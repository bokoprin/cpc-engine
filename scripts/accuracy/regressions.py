"""Observable behavior. Every red case is a real failure, never an expected pass."""

import subprocess

from inputs import database
from score import method_name, analyze, graph, targets, write


def order(opts, dest):
    src = dest / "src"
    db = []
    for unit, directory, value in [("one", "a", 11), ("two", "b", 22)]:
        inc = src / directory
        inc.mkdir(parents=True)
        (inc / "common.h").write_text(f"static inline int same(void){{return {value};}}\n")
        file = src / (unit + ".c")
        file.write_text(f"#include <common.h>\nint {unit}(void){{return same();}}\n")
        args = ["clang", "-std=c11", "-I" + str(inc), "-c", str(file)]
        db.append(dict(directory=str(src), file=str(file), arguments=args))
        subprocess.run([*args, "-o", dest / (unit + ".o")], check=True)
    main = dest / "main.c"
    main.write_text("int one(void); int two(void); int main(void){return one()!=11 || two()!=22;}")
    subprocess.run(["clang", dest / "one.o", dest / "two.o", main, "-o", dest / "demo"], check=True)
    subprocess.run([dest / "demo"], check=True)
    expected = [("one.c", "a/common.h"), ("two.c", "b/common.h")]
    runs = {}
    for label, rows in [("ab", db), ("ba", db[::-1])]:
        cache = dest / ("cache-" + label)
        for temp, entries in [("cold", rows), ("warm-reversed", rows[::-1])]:
            write(src / "compile_commands.json", entries)
            key = label + "-" + temp
            out = dest / key
            analyze(opts, src, out, cache=cache)
            edges = graph(out)[1]
            actual = sorted({(a[6], b[6]) for a, b, k in edges if k == "CALL"})
            hits = 0 if temp == "cold" else 2
            cache_ok = f"cache hits: {hits}, misses: {2 - hits})" in (out / "cli.log").read_text()
            runs[key] = dict(
                actual=actual, cache_ok=cache_ok, passed=cache_ok and actual == expected
            )
    return dict(expected=expected, runs=runs, passed=all(r["passed"] for r in runs.values()))


def callback(opts, dest):
    src = dest / "src"
    src.mkdir()
    file = src / "cb.c"
    file.write_text("""#include <stdio.h>
typedef void (*Callback)(void);
static void first(void) {puts("first");}
static void second(void) {puts("second");}
static Callback active = first;
static void set(Callback cb) { active=cb; }
int main(void) {
  active();
  set(second);
  active();
  set(first);
  active();
  return 0;
}
""")
    database(src, [file], ["clang", "-std=c11"])
    subprocess.run(["clang", file, "-o", dest / "demo"], check=True)
    trace = subprocess.check_output([dest / "demo"], text=True).splitlines()
    if trace != ["first", "second", "first"]:
        raise ValueError("unexpected callback driver trace")
    analyze(opts, src, dest / "graph")
    edges = graph(dest / "graph")[1]
    actual = [sorted({method_name(b) for b in targets(edges, "cb.c", line)}) for line in (8, 10, 12)]
    return dict(expected=trace, actual=actual, passed=actual == [[x] for x in trace])


def partial(opts, dest):
    src = dest / "src"
    src.mkdir()
    file = src / "bad.c"
    file.write_text('int present(void){return 1;}\n#include "missing-accuracy.h"\n')
    database(src, [file], ["clang", "-std=c11"])
    # The oracle must reject a nonempty but incomplete translation unit.
    proc = subprocess.run([opts.oracle, src], capture_output=True, text=True, timeout=30)
    (dest / "rejected.log").write_text(proc.stdout + proc.stderr)
    if proc.returncode <= 0 or "missing-accuracy.h" not in proc.stderr:
        raise ValueError("oracle did not reject the missing include")
    try:
        analyze(opts, src, dest / "graph")
    except ValueError as exc:
        if "Clang incomplete" not in str(exc):
            raise
        return dict(passed=True, reason=str(exc))
    return dict(passed=False, reason="partial AST counted as success")


def cache(opts, dest):
    root = dest / "src"
    root.mkdir()
    file = root / "main.c"
    file.write_text("#include <choice.h>\nint f(void){return FN();}\n")
    shared = dest / "cache"

    def header(directory, name):
        path = root / directory
        path.mkdir(exist_ok=True)
        (path / "choice.h").write_text(
            f"#if FLAG\n#define FN {name}\n#else\n#define FN off_{name}\n#endif\n"
            "static inline int FN(void){return 1;}\n"
        )

    header("a", "red")
    header("b", "green")
    runs = {}

    def test(label, expected, hits=0, directory="a", flag=1, fuzzy=False):
        database(
            root, [file], ["clang", "-std=c11", "-I" + str(root / directory), f"-DFLAG={flag}"]
        )
        out = dest / label
        analyze(opts, root, out, cache=shared, fuzzy=fuzzy)
        calls = sorted({method_name(b) for a, b, k in graph(out)[1] if k == "CALL"})
        hit_ok = f"cache hits: {hits}, misses: {1 - hits})" in (out / "cli.log").read_text()
        runs[label] = dict(
            calls=calls, cache_ok=hit_ok, passed=hit_ok and (fuzzy or calls == [expected])
        )

    test("cold", "red")
    test("warm", "red", hits=1)
    (shard,) = shared.rglob("*.tushard")
    data = shard.read_bytes()
    if data[:8] != b"TUSHARD6":
        raise ValueError("update cache compatibility test for new format")
    shard.write_bytes(b"TUSHARD5" + data[8:])
    test("old-magic", "red")
    header("a", "pink")
    test("header", "pink")
    test("macro", "off_pink", flag=0)
    test("include", "off_green", flag=0, directory="b")
    test("fuzzy", None, flag=0, directory="b", fuzzy=True)
    test("clang-again", "off_green", hits=1, flag=0, directory="b")
    return dict(runs=runs, passed=all(r["passed"] for r in runs.values()))


def zlib_branch(out):
    actual = sorted({method_name(b) for b in targets(graph(out)[1], "deflate.c", 1185)})
    expected = ["deflate_fast", "deflate_slow"]
    return dict(actual=actual, expected=expected, passed=actual == expected)
