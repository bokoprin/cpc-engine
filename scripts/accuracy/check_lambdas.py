"""Check source definitions against hand-labelled lines, independently of USRs."""
from pathlib import Path
import os
import sys
import tempfile
from types import SimpleNamespace

from inputs import database
from score import evaluate, graph, reference, units


def check(cli, extractor, oracle):
    opts = SimpleNamespace(cli=cli, extractor=extractor, oracle=oracle)
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp)
        src = root / "src"
        src.mkdir()
        (src / "member.hpp").write_text("""struct Options {
    int (*first)(int) = [](int x) { return x; };
    int (*second)(int) = [](int x) { return x + 1; };
};
template<typename T> int sum(T x) {
    auto a = [](T y) { return y; };
    auto b = [](T y) { return y + 1; };
    return a(x) + b(x);
}
""")
        main = src / "main.cpp"
        main.write_text('#include "member.hpp"\nint main() { return sum(4); }\n')
        database(src, [main], ["clang++", "-std=c++17"])
        result = evaluate(opts, src, root / "graph")
        nodes, _ = graph(root / "graph")
        lines = {int(n[7]) for n in nodes.values() if n[6] == "member.hpp"
                 and n[1] == "METHOD" and n[2] == "operator()" and n[13] == "false"}
        _, defs = reference(root / "graph.ref", units(src))
        data = (src / "member.hpp").read_bytes()
        ref = {data[:pos].count(b"\n")+1 for name, pos in defs if name == "member.hpp"}
        if lines != {2, 3, 6, 7} or ref != {2, 3, 5, 6, 7} or result["headers"]["f1"] != 1:
            raise ValueError(f"lambda coverage: methods={lines}, reference={ref}, metrics={result}")
        print("Lambda definitions PASS")


if __name__ == "__main__":
    os.environ["CPG_STRICT_CLANG"] = "1"
    check(*(Path(p).resolve(strict=True) for p in sys.argv[1:]))
