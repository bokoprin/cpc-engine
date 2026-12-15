"""Positive and abstention checks for implicit receivers in class templates."""
import argparse
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "accuracy"))
from inputs import database
from probes import analyze
from score import graph

SOURCE = """template<class T> struct Pool {
    template<class U = T> U* value() { return nullptr; }
    const T* value() const { return nullptr; }
    const T* view() const { return value(); }
    T* edit() { return value(); }
    const T* other(Pool& p) const { return p.value(); }
    const T* explicit_arg() const { return choose<T>(); }
    template<class U = T> U* choose() const { return nullptr; }
    const T* choose() const { return nullptr; }
    const T* ambiguous() const { return choose(); }
    template<class U = T> U* slot() { return nullptr; }
    virtual const T* slot() const { return nullptr; }
    const T* dynamic() const { return slot(); }
    bool probe() const { return noexcept(value()); }
};
template<class Base> struct Derived : Base {
    template<class U = int> U value() { return 0; }
    int value() const { return 1; }
    int load() const { return value(); }
};
"""


def check(opts):
    with tempfile.TemporaryDirectory() as tmp:
        root = Path(tmp) / "src"
        root.mkdir()
        unit = root / "pool.cpp"
        unit.write_text(SOURCE)
        database(root, [unit], ["clang++", "-std=c++17"])
        out = root.parent / "graph"
        analyze(opts, root, out)
        nodes, links = graph(out)
        calls = {int(n[7]) for n in nodes.values() if n[1] == "CALL" and n[6] == unit.name}
        edges = [(int(a[7]), int(b[7]), kind) for a, b, kind in links
                 if a[6] == unit.name and b[13] == "false"]
        if calls != {4, 5, 6, 7, 10, 13, 19} or edges != [(4, 3, "INDIRECT_CALL")]:
            raise ValueError(f"unexpected template calls {calls} or edges {edges}")
        print("Const template receiver PASS")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--cli", type=Path, required=True)
    parser.add_argument("--extractor", type=Path, required=True)
    parser.add_argument("--timeout", type=int, default=60)
    check(parser.parse_args())
