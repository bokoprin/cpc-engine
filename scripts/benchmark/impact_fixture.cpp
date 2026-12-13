// Caller-graph impact fixture for benchmarking: C++17, self-contained, no includes.
// Each function definition occupies a single line; comments state the expected callers/callees.

// Positive case: leaf of a two-hop chain; expected caller is middleChainNode only.
int leafNodeValue(int seed) { return seed + 1; }

// Positive case: middle of the two-hop chain; expected callers are rootChainEntry only, callee is leafNodeValue.
int middleChainNode(int seed) { return leafNodeValue(seed) * 2; }

// Positive case: top of the two-hop chain; expected callee is middleChainNode only, called by both self-checks.
int rootChainEntry(int seed) { return middleChainNode(seed) + 3; }

// Negative case: sibling unrelated to the chain; only negativeSelfCheck calls this.
int unrelatedSiblingNode(int seed) { return seed - 1; }

// Base interface for the virtual override graph; no direct callers, overrides are invoked through references.
struct VirtualBase { virtual int value(int seed) const { return seed; } };

// First override; expected caller is virtual dispatch inside overrideProbe.
struct VirtualAlpha : VirtualBase { int value(int seed) const override { return seed + 10; } };

// Second override; expected caller is virtual dispatch inside overrideProbe.
struct VirtualBeta : VirtualBase { int value(int seed) const override { return seed + 20; } };

// Positive case: two-class override dispatch; expected callees are VirtualAlpha::value and VirtualBeta::value.
int overrideProbe(int seed) { VirtualAlpha alpha; VirtualBeta beta; VirtualBase& a = alpha; VirtualBase& b = beta; return a.value(seed) + b.value(seed); }

// Positive case: callback target; expected caller is runCallback only.
int callbackTarget(int seed) { return seed * 5; }

// Positive case: invokes the target through a function pointer; expected callee is the selected local target.
int runCallback(int seed) { int (*callback)(int) = callbackTarget; return callback(seed); }

// Positive case: recursion; expected callers are itself and recursiveDriver.
int recursiveAccumulate(int remaining) { return remaining <= 0 ? 0 : remaining + recursiveAccumulate(remaining - 1); }

// Positive case: recursion entry; expected callee is recursiveAccumulate only.
int recursiveDriver(int count) { return recursiveAccumulate(count); }

// Positive self-check: true when chain, override dispatch, callback, and recursion match expected deterministic values.
bool positiveSelfCheck() { return rootChainEntry(2) == 9 && overrideProbe(0) == 30 && runCallback(4) == 20 && recursiveDriver(4) == 10; }

// Negative self-check: true when the chain does not accidentally depend on unrelatedSiblingNode (value must stay 9).
bool negativeSelfCheck() { return rootChainEntry(2) != unrelatedSiblingNode(1); }

int silentLeaf() { return 77; }
struct Left { int convert() const { return 4; } };
struct Right { int convert() const { return 5; } };
int leftOnly(Left a) { return a.convert(); }
int rightOnly(Right b) { return b.convert(); }
int main() { return positiveSelfCheck() && negativeSelfCheck() && leftOnly({}) == 4 && rightOnly({}) == 5 ? 0 : 1; }

struct Shape { virtual int sides() const = 0; virtual ~Shape() = default; };
struct Square : Shape { int sides() const override { return 4; } };
struct Triangle : Shape { int sides() const override { return 3; } };
int heapShape() {
    Shape *shape = new Square;
    int n = shape->sides();
    delete shape;
    return n;
}
int temporaryShape() { return Triangle().sides(); }
int borrowedShape(Shape &value) { return value.sides(); }
