// Dynamic targets are identified by return value and definition line.
#include <cstdio>

class Base {
public:
    virtual ~Base() = default;
    virtual int code() const = 0;
};

class A final : public Base {
public:
    int code() const override { return 11; } // target 11
};

class B final : public Base {
public:
    int code() const override { return 22; } // target 22
};

class C final : public Base {
public:
    int code() const override { return 33; } // target 33
};

int main() {
    A a;
    B b;
    C c;
    A& ra = a;         // ローカル参照
    A& alias = ra;     // 参照の別名
    const A& cr = a;   // const参照
    B* pb = &b;        // 非constポインタ
    const B* cpb = &b; // constポインタ
    A copy = a;        // 値コピー
    Base& up = c;      // 基底クラス参照（アップキャスト）

    std::printf("%d %d\n", __LINE__, a.code());
    std::printf("%d %d\n", __LINE__, ra.code());
    std::printf("%d %d\n", __LINE__, alias.code());
    std::printf("%d %d\n", __LINE__, cr.code());
    std::printf("%d %d\n", __LINE__, pb->code());
    std::printf("%d %d\n", __LINE__, (*pb).code());
    std::printf("%d %d\n", __LINE__, cpb->code());
    std::printf("%d %d\n", __LINE__, copy.code());
    std::printf("%d %d\n", __LINE__, up.code());
    std::printf("%d %d\n", __LINE__, b.code());
}
