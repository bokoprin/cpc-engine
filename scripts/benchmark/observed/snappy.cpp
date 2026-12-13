#include "snappy.h"
#include "snappy-sinksource.h"
#include <string>
#include <vector>
int main() {
    for (int n : {1, 10, 100, 1000, 10000, 100000}) {
        std::string input(n, 'x');
        std::vector<char> packed(snappy::MaxCompressedLength(n));
        snappy::ByteArraySource source(input.data(), input.size());
        snappy::UncheckedByteArraySink sink(packed.data());
        auto size = snappy::Compress(&source, &sink);
        snappy::ByteArraySource encoded(packed.data(), size);
        std::string decoded(n, ' ');
        snappy::UncheckedByteArraySink result(decoded.data());
        if (!snappy::Uncompress(&encoded, &result) || decoded != input) return 1;
    }
}
