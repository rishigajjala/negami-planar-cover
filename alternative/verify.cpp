// Alternative verification of the integer color certificate.
#include <algorithm>
#include <array>
#include <bit>
#include <compare>
#include <cstdint>
#include <fstream>
#include <cstddef>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <stdexcept>
#include <string>
#include <tuple>
#include <utility>
#include <vector>

namespace check {
using namespace std;
using i64 = int64_t;
using u64 = uint64_t;
using u32 = uint32_t;
using u8 = uint8_t;
static_assert(numeric_limits<int>::digits >= 31);
constexpr i64 D = 1610612736;
constexpr u32 C = 2 * D;
constexpr int all = 63, ng = 48;
template <class... Args> void report(Args... args) {
    (cout << ... << args) << endl;
}
#define CHECK(c)                                                                                   \
    do {                                                                                           \
        if (!(c))                                                                                  \
            throw runtime_error("Failed at " + string(__FILE__) + " line " + to_string(__LINE__) + \
                                ": " #c);                                                          \
    } while (0)

#include "disks.inc"
#include "payments.inc"
#include "faces.inc"

void run(const char* file) {
    initializeGroup();
    makeCatalog();
    getLinks();
    Payments(file).check();
    for (int mode = 0; mode <= 5; ++mode)
        checkFaces(mode);
    report("All link, node and face inequalities verified.");
}
} // namespace check
int main(int argc, char** argv) {
    try {
        if (argc != 2)
            throw std::runtime_error("Usage: verify table.bin");
        check::run(argv[1]);
    } catch (const std::exception& ex) {
        std::cerr << ex.what() << std::endl;
        return 1;
    }
    return 0;
}
