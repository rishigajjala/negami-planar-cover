// Independent certificate check based on proof.md and charges.xz only.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <compare>
#include <cstdint>
#include <deque>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <numeric>
#include <set>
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
using u16 = uint16_t;
using u8 = uint8_t;
constexpr i64 D = 1610612736;
constexpr u32 C = 2*D;
constexpr i64 gamma = (C+35LL)/36;
constexpr int all = 63;
constexpr int ng = 48;
const auto startTime = chrono::steady_clock::now();
template<class... Args> void report(Args... args) {
    const auto t = chrono::duration_cast<chrono::milliseconds>(chrono::steady_clock::now() - startTime).count();
    cout << "[" << t << " ms] ";
    (cout << ... << args) << endl;
}
#define CHECK(c) do { if (!(c)) throw runtime_error("Check failed at " + string(__FILE__) + " line " + to_string(__LINE__) + ": " #c); } while(0)

bool sortedOrder=false;
vector<int> preOrder;
#include "disks.inc"
#include "money.inc"
#include "faces.inc"

int run(int argc, char** argv) {
    CHECK(argc==3);
    CHECK(string(argv[2])=="sorted" || string(argv[2])=="paper");
    sortedOrder=string(argv[2])=="sorted";
    report(sortedOrder?"Ascending endpoint order, incident layer copies.":"Manuscript order, all layer copies.");
    initializeGroup();
    makeCatalog();
    readCharges(argv[1]);
    localChecks();
    makeWalks();
    for(int mode=0; mode<=5; ++mode) checkFaces(mode);
    report("All local bounds and all six face modes verified.");
    return 0;
}
}
int main(int argc,char** argv) {
    try { return check::run(argc,argv); }
    catch(const std::exception& ex) { std::cerr << ex.what() << std::endl; return 1; }
}
