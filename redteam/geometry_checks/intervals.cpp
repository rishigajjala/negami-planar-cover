// Enumerate unlabeled noncrossing partitions on a fixed sequence of 6q
// positions. Number blocks in order of first appearance. Revisiting a
// block underneath an unfinished block forces an alternating pair.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>

namespace {
constexpr int limit = 8;
int q, opened, top, stack[limit], left[limit], pos[limit][6];
std::array<std::uint64_t, limit + 1> buckets;

void visit(int i) {
  if (i == 6 * q) {
    assert(top == 0 && opened == q);
    int count = 0;
    for (int b = 0; b < q; ++b) {
      int consecutive = 0;
      for (int j = 0; j < 6; ++j)
        consecutive += (pos[b][(j + 1) % 6] == (pos[b][j] + 1) % (6 * q));
      count += (consecutive == 5);
    }
    ++buckets[count];
    return;
  }
  if (opened < q) {
    int b = opened++;
    stack[top++] = b;
    left[b] = 5;
    pos[b][0] = i;
    visit(i + 1);
    --top;
    --opened;
  }
  if (top > 0) {
    int b = stack[top - 1];
    pos[b][6 - left[b]] = i;
    if (!--left[b])
      --top;
    visit(i + 1);
    if (!left[b])
      stack[top++] = b;
    ++left[b];
  }
}

std::uint64_t expected() {
  // Coefficient of x^q in the formal solution of F = 1 + x F^6.
  std::uint64_t binomial = 1;
  for (int j = 1; j <= q; ++j)
    binomial = binomial * (5 * q + j) / j;
  return binomial / (5 * q + 1);
}
} // namespace

int main() {
  std::uint64_t all = 0;
  for (q = 2; q <= limit; ++q) {
    buckets.fill(0);
    visit(0);
    if (buckets[0] || buckets[1])
      return 1;
    std::uint64_t total = 0;
    for (int i = 2; i <= q; ++i)
      total += buckets[i];
    if (total != expected() || !buckets[2])
      return 2;
    all += total;
    std::cout << "q=" << q << ", exactly two intervals " << buckets[2]
              << ", total " << total << '\n';
  }
  std::cout << "tested noncrossing partitions " << all << '\n';
}
