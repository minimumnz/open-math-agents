#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using U = std::uint64_t;
struct Block {
  std::array<U, 64> first{};
  U left = 0, right = 0;
};
// On row n the j-th width increment has sign (-1)^(j+1) and is active
// precisely when n = j*(j+1)/2 + j*r, r >= 0. No factoring is used here.
int main(int argc, char **argv) {
  const U end = argc > 1 ? std::stoull(argv[1]) : 11890646454ULL;
  const U block = 1 << 19;
  std::vector<Block> results((end + block - 1) / block);
#pragma omp parallel for schedule(dynamic)
  for (U k = 0; k < results.size(); ++k) {
    U low = 1 + k * block, high = std::min(end, low + block - 1);
    std::vector<std::int32_t> width(high - low + 1, 0);
    for (U j = 1, t = 1; t <= high; ++j, t += j) {
      auto start = t >= low ? t : low + (j - (low - t) % j) % j;
      int sign = (j & 1) ? 1 : -1;
      for (U i = start; i <= high; i += j)
        width[i - low] += sign;
    }
    auto &r = results[k];
    while (r.left < width.size() && width[r.left] != 0)
      ++r.left;
    if (r.left == width.size()) {
      r.right = r.left;
      continue;
    }
    U length = 0;
    for (U i = r.left; i < width.size(); ++i) {
      if (width[i] != 0) {
        ++length;
        continue;
      }
      if (length && length < r.first.size() && !r.first[length])
        r.first[length] = low + i - length;
      length = 0;
    }
    r.right = length;
  }
  std::array<U, 64> first{};
  U carry = 0;
  for (U k = 0; k < results.size(); ++k) {
    const auto &r = results[k];
    U low = 1 + k * block;
    if (r.left == std::min(block, end - low + 1)) {
      carry += r.left;
      continue;
    }
    U length = carry + r.left;
    if (length && length < first.size() && !first[length])
      first[length] = low - carry;
    for (U n = 1; n < first.size(); ++n)
      if (!first[n])
        first[n] = r.first[n];
    carry = r.right;
  }
  for (U n = 1; n < first.size(); ++n)
    if (first[n])
      std::cout << n << " " << first[n] << "\n";
}
