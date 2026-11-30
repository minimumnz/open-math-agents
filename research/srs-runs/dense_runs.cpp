#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using U = std::uint64_t;
struct Segment {
  std::array<U, 65> first{};
  U left = 0, right = 0;
};
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  U last = std::stoull(argv[1]), width = 1ULL << 20;
  if (last < 1 || last > 100000000000000ULL)
    return 2;
  std::vector<Segment> blocks((last + width - 1) / width);
#pragma omp parallel for schedule(dynamic)
  for (U j = 0; j < blocks.size(); ++j) {
    U lo = 1 + j * width, hi = std::min(last, lo + width - 1);
    std::vector<unsigned char> x(hi - lo + 1);
    U a = 1;
    // Binary search the smallest a for which 2*a*a >= lo.
    U top = 1;
    while (2 * top * top < lo)
      top *= 2;
    while (a < top) {
      U m = (a + top) / 2;
      if (2 * m * m < lo)
        a = m + 1;
      else
        top = m;
    }
    for (; a * a <= hi; ++a) {
      U left = std::max(a, (lo + a - 1) / a), right = std::min(2 * a, hi / a);
      for (U i = a * left; i <= a * right; i += a)
        x[i - lo] = 1;
    }
    Segment &s = blocks[j];
    while (s.left < x.size() && x[s.left])
      ++s.left;
    U run = 0;
    for (U i = s.left; i < x.size(); ++i) {
      if (x[i]) {
        ++run;
        continue;
      }
      if (run >= s.first.size())
        std::abort();
      if (run >= 10 && run < s.first.size() && !s.first[run])
        s.first[run] = lo + i - run;
      run = 0;
    }
    s.right = run;
  }
  U carry = 0;
  std::array<U, 65> out{};
  for (U j = 0; j < blocks.size(); ++j) {
    U lo = 1 + j * width, len = std::min(width, last - lo + 1);
    auto &s = blocks[j];
    if (s.left == len) {
      carry += len;
      continue;
    }
    U run = carry + s.left;
    if (run >= out.size())
      std::abort();
    if (run >= 10 && run < out.size() && !out[run])
      out[run] = lo - carry;
    for (U t = 10; t < out.size(); ++t)
      if (!out[t])
        out[t] = s.first[t];
    carry = s.right;
  }
  for (U i = 10; i < out.size(); ++i)
    if (out[i])
      std::cout << i << " " << out[i] << "\n";
}
