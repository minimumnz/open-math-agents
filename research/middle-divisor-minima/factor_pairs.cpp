#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <vector>
using U = std::uint64_t;
U root(U n) {
  U a = std::sqrt(static_cast<long double>(n));
  while ((a + 1) * (a + 1) <= n)
    ++a;
  while (a * a > n)
    --a;
  return a;
}
int main(int argc, char **argv) {
  // Each factor pair contributes two complementary divisors, or one on the
  // diagonal.
  if (argc != 2)
    return 2;
  const U bound = std::stoull(argv[1]), block = 1ULL << 21;
  if (!bound || bound > 100000000000000ULL)
    return 2;
  std::vector<U> first(1);
#pragma omp parallel
  {
    std::vector<U> local(1);
    std::vector<std::uint32_t> counts(block / 2);
#pragma omp for schedule(dynamic)
    for (U k = 0; k < (bound + block - 1) / block; ++k) {
      U lo = k * block + 1, hi = std::min(bound, (k + 1) * block);
      U len = (hi - lo) / 2 + 1;
      std::fill(counts.begin(), counts.begin() + len, 0);
      for (U a = std::max<U>(1, root(lo / 2)) | 1; a * a <= hi; a += 2) {
        U b = std::max(a, (lo + a - 1) / a) | 1, end = std::min(2 * a, hi / a);
        if (b == a && b <= end) {
          ++counts[(a * b - lo) / 2];
          b += 2;
        }
        for (U ix = (a * b - lo) / 2; b <= end; b += 2, ix += a)
          counts[ix] += 2;
      }
      for (U i = 0; i < len; ++i) {
        unsigned m = counts[i];
        if (!m)
          continue;
        if (m >= local.size())
          local.resize(m + 1);
        U n = lo + 2 * i;
        if (!local[m] || n < local[m])
          local[m] = n;
      }
    }
#pragma omp critical
    {
      if (first.size() < local.size())
        first.resize(local.size());
      for (unsigned m = 1; m < local.size(); ++m)
        if (local[m] && (!first[m] || local[m] < first[m]))
          first[m] = local[m];
    }
  }
  for (unsigned m = 1; m < first.size(); ++m)
    if (first[m])
      std::cout << m << " " << first[m] << "\n";
}
