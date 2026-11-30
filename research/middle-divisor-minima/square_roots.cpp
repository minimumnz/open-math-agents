#include <algorithm>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using U = std::uint64_t;
struct Factor {
  unsigned p, e;
};
// Enumerate the divisors strictly below the square root in the middle interval.
unsigned count(U x, U k, const std::vector<Factor> &f, unsigned j) {
  if (j == f.size())
    return 2 * x * x >= k * k && x < k;
  auto [p, e] = f[j];
  unsigned c = 0;
  for (unsigned i = 0; i <= 2 * e && x <= k; ++i, x *= p)
    c += count(x, k, f, j + 1);
  return c;
}
int main(int argc, char **argv) {
  if (argc != 2)
    return 2;
  U lim = std::stoull(argv[1]);
  if (lim > 500000000 || !lim)
    return 2;
  std::vector<unsigned> spf(lim + 1);
  for (unsigned k = 3; k <= lim / k; k += 2)
    if (!spf[k])
      for (U i = U(k) * k; i <= lim; i += 2 * k)
        if (!spf[i])
          spf[i] = k;
  std::vector<U> first;
#pragma omp parallel
  {
    std::vector<U> local;
    std::vector<Factor> f;
#pragma omp for schedule(dynamic, 4096)
    for (unsigned k = 1; k <= lim; k += 2) {
      f.clear();
      unsigned remain = k, tau = 1, maxe = 0;
      while (remain > 1) {
        unsigned p = spf[remain] ? spf[remain] : remain, e = 0;
        do {
          remain /= p;
          ++e;
        } while (remain % p == 0);
        f.push_back({p, e});
        tau *= 2 * e + 1;
        maxe = std::max(maxe, 2 * e);
      }
      // Removing any prime power leaves at least m divisors at a count m.
      if (tau / (maxe + 1) < 31)
        continue;
      unsigned m = 1 + 2 * count(1, k, f, 0);
      if (m >= 31) {
        if (m >= local.size())
          local.resize(m + 1);
        if (!local[m] || k < local[m])
          local[m] = k;
      }
    }
#pragma omp critical
    {
      if (first.size() < local.size())
        first.resize(local.size());
      for (unsigned i = 31; i < local.size(); i += 2)
        if (local[i] && (!first[i] || local[i] < first[i]))
          first[i] = local[i];
    }
  }
  for (unsigned i = 31; i < first.size(); i += 2)
    if (first[i])
      std::cout << i << " " << first[i] * first[i] << " " << first[i] << "\n";
}
