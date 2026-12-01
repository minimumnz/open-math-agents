// Given 15-vertex parents with 273 edges, count possible common-neighbour
// sets of the two new vertices after a necessary deletion-budget test.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <iostream>
#include <string>

using Mask = unsigned;
constexpr int n = 15;
constexpr int full = (1 << n) - 1;

int main(int argc, char** argv) {
    if (argc != 2) return 2;
    int s = std::stoi(argv[1]), q = n - s;
    if (q < 1 || q > 6) return 2;
    const int slack = n*(n-1) - s*(s-1)/2 - (406-273-s);
    std::array<std::array<uint16_t, 1<<n>, n> costs{};
    int first;
    while (std::cin >> first) {
        std::array<std::array<Mask,n>,n> adj{};
        for (int t=0; t<273; ++t) {
            int a, b, c;
            if (t == 0) a = first;
            else if (!(std::cin >> a)) return 2;
            if (!(std::cin >> b >> c) || !(0 <= a && a < b && b < c && c < n)) return 2;
            if (adj[a][b] & (1u << c)) return 2;
            adj[a][b] |= 1u<<c; adj[a][c] |= 1u<<b;
            adj[b][a] |= 1u<<c; adj[b][c] |= 1u<<a;
            adj[c][a] |= 1u<<b; adj[c][b] |= 1u<<a;
        }
        // cost_w(S) = min over T contained in S of q*(|S|-|T|)+e(link_w[T]).
        for (int w=0; w<n; ++w) {
            std::array<uint8_t, 1<<n> edges{};
            auto &cost = costs[w];
            cost[0] = 0;
            const Mask allowed = full ^ (1u<<w);
            for (Mask m=0; m!=allowed;) {
                m = (m - allowed) & allowed;
                int bit = std::countr_zero(m);
                Mask prev = m & (m-1);
                edges[m] = edges[prev] + std::popcount(adj[w][bit] & prev);
                cost[m] = edges[m];
            }
            for (int bit=0; bit<n; ++bit) if (bit!=w) {
                Mask rest = allowed ^ (1u<<bit);
                Mask m=0;
                do {
                    auto &entry = cost[m | (1u<<bit)];
                    entry = std::min<int>(entry, q + cost[m]);
                    m = (m - rest) & rest;
                } while (m);
            }
        }
        int survived=0, total=0;
        for (Mask w=1; w<=full; ++w) if (std::popcount(w)==q) {
            int charge=0;
            for (Mask left=w; left; left &= left-1)
                charge += costs[std::countr_zero(left)][full ^ w];
            survived += charge <= q*slack;
            ++total;
        }
        std::cout << survived << ' ' << total << '\n';
    }
    return std::cin.eof() ? 0 : 2;
}
