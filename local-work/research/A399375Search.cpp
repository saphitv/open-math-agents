#include <bit>
#include <cstdint>
#include <iostream>
#include <vector>
int main() {
  constexpr int limit = 1 << 24;
  std::vector<int> least(limit), index(limit), primes;
  for (int n = 2; n < limit; ++n) {
    if (!least[n]) {
      least[n] = n;
      index[n] = primes.size();
      primes.push_back(n);
    }
    for (int p : primes) {
      if (p > least[n] || (int64_t)p*n >= limit) break;
      least[p*n] = p;
    }
  }
  int bad = 0, matches = 0;
  for (unsigned n = 1; n < limit; n += 2) {
    int tree[32], input[32], t = 0, s = 0, shift = 0;
    for (unsigned k = n; k > 1; k >>= 1) {
      if (k & 1) ++shift;
      else tree[t++] = shift;
    }
    tree[t++] = shift;
    for (unsigned k = n; k > 1; k /= least[k]) input[s++] = index[least[k]];
    if (t != s) continue;
    bool same = true;
    for (int j = 1; j < s; ++j) {
      if (tree[j]-tree[0] != input[j]-input[0]) {same=false;break;}
    }
    if (!same) continue;
    ++matches;
    if (!std::has_single_bit(n+1) || least[n] != (int)n) {
      std::cout << "counterexample candidate " << n << '\n';
      if (++bad == 30) break;
    } else std::cout << "Mersenne prime " << n << '\n';
  }
  std::cout << "exclusive upper bound " << limit << ", equalities " << matches
    << ", other candidates " << bad << '\n';
}
