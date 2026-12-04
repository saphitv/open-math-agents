#include <algorithm>
#include <cmath>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <vector>

using i64 = std::int64_t;

i64 value(i64 n) {
    return n * (n - 1) / 2 + 2;
}

i64 power(i64 a, i64 n, i64 p) {
    i64 out = 1;
    for (; n; n /= 2) {
        if (n % 2) out = out * a % p;
        a = a * a % p;
    }
    return out;
}

// Tonelli–Shanks for a nonzero quadratic residue modulo an odd prime.
i64 root(i64 a, i64 p) {
    if (p % 4 == 3) return power(a, (p + 1) / 4, p);
    i64 odd = p - 1;
    int e = 0;
    while (odd % 2 == 0) { odd /= 2; ++e; }
    i64 z = 2;
    while (power(z, (p - 1) / 2, p) == 1) ++z;
    i64 c = power(z, odd, p), x = power(a, (odd + 1) / 2, p);
    i64 t = power(a, odd, p);
    while (t != 1) {
        int j = 1;
        i64 s = t * t % p;
        while (s != 1) {
            if (++j >= e) throw std::logic_error("invalid residue");
            s = s * s % p;
        }
        i64 b = power(c, i64(1) << (e - j - 1), p);
        x = x * b % p;
        c = b * b % p;
        t = t * c % p;
        e = j;
    }
    return x;
}

std::vector<bool> sieve(int N) {
    std::vector<bool> ok(N + 1, true);
    ok[0] = false;
    auto strike = [&](i64 first, i64 period, i64 divisor) {
        for (i64 n = first; n <= N; n += period)
            if (value(n) != divisor) ok[n] = false;
    };
    strike(4, 4, 2);
    strike(5, 4, 2);
    i64 limit = std::sqrt(static_cast<long double>(value(N)));
    while ((limit + 1) * (limit + 1) <= value(N)) ++limit;
    while (limit * limit > value(N)) --limit;
    std::vector<bool> prime(limit + 1, true);
    for (i64 p = 3; p <= limit; p += 2) {
        if (!prime[p]) continue;
        for (i64 j = p * p; j <= limit; j += 2 * p) prime[j] = false;
        i64 a = (p - 15 % p) % p;
        if (a && power(a, (p - 1) / 2, p) != 1) continue;
        i64 r = a ? root(a, p) : 0;
        if (r * r % p != a) throw std::logic_error("wrong square root");
        i64 first = (1 + r) * ((p + 1) / 2) % p;
        strike(first, p, p);
        if (r) strike((p + 1 - first) % p, p, p);
    }
    return ok;
}

struct IndexTest {
    const std::vector<int>& pos;
    i64 rectangles = 0;
    bool check(int lo, int hi, int low, int high) {
        ++rectangles;
        if (lo > high || lo + low >= static_cast<int>(pos.size())) return true;
        if (pos[lo + low] >= pos[hi] + pos[high] - 1) return true;
        if (lo == hi && low == high) {
            std::cerr << "Failing prime indices " << pos[lo] << ' ' << pos[low]
                      << ' ' << pos[lo + low] << '\n';
            return false;
        }
        if (hi - lo > high - low) {
            int mid = lo + (hi - lo) / 2;
            return check(lo, mid, low, high) && check(mid + 1, hi, low, high);
        }
        int mid = low + (high - low) / 2;
        return check(lo, hi, low, mid) && check(lo, hi, mid + 1, high);
    }
};

bool direct(int N, const std::vector<bool>& flags) {
    std::vector<int> prefix(N + 1);
    for (int n = 1; n <= N; ++n) {
        bool isprime = true;
        for (i64 d = 2; d * d <= value(n); ++d)
            if (value(n) % d == 0) { isprime = false; break; }
        if (isprime != flags[n]) throw std::logic_error("sieve mismatch");
        prefix[n] = prefix[n - 1] + isprime;
    }
    for (int a = 1; a < N; ++a)
        for (int b = a + 1; b <= N; ++b)
            if (prefix[b] - prefix[a - 1] > prefix[b - a + 1]) return false;
    return true;
}

int main(int argc, char** argv) {
    int N = argc == 2 ? std::stoi(argv[1]) : 100000000;
    if (N < 1 || N > 1000000000) return 2;
    auto flags = sieve(N);
    std::vector<int> indices;
    for (int n = 1; n <= N; ++n) if (flags[n]) indices.push_back(n);
    IndexTest test{indices};
    bool passed = test.check(0, indices.size() - 1, 0, indices.size() - 1);
    if (!direct(std::min(N, 2000), flags))
        throw std::logic_error("small window counterexample");
    std::cout << "endpoint " << N << ", hits " << indices.size() << ", rectangles "
              << test.rectangles << ", all windows " << (passed ? "pass" : "fail") << '\n';
    return passed ? 0 : 1;
}
