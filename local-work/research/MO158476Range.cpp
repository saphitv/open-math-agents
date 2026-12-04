#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using Z = std::int64_t;
using Factors = std::vector<std::pair<Z, int>>;

Z powerMod(Z x, Z e, Z m) {
    Z v = 1;
    while (e > 0) {
        if (e % 2) v = (__int128)v*x % m;
        x = (__int128)x*x % m;
        e /= 2;
    }
    return v;
}

bool distinctPowers(Z r, int exponent, Z q) {
    // r and q are different primes, so cancellation reduces a collision to r^k = 1 mod q.
    Z value = 1;
    for (int k = 1; k <= exponent; ++k) {
        value = (__int128)value*r % q;
        if (value == 1) return false;
    }
    return true;
}

bool isolated(const Factors &f, Z q, int e) {
    for (auto [r,a] : f)
        if (r != q && (!distinctPowers(r,a,q) || !distinctPowers(q,e,r))) return false;
    return true;
}

bool uniqueCount(const Factors &f, Z q) {
    std::vector<Z> divisors{1};
    for (auto [r,e] : f) {
        if (r == q) continue;
        std::size_t size = divisors.size();
        Z pow = 1;
        for (int k = 1; k <= e; ++k) {
            pow *= r;
            for (std::size_t j = 0; j < size; ++j) {
                Z d = divisors[j]*pow;
                if (d % q == 1) return false;
                divisors.push_back(d);
            }
        }
    }
    return true;
}

int main(int argc, char **argv) {
    int bound = argc == 2 ? std::stoi(argv[1]) : 10000000;
    assert(14 <= bound && bound <= 20000000);
    std::vector<bool> prime(bound+1,true);
    prime[0] = prime[1] = false;
    for (int r = 2; (Z)r*r <= bound; ++r)
        if (prime[r]) for (int j=r*r; j<=bound; j+=r) prime[j]=false;
    std::vector<int> ps, index(bound+1,-1);
    std::vector<Z> remaining;
    for (int p=17; p<=bound; ++p) if (prime[p] && p != 239) {
        index[p] = ps.size(); ps.push_back(p);
        remaining.push_back(((Z)p*p+1)/2);
    }
    std::vector<Factors> factors(ps.size());
    // Every odd prime divisor of p^2+1 is 1 modulo 4. Divide every such
    // prime up to sqrt(max n) from the two progressions solving x^2=-1 mod r.
    Z maxN=((Z)bound*bound+1)/2;
    for (int r=5; (Z)r*r<=maxN; r+=4) if (prime[r]) {
        Z root=0;
        for (int base=2; root*root%r!=r-1; ++base) root=powerMod(base,(r-1)/4,r);
        for (Z residue : {root,r-root}) for (int j=residue; j<=bound; j+=r) {
            int i=index[j]; if (i<0) continue;
            int e=0;
            assert(remaining[i] % r == 0);
            do { remaining[i]/=r; ++e; } while (remaining[i]%r==0);
            factors[i].push_back({r,e});
        }
    }
    int unresolved=0, elementary=0, both=0, residueOnly=0;
    for (std::size_t i=0; i<ps.size(); ++i) {
        if (remaining[i]>1) factors[i].push_back({remaining[i],1});
        Z product=1; bool count=false, residue=false;
        for (auto [r,e] : factors[i]) {
            for (int k=0;k<e;++k) product*=r;
            if(e>2) continue;
            count |= uniqueCount(factors[i],r);
            residue |= isolated(factors[i],r,e);
        }
        assert(product==((Z)ps[i]*ps[i]+1)/2);
        if(count) { ++elementary; both+=residue; }
        else if(residue) {
            ++residueOnly;
            for (auto [q,e] : factors[i]) if(e<=2 && isolated(factors[i],q,e)) {
                std::cout << "Residue " << ps[i] << " " << q << " " << e;
                for(auto [r,a] : factors[i]) std::cout << " " << r << "^" << a;
                std::cout << "\n";
                break;
            }
        }
        else {++unresolved; if(unresolved<=50) std::cout<<"Remaining p "<<ps[i]<<"\n";}
    }
    std::cout<<"Primes checked "<<ps.size()<<", ordinary count "<<elementary
             <<", both "<<both<<", residue test only "<<residueOnly<<", remaining "<<unresolved<<"\n";
}
