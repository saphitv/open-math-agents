#include <algorithm>
#include <cmath>
#include <iostream>
#include <vector>

int main() {
    const int end = 100000000, radius = 65535, top = end + radius;
    std::vector<bool> composite(top + 1), repeated(top / 2 + 1), square(4 * top + 1);
    composite[0] = composite[1] = true;
    for (int i = 2; i <= top / i; ++i) {
        if (!composite[i])
            for (int j = i*i; j <= top; j += i) composite[j] = true;
        for (int j = i*i; j <= top/2; j += i*i) repeated[j] = true;
    }
    for (int i = 0; i*i <= 4*top; ++i) square[i*i] = true;
    std::vector<bool> member(top + 1);
    for (int p = 7; p <= top; p += 8) {
        const int q = (p-1)/2;
        member[p] = !composite[p] && !repeated[q] && !square[q+1] && !square[4*p-q];
    }
    std::vector<int> allowed{1};
    for (int d=3; d<=radius; d+=2) if (!composite[d]) allowed.push_back(d);
    int max_distance=0, count=0;
    for (int e=48; e<=end; e+=2) {
        int found=0;
        for (int d:allowed) {
            if (d>e) break;
            if (member[e-d] || member[e+d]) {found=d; break;}
        }
        if (!found) {
            ++count;
            std::cout << (e<=radius ? "exception " : "unresolved ") << e << '\n';
        }
        max_distance=std::max(max_distance,found);
    }
    std::cout << "inclusive limit " << end << ", unmatched " << count
              << ", largest nearest witness distance " << max_distance << '\n';
}
