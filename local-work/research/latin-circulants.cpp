#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <numeric>
using Row = std::array<long long, 10>;
using Square = std::array<Row, 10>;
long long determinant(Square a) {
    int sign = 1;
    long long previous = 1;
    for (int k=0; k<9; ++k) {
        int pivot=k;
        while (pivot<10 && !a[pivot][k]) ++pivot;
        if (pivot==10) return 0;
        if (pivot!=k) { std::swap(a[pivot],a[k]); sign=-sign; }
        for (int i=k+1; i<10; ++i) for (int j=k+1; j<10; ++j) {
            __int128 x=static_cast<__int128>(a[i][j])*a[k][k]
                      -static_cast<__int128>(a[i][k])*a[k][j];
            assert(x%previous==0);
            a[i][j]=static_cast<long long>(x/previous);
        }
        previous=a[k][k];
    }
    return sign*a[9][9];
}
int main() {
    Row row;
    std::iota(row.begin(),row.end(),1);
    long long best=0;
    unsigned visited=0;
    do {
        Square a;
        for(int i=0;i<10;++i) for(int j=0;j<10;++j) a[i][j]=row[(j+10-i)%10];
        best=std::max(best,std::llabs(determinant(a)));
        ++visited;
    } while(std::next_permutation(row.begin()+1,row.end()));
    std::cout << visited << " rows with first entry 1; maximum absolute determinant " << best << '\n';
    return !(visited==362880 && best==36843728625);
}
