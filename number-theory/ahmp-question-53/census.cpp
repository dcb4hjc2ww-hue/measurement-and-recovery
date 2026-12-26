// Independent fixed-bound census for Question 5.3. C++17, Clang or GCC.
// Each line gives n followed by DISTINCT proper divisors summing to n,
// or n alone if no representation exists. Run without -DNDEBUG.
#include <algorithm>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>

using Z = std::uint64_t;
using W = unsigned __int128;
constexpr Z bound = 70385835920384ULL;
constexpr Z cap = 8400000;
static_assert(cap*cap > bound);
std::vector<Z> primes;
struct Block { Z p, last, sum; };
std::vector<Block> path;
std::vector<Z> divs, sums, chosen;

// Work on the original target n, trying exclusion before inclusion.
bool solve(std::size_t i, Z target) {
    if (target == 0) return true;
    if (target > sums[i]) return false;
    if (target == sums[i]) {
        chosen.insert(chosen.end(), divs.begin(), divs.begin()+i);
        return true;
    }
    if (solve(i-1, target)) return true;
    Z d = divs[i-1];
    if (d > target || !solve(i-1, target-d)) return false;
    chosen.push_back(d);
    return true;
}

void check(Z n, Z s) {
    for (auto b : path)
        if ((s/b.sum)*(b.sum-b.last) >= 2*(n/b.p)) return;
    divs.assign(1,1);
    for (auto b : path) {
        auto len = divs.size();
        for (Z v=b.p;; v*=b.p) {
            for (std::size_t i=0; i<len; ++i) divs.push_back(divs[i]*v);
            if (v == b.last) break;
        }
    }
    std::sort(divs.begin(), divs.end());
    assert(divs.back() == n);
    divs.pop_back();
    sums.assign(1,0);
    for (Z d : divs) sums.push_back(sums.back()+d);
    assert(sums.back()+n == s);
    chosen.clear();
    std::cout << n;
    if (solve(divs.size(), n)) {
        Z prev=0, sum=0;
        for (Z d : chosen) {
            assert(prev < d && d < n && n%d == 0);
            prev=d;
            sum+=d;
            std::cout << " " << d;
        }
        assert(sum == n);
    }
    std::cout << '\n';
}

// Bound using consecutive primes, each given unbounded exponent.
// A later start only decreases this upper bound.
bool possible(Z m, Z s, std::size_t i) {
    W top=s, bottom=2*m;
    for (; i<primes.size() && m<=bound/primes[i]; ++i) {
        Z r=primes[i];
        top*=r; bottom*=r-1; m*=r;
        if (top>bottom) return true;
    }
    return false;
}

void visit(Z m, Z s, std::size_t first) {
    Z budget=bound/m;
    for (std::size_t i=first; i<primes.size(); ++i) {
        Z p=primes[i];
        if (p*p>budget || !possible(m,s,i)) break;
        Z last=1, series=1;
        while (last<=budget/p) {
            last*=p;
            series+=last;
            Z n=m*last, total=s*series;
            path.push_back({p,last,series});
            if (total>2*n && last>p) check(n,total);
            if (total<2*n && (p+2)*(p+2)<=bound/n) visit(n,total,i+1);
            path.pop_back();
            if (total>=2*n) break;
        }
    }
}

int main() {
    std::ios::sync_with_stdio(false);
    std::vector<bool> crossed(cap+1);
    for (Z i=3; i<=cap; i+=2) if (!crossed[i]) {
        primes.push_back(i);
        for (Z j=i*i; j<=cap; j+=2*i) crossed[j]=true;
    }
    for (Z h=1; h<=bound/9; h*=2) {
        if (h>1) path.push_back({2,h,2*h-1});
        visit(h,2*h-1,0);
        if (h>1) path.pop_back();
    }
}
