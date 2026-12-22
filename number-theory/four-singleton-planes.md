# Four singleton planes in a 37-point subset of the affine 5-cube

**Gregory Fairweather · Regis University**

**Result.** Let S be a 37-point subset of affine three-space over the field with five elements. Suppose every affine line contains at most three points of (S) and every affine plane contains at most nine. Then at most three affine planes contain exactly one point of (S).

This is a computer-assisted result about a finite configuration related to constructions of sets with no three-term arithmetic progression. It leaves the remaining configurations and [Erdős Problem 142](https://www.erdosproblems.com/142) open. For broader context on finite constructions and lower bounds, see [Elsholtz and Roth, Proposition 2.2](https://arxiv.org/html/2611.40206v1).

## Reduction

A singleton plane belongs to a parallel class whose occupancies are 1, 9, 9, 9, 9. If its equation is n·x = b, summing n·x over the set gives (1 − 9)b in the field, because the five field elements sum to zero. Since 37 is invertible and equals 1 − 9 in this field, the centroid satisfies n·x = b. Translate the centroid to zero.

Two singleton planes have distinct normal directions. If three normals were dependent, their planes would share a line. The six planes through that line cover the full space, counting points on the line six times. Their occupancies would sum to at least 37, whereas three singleton planes and three planes with occupancy at most nine give at most 30. Thus any three singleton normals are independent. If four singleton planes exist, the first three can be made coordinate planes. The fourth has three nonzero coefficients, so rescaling the coordinates makes its equation x + y + z = 0.

Of the 31 lines through zero, 18 are contained in the union of the four planes. If zero is selected, that union contributes only zero and each of the other 13 lines contributes at most two points, giving at most 27. Otherwise, any line in the union contributes at most one point, and each exterior line contributes at most three. Each of the four planes must be hit exactly once. These constraints, the total of 37 points, and the 31 plane caps through zero leave 27 radial occupancy patterns.

## Exact checks

The C++20 program below generates the radial occupancies directly, tries all compatible point selections on each line, and rejects any partial choice that exceeds a plane cap. Each nonzero candidate point is a nonzero scalar times the normalized direction on its line. Multiplying all points by a common nonzero scalar preserves the constraints, so the program can fix the point on the first occupied one-point line. Enforcing all 155 affine plane caps eliminates all 27 patterns. The placement search even permits arbitrary collinearities on lines away from zero, so infeasibility still applies with the full line constraints.

A separate SAT encoding grouped the same patterns into four coordinate-permutation orbits of sizes 3, 6, 6 and 12. CaDiCaL returned unsatisfiable for all four representatives. The C++ check uses no SAT solver or orbit reduction and visited 151,723,928 placement nodes. The result reported here is checked computationally. A Lean formalization of this four-plane result remains outstanding.

## Reproduce

Save the source below as `four-singleton-planes.cpp`, then run:

```sh
c++ -std=c++20 -O3 four-singleton-planes.cpp -o four-singleton-planes
./four-singleton-planes
```

The final line should read `27 impossible occupancies, 151723928 placement nodes total`.

Fairweather proposed using plane layers and geometric constraints to guide the search. AI assistance contributed to the derivation, software and verification.

## Source

```cpp
#include <algorithm>
#include <array>
#include <bit>
#include <iostream>
#include <vector>

// Independently enumerate radial occupations, then place their points.
using Point = std::array<int, 3>;
using Loads = std::array<unsigned char, 155>;

int dot(Point a, Point b) {
    return (a[0] * b[0] + a[1] * b[1] + a[2] * b[2]) % 5;
}

bool canPlace(const std::vector<Point>& dirs, const std::vector<int>& counts,
              unsigned long long& nodes) {
    std::vector<std::vector<Loads>> groups;
    bool scaled = false;
    for (int v = 0; v < 31; ++v) {
        if (counts[v] == 0) continue;
        std::vector<Loads> options;
        // The first occupied singleton ray may be fixed by global dilation.
        const bool fix = !scaled && counts[v] == 1;
        scaled |= fix;
        for (unsigned mask = 1; mask < 16; ++mask) {
            if (std::popcount(mask) != counts[v] || (fix && mask != 1)) continue;
            Loads loads{};
            for (int t = 1; t <= 4; ++t)
                if (mask & (1u << (t - 1)))
                    for (int n = 0; n < 31; ++n)
                        ++loads[5 * n + t * dot(dirs[v], dirs[n]) % 5];
            options.push_back(loads);
        }
        groups.push_back(options);
    }
    Loads room;
    room.fill(9);
    auto visit = [&](auto&& self, unsigned pending) -> bool {
        ++nodes;
        if (!pending) return true;
        int next = -1;
        unsigned choices = 0;
        for (unsigned g = 0; g < groups.size(); ++g) {
            if (!(pending & (1u << g))) continue;
            unsigned valid = 0;
            for (unsigned i = 0; i < groups[g].size(); ++i)
                if (std::ranges::equal(groups[g][i], room,
                                       [](int load, int cap) { return load <= cap; }))
                    valid |= 1u << i;
            if (!valid) return false;
            if (next < 0 || std::popcount(valid) < std::popcount(choices)) {
                next = g;
                choices = valid;
            }
        }
        for (unsigned i = 0; i < groups[next].size(); ++i) {
            if (!(choices & (1u << i))) continue;
            const auto& loads = groups[next][i];
            for (int p = 0; p < 155; ++p) room[p] -= loads[p];
            if (self(self, pending ^ (1u << next))) return true;
            for (int p = 0; p < 155; ++p) room[p] += loads[p];
        }
        return false;
    };
    return visit(visit, (1u << groups.size()) - 1);
}

int main() {
    const std::array<Point, 4> frame{{{1,0,0}, {0,1,0}, {0,0,1}, {1,1,1}}};
    std::vector<Point> dirs;
    for (int x = 0; x < 5; ++x)
        for (int y = 0; y < 5; ++y)
            for (int z = 0; z < 5; ++z)
                if ((x ? x : y ? y : z) == 1) dirs.push_back({x,y,z});
    std::vector<unsigned> covered;
    std::vector<int> capacity;
    for (Point v : dirs) {
        unsigned mask = 0;
        for (unsigned i = 0; i < frame.size(); ++i)
            if (dot(v, frame[i]) == 0) mask |= 1u << i;
        covered.push_back(mask);
        capacity.push_back(mask ? 1 : 3);
    }
    std::vector<int> suffix(32), counts(31);
    for (int v = 30; v >= 0; --v) suffix[v] = suffix[v + 1] + capacity[v];
    std::array<int, 31> centralLoads{};
    int configurations = 0;
    unsigned long long nodes = 0;
    auto enumerate = [&](auto&& self, int v, int left, unsigned hit) -> bool {
        if (left < 0 || left > suffix[v]) return false;
        if (v == 31) {
            if (hit != 15) return false;
            ++configurations;
            const auto before = nodes;
            const bool found = canPlace(dirs, counts, nodes);
            std::cout << "Occupancy " << configurations << ": "
                      << (found ? "feasible" : "impossible") << " ("
                      << nodes - before << " nodes)" << std::endl;
            return found;
        }
        int upper = covered[v] & hit ? 0 : capacity[v];
        for (int n = 0; n < 31; ++n)
            if (dot(dirs[n], dirs[v]) == 0) upper = std::min(upper, 9 - centralLoads[n]);
        for (int k = std::max(0, left - suffix[v + 1]); k <= upper; ++k) {
            counts[v] = k;
            for (int n = 0; n < 31; ++n)
                if (dot(dirs[n], dirs[v]) == 0) centralLoads[n] += k;
            if (self(self, v + 1, left - k, hit | (k ? covered[v] : 0))) return true;
            for (int n = 0; n < 31; ++n)
                if (dot(dirs[n], dirs[v]) == 0) centralLoads[n] -= k;
        }
        return false;
    };
    if (enumerate(enumerate, 0, 37, 0)) return 1;
    std::cout << configurations << " impossible occupancies, " << nodes
              << " placement nodes total\n";
    return configurations == 27 ? 0 : 2;
}
```
