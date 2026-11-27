"""Independent exact checks for the cyclic dimer diffraction note (Python 3.9+)."""
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import comb


PERIOD = 48
TARGET = (0, 1, 12, 13, 28, 29)
RIVAL_1 = (0, 1, 12, 16, 29, 33)
RIVAL_2 = (0, 1, 13, 17, 28, 32)
ACTIVE = {1, 11, 12, 13, 15, 16, 17, 19, 20, 21}


def require(result, message):
    if not result:
        raise AssertionError(message)


def folded(x, y):
    diff = abs(x - y)
    return min(diff, PERIOD - diff)


def multiplicities(sites):
    return Counter(folded(x, y) for x, y in combinations(sites, 2))


def shape(sites):
    """Least sorted representative after moving an occupied site to zero."""
    return min(tuple(sorted((sign * (x - start)) % PERIOD for x in sites))
               for start in sites for sign in (-1, 1))


def check_sieve():
    for tail in combinations(range(2, PERIOD), 3):
        require(not ACTIVE.issubset(multiplicities((0, 1) + tail)),
                f"five-site candidate {tail}")
    covered = 0
    orbit_sizes = Counter()
    for tail in combinations(range(2, PERIOD), 4):
        support = (0, 1) + tail
        counts = multiplicities(support)
        if not ACTIVE.issubset(counts):
            continue
        covered += 1
        if any(n == 1 and distance not in ACTIVE for distance, n in counts.items()):
            continue
        orbit_sizes[shape(support)] += 1
    require(covered == 222, "coverage total")
    require(orbit_sizes == {TARGET: 6, RIVAL_1: 2, RIVAL_2: 2}, "dihedral classes")
    print(f"Five-site tails: {comb(46, 3)} tested, 0 cover all active distances.")
    print(f"Six-site tails: {comb(46, 4)} tested, {covered} cover, {sum(orbit_sizes.values())} survive.")
    for support, count in sorted(orbit_sizes.items()):
        print(f"  {support}: {count} normalized representative(s)")


def correlation(period, sites, weights):
    dense = [0] * period
    for site, value in zip(sites, weights):
        dense[site] = value
    return [sum(value * dense[(t + d) % period] for t, value in enumerate(dense))
            for d in range(period // 2 + 1)]


def check_measurements():
    weights = (-3, 2, 7, -5, 11, 13)
    a, b, c, d, e, f = weights
    expected = [a*d, e*d, e*b, c*b, c*f, a*c+b*d, c*e+d*f, a*e+b*f]
    for q in (4, 5, 6, 7, 11, 16, 31, 64):
        sites = (0, 1, 3*q, 3*q+1, 7*q, 7*q+1)
        F = correlation(12*q, sites, weights)
        lags = (3*q+1, 4*q-1, 5*q+1, 3*q-1, 4*q+1, 3*q, 4*q, 5*q)
        require([F[v] for v in lags] == expected, f"lag table at q={q}")
    for sites, r1, r2 in ((RIVAL_1, 11, 19), (RIVAL_2, 13, 21)):
        F = correlation(PERIOD, sites, weights)
        require(F[r1]*F[r2] == F[12]*F[20], "rival identity")
    F = correlation(PERIOD, TARGET, weights)
    require(F[12]*F[20] - F[11]*F[19] == a*c*a*e + b*d*a*e + b*d*b*f, "residual 1")
    require(F[12]*F[20] - F[13]*F[21] == a*c*a*e + a*c*b*f + b*d*b*f, "residual 2")
    x = correlation(PERIOD, TARGET, (1, 6, 1, Fraction(2, 3), 1, 6))
    y = correlation(PERIOD, TARGET, (2, 3, 2, Fraction(1, 3), 2, 3))
    require(all(x[v] == y[v] for v in (13, 15, 21, 11, 17, 12, 16)), "seven equal measurements")
    require((x[20], y[20]) == (37, 13), "deleted central lag")
    x = correlation(PERIOD, TARGET, (1, 2, 2, 4, 3, 6))
    y = correlation(PERIOD, TARGET, (2, 1, 4, 2, 6, 3))
    require(x == y, "full autocorrelation of swapped proportional dimers")
    print("Cyclic lag table, rival identities, two residuals, deleted-lag witness and swap: passed.")


if __name__ == "__main__":
    check_sieve()
    check_measurements()
