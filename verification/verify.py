"""Exact finite stress tests for identification with bounded displacement.

All sets are represented by their ambient ranks, starting at one. No theorem
prover output or source code is read. Run with Python 3.10 or newer.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import isqrt


def subsets(xs):
    for k in range(len(xs) + 1):
        yield from combinations(xs, k)


def fits(words, budget):
    """Numerical test on a sorted set of ambient ranks."""
    return all(a <= budget[j] for j, a in enumerate(sorted(words)))


def matching(words, budget):
    """Independent assignment search. Place largest ranks first in any slot."""
    if not words:
        return True
    a = max(words)
    for i, cap in enumerate(budget):
        if a <= cap and matching(words - {a}, budget[:i] + budget[i + 1:]):
            return True
    return False


def schedules(size):
    """All monotone deadlines with j <= B(j) <= size."""
    for b in combinations_with_replacement(range(1, size + 1), size):
        if all(j <= cap for j, cap in enumerate(b, 1)):
            yield b


def check_extension(size):
    # Exhaustively compare complete schedules, extendible histories, numerical
    # tests, and the quantification over all blocking sets used in Lean.
    universe = tuple(range(1, size + 1))
    budgets = instances = good = histories = forced = 0
    for budget in schedules(size):
        budgets += 1
        for k in subsets(universe):
            instances += 1
            n = len(k)
            expected = fits(k, budget)
            assert matching(set(k), budget[:n]) == expected
            rooms = True
            for j in range(n):
                available = {a for a in k if a <= budget[j]}
                # It suffices to try maximal blocks of size j inside k.
                ok = all(available.difference(block) for block in combinations(k, j))
                assert ok == (len(available) >= j + 1)
                rooms &= ok
            assert rooms == expected
            # All legal histories, even ones which might be dead ends.
            reachable, extendible = {()}, set()
            for order in permutations(k):
                length = 0
                for i, a in enumerate(order):
                    if a > budget[i]:
                        break
                    length += 1
                    reachable.add(order[:length])
                if length == n:
                    extendible.update(order[:j] for j in range(n + 1))
            histories += len(reachable)
            assert bool(extendible) == expected
            if not expected:
                continue
            good += 1
            assert reachable == extendible
            for h in reachable:
                # A simple continuation must also meet the sublanguage budget.
                tail = tuple(a for a in k if a not in h)
                assert h + tail in extendible
                assert all(k.index(a) + 1 <= budget[j] for j, a in enumerate(h + tail))
                forced += 1
    print(f"Ambient size {size}, monotone budgets {budgets}, subsets with budgets {instances}")
    print(f"Feasible pairs {good}, legal histories {histories}, continuations checked {forced}")


def check_repair(n):
    # At each round admit a candidate on a snapshot of all the current data.
    # Compare with exact slot matching even when the round order violates caps.
    caps = {tuple((num * j) // den for j in range(1, n + 1))
            for den in range(1, n + 1) for num in range(den, 2 * den + 1)}
    caps.add(tuple(isqrt(2 * j * j) for j in range(1, n + 1)))
    calls = recovered = exceptions = 0
    for b in sorted(caps):
        table = {}
        for s in subsets(tuple(range(1, n + 1))):
            table[s] = matching(set(s), b[:len(s)])
            assert table[s] == fits(s, b)
        for order in permutations(range(1, n + 1)):
            last = max((j for j, a in enumerate(order, 1) if a > b[j-1]), default=0)
            # After the last exception is absorbed by the rank bound, only
            # earlier snapshot tests can fail. Collect their repair times.
            absorb = next((j for j in range(max(last, 1), n+1)
                           if max(order[:last], default=0) <= b[j-1]))
            wait = max((order.index(a)+1 for a in range(1, absorb)), default=1)
            failed = False
            for j in range(1, n + 1):
                calls += 1
                admitted = table[tuple(sorted(order[:j]))]
                if j >= max(absorb, wait):
                    assert admitted
                if not admitted:
                    failed = True
            assert admitted
            exceptions += bool(last)
            recovered += failed
    assert 0 < recovered <= exceptions
    print(f"Size {n}, exact cap vectors {len(caps)}, snapshot tests {calls}")
    print(f"Orders with exceptions {exceptions}, initially or temporarily rejected then repaired {recovered}")


def check_repeats():
    # At M=1 a strict all-time schedule on the elapsed clock exists through
    # any finite horizon precisely when the first ambient word is present.
    # Check every *ordered* prefix. Complete it with repetitions if necessary.
    count = pads = 0
    for k in subsets(tuple(range(1, 7))):
        if not k:
            continue
        for length in range(5):
            legal = 0
            for h in product(k, repeat=length):
                if any(a > j for j, a in enumerate(h, 1)):
                    continue
                legal += 1
                if 1 not in k:
                    continue
                count += 1
                ext = list(h)
                for a in k:
                    if a not in ext:
                        while len(ext) + 1 < a:
                            ext.append(1)
                            pads += 1
                        ext.append(a)
                assert set(ext) == set(k)
                assert all(k.index(a) + 1 <= a <= j for j, a in enumerate(ext, 1))
            assert bool(legal) == (length == 0 or 1 in k)
    print(f"Elapsed-clock legal prefix extensions {count}, padding entries {pads}")


def check_separations():
    # Families obtained from the universe by deleting the finite interval
    # (k, k+h]. The exact maximal ratio is attained at j=k+1.
    cases = ties = 0
    for k in range(1, 21):
        for h in range(1, 25):
            dilation = 1 + Fraction(h, k+1)
            ranks = tuple(j + (h if j > k else 0) for j in range(1, 81))
            assert max(Fraction(a, j) for j, a in enumerate(ranks, 1)) == dilation
            for rate in (Fraction(1), Fraction(3, 2), Fraction(2), dilation,
                         dilation - Fraction(1, 1000), dilation + Fraction(1, 1000)):
                b = tuple((j * rate.numerator) // rate.denominator for j in range(1, 81))
                assert fits(ranks, b) == (rate >= dilation)
                ties += rate == dilation
                cases += 1
    # Three sharp cutoff types using only cofinite competitors.
    for k in range(1, 200):
        for h, cutoff, side in ((k+1, 2, 0), (k+2, 2, 1), (1, 1, 1)):
            d = 1 + Fraction(h, k+1)
            assert (d == cutoff if side == 0 else d > cutoff)
    print(f"Finite-gap dilation comparisons {cases}, exact ties {ties}")
    print("Cutoff sequences at 1 and 2 checked for k = 1,...,199")


def check_identifier():
    # One infinite indexed family, with 0 for N. K_1 misses 2, K_i
    # for i>=2 misses (i,2i+2]. At M=2 the sole fitting proper rival
    # to N is K_1. Different deletion intervals are incomparable.
    def gap(i):
        return 0 if not i else (1 if i == 1 else i + 2)

    def word(i, j):
        return j if j <= i else j + gap(i)

    def passes(i, data, use_witness):
        if i == 0 and use_witness and 2 not in data:
            return False
        if any(i < a <= i + gap(i) for a in data):
            return False
        return all(sum(a <= word(i, 2*j) for a in data) >= j
                   for j in range(1, len(data)+1))

    def learn(data):
        return next((i for i in range(len(data)) if passes(i, data, True)), 0)

    count = 0
    for target in range(5):
        initial = tuple(word(target, j) for j in range(1, 7))
        for order in permutations(initial):
            data = set()
            for j, a in enumerate(order + (word(target, 7), word(target, 8)), 1):
                data.add(a)
                answer = learn(data)
                count += 1
                if j >= 6:
                    assert answer == target
                    assert passes(target, data, True)
                    assert all(not passes(i, data, True) for i in range(target))
                    if target == 1:
                        assert passes(0, data, False)  # wrong without the witness
    print(f"Countable-family learner decisions {count}, including a necessary nonempty witness")


def check_reset():
    # Independent adversarial construction. For gaps (k,2k+1] at M=2,
    # splice arbitrary orders up to [k], then take the canonical K_k tail
    # for r steps. Fill the holes to regain a whole initial interval.
    checked = 0
    for k in range(1, 8):
        for p in permutations(range(1, k+1)):
            if any(a > 2*j for j, a in enumerate(p, 1)):
                continue
            for r in range(1, 7):
                stop = 2*k+1+r
                pre = p + tuple(range(2*k+2, stop+1))
                inside = tuple(a if a <= k else a-k-1 for a in pre)
                assert all(a <= 2*j for j, a in enumerate(inside, 1))
                seq = pre + tuple(range(k+1, 2*k+2))
                assert all(a <= 2*j for j, a in enumerate(seq, 1))
                assert sorted(seq) == list(range(1, stop+1))
                checked += 1
    print(f"Independent adversarial splices with full prefix restored {checked}")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Rerun without -O so all assertions execute.")
    check_extension(6)
    check_repair(7)
    check_repeats()
    check_separations()
    check_identifier()
    check_reset()
    print("PASS")
