"""Exact checks for the 3412 / 213 cycle enumeration. Run with Python 3.9+."""

from functools import lru_cache
from itertools import combinations, permutations
from math import comb


def check(condition, message, witness=None):
    if not condition:
        raise AssertionError(f"{message}. Witness: {witness!r}")


def one_line(cycle):
    images = [0] * len(cycle)
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        images[a - 1] = b
    return tuple(images)


def avoids_literal(word, pattern):
    order = sorted(range(len(pattern)), key=pattern.__getitem__)
    for subword in combinations(word, len(pattern)):
        if all(subword[i] < subword[j] for i, j in zip(order, order[1:])):
            return False
    return True


def check_examples():
    check(one_line((1, 4, 5, 2, 6, 8, 7, 3)) == (4, 6, 1, 5, 2, 8, 3, 7),
          "Section 1.1 cycle conversion")
    check(avoids_literal((2, 5, 1, 6, 8, 3, 4, 9, 7), (3, 2, 1)),
          "Section 1.1 example of 321 avoidance")
    cycle = (1, 7, 6, 5, 2, 3, 4)
    images = (7, 3, 4, 1, 2, 5, 6)
    check(one_line(cycle) == images and avoids_literal(images, (1, 3, 2))
          and avoids_literal(cycle, (2, 3, 1)), "Section 1.1 mixed avoidance example")
    inserted = one_line((1, 5, 2, 3, 4))
    check(inserted == (5, 3, 4, 1, 2) and not avoids_literal(inserted, (3, 4, 1, 2)),
          "Worked example of a newly created 3412")
    print("Source examples and worked insertion example passed.")


def avoids_3412(word):
    # Fix the first bottom a. After the first b > a, look for an increasing
    # pair c < d < a. An earlier b leaves at least as much room as a later b.
    for i, a in enumerate(word):
        seen_top = False
        lowest = a
        for value in word[i + 1:]:
            if value > a:
                seen_top = True
            elif seen_top:
                if lowest < value:
                    return False
                lowest = value
    return True


def decreasing_before_minimum(word):
    prefix = word[:word.index(min(word))]
    return all(a > b for a, b in zip(prefix, prefix[1:]))


@lru_cache(maxsize=None)
def words_avoiding_213(length):
    # Split at the minimum. All entries to its left must exceed every entry
    # to its right. Conversely, gluing two avoiders this way is reversible.
    if length == 0:
        return ((),)
    words = []
    for left_size in range(length):
        right_size = length - 1 - left_size
        for left in words_avoiding_213(left_size):
            prefix = tuple(i + right_size + 1 for i in left) + (1,)
            for right in words_avoiding_213(right_size):
                words.append(prefix + tuple(i + 1 for i in right))
    return tuple(words)


def all_cycles(literal_limit):
    counts = {}
    for n in range(1, literal_limit + 1):
        tails = set()
        count = 0
        for tail in permutations(range(1, n)):
            cycle = (1,) + tuple(i + 1 for i in tail)
            if avoids_literal(cycle, (2, 1, 3)):
                tails.add(tail)
                images = one_line(cycle)
                literal = avoids_literal(images, (3, 4, 1, 2))
                check(literal == avoids_3412(images), "Two 3412 tests disagree", cycle)
                count += literal
        generated = words_avoiding_213(n - 1)
        check(len(generated) == len(tails) and set(generated) == tails,
              "Recursive generator versus all cycles", n)
        counts[n] = count
    return counts


def check_structural_lemmas(cycle, images, accepted):
    n = len(cycle)
    j = cycle[1]
    low = tuple(i for i in cycle[2:] if i < j)
    high = tuple(i for i in cycle[2:] if i > j)
    check(cycle == (1, j) + high + low, "High and low blocks interleave", cycle)
    lower = (1, j) + low
    upper = (1,) + tuple(i - j + 1 for i in high)
    upper_images = one_line(upper)
    factors_good = avoids_3412(one_line(lower)) and avoids_3412(upper_images)
    check(accepted == factors_good, "Splitting criterion", cycle)

    lifted = (1, n + 1) + cycle[1:]
    lifted_images = one_line(lifted)
    check(lifted_images == (n + 1,) + images[1:] + (j,), "Insertion word", cycle)
    lift_good = avoids_3412(lifted_images)
    check(lift_good == (factors_good and decreasing_before_minimum(upper_images)),
          "Maximum insertion criterion", cycle)
    if accepted:
        check(decreasing_before_minimum(images) == (n == 2 or j != 2),
              "Decreasing prefix classification", cycle)


def structural_enumeration(limit, literal_counts):
    counts = {}
    for n in range(1, limit + 1):
        tails = words_avoiding_213(n - 1)
        # Catalan count for an independent check on the size of the pool.
        check(len(tails) == comb(2 * n - 2, n - 1) // n, "Catalan count", n)
        count = 0
        for tail in tails:
            cycle = (1,) + tuple(i + 1 for i in tail)
            images = one_line(cycle)
            accepted = avoids_3412(images)
            count += accepted
            if n >= 2:
                check_structural_lemmas(cycle, images, accepted)
        if n in literal_counts:
            check(count == literal_counts[n], "Direct enumeration disagrees", n)
        counts[n] = count
    return counts


def count_from_bijections(limit):
    # Arrays use ordinary cycle size as index, including the singleton.
    a = [0] * (limit + 1)
    b = [0] * (limit + 1)
    v = [0] * (limit + 1)
    a[1] = v[1] = 1
    for n in range(2, limit + 1):
        b[n] = 1 if n == 2 else sum(b[j] * v[n - j] for j in range(2, n))
        a[n] = sum(b[j] * a[n - j + 1] for j in range(2, n + 1))
        v[n] = a[n] if n == 2 else a[n] - a[n - 1]
    return a


def expand_printed_radical(degree):
    # First solve R^2 = 1 - 4x + 4x^3 for R(0)=1. Next solve
    # (1 - 2x + R)S = 2x. Both divisions are exact divisions of integers.
    radicand = {0: 1, 1: -4, 3: 4}
    root = [1]
    series = [0]
    for k in range(1, degree + 1):
        cross = sum(root[i] * root[k - i] for i in range(1, k))
        coeff, remainder = divmod(radicand.get(k, 0) - cross, 2)
        check(remainder == 0, "Nonintegral square root coefficient", k)
        root.append(coeff)
        cross = sum(root[i] * series[k - i] for i in range(1, k + 1))
        coeff, remainder = divmod(2 * (k == 1) + 2 * series[k - 1] - cross, 2)
        check(remainder == 0, "Nonintegral series coefficient", k)
        series.append(coeff)
    return series


def main():
    check_examples()
    literal_limit, structural_limit, series_limit = 9, 13, 200
    direct = all_cycles(literal_limit)
    print(f"Literal subsequence tests on the complete cycle search through n={literal_limit} passed.")
    counts = structural_enumeration(structural_limit, direct)
    a = count_from_bijections(series_limit)
    for n, count in counts.items():
        check(a[n] == count, "Bijection counts versus cycle enumeration", n)
    series = expand_printed_radical(series_limit - 1)
    check(series[1:] == a[2:], "Radical versus structural recurrence")
    print(f"All 213-avoiding cycle words through n={structural_limit} passed the structural checks.")
    print("Counts starting at n=1:", ", ".join(map(str, counts.values())))
    print(f"Bijection recurrence and radical agree for every size from 2 through {series_limit}.")


if __name__ == "__main__":
    main()
