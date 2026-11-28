from itertools import combinations, permutations
from functools import cache


def images(cycle):
    result = [0] * len(cycle)
    for a, b in zip(cycle, cycle[1:] + cycle[:1]):
        result[a - 1] = b
    return tuple(result)


def avoids(word, pattern):
    order = sorted(range(len(pattern)), key=pattern.__getitem__)
    return not any(all(s[i] < s[j] for i, j in zip(order, order[1:]))
                   for s in combinations(word, len(pattern)))


def avoids3412(word):
    # At the cut between the two pairs, compare the largest available
    # bottom of a left rise to the smallest available top of a right rise.
    left_best = 0
    for cut in range(2, len(word) - 1):
        b = word[cut - 1]
        left_best = max([left_best] + [a for a in word[:cut-1] if a < b])
        smallest = len(word) + 1
        for d in word[cut:]:
            if smallest < d < left_best:
                return False
            smallest = min(smallest, d)
    return True


@cache
def av213(n):
    if n == 0:
        return [()]
    return [tuple(i+n-left for i in a) + (1,) + tuple(i+1 for i in b)
            for left in range(n) for a in av213(left) for b in av213(n-left-1)]


def example_checks():
    assert images((1,4,5,2,6,8,7,3)) == (4,6,1,5,2,8,3,7)
    assert avoids((2,5,1,6,8,3,4,9,7), (3,2,1))
    c = (1,7,6,5,2,3,4)
    assert images(c) == (7,3,4,1,2,5,6)
    assert avoids(images(c), (1,3,2)) and avoids(c, (2,3,1))
    print("Source examples reproduced.", flush=True)


if __name__ == "__main__":
    example_checks()
    for n in range(1, 13):
        if n <= 7:
            assert set(av213(n)) == {p for p in permutations(range(1,n+1)) if avoids(p,(2,1,3))}
        counts = [0] * n
        for w in av213(n-1):
            c = (1,) + tuple(i+1 for i in w)
            p = images(c)
            good = avoids3412(p)
            if n <= 8:
                assert good == avoids(p, (3,4,1,2))
            if good:
                counts[p[0]-1] += 1
        print(n, sum(counts), counts, flush=True)
