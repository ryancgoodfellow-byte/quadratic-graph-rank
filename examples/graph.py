"""The five-cycle illustrates the distinction between the two operations."""
from fractions import Fraction as Q
from itertools import product

def independent(x):
    return all(x[i] + x[(i+1) % 5] <= 1 for i in range(5))

whole = [x for x in product(range(2), repeat=5) if independent(x)]
half = [Q(1, 2)] * 5
assert independent(half)
assert max(map(sum, whole)) == 2 < sum(half) == Q(5, 2)
for i in range(5):
    for b in (0, 1):
        assert max(sum(x) for x in whole if x[i] == b) == 2
print("Five-cycle: clique witness 5/2, whole optimum 2, rounded edge sum 2.")
