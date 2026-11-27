#!/usr/bin/env python3
"""Finite, independent sanity checks for the paper's relation examples."""

from itertools import permutations, product


def affluent(states, earlier, later):
    union = earlier | later
    return all((a, c) in union for a, b in later for x, c in earlier if b == x)


# Section 1, each component is well founded but their union contains a cycle.
states = range(2)
a_to_b = {(0, 1)}
b_to_a = {(1, 0)}
assert not affluent(states, a_to_b, b_to_a)
assert not affluent(states, b_to_a, a_to_b)

# Example 17, 0=a, 1=b, 2=c, 3=d.
first = {(1, 3)}
second = {(2, 3), (3, 0), (0, 1)}
third = {(0, 3), (1, 2)}
assert (0, 3) in third and (3, 0) in second
for relation in (first, second, third):
    assert all((x, x) not in relation for x in range(4))
union = first | second | third
def family_affluent(order):
    return all((a, c) in union
               for i in range(len(order))
               for j in range(i + 1, len(order))
               for a, b in order[j]
               for middle, c in order[i] if b == middle)
assert not any(family_affluent(order) for order in permutations((first, second, third)))

# Paper Example 18(2), finite domain. The unrestricted pair fails in the
# displayed order. Adding x >= x' to the y-decrease relation repairs it.
points = list(product(range(4), repeat=2))
x_decrease = {(p, q) for p, q in product(points, repeat=2)
              if p[0] > 0 and p[0] > q[0]}
y_decrease = {(p, q) for p, q in product(points, repeat=2)
              if p[1] > 0 and p[1] > q[1]}
restricted = {(p, q) for p, q in y_decrease if p[0] >= q[0]}
assert not affluent(points, x_decrease, y_decrease)
assert affluent(points, x_decrease, restricted)

# Alternating loop certificate printed by the tool, bounded signed states.
values = range(-6, 7)
negative = {(x, y) for x, y in product(values, repeat=2)
            if x < 0 and y == -(x + 1)}
positive = {(x, y) for x, y in product(values, repeat=2)
            if x > 0 and -x <= y < x}
assert affluent(values, negative, positive)
assert (-3, 2) in negative and (2, -2) in positive
assert (-3, -2) not in negative | positive
print("Independent finite relation checks passed")
