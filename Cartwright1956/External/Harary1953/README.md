# Harary (1953): paths, and the structure theorem

## Source

F. Harary, *On the notion of balance of a signed graph*, Michigan Mathematical Journal 2 (1953-54), 143-146,
<https://doi.org/10.1307/mmj/1028989917>.

## Statements

A signed graph is a set of points with two disjoint sets of lines, positive and negative. It is balanced if all
its cycles are positive. In `Theorems.lean`, for a set of points of any size:

- `theorem2`: a signed graph is balanced if and only if, for each pair of distinct points, all paths joining
  them have the same sign.
- `theorem3`: a signed graph is balanced if and only if its points can be partitioned into two disjoint subsets
  such that each positive line joins two points of the same subset and each negative line joins two points
  of different subsets.

## Arguments

- `theorem2`. In a balanced graph every closed walk is positive, because removing a detour from a walk removes
  positive cycles or lines traversed twice. Two paths with the same ends make a closed walk. Conversely, a
  cycle is a line and a path with the same ends. Harary instead deletes the lines common to the two paths and
  splits the others into cycles. He says that each of these consists of a subpath of each path, which is false
  in general: the paths A x y B and A y x B leave the one cycle A x B y, with two subpaths of each. His
  conclusion holds, since each line that is left is in exactly one of the cycles.
- `theorem3`. One subset has the points that a positive walk joins to a chosen point of their component; the
  signs of the walks do not depend on the choice, as in `theorem2`. Conversely, a walk is positive exactly when
  its ends are in the same subset (`edgeProd_eq_one_iff`). Harary first proves the theorem for complete graphs,
  and then adds lines to a balanced graph until it is complete.

## Use in the paper

The two theorems of p. 286, for which the paper refers to this source: "Since the proofs of these theorems
may be found in the other paper, we shall not repeat them here." The paper's theorem on paths does not say that
the two points are distinct. The only path from a point to itself has no lines, so the statements agree.
