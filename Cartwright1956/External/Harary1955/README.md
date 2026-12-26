# Harary (1955): the theorem on local balance

## Source

F. Harary, *On local balance and N-balance in signed graphs*, Michigan Mathematical Journal 3 (1955-56), 37-41,
<https://doi.org/10.1307/mmj/1031710532>. The article was not read: the statement is the one that Cartwright
and Harary quote (p. 289). T. Zaslavsky, *A mathematical bibliography of signed and gain graphs and allied
areas* (Electronic Journal of Combinatorics, Dynamic Survey 8, <https://doi.org/10.37236/29>), describes the
article's theorem in another form: a signed graph is balanced at a point if and only if each block that
contains the point is balanced.

## Statement

`localBalance`, in `LocalBalance.lean`: if all cycles through `P` are positive, `Q` is on a cycle through `P`, and
the graph without `Q` is connected, then all cycles through `Q` are positive. The set of points may have any size.
The source's graph is connected; this follows from the other hypotheses, so it is not one of `localBalance`.

## Argument

The formalization's own. Let `c` be a cycle through `Q` that does not contain `P`. If a path through `P` joins two
points of `c` and meets `c` nowhere else, then it makes two cycles through `P` with the two arcs of `c`. The product of
their signs is the sign of `c`, so `c` is positive (`edgeProd_eq_one_of_path`). To find the path, follow a cycle
through `P` and `Q` from `P`, in its two directions, to the first points in `c`. If they are different, the two arcs make
the path. If they are the same, this point is `Q`. The graph without `Q` is connected, so a path leads from `P` to
another point of `c` and avoids `Q`. Its part after its last point in the cycle through `P`, up to its first point in
`c`, and an arc of that cycle through `P` that ends at `Q` make the path (`exists_arc`).

## Use in the paper

The theorem of p. 289: "We now state the main theorem on local balance, without proof."
