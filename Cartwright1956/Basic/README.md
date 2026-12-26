# General mathematics

Lemmas on walks in simple graphs that say nothing about signed graphs or about the paper, named as Mathlib
would name them, so that they can be contributed to Mathlib. They import only Mathlib.

| Module | Contents |
| --- | --- |
| [`EdgeProd.lean`](Combinatorics/SimpleGraph/EdgeProd.lean) | the product of a function of the edges along a walk: walks joined, reversed and rotated, and, for values `1` and `-1`, that the product depends only on the ends of the walk when it is `1` on every cycle |
| [`FirstHit.lean`](Combinatorics/SimpleGraph/FirstHit.lean) | the first point of a path in a given set, and two paths that share only their ends, which make a cycle |
| [`InducePreconnected.lean`](Combinatorics/SimpleGraph/InducePreconnected.lean) | two criteria, which `decide` can check, for whether the subgraph on a set of vertices is connected |

Before adding one, search Mathlib and lean4-netsci (`NetworkScience/ForMathlib/`): a lemma that a
second repository of the collection needs moves up the tree, to the lowest hub above both
(lean4-netsci, docs/CONVENTIONS.md, Section 4).
