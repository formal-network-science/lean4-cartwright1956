# Audit of the paper and the formalization

Paper: D. Cartwright and F. Harary, *Structural balance: a generalization of Heider's theory*,
Psychological Review 63 (1956), 277–293, <https://doi.org/10.1037/h0046049>. There is no TeX source. The
audit was made against the printed pages, figures included, and page numbers are the journal's. The paper does
not number its theorems. Its claims are named by the labels of [`paper_routes.tsv`](paper_routes.tsv), which
begin with the page.

Status of the formalization:

- Every mathematical claim of the paper is stated and proved: its three theorems, and the claims of its
  running text, figures and footnotes. Section 9 lists what is not a mathematical claim.
- The three theorems hold as printed. Two claims on the degree of balance need a cycle, a condition that the paper
  leaves out: that the degree is 1 exactly for balanced s-graphs, and that it is a probability (E3).
- The paper proves none of its theorems, and cites Harary (1953) and Harary (1955) for them. The cited
  results are proved in [`Cartwright1956/External/`](../../Cartwright1956/External) (Section 2). Nothing is assumed.
- There is no `sorry` outside the Challenge and no `axiom`. [`scripts/Audit.lean`](../../scripts/Audit.lean) checks that every
  declaration of the library depends only on [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound).
- The Challenge, [`palomar/Cartwright1956/Challenge.lean`](../../palomar/Cartwright1956/Challenge.lean), states the main results in Mathlib's vocabulary,
  and the Solution proves them from the library. Comparator, which checks that the two state the same
  theorems and checks the proofs again with two kernels, accepts the Solution.
- Where the paper gives an argument, the proof is that argument (Section 7).

## 1. Summary

| Kind | Findings |
| --- | --- |
| Errors | two slips, which change no result. E2: one of the three semicycles listed for Fig. 2 has an arrow in the wrong direction. E4: in footnote 10, the weight 1 belongs to the cycles of length at most `N`, not of length `N` |
| Gaps | E1: the definitions of a cycle and of a semicycle do not say that the lines are distinct, which matters for two points |
| Typos | E5 |
| Missing hypotheses | E3: `b(G) = 1` if and only if `G` is balanced, and the reading of `b(G)` as a probability, need a cycle (Section 4) |
| Redundant hypotheses | "connected", in the theorem on local balance (Section 5) |
| Use of cited results | correct. A step of the proof of one of them in its source is false, and its conclusion holds (Section 2) |

## 2. Results from prior work and how the paper uses them

### Proved in `External/`

| Result | Where the paper uses it | Source | Theorem in `External/` | Argument |
| --- | --- | --- | --- | --- |
| An s-graph is balanced if and only if all paths joining the same pair of points have the same sign | p. 286, the first theorem | Harary (1953), Theorem 2 | [`External.Harary1953.theorem2`](../../Cartwright1956/External/Harary1953/Theorems.lean#L38) | another than the source's: every closed walk of a balanced s-graph is positive, because removing a detour removes positive cycles or lines traversed twice |
| The structure theorem | p. 286, the second theorem | Harary (1953), Theorem 3 | [`External.Harary1953.theorem3`](../../Cartwright1956/External/Harary1953/Theorems.lean#L87) | another than the source's: one subset has the points that a positive walk joins to a chosen point of their component |
| The theorem on local balance | p. 289 | Harary (1955), by the paper's statement | [`External.Harary1955.localBalance`](../../Cartwright1956/External/Harary1955/LocalBalance.lean#L92) | the formalization's own: a path through `P` between two points of a cycle through `Q`, which makes two cycles through `P` |

The README of each source, [`Cartwright1956/External/Harary1953/README.md`](../../Cartwright1956/External/Harary1953/README.md) and
[`Cartwright1956/External/Harary1955/README.md`](../../Cartwright1956/External/Harary1955/README.md), gives the statements and the arguments. Harary (1955) was not
read. The statement is the one that the paper quotes from it.

### Standard facts

| Fact | Where | In the formalization |
| --- | --- | --- |
| A graph is an irreflexive symmetric relation, and may be represented as a matrix | p. 281; footnote 7 refers to Festinger, and to Harary and Norman | [`graphEquivRelation`](../../Cartwright1956/Concepts/Relations.lean#L19), [`graph_matrix`](../../Cartwright1956/Concepts/Relations.lean#L30), with Mathlib's `SimpleGraph` and its adjacency matrix |
| A product of signs is positive exactly when the number of negative factors is even | p. 284 | [`cycleSign_eq`](../../Cartwright1956/Balance/Signs.lean#L17) |

### Does the paper use each cited result correctly?

| Cited result | Where | Verdict |
| --- | --- | --- |
| Harary (1953), Theorem 2 | p. 286 | correct. The source says "each pair of distinct points" and the paper "the same pair of points". The only path from a point to itself has no lines, so the two agree |
| Harary (1953), Theorem 3 | p. 286 | correct |
| Harary (1955) | p. 289 | not compared with the source. The statement is true as quoted |

The source's proof of Theorem 2 has a false step. Harary deletes the common lines of two paths that join `A` and
`B`, which leaves line-disjoint cycles, and says (p. 144) that each of them "consists of a subpath" of each path.
The paths `A x y B` and `A y x B` have the line `xy` in common, and leave the one cycle `A x B y`, with two
subpaths of each. The conclusion holds, since each line that is left is in exactly one of the cycles, and
these are positive. The article has an addendum, before p. 1 of the volume, which was not read.

The other citations give context: the psychological theories (Heider, Newcomb, Lewin), experiments, and
references for graph theory (König; Festinger; Harary and Norman; Ross and Harary).

## 3. Errors and gaps in the paper

### E1. P. 283, cycles and semicycles on two points

"A *cycle* consists of the above path together with the line `EA`." If the path is the one line `AB`, the line that
closes it is `BA`, the same line of the graph. "A *semicycle* is a collection of lines obtained by taking exactly
one from each pair" has the same problem for two points: both pairs are `AB` or `BA`, and the same line can be
taken from both. The paper's examples show what is meant. The s-graphs of Fig. 4 have one cycle each, and the
two directed lines `AD`, `DA` of Fig. 2 are one semicycle.

The formalization asks the lines of a cycle to be distinct ([`IsCycle`](../../palomar/Cartwright1956/Challenge.lean#L63)). In a graph a cycle then has at
least three lines. Two directed lines in opposite directions, or two lines of different types, form a cycle of
length 2, as the paper wants (pp. 283, 285). No result of the paper changes.

### E2. P. 283, the third semicycle of Fig. 2

The paper lists three semicycles, each line with an arrow over it. The third is printed `AD, DB, BA` with all arrows
to the left: the lines from `D` to `A`, from `B` to `D` and from `A` to `B`. Fig. 2 has no line from `B` to `D`, only one from `D` to
`B`. The three lines as printed would also form a cycle, while the paper goes on: "The last two of these
semicycles are not cycles." The third semicycle has the lines from `D` to `A`, from `D` to `B` and from `A` to `B`.
[`fig2_semicycles`](../../Cartwright1956/Concepts/Figures.lean#L41) proves that this one and the first two are all the semicycles, and [`fig2_dicycles`](../../Cartwright1956/Concepts/Figures.lean#L53) that only the first is a
cycle.

### E3. P. 288, the degree of balance without cycles

"Obviously `b(G) = 1` if and only if `G` is balanced." The degree of balance is `b(G) = c₊(G) / c(G)`, and `c(G)` can be
zero. By footnote 8 an s-graph without cycles is balanced, "vacuously", and its `b(G)` is `0 / 0`. The
equivalence holds for every s-graph with a cycle ([`SGraph.degree_eq_one_iff`](../../Cartwright1956/Further/Degree.lean#L60)), and so does the
reading of `b(G)` as "the probability that a randomly chosen cycle is positive"
([`SGraph.degree_eq_probability`](../../Cartwright1956/Further/Degree.lean#L65)). With the convention `b(G) = 1` for no cycle, which Aref and Wilson (2018) adopt,
the equivalence holds for every finite s-graph. The same applies to the degrees of `N`-balance and of local
`N`-balance, and to s-digraphs.

### E4. P. 289, footnote 10, the weights for `N`-balance

"One way of viewing the definition of `N`-balance is to regard cycles of length `N` as having weight 1, and all
longer cycles as of weight 0." By the definition (pp. 288-289) an s-graph is `N`-balanced if all its cycles "of length not exceeding
`N`" are positive, so the shorter cycles also have weight 1. The footnote does not mention them.
[`weightedRatio_eq_degreeN`](../../Cartwright1956/Further/NBalance.lean#L56) proves the corrected claim.

### E5. Typos

- P. 279: "the L and U relations between each pair of elements was systematically varied", for "were".
- P. 283, caption of Fig. 3: "neither liking or disliking", for "nor".
- P. 284, caption of Fig. 4: "Structure a and b are balanced", for "Structures".
- P. 288: "s-diagraphs", for "s-digraphs".
- P. 289, footnote 10: "weight `1/2ⁿ` to length `N`", where the exponent is the length.

## 4. Missing hypotheses

| Where | Missing hypothesis | Counterexample without it | In the formalization |
| --- | --- | --- | --- |
| P. 288: `b(G) = 1` if and only if `G` is balanced | `G` has a cycle | an s-graph with one line: balanced, and `b(G)` is `0 / 0` | a hypothesis of [`SGraph.degree_eq_one_iff`](../../Cartwright1956/Further/Degree.lean#L60) |
| P. 288: `b(G)` is the probability that a random cycle is positive | `G` has a cycle | the same | a hypothesis of [`SGraph.degree_eq_probability`](../../Cartwright1956/Further/Degree.lean#L65) |

## 5. Redundant hypotheses

| Result | Hypothesis that is not needed | Lean |
| --- | --- | --- |
| Theorem on local balance (p. 289) | `G` is connected. The graph without `Q` is connected, since `Q` is not an articulation point, and `Q` is on a cycle | left out of [`theorem_local_balance`](../../Cartwright1956/Further/LocalBalance.lean#L61) in the library. The Challenge keeps it |

The paper defines articulation points for connected graphs only, so the hypothesis gives the statement its
meaning. The formalization's definition, that the graph without the point is not connected, applies to every
graph.

The two theorems of p. 286 and the theorem on local balance hold for a set of points of any size. The paper's
graphs are finite, and the Challenge's too.

## 6. How the formalization reads the paper

- An s-graph ([`SGraph`](../../palomar/Cartwright1956/Challenge.lean#L93)) is a pair of disjoint simple graphs, of its positive and of its negative lines.
  An s-digraph ([`SDigraph`](../../palomar/Cartwright1956/Challenge.lean#L156)) is a pair of disjoint sets of ordered pairs of distinct points. An s-graph of type `τ`
  ([`TypedSGraph`](../../palomar/Cartwright1956/Challenge.lean#L191)) is a family of `τ` s-graphs on the same points.
- A cycle is a finite set of lines, as the paper's paths and semicycles are ("a collection of lines"). It has no first
  point and no direction, so `c(G)` counts it once. One definition, [`IsCycle`](../../palomar/Cartwright1956/Challenge.lean#L63), gives the cycles of s-graphs, the
  semicycles of s-digraphs and the cycles of s-graphs of type `τ`. [`mem_cycles_iff_exists_walk`](../../Cartwright1956/Balance/CycleWalk.lean#L62) shows that the
  cycles of an s-graph are the sets of lines of Mathlib's cycles, which are closed walks.
- Signs are the two units `1` and `-1` of the integers. The sign of a path is the product of the signs of its
  lines, and "influence" along a path (p. 287) is this sign.
- The degree of balance is a rational number, and `0 / 0` is `0` in Lean. A randomly chosen cycle (p. 288) is
  uniform among the cycles.
- "Balanced only if", for the P-O-X units (p. 285), is proved in both directions ([`pox_balanced_of_like`](../../Cartwright1956/Balance/Digraphs.lean#L65),
  [`pox_balanced_of_dislike`](../../Cartwright1956/Balance/Digraphs.lean#L76)).
- "One of the two subsets may be empty" (p. 287) is read in two ways: with only positive lines, all points and no point
  are such subsets ([`isSeparation_univ_empty`](../../Cartwright1956/Theorems/Structure.lean#L34)), and if the graph is connected, one subset is always empty
  ([`SGraph.IsSeparation.eq_empty_or_eq_empty`](../../Cartwright1956/Theorems/Structure.lean#L41)).
- The units that the paper takes from Heider, Newcomb and Jordan (pp. 277–280, 291) are s-graphs of type 2, with
  the relations L and U, without the directions of the lines. Two points have at most one relation of
  each type there, so the directions do not matter.
- The paper says that a unit with L and U relations is an s-digraph of type 2 (p. 283), and defines balance for
  s-digraphs and for s-graphs of type `τ` only. [`TypedSDigraph.Balanced`](../../Cartwright1956/Balance/Types.lean#L66) combines the two definitions.
- The paper attributes one claim to others: a unit of four entities is balanced if its two units of three are (p. 279,
  "They seem to imply"). [`unit_four`](../../Cartwright1956/Adequacy/Units.lean#L37) proves it for the relations that its authors consider, and shows that it is
  false with a relation between `Q` and `O`.
- Newcomb's "relatively little attraction" (p. 280) is a negative relation L, one of the readings that the paper
  considers. His outcome b is balanced with this reading ([`newcomb_outcomes`](../../Cartwright1956/Adequacy/Units.lean#L61)).
- Jordan's situations (p. 291) are the triples of relations among L, ~L, U and ~U. In the paper's reinterpretation ~U is
  the absence of a line ([`Situation.revisedGraph`](../../Cartwright1956/Adequacy/Jordan.lean#L52)).
- The s-graphs of the figures were read from the printed pages ([`Cartwright1956/Concepts/Figures.lean`](../../Cartwright1956/Concepts/Figures.lean)).

## 7. Departures from the paper's proofs

None. The paper gives no proof of its three theorems. For several other claims it gives an argument of a sentence,
and the proof is that argument. For the rest it gives none ("obviously", "it is clear", "it will be apparent"),
and the proofs are the formalization's own. [`paper_routes.tsv`](paper_routes.tsv) says which is the case for
each claim.

The proofs of the cited results do not follow their sources (Section 2). The paper uses only the statements.

## 8. What each result depends on

The table, from [`scripts/Audit.lean`](../../scripts/Audit.lean), lists the results that use prior work. The others use none.

| Result | Lean | Results from prior work used |
| --- | --- | --- |
| The theorem on paths (p. 286) | [`theorem_paths`](../../Cartwright1956/Theorems/Paths.lean#L26) | Harary (1953), Theorem 2 |
| The structure theorem (p. 286) | [`structure_theorem`](../../Cartwright1956/Theorems/Structure.lean#L17) | Harary (1953), Theorem 3 |
| Figs. 7 and 8 are balanced (p. 286) | [`fig7_balanced`](../../Cartwright1956/Theorems/Figures.lean#L42), [`fig8a_balanced`](../../Cartwright1956/Theorems/Figures.lean#L101), [`fig8b_balanced`](../../Cartwright1956/Theorems/Figures.lean#L164) | Harary (1953), Theorem 3 |
| The two cliques of a balanced group (p. 287) | [`SGraph.Balanced.exists_cliques`](../../Cartwright1956/Theorems/Structure.lean#L95) | Harary (1953), Theorem 3 |
| Influence in Fig. 7, along any path (p. 287) | [`fig7_influence_any`](../../Cartwright1956/Theorems/Figures.lean#L75) | Harary (1953), Theorems 2 and 3 |
| Influence in a balanced group, along any path (p. 287) | [`SGraph.Balanced.pathSign_eq`](../../Cartwright1956/Theorems/Paths.lean#L39) | Harary (1953), Theorem 2 |
| Influence within and between cliques (p. 287) | [`SGraph.Balanced.exists_influence`](../../Cartwright1956/Theorems/Structure.lean#L106) | Harary (1953), Theorem 3 |
| The theorem on local balance (p. 289) | [`theorem_local_balance`](../../Cartwright1956/Further/LocalBalance.lean#L61) | Harary (1955) |
| An s-graph as an s-digraph (p. 290) | [`SGraph.toSDigraph_balanced_iff`](../../Cartwright1956/Theorems/Symmetric.lean#L38) | Harary (1953), Theorem 3 |

[`scripts/route_check.py`](../../scripts/route_check.py) compares each proof with the results that the paper's argument uses. The only
difference, recorded in [`route_differences.tsv`](route_differences.tsv), is the use of
[`mem_cycles_iff_exists_walk`](../../Cartwright1956/Balance/CycleWalk.lean#L62), which connects two forms of the notion of cycle.

## 9. Not formalized

- The psychological theories and their review (pp. 277–281), the design and the results of the experiments,
  and the interpretation of balance. The states that the paper calls balanced or not are formalized.
- The mean ratings of Jordan's situations (p. 291), which are data. The counts of the situations are
  formalized ([`jordan_counts`](../../Cartwright1956/Adequacy/Jordan.lean#L216)).
- "The distribution curve for `b(G)`, which is determined by the structure of `G`" (p. 288): the paper does not say how
  the signs are distributed. The two values for the graph of Fig. 9 are formalized ([`fig9_values`](../../Cartwright1956/Further/Values.lean#L99)).
- The graph of strength `σ` (p. 292), which the paper only names.

## 10. The paper in the literature

Searched on 2026-12-26: T. Zaslavsky, *A mathematical bibliography of signed and gain graphs and allied areas*
(Electronic Journal of Combinatorics, Dynamic Survey 8, edition of 2018, <https://doi.org/10.37236/29>), below "the
bibliography"; Crossref, arXiv and the web. The paper is cited very often. The works below were chosen because
they prove, change or measure something that the paper defines. Works that were not read are described by the
bibliography's annotations, and marked so.

### Before the paper

- F. Heider, "Attitudes and cognitive organization" (Journal of Psychology 21, 1946,
  <https://doi.org/10.1080/00223980.1946.9917275>), is the theory that the paper generalizes, from units of two or
  three entities to any number (by the paper's account, not read).
- D. König, *Theorie der endlichen und unendlichen Graphen* (1936), Theorem X.11, has the structure theorem without
  the language of signs, for finite and infinite graphs (by the bibliography, not read). The paper cites the
  book for definitions only.
- F. Harary (1953) introduced signed graphs and their balance, and proved the two theorems of p. 286.
  F. Harary (1955) introduced local balance and `N`-balance. By the bibliography, it proves that a signed graph is balanced at a
  point if and only if every block that contains the point is balanced.

The degree of balance is new in the paper, and so is balance for s-digraphs. For graphs of type `τ` the paper adds the
types. Harary (1953, p. 145) already extends balance and the structure theorem to several lines that join the same two
points, with cycles of length 2.

### Concurrent work

None was found.

### Since the paper

On the theorems:

- F. Harary, R. Z. Norman and D. Cartwright, *Structural Models* (Wiley, 1965), Chapter 13, treats the paper's
  results for signed digraphs in a textbook (by the bibliography, not read).
- J. A. Davis, "Clustering and structural balance in graphs" (Human Relations 20, 1967,
  <https://doi.org/10.1177/001872676702000206>), generalizes the structure theorem to any number of subsets: they exist
  if and only if no cycle has exactly one negative line. D. Cartwright and F. Harary, "On the coloring of signed graphs"
  (Elemente der Mathematik 23, 1968), continue this (by the bibliography, not read).
- T. Zaslavsky, "Signed graphs" (Discrete Applied Mathematics 4, 1982,
  <https://doi.org/10.1016/0166-218X(82)90033-6>), makes balance part of matroid theory, and extends most of
  its results to graphs whose lines carry elements of a group.
- F. Harary and J. A. Kabell, "A simple algorithm to detect balance in signed graphs" (Mathematical Social Sciences 1,
  1980, <https://doi.org/10.1016/0165-4896(80)90010-4>), decide balance without listing the cycles (by the bibliography, not
  read).
- R. Rangarajan and P. S. K. Reddy, "Notions of balance in symmetric n-sigraphs" (Proceedings of the Jangjeon
  Mathematical Society 11, 2008), generalize the theorem on paths and Harary's theorem on local balance to
  labels that are tuples of signs (by the bibliography, which finds an error in the proof of one direction of the
  first; not read).
- P. Doreian and A. Mrvar, "A partitioning approach to structural balance" (Social Networks 18, 1996,
  <https://doi.org/10.1016/0378-8733(95)00259-6>), search for the partition with the fewest lines that contradict the
  structure theorem or its generalization by Davis.

On the degree of balance:

- J. O. Morrissette, "An experimental study of the theory of structural balance" (Human Relations 11, 1958,
  <https://doi.org/10.1177/001872675801100304>), gives the lines strengths between -1 and 1 and changes the degree of
  balance accordingly (by the bibliography, not read). This is a first answer to the problem of p. 292.
- R. P. Abelson and M. J. Rosenberg, "Symbolic psycho-logic: a model of attitudinal cognition" (Behavioral Science 3, 1958,
  <https://doi.org/10.1002/bs.3830030102>), measure imbalance by the least number of signs to change (by the
  bibliography, not read).
- F. Harary, "On the measurement of structural balance" (Behavioral Science 4, 1959,
  <https://doi.org/10.1002/bs.3830040405>), compares the degree of balance with the least number of lines, or of
  points, whose removal gives balance. For unbalanced blocks with a given cyclomatic number, it bounds the extreme
  values of `b(G)` and conjectures that the bounds are best possible (by the bibliography, not read).
- R. Z. Norman and F. S. Roberts, "A derivation of a measure of relative balance for social structures and a
  characterization of extensive ratio systems" (Journal of Mathematical Psychology 9, 1972,
  <https://doi.org/10.1016/0022-2496(72)90006-5>), study ratios in which a cycle has a weight that depends on its
  length, the idea of footnote 10 (by the bibliography, not read).
- O. Frank and F. Harary, "Balance in stochastic signed graphs" (Social Networks 2, 1979,
  <https://doi.org/10.1016/0378-8733(79)90004-2>), compute expected values of two measures on triangles and on three points, for random
  lines and signs (by the bibliography, not read).
- D.-R. Popescu and I. Tomescu, "Negative cycles in complete signed graphs" (Discrete Applied Mathematics 68, 1996,
  <https://doi.org/10.1016/0166-218X(95)00010-O>), find the extreme numbers of negative cycles of a given length in a
  complete graph with many points and a given number of negative lines (by the bibliography, not read).
- G. Facchetti, G. Iacono and C. Altafini, "Computing global structural balance in large-scale signed social
  networks" (PNAS 108, 2011, <https://doi.org/10.1073/pnas.1109521108>), estimate the least number of lines whose
  signs must change to give balance, for networks too large to list cycles.
- E. Estrada and M. Benzi, "Walk-based measure of balance in signed networks" (Physical Review E 90, 2014,
  <https://doi.org/10.1103/PhysRevE.90.042802>), replace cycles by closed walks, weighted by length, for the whole network and for each of its points.
- P.-L. Giscard, P. Rochet and R. C. Wilson, "Evaluating balance on social networks from their simple cycles" (Journal
  of Complex Networks 5, 2017, <https://doi.org/10.1093/comnet/cnx005>), estimate the proportion of negative cycles of
  each length up to 20.
- S. Aref and M. C. Wilson, "Measuring partial balance in signed networks" (Journal of Complex Networks 6, 2018,
  <https://doi.org/10.1093/comnet/cnx044>), compare the measures by axioms and on data. They advise against the
  degree of balance, whatever the weights.
- T. Zaslavsky, "Negative (and positive) circles in signed graphs: a problem collection" (AKCE International Journal of Graphs
  and Combinatorics 15, 2018, <https://doi.org/10.1016/j.akcej.2018.01.011>), asks which numbers of negative cycles of a given
  length a graph can have, and says that only complete graphs have been studied.
- A. Kirkley, G. T. Cantwell and M. E. J. Newman, "Balance in signed networks" (Physical Review E 99, 2019,
  <https://doi.org/10.1103/PhysRevE.99.012320>), propose measures for the paper's balance and for the weaker one of
  Davis.
- F. Diaz-Diaz, P. Bartesaghi and E. Estrada, "Mathematical modeling of local balance in signed networks and its
  applications to global international analysis" (Journal of Applied Mathematics and Computing, 2024,
  <https://doi.org/10.1007/s12190-024-02204-2>), study an index of balance at a point, from closed walks.

No erratum of the paper was found, and no work that contradicts one of its theorems.

### Formalizations

No formalization of this paper, of the theorem on local balance or of the degree of balance was found. The structure
theorem has been formalized in Lean 4 in two collections:

- [`SignedGraphBalance`](https://github.com/LeanPool/lean-pool/tree/main/LeanPool/SignedGraphBalance), in LeanPool, by
  Takuya Nemoto: for a set of points of any size, with loops allowed, and with the uniqueness of the two subsets up to an exchange in each
  component;
- [`SignedGraph`](https://github.com/google-deepmind/formal-papers/tree/main/PaperLib/Combinatorics/SignedGraph), in
  formal-papers: for graphs with parallel edges and loops, with switching and the theorem of Davis.

This work uses nothing from them.

## 11. What's next

### Open directions

- *Relations of varying strength.* The paper calls their "systematic treatment" "one of the principal unsolved problems"
  (p. 292). For strengths in a group, with a line taken in the opposite direction having the inverse strength, there is an
  answer: every cycle has product 1 if and only if the strengths come from a function on the points (F. Harary, B. Lindström and
  H.-O. Zetterström, "On balance in group graphs", Networks 12, 1982, <https://doi.org/10.1002/net.3230120308>). Strengths of undirected lines, such as numbers
  between -1 and 1, are not of this kind. The task is to find a condition on their cycles that has a structure theorem.
- *The values of the degree of balance.* The graph of Fig. 9 can have only the degrees 1/3 and 1. Which values can
  occur for a given graph, or for the graphs with a given number of independent cycles? The conjecture of Harary (1959)
  on the extreme values for blocks is a precise form. The bibliography's note on it, revised in 2010, knows of no work on
  it. Zaslavsky (2018) asks the question for the cycles of one length.
- *The weights of footnote 10.* Aref and Wilson (2018) say that no objective criterion is known for choosing the
  weight of a cycle from its length. The aim is a set of conditions on a measure of balance that only one family of
  weights satisfies. Norman and Roberts (1972), who derive a measure of this kind, may answer a part of the question.

### Simpler proofs

- *The theorem on local balance.* From Harary's theorem on blocks, as the bibliography gives it: a point that is not an
  articulation point is in one block, so all cycles through `Q` are in the block of a cycle through `P` and `Q`. This block
  contains `P`, so it is balanced. This is shorter than the proof in the library, once the theorem on blocks is known
  (checked on paper only).
- *The structure theorem.* Harary adds lines to a balanced s-graph until it is complete, and proves the theorem for complete
  s-graphs first. The proof in the library puts in one subset the points that a positive walk joins to a
  chosen point. It needs no induction on the number of lines, and no finiteness.

### The formalization

- The library states the theorem on paths and the structure theorem for s-graphs, as the paper does. Harary (1953) says
  that the structure theorem holds when several lines may join two points. With [`IsCycle`](../../palomar/Cartwright1956/Challenge.lean#L63), which is
  defined for any family of lines, it could be stated once for s-graphs, s-digraphs and s-graphs of type `τ`.
- The theorem on local balance holds for s-digraphs and for s-graphs of type `τ` too, and could be stated for them. Replace each
  line by a path of two lines, one with its sign and one positive. This gives an s-graph with the same cycles and signs, in which a
  point that was not an articulation point is still none (checked on paper only).
- Harary's theorem on blocks would follow from the argument for [`External.Harary1955.localBalance`](../../Cartwright1956/External/Harary1955/LocalBalance.lean#L92), once blocks
  are defined. Its source has to be read first.
- [`Cartwright1956/Basic/`](../../Cartwright1956/Basic) holds facts on walks that Mathlib could take: the product of a function of the edges along
  a walk, the first point of a path in a set, and two paths that share only their ends.
- [`Cartwright1956/External/Harary1953/`](../../Cartwright1956/External/Harary1953) states the two theorems of Harary for Mathlib's `SimpleGraph` with a sign for
  each edge. Other formalizations about signed graphs could use them.
