# Cartwright and Harary 1956 (structural balance), in Lean

[![CI](https://github.com/formal-network-science/lean4-cartwright1956/actions/workflows/lean_action_ci.yml/badge.svg)](https://github.com/formal-network-science/lean4-cartwright1956/actions/workflows/lean_action_ci.yml)

A Lean 4 formalization of Dorwin Cartwright and Frank Harary (1956), "Structural balance: a generalization of
Heider's theory", Psychological Review 63(5), 277-293, <https://doi.org/10.1037/h0046049>. It belongs to the hub
[lean4-netsci-signed-networks](https://github.com/formal-network-science/lean4-netsci-signed-networks) (Signed
networks), in the collection rooted at [lean4-netsci](https://github.com/formal-network-science/lean4-netsci).

A signed graph has positive lines, such as liking, and negative lines, such as disliking. It is balanced if
every cycle has an even number of negative lines. The structure theorem says that this holds exactly when the
points separate into two subsets, with the positive lines inside the subsets and the negative lines between
them. The paper extends balance to signed digraphs and to relations of several types, and introduces the degree
of balance: the proportion of the cycles that are positive.

Every mathematical claim of the paper is stated and proved, including the theorems that it takes from Harary
(1953) and Harary (1955). Its three theorems hold as printed. Two claims on the degree of balance need a graph with
at least one cycle.

## Status

| Part of the paper | Formalization |
| --- | --- |
| Heider's theory (pp. 277-281) | the claims on which states are balanced: proved |
| Graphs, digraphs and signed graphs (pp. 281-283) | defined; the claims on Figs. 1 to 3 proved, one semicycle of Fig. 2 in corrected form (E2) |
| Balance (pp. 283-286) | defined; the claims on Figs. 4 to 6 and the agreement with Heider's definition proved |
| Some theorems on balance (pp. 286-287) | proved, with the theorems of Harary (1953) |
| Further concepts (pp. 287-290) | proved, with the theorem of Harary (1955); two claims need a cycle (E3), and footnote 10 is corrected (E4) |
| Adequacy of the theory (pp. 290-292) | the mathematical claims proved, among them the counts of Jordan's situations |

## Main results

The theorems marked with a star are in the Challenge, [`palomar/Cartwright1956/Challenge.lean`](palomar/Cartwright1956/Challenge.lean), with their
definitions, among them [`SGraph`](palomar/Cartwright1956/Challenge.lean#L93), [`SDigraph`](palomar/Cartwright1956/Challenge.lean#L156), [`TypedSGraph`](palomar/Cartwright1956/Challenge.lean#L191), [`IsCycle`](palomar/Cartwright1956/Challenge.lean#L63) and [`SGraph.degree`](palomar/Cartwright1956/Challenge.lean#L130).

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem, p. 286 * | [`theorem_paths`](Cartwright1956/Theorems/Paths.lean#L26) | a signed graph is balanced if and only if all paths joining the same pair of points have the same sign |
| Structure theorem, p. 286 * | [`structure_theorem`](Cartwright1956/Theorems/Structure.lean#L17) | a signed graph is balanced if and only if its points separate into two subsets, with positive lines inside them and negative lines between them |
| P. 287 * | [`SGraph.Balanced.exists_influence`](Cartwright1956/Theorems/Structure.lean#L106) | in a balanced group, every path within a clique is positive and every path from one clique to the other is negative |
| Theorem, p. 289 * | [`theorem_local_balance`](Cartwright1956/Further/LocalBalance.lean#L61) | if all cycles through `P` are positive, and `Q` is on a cycle through `P` and is not an articulation point, then all cycles through `Q` are positive |
| P. 288 * | [`SGraph.degree_mem_Icc`](Cartwright1956/Further/Degree.lean#L54), [`SGraph.degree_eq_one_iff`](Cartwright1956/Further/Degree.lean#L60) | the degree of balance is between 0 and 1, and is 1 exactly for balanced graphs, when there is a cycle |
| Fig. 9 * | [`fig9_values`](Cartwright1956/Further/Values.lean#L99) | the graph of Fig. 9 can have only the degrees of balance 1/3 and 1 |
| Pp. 284, 285 * | [`heider_three_entities`](Cartwright1956/Balance/ThreePoints.lean#L94), [`heider_two_entities`](Cartwright1956/Balance/Types.lean#L30) | the definitions agree with Heider's for three entities, and for two |
| Pp. 285, 290 * | [`not_balanced_of_unsymmetric`](Cartwright1956/Balance/Digraphs.lean#L88) | a signed digraph is not balanced if `P` likes `O` and `O` dislikes `P` |
| P. 291 | [`jordan_counts`](Cartwright1956/Adequacy/Jordan.lean#L216) | of Jordan's 64 situations, 32 are balanced; 18 of these, and 19 of the others, have a relation ~U |

## What the audit found

| | Finding |
| --- | --- |
| E3 | "`b(G) = 1` if and only if `G` is balanced" and the reading of `b(G)` as a probability need a cycle: without one, `b(G)` is `0 / 0` and `G` is balanced |
| E1 | the definitions of cycle and semicycle do not say that the lines are distinct, which matters for two points |
| E2 | one semicycle listed for Fig. 2 has an arrow in the wrong direction |
| E4 | in footnote 10, the weight 1 belongs to the cycles of length at most `N` |

The full list is in [`REPORT.md`](docs/Cartwright1956/REPORT.md), Sections 3 to 5. The paper gives no proof of its
theorems. Where it gives an argument for another claim, the proof is that argument (Section 7).

## Trust

- `lake build` succeeds, with `sorry` only in the Challenge, whose statements the Solution proves. There is no
  axiom beyond Lean's [`propext`](https://leanprover-community.github.io/mathlib4_docs/Init/Core.html#propext), [`Classical.choice`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Classical.choice) and [`Quot.sound`](https://leanprover-community.github.io/mathlib4_docs/Init/Prelude.html#Quot.sound): [`scripts/Audit.lean`](scripts/Audit.lean) checks every declaration
  of the library.
- [`scripts/route_check.py`](scripts/route_check.py) compares the results that each proof uses with those that the paper's argument uses.
- Agents independent of the writer checked the statements, the proofs and the report against the paper. No
  person has reviewed the proofs.
- Harary (1955) was not read. Its theorem is stated as the paper quotes it, and proved.

## Dependencies

- [Mathlib](https://github.com/leanprover-community/mathlib4).
- [NetworkScience](https://github.com/formal-network-science/lean4-netsci) and
  [NetSciSignedNetworks](https://github.com/formal-network-science/lean4-netsci-signed-networks), the libraries of
  the collection above this paper. The proofs use nothing from them.

## Building

```sh
lake exe cache get
lake build
lake build NetworkScience NetSciSignedNetworks
lake env lean scripts/Audit.lean
```

Lean and Mathlib `v4.37.0-rc1` ([`lean-toolchain`](lean-toolchain), [`lake-manifest.json`](lake-manifest.json)).

## Palomar

The submission is in [`palomar/Cartwright1956/`](palomar/Cartwright1956): the Challenge, the Solution, the configuration of Comparator and
the metadata. To replay the proofs with Comparator (it needs bubblewrap):

```sh
lake env lake comparator --config=palomar/Cartwright1956/comparator.json
```

## Layout

| Directory | Content |
| --- | --- |
| [`Cartwright1956/`](Cartwright1956) | the library: `Defs.lean`, then `Concepts/` (pp. 281-283), `Balance/` (pp. 283-286), `Theorems/` (pp. 286-287), `Further/` (pp. 287-290) and `Adequacy/` (pp. 277-280 and 290-292) |
| [`Cartwright1956/Basic/`](Cartwright1956/Basic) | general mathematics: walks in graphs |
| [`Cartwright1956/External/`](Cartwright1956/External) | the results of Harary (1953) and Harary (1955) |
| [`palomar/Cartwright1956/`](palomar/Cartwright1956) | the Challenge, the Solution and the metadata |
| [`docs/Cartwright1956/`](docs/Cartwright1956) | the audit report, the credits, the routes of the paper's proofs |
| [`scripts/`](scripts) | the audit and the checks that CI runs |

## Related work and credits

- The report's Section 10 places the paper in the literature: König's earlier form of the structure theorem, its
  generalization by Davis to more than two subsets, the later measures of balance, and two other
  formalizations of the structure theorem.
- Maintainer: The-Anh Vu-Le, who asked for the formalization. Claude Code with the model Claude Opus 5.6 wrote it
  in December 2026, with the [formalize-math-paper](https://github.com/vltanh/formalize-math-paper) skill:
  [`CREDITS.md`](docs/Cartwright1956/CREDITS.md).

## License

Apache-2.0: [LICENSE](LICENSE).
