module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.DeriveFintype

/-! # Cartwright and Harary 1956: the statements of record

D. Cartwright and F. Harary, *Structural balance: a generalization of Heider's theory*, Psychological
Review 63 (1956), 277-293, <https://doi.org/10.1037/h0046049>.

## Conventions

- Points form a finite type `V`. An s-graph (`SGraph`) is a pair of disjoint simple graphs, of its
  positive and of its negative lines, and `G.graph` is their union. Signs are elements of `ℤˣ`, the
  group of `1` and `-1`.
- A cycle is a finite set of lines (the paper calls a path, and a semicycle, "a collection of lines",
  p. 283), so that the number of cycles `c(G)` does not count a cycle once for each starting point and
  direction. `IsCycle` is one definition for the cycles of s-graphs, the semicycles of s-digraphs and the
  cycles of s-graphs of type `τ`. The cycles of an s-graph are the sets of lines of Mathlib's cycles
  (`mem_cycles_iff_exists_walk`).
- Balance and its variants say that all cycles of a collection are positive (`AllPositive`), and the
  degree of balance is the proportion of the positive ones (`positiveRatio`).

## The statements

- `theorem_paths`, `structure_theorem`: the two criteria for balance (p. 286), from Harary (1953).
- `influence_within`, `influence_between`: in a balanced group every path within a clique is positive,
  and every path from one clique to the other is negative (p. 287).
- `theorem_local_balance`: the theorem on local balance (p. 289), from Harary (1955). `fig11_spec`
  illustrates it.
- `degree_mem_Icc`, `degree_eq_one_iff`: the degree of balance `b(G)` is between 0 and 1, and is 1
  exactly for balanced s-graphs (p. 288). The second needs a cycle: with none, `b(G)` is `0 / 0`, and
  the paper calls the s-graph balanced.
- `degree_complete_three`, `fig9_degree`, `fig9_values`: the values that `b(G)` can take on the complete
  graph of three points and on the graph of Fig. 9 (p. 288).
- `fig10_spec`: an s-graph that is 3-balanced and not 4-balanced (p. 288).
- `heider_three_entities`, `heider_two_entities`: the definitions agree with Heider's for three
  entities, and for two entities with relations of several types (pp. 284, 285).
- `pox_semicycles`, `pox_balanced`, `not_balanced_of_unsymmetric`: the semicycles of the P-O-X units, when
  such a unit is balanced, and the s-digraphs with an unsymmetric relation (pp. 285, 290). -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS
namespace Cartwright1956

/-! ### Cycles and their signs

One definition serves the cycles of an s-graph, the semicycles of an s-digraph and the cycles of an
s-graph of type `τ`. `L` is the type of the lines, and `ends l` the unordered pair of points that the
line `l` joins. -/

section Cycles

variable {V L : Type*}

/-- The lines of `C` form a **cycle** (pp. 283, 285): there are at least two distinct points
`v 0, v 1, …` and as many distinct lines `l 0, l 1, …`, the lines of `C`, such that `l i` joins `v i`
and `v (i + 1)`, and the last line joins the last point and `v 0` (the addition of `Fin` is cyclic).
A cycle is a set of lines: it has no first point and no direction. -/
def IsCycle (ends : L → Sym2 V) (C : Finset L) : Prop :=
  ∃ (n : ℕ) (v : Fin (n + 2) → V) (l : Fin (n + 2) → L),
    Function.Injective v ∧ Function.Injective l ∧
      (∀ i, ends (l i) = s(v i, v (i + 1))) ∧ (C : Set L) = Set.range l

/-- The cycles that can be formed from the lines of the set `lines`. -/
def cyclesOf (ends : L → Sym2 V) (lines : Set L) : Set (Finset L) := {C | ↑C ⊆ lines ∧ IsCycle ends C}

/-- The set of lines `C` passes through the point `P`. -/
def PassesThrough (ends : L → Sym2 V) (C : Finset L) (P : V) : Prop :=
  ∃ l ∈ C, P ∈ ends l

/-- The **sign of a cycle** (p. 283): the product of the signs, `1` or `-1`, of its lines. -/
def cycleSign (σ : L → ℤˣ) (C : Finset L) : ℤˣ := ∏ l ∈ C, σ l

/-- All the cycles of the collection `S` are positive. -/
def AllPositive (σ : L → ℤˣ) (S : Set (Finset L)) : Prop := ∀ C ∈ S, cycleSign σ C = 1

/-- The ratio of the number of positive cycles of the collection `S` to the number of its cycles, for a
finite collection. With no cycle, it is `0 / 0`, which is `0` in Lean. -/
noncomputable def positiveRatio (σ : L → ℤˣ) (S : Set (Finset L)) : ℚ :=
  ({C ∈ S | cycleSign σ C = 1}.ncard : ℚ) / S.ncard

end Cycles

/-! ### Signed graphs -/

/-- A **signed graph**, or s-graph (p. 282), on the points `V`: a graph whose lines are divided into
positive and negative ones. -/
@[ext]
structure SGraph (V : Type*) where
  /-- The positive lines. -/
  pos : SimpleGraph V
  /-- The negative lines. -/
  neg : SimpleGraph V
  /-- No line is both positive and negative. -/
  disjoint : Disjoint pos neg

namespace SGraph

variable {V : Type*} (G : SGraph V)

/-- The graph whose lines are the positive and the negative lines. -/
def graph : SimpleGraph V := G.pos ⊔ G.neg

open Classical in
/-- The sign of a line: `-1` for a negative line and `1` for a positive one. -/
noncomputable def sign (e : Sym2 V) : ℤˣ := if e ∈ G.neg.edgeSet then -1 else 1

/-- The cycles of an s-graph, as sets of lines (p. 283). -/
def cycles : Set (Finset (Sym2 V)) := cyclesOf id G.graph.edgeSet

/-- The cycles through the point `P`. -/
def cyclesAt (P : V) : Set (Finset (Sym2 V)) := {C ∈ G.cycles | PassesThrough id C P}

/-- An s-graph is **balanced** if all of its cycles are positive (p. 284). -/
def Balanced : Prop := AllPositive G.sign G.cycles

/-- An s-graph is **`N`-balanced** if all its cycles of length not exceeding `N` are positive
(p. 288). -/
def NBalanced (N : ℕ) : Prop := AllPositive G.sign {C ∈ G.cycles | C.card ≤ N}

/-- An s-graph is **locally balanced at `P`** if all cycles through `P` are positive (p. 289). -/
def BalancedAt (P : V) : Prop := AllPositive G.sign (G.cyclesAt P)

/-- The **degree of balance** `b(G) = c₊(G) / c(G)` (p. 288): the ratio of the number of positive
cycles to the total number of cycles. -/
noncomputable def degree : ℚ := positiveRatio G.sign G.cycles

/-- The sign of a path: the product of the signs of its lines. -/
noncomputable def pathSign {A B : V} (p : G.graph.Walk A B) : ℤˣ := (p.edges.map G.sign).prod

/-- The points are separated into the two mutually exclusive subsets `E₁` and `E₂`, such that each
positive line joins two points of the same subset and each negative line joins points from different
subsets (the condition of the structure theorem, p. 286). -/
structure IsSeparation (E₁ E₂ : Set V) : Prop where
  isCompl : IsCompl E₁ E₂
  pos : ∀ A B, G.pos.Adj A B → (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)
  neg : ∀ A B, G.neg.Adj A B → (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)

end SGraph

/-- An **articulation point** of a connected graph: a point whose removal, with all lines to which it
is incident, results in a disconnected graph (p. 289 and footnote 12). The paper uses the notion for
connected graphs only. -/
def IsArticulationPoint {V : Type*} (G : SimpleGraph V) (Q : V) : Prop :=
  ¬(G.induce {Q}ᶜ).Preconnected

/-! ### Signed digraphs, and relations of different types -/

/-- A **signed digraph**, or s-digraph (p. 282), on the points `V`: its lines are ordered pairs of
distinct points, divided into positive and negative ones. -/
@[ext]
structure SDigraph (V : Type*) where
  /-- The positive lines. -/
  pos : Set (V × V)
  /-- The negative lines. -/
  neg : Set (V × V)
  /-- A line joins two distinct points. -/
  ne_of_mem : ∀ l ∈ pos ∪ neg, l.1 ≠ l.2
  /-- No line is both positive and negative. -/
  disjoint : Disjoint pos neg

/-- The two points that a directed line joins, without their order. -/
def dirEnds {V : Type*} (l : V × V) : Sym2 V := s(l.1, l.2)

namespace SDigraph

variable {V : Type*} (G : SDigraph V)

/-- The lines of an s-digraph. -/
def lines : Set (V × V) := G.pos ∪ G.neg

open Classical in
/-- The sign of a line: `-1` for a negative line and `1` for a positive one. -/
noncomputable def sign (l : V × V) : ℤˣ := if l ∈ G.neg then -1 else 1

/-- The **semicycles** of an s-digraph (p. 283): the sets of lines that form a cycle when their
directions are ignored. -/
def semicycles : Set (Finset (V × V)) := cyclesOf dirEnds G.lines

/-- An s-digraph is **balanced** if all of its semicycles are positive (p. 285). -/
def Balanced : Prop := AllPositive G.sign G.semicycles

end SDigraph

/-- An **s-graph of type `τ`** (pp. 282-283): the lines have `τ` colors, and the lines of each color
form an s-graph on the same points. Lines of different colors may join the same pair of points. -/
abbrev TypedSGraph (τ : ℕ) (V : Type*) : Type _ := Fin τ → SGraph V

namespace TypedSGraph

variable {τ : ℕ} {V : Type*} (G : TypedSGraph τ V)

/-- The lines of an s-graph of type `τ`: a color, and a line of that color. -/
def lines : Set (Fin τ × Sym2 V) := {l | l.2 ∈ (G l.1).graph.edgeSet}

/-- The sign of a line. -/
noncomputable def sign (l : Fin τ × Sym2 V) : ℤˣ := (G l.1).sign l.2

/-- The cycles of an s-graph of type `τ`, whatever the types of their lines (p. 285). Two lines of
different types that join the same points form a cycle of length 2. -/
def cycles : Set (Finset (Fin τ × Sym2 V)) := cyclesOf Prod.snd G.lines

/-- An s-graph of type `τ` is **balanced** if all of its cycles are positive (pp. 285-286). -/
def Balanced : Prop := AllPositive G.sign G.cycles

end TypedSGraph

/-! ### The figures and the units that the statements name -/

/-- The entities of Heider's P-O-X unit: the persons `P` and `O` and the impersonal entity `X`. -/
inductive POX | P | O | X
  deriving DecidableEq, Fintype

/-- The lines of the P-O-X units of Fig. 6 (p. 285): each person has a relation to the other person and
to `X`, and `X` has none. -/
def poxLines : Set (POX × POX) := {(.P, .O), (.O, .P), (.P, .X), (.O, .X)}

/-- The points of Fig. 9, and of the other figures with four points. -/
inductive Point4 | A | B | C | D
  deriving DecidableEq, Fintype

/-- The points of Figs. 10 and 11. -/
inductive Point6 | A | B | C | D | E | F
  deriving DecidableEq, Fintype

/-- The graph of Fig. 9 (p. 288), without signs: the lines AB, BC, CD, DA and AC. -/
def fig9 : SimpleGraph Point4 :=
  .fromEdgeSet {s(.A, .B), s(.B, .C), s(.C, .D), s(.D, .A), s(.A, .C)}

open SimpleGraph in
/-- The s-graph of Fig. 10 (p. 288). -/
def fig10 : SGraph Point6 where
  pos := fromEdgeSet {s(.A, .F), s(.F, .E), s(.A, .E), s(.E, .D), s(.D, .B)}
  neg := fromEdgeSet {s(.A, .B), s(.B, .C), s(.C, .D)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

open SimpleGraph in
/-- The s-graph of Fig. 11 (p. 289). -/
def fig11 : SGraph Point6 where
  pos := fromEdgeSet {s(.A, .B), s(.C, .D), s(.D, .E), s(.D, .F)}
  neg := fromEdgeSet {s(.A, .C), s(.B, .D), s(.E, .F)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

end Cartwright1956
-- END SHARED DEFINITIONS

namespace Cartwright1956Challenge

open Cartwright1956

variable {V : Type*}

/-- **The cycles of an s-graph** (p. 283) are the sets of lines of Mathlib's cycles. -/
theorem mem_cycles_iff_exists_walk [Finite V] {G : SGraph V} {C : Finset (Sym2 V)} :
    C ∈ G.cycles ↔ ∃ (A : V) (p : G.graph.Walk A A),
      p.IsCycle ∧ (C : Set (Sym2 V)) = {e | e ∈ p.edges} ∧ C.card = p.length := by
  sorry

/-- **Theorem** (p. 286). An s-graph is balanced if and only if all paths joining the same pair of points
have the same sign. -/
theorem theorem_paths [Finite V] (G : SGraph V) :
    G.Balanced ↔ ∀ (A B : V) (p q : G.graph.Walk A B), p.IsPath → q.IsPath →
      G.pathSign p = G.pathSign q := by
  sorry

/-- **Structure theorem** (p. 286). An s-graph is balanced if and only if its points can be separated
into two mutually exclusive subsets such that each positive line joins two points of the same subset
and each negative line joins points from different subsets. -/
theorem structure_theorem [Finite V] (G : SGraph V) :
    G.Balanced ↔ ∃ E₁ E₂ : Set V, G.IsSeparation E₁ E₂ := by
  sorry

/-- **Influence within a clique** (p. 287). For two points of the same subset of the structure theorem,
every path that joins them is positive, even if it leaves the subset. -/
theorem influence_within [Finite V] {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂) {A B : V}
    (h : (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)) (p : G.graph.Walk A B) (hp : p.IsPath) :
    G.pathSign p = 1 := by
  sorry

/-- **Influence between cliques** (p. 287). For two points of different subsets of the structure theorem,
every path that joins them is negative. -/
theorem influence_between [Finite V] {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂) {A B : V}
    (h : (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) (p : G.graph.Walk A B) (hp : p.IsPath) :
    G.pathSign p = -1 := by
  sorry

/-- **Theorem** on local balance (p. 289). If a connected s-graph `G` is balanced at `P`, and `Q` is a
point on a cycle passing through `P`, where `Q` is not an articulation point, then `G` is also balanced
at `Q`. -/
theorem theorem_local_balance [Finite V] {G : SGraph V} (hG : G.graph.Connected) {P Q : V}
    (hP : G.BalancedAt P) (hPQ : ∃ C ∈ G.cyclesAt P, PassesThrough id C Q)
    (hQ : ¬IsArticulationPoint G.graph Q) : G.BalancedAt Q := by
  sorry

/-- **Fig. 11** (p. 289). The graph is connected, D is its only articulation point, the s-graph is
locally balanced at the points A, B, C and not at D, E, F, and a cycle through A passes through B and
through D. -/
theorem fig11_spec : fig11.graph.Connected ∧
    (∀ Q, IsArticulationPoint fig11.graph Q ↔ Q = .D) ∧
    (∀ Q, fig11.BalancedAt Q ↔ Q = .A ∨ Q = .B ∨ Q = .C) ∧
    ∃ C ∈ fig11.cyclesAt .A, PassesThrough id C .B ∧ PassesThrough id C .D := by
  sorry

/-- **The degree of balance** (p. 288) lies between 0 and 1. -/
theorem degree_mem_Icc [Finite V] (G : SGraph V) : G.degree ∈ Set.Icc 0 1 := by
  sorry

/-- **The degree of balance** (p. 288) is 1 if and only if the s-graph is balanced, for an s-graph with at
least one cycle. -/
theorem degree_eq_one_iff [Finite V] {G : SGraph V} (hne : G.cycles.Nonempty) :
    G.degree = 1 ↔ G.Balanced := by
  sorry

/-- **The complete graph of 3 points** (p. 288) has one cycle, and if an s-graph on it is not balanced,
then its degree of balance is 0. -/
theorem degree_complete_three [Fintype V] (hV : Fintype.card V = 3) {G : SGraph V}
    (hG : G.graph = ⊤) : G.cycles.ncard = 1 ∧ (¬G.Balanced → G.degree = 0) := by
  sorry

/-- **Fig. 9** (p. 288). If the lines of `G` are as in Fig. 9 and `G` is not balanced, then
`b(G) = 1/3`. -/
theorem fig9_degree {G : SGraph Point4} (hG : G.graph = fig9) (h : ¬G.Balanced) :
    G.degree = 1 / 3 := by
  sorry

/-- **Fig. 9** (p. 288). The graph can acquire degrees of balance of only 1/3 and 1, regardless of the
assignment of positive and negative signs to its five lines. -/
theorem fig9_values : {b : ℚ | ∃ G : SGraph Point4, G.graph = fig9 ∧ G.degree = b} = {1 / 3, 1} := by
  sorry

/-- **Fig. 10** (p. 288). The s-graph is 3-balanced, but it has a negative 4-cycle: it is not 4-balanced,
and not balanced. -/
theorem fig10_spec : fig10.NBalanced 3 ∧
    (∃ C ∈ fig10.cycles, C.card = 4 ∧ cycleSign fig10.sign C = -1) ∧
    ¬fig10.NBalanced 4 ∧ ¬fig10.Balanced := by
  sorry

/-- **Three entities** (p. 284). When each is related to the others, a balanced state exists exactly when
all three relations are positive, or two are negative and one is positive, as in Heider's definition. -/
theorem heider_three_entities [Fintype V] (hV : Fintype.card V = 3) (G : SGraph V)
    (hG : G.graph = ⊤) :
    G.Balanced ↔ (G.pos.edgeSet.ncard = 3 ∧ G.neg.edgeSet.ncard = 0) ∨
      (G.neg.edgeSet.ncard = 2 ∧ G.pos.edgeSet.ncard = 1) := by
  sorry

/-- **Two entities** with relations of `τ` types (p. 285). A balanced state exists exactly when all
relations between them have the same sign, as in Heider's definition. -/
theorem heider_two_entities {τ : ℕ} [Fintype V] (hV : Fintype.card V = 2) (G : TypedSGraph τ V) :
    G.Balanced ↔ ∀ l ∈ G.lines, ∀ l' ∈ G.lines, G.sign l = G.sign l' := by
  sorry

/-- **The P-O-X units** of Fig. 6 (p. 285) have three semicycles: PO, OP; PO, OX, XP; and OP, OX, XP. -/
theorem pox_semicycles {G : SDigraph POX} (hG : G.lines = poxLines) :
    G.semicycles = {{(.P, .O), (.O, .P)}, {(.P, .O), (.O, .X), (.P, .X)},
      {(.O, .P), (.O, .X), (.P, .X)}} := by
  sorry

/-- **The P-O-X units** of Fig. 6 (p. 285). When P and O like each other, the unit is balanced exactly when
both like X or both dislike X. When they dislike each other, it is balanced exactly when one likes X and
the other dislikes X. -/
theorem pox_balanced {G : SDigraph POX} (hG : G.lines = poxLines) :
    ((.P, .O) ∈ G.pos → (.O, .P) ∈ G.pos → (G.Balanced ↔
      ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.pos) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.neg))) ∧
    ((.P, .O) ∈ G.neg → (.O, .P) ∈ G.neg → (G.Balanced ↔
      ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.neg) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.pos))) := by
  sorry

/-- **Unsymmetric relations** (pp. 285, 290). Whenever the lines PO and OP are of different signs, the
s-digraph containing them is not balanced. -/
theorem not_balanced_of_unsymmetric [Finite V] {G : SDigraph V} {P O : V} (hPO : (P, O) ∈ G.pos)
    (hOP : (O, P) ∈ G.neg) : ¬G.Balanced := by
  sorry

end Cartwright1956Challenge
