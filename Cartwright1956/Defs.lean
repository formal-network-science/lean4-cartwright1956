module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Tactic.DeriveFintype

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Cartwright1956/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection. -/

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
