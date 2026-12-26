module

public import Cartwright1956.Balance.Types
public import Mathlib.Data.Fin.VecNotation

/-! # Jordan's 64 situations (p. 291)

Jordan (1953) presented 64 hypothetical situations with three entities, P, O and X. Each pair of
entities has one relation: L ("like"), its opposite ~L ("dislike"), U ("has some sort of bond or
relationship with") or ~U ("has no sort of bond or relationship with"). He took ~U as a negative
relation. The paper represents it as the absence of a line. -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The four relations that Jordan's situations specify. -/
inductive JordanRelation | L | notL | U | notU
  deriving DecidableEq, Fintype

/-- A situation gives the relations between P and O, between O and X, and between P and X. -/
abbrev Situation : Type := JordanRelation × JordanRelation × JordanRelation

namespace Situation

/-- The pairs of entities that have the relation `r` in the situation. -/
def pairs (S : Situation) (r : JordanRelation) : Set (Sym2 POX) :=
  {e | (S.1 = r ∧ e = s(.P, .O)) ∨ (S.2.1 = r ∧ e = s(.O, .X)) ∨ (S.2.2 = r ∧ e = s(.P, .X))}

theorem disjoint_pairs (S : Situation) {r r' : JordanRelation} (h : r ≠ r') :
    Disjoint (fromEdgeSet (S.pairs r)) (fromEdgeSet (S.pairs r')) := by
  sorry

/-- The situation as an s-graph of type 2, with the lines of type L and those of type U, where ~L and ~U
are negative lines: Jordan's reading. -/
def jordanGraph (S : Situation) : TypedSGraph 2 POX :=
  ![⟨fromEdgeSet (S.pairs .L), fromEdgeSet (S.pairs .notL), S.disjoint_pairs (by decide)⟩,
    ⟨fromEdgeSet (S.pairs .U), fromEdgeSet (S.pairs .notU), S.disjoint_pairs (by decide)⟩]

/-- The situation as an s-graph of type 2 where ~L is a negative line and ~U is the absence of a line:
the paper's reading. -/
def revisedGraph (S : Situation) : TypedSGraph 2 POX :=
  ![⟨fromEdgeSet (S.pairs .L), fromEdgeSet (S.pairs .notL), S.disjoint_pairs (by decide)⟩,
    ⟨fromEdgeSet (S.pairs .U), ⊥, disjoint_bot_right⟩]

/-- The situation contains a ~U relation. -/
def HasNotU (S : Situation) : Prop := S.1 = .notU ∨ S.2.1 = .notU ∨ S.2.2 = .notU

end Situation

/-- **P. 291** (`p291:no-line`). All of Jordan's situations containing ~U relations are vacuously balanced
by the paper's definition, since there are no cycles. -/
theorem revisedGraph_cycles_eq_empty {S : Situation} (h : S.HasNotU) :
    S.revisedGraph.cycles = ∅ ∧ S.revisedGraph.Balanced := by
  sorry

/-- **P. 291** (`p291:remain`). The situations with no ~U relation remain balanced, or remain imbalanced,
and have a cycle. -/
theorem revisedGraph_balanced_iff {S : Situation} (h : ¬S.HasNotU) :
    S.revisedGraph.cycles.Nonempty ∧ (S.revisedGraph.Balanced ↔ S.jordanGraph.Balanced) := by
  sorry

/-- **P. 291** (`p291:counts`). Of the 64 situations, half are "balanced" and half "imbalanced" by Jordan's
definition. Of the 32 "balanced" ones 14 have no ~U relation and 18 have at least one; of the 32
"imbalanced" ones 13 have none and 19 at least one. -/
theorem jordan_counts : Fintype.card Situation = 64 ∧
    {S : Situation | S.jordanGraph.Balanced}.ncard = 32 ∧
    {S : Situation | ¬S.jordanGraph.Balanced}.ncard = 32 ∧
    {S : Situation | S.jordanGraph.Balanced ∧ ¬S.HasNotU}.ncard = 14 ∧
    {S : Situation | S.jordanGraph.Balanced ∧ S.HasNotU}.ncard = 18 ∧
    {S : Situation | ¬S.jordanGraph.Balanced ∧ S.HasNotU}.ncard = 19 ∧
    {S : Situation | ¬S.jordanGraph.Balanced ∧ ¬S.HasNotU}.ncard = 13 := by
  sorry

end Cartwright1956
