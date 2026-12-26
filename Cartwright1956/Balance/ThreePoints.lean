module

public import Cartwright1956.Balance.Signs

/-! # Three entities: Figure 4 and Heider's definition (pp. 283-284) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The points of Fig. 4. -/
inductive Point3 | A | B | C
  deriving DecidableEq, Fintype

/-- The s-graph of Fig. 4 a: three positive lines. -/
def fig4a : SGraph Point3 where
  pos := ⊤
  neg := ⊥
  disjoint := disjoint_bot_right

/-- The s-graph of Fig. 4 b: AB is positive, BC and CA are negative. -/
def fig4b : SGraph Point3 where
  pos := fromEdgeSet {s(.A, .B)}
  neg := fromEdgeSet {s(.B, .C), s(.C, .A)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The s-graph of Fig. 4 c: AB and BC are positive, CA is negative. -/
def fig4c : SGraph Point3 where
  pos := fromEdgeSet {s(.A, .B), s(.B, .C)}
  neg := fromEdgeSet {s(.C, .A)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The s-graph of Fig. 4 d: three negative lines. -/
def fig4d : SGraph Point3 where
  pos := ⊥
  neg := ⊤
  disjoint := disjoint_bot_left

/-- **Fig. 4** (`p283:fig4-cycle`). Each of these s-graphs contains one cycle: AB, BC, CA. -/
theorem fig4_cycles : ∀ G ∈ ({fig4a, fig4b, fig4c, fig4d} : Set (SGraph Point3)),
    G.cycles = {{s(.A, .B), s(.B, .C), s(.C, .A)}} := by
  sorry

/-- **Fig. 4** (`p283:fig4`). The cycle AB, BC, CA is positive in the s-graphs a and b, which are
balanced, and negative in c and d, which are not. -/
theorem fig4_balanced : fig4a.Balanced ∧ fig4b.Balanced ∧ ¬fig4c.Balanced ∧ ¬fig4d.Balanced := by
  sorry

/-- **P. 284** (`p284:heider3`). When there are three entities, each related to the others, a balanced
state exists exactly when all three relations are positive, or two are negative and one is positive:
the definition of balance agrees with Heider's. -/
theorem heider_three_entities {V : Type*} [Fintype V] (hV : Fintype.card V = 3) (G : SGraph V)
    (hG : G.graph = ⊤) :
    G.Balanced ↔ (G.pos.edgeSet.ncard = 3 ∧ G.neg.edgeSet.ncard = 0) ∨
      (G.neg.edgeSet.ncard = 2 ∧ G.pos.edgeSet.ncard = 1) := by
  sorry

end Cartwright1956
