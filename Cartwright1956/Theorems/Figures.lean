module

public import Cartwright1956.Theorems.Structure

/-! # Figures 7 and 8 (pp. 286-287) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The points of Figs. 7 and 8 a. -/
inductive Point8 | A | B | C | D | E | F | G | H
  deriving DecidableEq, Fintype

/-- The s-graph of Fig. 7. -/
def fig7 : SGraph Point8 where
  pos := fromEdgeSet {s(.A, .B), s(.B, .C), s(.C, .D), s(.A, .D), s(.H, .G), s(.G, .F), s(.F, .E)}
  neg := fromEdgeSet {s(.A, .H), s(.A, .G), s(.B, .F), s(.D, .H), s(.D, .F), s(.D, .E)}
  disjoint := by simp [Set.disjoint_left]

/-- **Fig. 7** (`p286:fig7`). The s-graph has eight points and thirteen lines, and A, B, C, D and
E, F, G, H are two subsets that satisfy the conditions of the structure theorem. Hence it is
balanced. -/
theorem fig7_balanced : Fintype.card Point8 = 8 ∧ fig7.graph.edgeSet.ncard = 13 ∧
    fig7.IsSeparation {.A, .B, .C, .D} {.E, .F, .G, .H} ∧ fig7.Balanced := by
  sorry

/-- **Fig. 7** (`p286:fig7-paths`). All paths between A and E are negative, and all paths joining A and C
are positive. A's influence upon G is negative, whatever the path. -/
theorem fig7_paths : (∀ p : fig7.graph.Walk .A .E, p.IsPath → fig7.pathSign p = -1) ∧
    (∀ p : fig7.graph.Walk .A .C, p.IsPath → fig7.pathSign p = 1) ∧
    ∀ p : fig7.graph.Walk .A .G, p.IsPath → fig7.pathSign p = -1 := by
  sorry

/-- **Fig. 7** (`p287:fig7-influence`). A's influence upon H is negative, H's influence upon G is positive,
and A's indirect influence upon G, through H, is negative. -/
theorem fig7_influence : fig7.neg.Adj .A .H ∧ fig7.pos.Adj .H .G ∧
    ∃ p : fig7.graph.Walk .A .G, p.IsPath ∧ p.support = [.A, .H, .G] ∧ fig7.pathSign p = -1 := by
  sorry

/-- The s-graph of Fig. 8 a. -/
def fig8a : SGraph Point8 where
  pos := fromEdgeSet {s(.A, .H), s(.B, .C), s(.D, .E), s(.F, .G)}
  neg := fromEdgeSet {s(.A, .B), s(.C, .D), s(.E, .F), s(.G, .H)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- **Fig. 8** (`p286:fig8a`). The first s-graph of Fig. 8 is balanced, with the subsets A, D, E, H and
B, C, F, G, though neither of them is a connected subgraph. -/
theorem fig8a_balanced : fig8a.IsSeparation {.A, .D, .E, .H} {.B, .C, .F, .G} ∧ fig8a.Balanced ∧
    ¬(fig8a.graph.induce {.A, .D, .E, .H}).Connected ∧
    ¬(fig8a.graph.induce {.B, .C, .F, .G}).Connected := by
  sorry

/-- The points of Fig. 8 b: `A₁, …, A₅` and `B₁, …, B₅`, with indices from 0. -/
inductive Ladder | A (i : Fin 5) | B (i : Fin 5)
  deriving DecidableEq, Fintype

/-- The s-graph of Fig. 8 b: the lines `Aᵢ Bᵢ` are positive, the lines `Aᵢ Aᵢ₊₁` and `Bᵢ Bᵢ₊₁`
negative. -/
def fig8b : SGraph Ladder where
  pos := fromEdgeSet (Set.range fun i : Fin 5 ↦ s(.A i, .B i))
  neg := fromEdgeSet ((Set.range fun i : Fin 4 ↦ s(.A i.castSucc, .A i.succ)) ∪
    Set.range fun i : Fin 4 ↦ s(.B i.castSucc, .B i.succ))
  disjoint := by
    rw [fromEdgeSet_disjoint, edgeSet_fromEdgeSet, Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨⟨j, hj⟩ | ⟨j, hj⟩, -⟩ <;> simp at hj

/-- **Fig. 8** (`p286:fig8b`). The second s-graph of Fig. 8 is balanced, with the subsets
`A₁, B₁, A₃, B₃, A₅, B₅` and `A₂, B₂, A₄, B₄`, though neither of them is a connected subgraph. -/
theorem fig8b_balanced :
    fig8b.IsSeparation {.A 0, .B 0, .A 2, .B 2, .A 4, .B 4} {.A 1, .B 1, .A 3, .B 3} ∧
    fig8b.Balanced ∧
    ¬(fig8b.graph.induce {.A 0, .B 0, .A 2, .B 2, .A 4, .B 4}).Connected ∧
    ¬(fig8b.graph.induce {.A 1, .B 1, .A 3, .B 3}).Connected := by
  sorry

end Cartwright1956
