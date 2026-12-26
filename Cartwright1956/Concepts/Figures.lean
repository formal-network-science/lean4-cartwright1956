module

public import Cartwright1956.Concepts.Semicycles

/-! # Figures 1, 2 and 3 (pp. 281-283) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The graph of Fig. 1 (p. 282). -/
def fig1 : SimpleGraph Point4 := fromEdgeSet {s(.A, .B), s(.A, .D), s(.B, .D), s(.C, .D)}

/-- **Fig. 1** (`p281:fig1`). The graph has four points and four lines. D is in the relation with all
other persons, while C is in the relation only with D. -/
theorem fig1_spec : Fintype.card Point4 = 4 ∧ fig1.edgeSet.ncard = 4 ∧
    (∀ Q, fig1.Adj .D Q ↔ Q ≠ .D) ∧ ∀ Q, fig1.Adj .C Q ↔ Q = .D := by
  sorry

/-- The directed lines of Fig. 2 (p. 282). -/
def fig2 : Set (Point4 × Point4) := {(.A, .B), (.A, .D), (.D, .A), (.D, .B), (.C, .D)}

/-- **Fig. 2** (`p282:fig2`). There are three semicycles in the digraph of Fig. 2, which has five
directed lines. -/
theorem fig2_semicycles : fig2.ncard = 5 ∧ cyclesOf dirEnds fig2 =
    {{(.A, .D), (.D, .A)}, {(.A, .D), (.D, .B), (.A, .B)}, {(.D, .A), (.D, .B), (.A, .B)}} := by
  sorry

/-- **Fig. 2** (`p282:fig2-cycles`). The last two of these semicycles are not cycles; the first is. -/
theorem fig2_dicycles : dicyclesOf fig2 = {{(.A, .D), (.D, .A)}} := by
  sorry

/-- The s-graph of Fig. 3 (p. 283). -/
def fig3 : SGraph Point4 where
  pos := fromEdgeSet {s(.A, .B), s(.C, .D), s(.A, .D)}
  neg := fromEdgeSet {s(.B, .C), s(.A, .C)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- **Fig. 3** (`p283:fig3`). The s-graph has five lines. A and B like each other, A and C dislike each
other, and B and D have a relationship of indifference: no line joins them. -/
theorem fig3_spec : fig3.graph.edgeSet.ncard = 5 ∧ fig3.pos.Adj .A .B ∧ fig3.neg.Adj .A .C ∧
    ¬fig3.graph.Adj .B .D := by
  sorry

end Cartwright1956
