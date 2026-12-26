module

public import Cartwright1956.Balance.Signs

/-! # Figure 5: four entities (p. 284) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The s-graph of Fig. 5 a: all lines are positive. -/
def fig5a : SGraph Point4 where
  pos := ⊤
  neg := ⊥
  disjoint := disjoint_bot_right

/-- The s-graph of Fig. 5 b: the lines of C are negative. -/
def fig5b : SGraph Point4 where
  pos := fromEdgeSet {s(.A, .B), s(.A, .D), s(.B, .D)}
  neg := fromEdgeSet {s(.A, .C), s(.B, .C), s(.C, .D)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The s-graph of Fig. 5 c: AC and BD are negative. -/
def fig5c : SGraph Point4 where
  pos := fromEdgeSet {s(.A, .B), s(.B, .C), s(.C, .D), s(.A, .D)}
  neg := fromEdgeSet {s(.A, .C), s(.B, .D)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The s-graph of Fig. 5 d: all lines are negative. -/
def fig5d : SGraph Point4 where
  pos := ⊥
  neg := ⊤
  disjoint := disjoint_bot_left

/-- The seven cycles that p. 284 lists for the s-graphs of Fig. 5. -/
def sevenCycles : Finset (Finset (Sym2 Point4)) :=
  {{s(.A, .B), s(.B, .C), s(.C, .A)}, {s(.A, .B), s(.B, .D), s(.D, .A)},
    {s(.B, .C), s(.C, .D), s(.D, .B)}, {s(.A, .C), s(.C, .D), s(.D, .A)},
    {s(.A, .B), s(.B, .C), s(.C, .D), s(.D, .A)}, {s(.A, .B), s(.B, .D), s(.D, .C), s(.C, .A)},
    {s(.B, .C), s(.C, .A), s(.A, .D), s(.D, .B)}}

/-- **Fig. 5** (`p284:fig5-cycles`). In each of these s-graphs, which have six lines, there are seven
cycles. -/
theorem fig5_cycles : sevenCycles.card = 7 ∧
    ∀ G ∈ ({fig5a, fig5b, fig5c, fig5d} : Set (SGraph Point4)),
      G.graph.edgeSet.ncard = 6 ∧ G.cycles = sevenCycles := by
  sorry

/-- **Fig. 5** (`p284:fig5`). In the s-graphs a and b all seven cycles are positive, and these s-graphs
are balanced. In c and d the cycle AB, BC, CA is negative, as are three others, and these s-graphs are
not balanced. -/
theorem fig5_balanced : fig5a.Balanced ∧ fig5b.Balanced ∧
    ∀ G ∈ ({fig5c, fig5d} : Set (SGraph Point4)),
      cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1 ∧
        {C ∈ G.cycles | cycleSign G.sign C = -1}.ncard = 4 ∧ ¬G.Balanced := by
  sorry

end Cartwright1956
