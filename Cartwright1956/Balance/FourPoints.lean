module

public import Cartwright1956.Balance.SmallCycles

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

set_option synthInstance.maxSize 512 in
/-- **Fig. 5** (`p284:fig5-cycles`). In each of these s-graphs, which have six lines, there are seven
cycles. -/
theorem fig5_cycles : sevenCycles.card = 7 ∧
    ∀ G ∈ ({fig5a, fig5b, fig5c, fig5d} : Set (SGraph Point4)),
      G.graph.edgeSet.ncard = 6 ∧ G.cycles = sevenCycles := by
  have h : ∀ G ∈ ({fig5a, fig5b, fig5c, fig5d} : Set (SGraph Point4)), G.graph = ⊤ := by
    rintro G (rfl | rfl | rfl | rfl)
    · simp [fig5a, SGraph.graph]
    · simp only [fig5b, SGraph.graph]; ext a b; revert a b; decide
    · simp only [fig5c, SGraph.graph]; ext a b; revert a b; decide
    · simp [fig5d, SGraph.graph]
  refine ⟨by decide, fun G hG ↦ ?_⟩
  rw [SGraph.cycles, h G hG]
  refine ⟨by rw [ncard_edgeSet_eq]; decide, Set.Subset.antisymm (fun C hC ↦ ?_) fun C hC ↦ ?_⟩
  · exact graph_induction_four (P := (· ∈ sevenCycles)) hC hC.2.card_mem_Icc.2 (by decide) (by decide)
  · simp only [sevenCycles, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact triangle_mem_cyclesOf Point4.A Point4.B Point4.C (by decide)
    · exact triangle_mem_cyclesOf Point4.A Point4.B Point4.D (by decide)
    · exact triangle_mem_cyclesOf Point4.B Point4.C Point4.D (by decide)
    · exact triangle_mem_cyclesOf Point4.A Point4.C Point4.D (by decide)
    · exact square_mem_cyclesOf Point4.A Point4.B Point4.C Point4.D (by decide)
    · exact square_mem_cyclesOf Point4.A Point4.B Point4.D Point4.C (by decide)
    · exact square_mem_cyclesOf Point4.B Point4.C Point4.A Point4.D (by decide)

/-- **Fig. 5** (`p284:fig5`). In the s-graphs a and b all seven cycles are positive, and these s-graphs
are balanced. In c and d the cycle AB, BC, CA is negative, as are three others, and these s-graphs are
not balanced. -/
theorem fig5_balanced : fig5a.Balanced ∧ fig5b.Balanced ∧
    ∀ G ∈ ({fig5c, fig5d} : Set (SGraph Point4)),
      cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1 ∧
        {C ∈ G.cycles | cycleSign G.sign C = -1}.ncard = 4 ∧ ¬G.Balanced := by
  have h {G : SGraph Point4} (hG : G ∈ ({fig5a, fig5b, fig5c, fig5d} : Set (SGraph Point4))) :
      G.cycles = sevenCycles := (fig5_cycles.2 G hG).2
  have hnot {G : SGraph Point4} (hG : G ∈ ({fig5a, fig5b, fig5c, fig5d} : Set (SGraph Point4)))
      (hs : cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1) : ¬G.Balanced := fun hb ↦ by
    have := hb _ (show {s(.A, .B), s(.B, .C), s(.C, .A)} ∈ G.cycles by
      rw [h hG, Finset.mem_coe]; decide)
    rw [hs] at this
    exact absurd this (by decide)
  refine ⟨?_, ?_, ?_⟩
  · rw [SGraph.Balanced, AllPositive, h (by simp)]
    simp only [SGraph.sign_eq, fig5a, Finset.mem_coe]
    decide +kernel
  · rw [SGraph.Balanced, AllPositive, h (by simp)]
    simp only [SGraph.sign_eq, fig5b, Finset.mem_coe]
    decide +kernel
  · rintro G (rfl | rfl)
    · have hs : cycleSign fig5c.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1 := by
        simp only [SGraph.sign_eq, fig5c]; decide +kernel
      refine ⟨hs, ?_, hnot (by simp) hs⟩
      rw [h (by simp), ncard_sep_coe]
      simp only [SGraph.sign_eq, fig5c]
      decide +kernel
    · have hs : cycleSign fig5d.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1 := by
        simp only [SGraph.sign_eq, fig5d]; decide +kernel
      refine ⟨hs, ?_, hnot (by simp) hs⟩
      rw [h (by simp), ncard_sep_coe]
      simp only [SGraph.sign_eq, fig5d]
      decide +kernel

end Cartwright1956
