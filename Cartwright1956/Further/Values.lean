module

public import Cartwright1956.Balance.ThreePoints
public import Cartwright1956.Balance.FourPoints
public import Cartwright1956.Further.Degree

/-! # The possible values of the degree of balance (p. 288) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- **P. 288** (`p288:k3`). If `G` is the complete graph of 3 points and `G` is not balanced, then the
only possible value is `b(G) = 0`, since there is only one cycle. -/
theorem degree_complete_three {V : Type*} [Fintype V] (hV : Fintype.card V = 3) {G : SGraph V}
    (hG : G.graph = ⊤) : G.cycles.ncard = 1 ∧ (¬G.Balanced → G.degree = 0) := by
  classical
  obtain ⟨A, B, D, hAB, hAD, hBD, huniv⟩ := Finset.card_eq_three.1 (Finset.card_univ.trans hV)
  have hcycles : G.cycles = {{s(A, B), s(B, D), s(D, A)}} := by
    rw [SGraph.cycles, hG]
    exact cyclesOf_top_of_card_three huniv hAB hBD hAD.symm
  refine ⟨by rw [hcycles, Set.ncard_singleton], fun h ↦ ?_⟩
  rw [SGraph.balanced_iff_of_cycles_eq_singleton hcycles] at h
  rw [SGraph.degree, positiveRatio, hcycles]
  have : {C ∈ ({{s(A, B), s(B, D), s(D, A)}} : Set (Finset (Sym2 V))) | cycleSign G.sign C = 1} =
      ∅ := by
    ext C
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨rfl, h'⟩
    exact h h'
  rw [this, Set.ncard_empty, Nat.cast_zero, zero_div]

/-- The three cycles of Fig. 9: AB, BC, CA; AC, CD, DA; and AB, BC, CD, DA. -/
def fig9Cycles : Finset (Finset (Sym2 Point4)) :=
  {{s(.A, .B), s(.B, .C), s(.C, .A)}, {s(.A, .C), s(.C, .D), s(.D, .A)},
    {s(.A, .B), s(.B, .C), s(.C, .D), s(.D, .A)}}

set_option synthInstance.maxSize 1024 in
/-- The graph of Fig. 9 has three cycles. -/
theorem fig9_cycles : cyclesOf id fig9.edgeSet = fig9Cycles := by
  refine Set.Subset.antisymm (fun C hC ↦ ?_) fun C hC ↦ ?_
  · refine graph_induction_four (P := (· ∈ fig9Cycles)) hC hC.2.card_mem_Icc.2 ?_ ?_
    · simp only [fig9]; decide
    · simp only [fig9]; decide
  · simp only [fig9Cycles, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hC
    rcases hC with rfl | rfl | rfl
    · exact triangle_mem_cyclesOf Point4.A Point4.B Point4.C (by simp only [fig9]; decide)
    · exact triangle_mem_cyclesOf Point4.A Point4.C Point4.D (by simp only [fig9]; decide)
    · exact square_mem_cyclesOf Point4.A Point4.B Point4.C Point4.D (by simp only [fig9]; decide)

/-- An s-graph with the lines of Fig. 9 is balanced exactly when its two triangles are positive. The sign of
the cycle AB, BC, CD, DA is the product of their signs. -/
theorem fig9_balanced_iff {G : SGraph Point4} (hG : G.graph = fig9) :
    cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .D), s(.D, .A)} =
        cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} *
          cycleSign G.sign {s(.A, .C), s(.C, .D), s(.D, .A)} ∧
      (G.Balanced ↔ cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = 1 ∧
        cycleSign G.sign {s(.A, .C), s(.C, .D), s(.D, .A)} = 1) := by
  have h₃ : cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .D), s(.D, .A)} =
      cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} *
        cycleSign G.sign {s(.A, .C), s(.C, .D), s(.D, .A)} := by
    simp only [cycleSign]
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide),
      Finset.prod_insert (by decide), Finset.prod_pair (by decide), Finset.prod_insert (by decide),
      Finset.prod_pair (by decide), Sym2.eq_swap (a := Point4.C) (b := Point4.A)]
    calc _ = G.sign s(.A, .B) * (G.sign s(.B, .C) * (G.sign s(.A, .C) * G.sign s(.A, .C) *
          (G.sign s(.C, .D) * G.sign s(.D, .A)))) := by rw [Int.units_mul_self, one_mul]
      _ = _ := by simp only [mul_assoc]
  refine ⟨h₃, ?_⟩
  rw [SGraph.Balanced, AllPositive, SGraph.cycles, hG, fig9_cycles]
  simp only [fig9Cycles, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton,
    forall_eq_or_imp, forall_eq, h₃]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun h ↦ ⟨h.1, h.2, by rw [h.1, h.2, one_mul]⟩⟩

/-- **Fig. 9** (`p288:fig9`). If the lines of `G` are as in Fig. 9, some of which may be negative, and if
`G` is not balanced, then the only possible value is `b(G) = 1/3`. -/
theorem fig9_degree {G : SGraph Point4} (hG : G.graph = fig9) (h : ¬G.Balanced) :
    G.degree = 1 / 3 := by
  have hcycles : G.cycles = fig9Cycles := by rw [SGraph.cycles, hG, fig9_cycles]
  obtain ⟨h₃, hbal⟩ := fig9_balanced_iff hG
  rw [hbal] at h
  have hone : (-1 : ℤˣ) ≠ 1 := by decide
  rw [SGraph.degree, positiveRatio, hcycles, ncard_sep_coe, Set.ncard_coe_finset,
    show fig9Cycles.card = 3 by decide, fig9Cycles]
  simp only [Finset.filter_insert, Finset.filter_singleton, h₃]
  rcases Int.units_eq_one_or (cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)}) with hx | hx <;>
    rcases Int.units_eq_one_or (cycleSign G.sign {s(.A, .C), s(.C, .D), s(.D, .A)}) with hy | hy
  · exact absurd ⟨hx, hy⟩ h
  · simp [hx, hy, hone]
  · simp [hx, hy, hone]
  · simp [hx, hy, hone]

/-- **Fig. 9** (`p288:fig9-values`). The graph of Fig. 9 can acquire degrees of balance of only 1/3 and 1,
regardless of the assignment of positive and negative signs to its five lines. In particular
`b(G) = 50%` does not occur. -/
theorem fig9_values : {b : ℚ | ∃ G : SGraph Point4, G.graph = fig9 ∧ G.degree = b} = {1 / 3, 1} := by
  have hne {G : SGraph Point4} (hG : G.graph = fig9) : G.cycles.Nonempty := by
    rw [SGraph.cycles, hG, fig9_cycles]
    exact ⟨{s(.A, .B), s(.B, .C), s(.C, .A)}, by simp [fig9Cycles]⟩
  refine Set.Subset.antisymm ?_ ?_
  · rintro b ⟨G, hG, rfl⟩
    by_cases h : G.Balanced
    · exact .inr ((SGraph.degree_eq_one_iff (hne hG)).2 h)
    · exact .inl (fig9_degree hG h)
  · rintro b (rfl | rfl)
    · -- One negative line, AB.
      let G : SGraph Point4 :=
        { pos := fromEdgeSet {s(.B, .C), s(.C, .D), s(.D, .A), s(.A, .C)}
          neg := fromEdgeSet {s(.A, .B)}
          disjoint := by rw [SimpleGraph.disjoint_left]; decide }
      have hG : G.graph = fig9 := by
        simp only [G, SGraph.graph, fig9]; ext a b; revert a b; decide
      refine ⟨G, hG, fig9_degree hG fun h ↦ ?_⟩
      have := h {s(.A, .B), s(.B, .C), s(.C, .A)} (by
        rw [SGraph.cycles, hG, fig9_cycles]; simp [fig9Cycles])
      simp only [SGraph.sign_eq, G] at this
      exact absurd this (by decide)
    · let G : SGraph Point4 := ⟨fig9, ⊥, disjoint_bot_right⟩
      have hG : G.graph = fig9 := by simp [G, SGraph.graph]
      refine ⟨G, hG, (SGraph.degree_eq_one_iff (hne hG)).2 fun C _ ↦ ?_⟩
      exact cycleSign_eq_one_of_forall fun e _ ↦ by simp [SGraph.sign, G]

end Cartwright1956
