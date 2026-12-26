module

public import Cartwright1956.Balance.SmallCycles
public import Cartwright1956.Further.Degree

/-! # `N`-balance (pp. 288-289) -/

@[expose] public section

namespace Cartwright1956

variable {V L : Type*}

/-- The **degree of `N`-balance** (p. 289): the ratio of the number of positive cycles of length not
exceeding `N` to the number of these cycles. -/
noncomputable def SGraph.degreeN (G : SGraph V) (N : ℕ) : ℚ :=
  positiveRatio G.sign {C ∈ G.cycles | C.card ≤ N}

/-- **P. 289** (`p289:degree-N`). The degree of `N`-balance lies between 0 and 1, and is 1 if and only if
the s-graph is `N`-balanced, when it has a cycle of length at most `N`. The paper says only that this
degree "is definable and computable for any s-graph". -/
theorem SGraph.degreeN_spec [Finite V] (G : SGraph V) (N : ℕ) : G.degreeN N ∈ Set.Icc 0 1 ∧
    ({C ∈ G.cycles | C.card ≤ N}.Nonempty → (G.degreeN N = 1 ↔ G.NBalanced N)) :=
  have hfin := G.finite_cycles.subset (Set.sep_subset _ fun C ↦ C.card ≤ N)
  ⟨positiveRatio_mem_Icc _ hfin, positiveRatio_eq_one_iff _ hfin⟩

set_option synthInstance.maxSize 1024 in
/-- **Fig. 10** (`p289:fig10`). The s-graph of Fig. 10 is 3-balanced, since all of its 3-cycles are
positive, but it has a negative 4-cycle: it is not 4-balanced, and not balanced. -/
theorem fig10_spec : fig10.NBalanced 3 ∧
    (∃ C ∈ fig10.cycles, C.card = 4 ∧ cycleSign fig10.sign C = -1) ∧
    ¬fig10.NBalanced 4 ∧ ¬fig10.Balanced := by
  have h₄ : ∃ C ∈ fig10.cycles, C.card = 4 ∧ cycleSign fig10.sign C = -1 := by
    refine ⟨{s(.A, .B), s(.B, .D), s(.D, .E), s(.E, .A)}, ?_, by decide, ?_⟩
    · refine square_mem_cyclesOf (G := fig10.graph) Point6.A Point6.B Point6.D Point6.E ?_
      simp only [fig10, SGraph.graph]; decide
    · simp only [SGraph.sign_eq, fig10]; decide
  obtain ⟨C, hC, hcard, hsign⟩ := h₄
  refine ⟨?_, ⟨C, hC, hcard, hsign⟩, fun h ↦ ?_, fun h ↦ ?_⟩
  · rintro C ⟨hC, hcard⟩
    refine graph_induction_three (P := fun C ↦ cycleSign fig10.sign C = 1) hC hcard ?_
    simp only [SGraph.sign_eq, fig10, SGraph.graph]
    decide
  · exact absurd ((h C ⟨hC, hcard.le⟩).symm.trans hsign) (by decide)
  · exact absurd ((h C hC).symm.trans hsign) (by decide)

/-- The ratio of positive cycles in which a cycle of length `n` has the **weight** `w n` (footnote
10). -/
noncomputable def weightedRatio (w : ℕ → ℚ) (σ : L → ℤˣ) (S : Set (Finset L)) : ℚ :=
  (∑ᶠ C ∈ {C ∈ S | cycleSign σ C = 1}, w C.card) / ∑ᶠ C ∈ S, w C.card

/-- **Footnote 10** (`p289:weights`). One way of viewing `N`-balance is to regard the cycles of length at
most `N` as having weight 1, and all longer cycles as of weight 0. The paper prints "cycles of length
`N`" for the first. Its other example, the weight `1 / 2 ^ n` for the length `n`, is also a function
`w`. -/
theorem weightedRatio_eq_degreeN [Finite V] (G : SGraph V) (N : ℕ) :
    weightedRatio (fun n ↦ if n ≤ N then 1 else 0) G.sign G.cycles = G.degreeN N := by
  classical
  have key {S : Set (Finset (Sym2 V))} (hS : S.Finite) :
      ∑ᶠ C ∈ S, (if C.card ≤ N then 1 else 0 : ℚ) = ({C ∈ S | C.card ≤ N}.ncard : ℚ) := by
    rw [finsum_mem_eq_finite_toFinset_sum _ hS, Finset.sum_boole, ← Set.ncard_coe_finset]
    congr 2
    ext C
    simp
  rw [weightedRatio, SGraph.degreeN, positiveRatio, key G.finite_cycles,
    key (G.finite_cycles.subset (Set.sep_subset _ _))]
  congr 3
  ext C
  simp only [Set.mem_ofPred_eq]
  tauto

end Cartwright1956
