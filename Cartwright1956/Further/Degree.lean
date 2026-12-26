module

public import Cartwright1956.Balance.Signs
public import Mathlib.Probability.UniformOn

/-! # The degree of balance (p. 288) -/

@[expose] public section

namespace Cartwright1956

open MeasureTheory ProbabilityTheory

variable {V L : Type*}

/-- A finite s-graph has finitely many cycles. -/
theorem SGraph.finite_cycles [Finite V] (G : SGraph V) : G.cycles.Finite := by
  classical
  have := Fintype.ofFinite V
  exact Set.toFinite _

/-- A finite s-digraph has finitely many semicycles. -/
theorem SDigraph.finite_semicycles [Finite V] (G : SDigraph V) : G.semicycles.Finite := by
  classical
  have := Fintype.ofFinite V
  exact Set.toFinite _

/-- The number of positive cycles of a finite collection ranges from zero to the number of cycles. -/
theorem ncard_positive_le (σ : L → ℤˣ) {S : Set (Finset L)} (hS : S.Finite) :
    {C ∈ S | cycleSign σ C = 1}.ncard ≤ S.ncard := Set.ncard_le_ncard (Set.sep_subset _ _) hS

/-- The ratio of positive cycles is between 0 and 1. -/
theorem positiveRatio_mem_Icc (σ : L → ℤˣ) {S : Set (Finset L)} (hS : S.Finite) :
    positiveRatio σ S ∈ Set.Icc 0 1 :=
  ⟨by unfold positiveRatio; positivity,
    div_le_one_of_le₀ (by exact_mod_cast ncard_positive_le σ hS) (by positivity)⟩

/-- The ratio of positive cycles is 1 exactly when all are positive, for a finite collection with at
least one cycle. -/
theorem positiveRatio_eq_one_iff (σ : L → ℤˣ) {S : Set (Finset L)} (hS : S.Finite)
    (hne : S.Nonempty) : positiveRatio σ S = 1 ↔ AllPositive σ S := by
  have h0 : (S.ncard : ℚ) ≠ 0 := by exact_mod_cast (Set.ncard_pos hS).2 hne |>.ne'
  rw [positiveRatio, div_eq_one_iff_eq h0, Nat.cast_inj]
  constructor
  · intro h C hC
    rw [← Set.eq_of_subset_of_ncard_le (Set.sep_subset _ _) h.ge hS] at hC
    exact hC.2
  · intro h
    congr 1
    exact Set.sep_eq_self_iff_mem_true.2 h

/-- **P. 288** (`p288:degree-range`). The number `c₊(G)` ranges from zero to `c(G)`, and `b(G)` lies
between 0 and 1. -/
theorem SGraph.degree_mem_Icc [Finite V] (G : SGraph V) :
    {C ∈ G.cycles | cycleSign G.sign C = 1}.ncard ≤ G.cycles.ncard ∧ G.degree ∈ Set.Icc 0 1 :=
  ⟨ncard_positive_le _ G.finite_cycles, positiveRatio_mem_Icc _ G.finite_cycles⟩

/-- **P. 288** (`p288:degree-one`). `b(G) = 1` if and only if `G` is balanced, for an s-graph with at
least one cycle: without cycles, `b(G)` is `0 / 0`. -/
theorem SGraph.degree_eq_one_iff [Finite V] {G : SGraph V} (hne : G.cycles.Nonempty) :
    G.degree = 1 ↔ G.Balanced := positiveRatio_eq_one_iff _ G.finite_cycles hne

/-- **P. 288** (`p288:probability`). The degree of balance of an s-graph with at least one cycle is the
probability that a randomly chosen cycle, uniform among the cycles, is positive. -/
theorem SGraph.degree_eq_probability [Finite V] [MeasurableSpace (Finset (Sym2 V))]
    [MeasurableSingletonClass (Finset (Sym2 V))] {G : SGraph V} (hne : G.cycles.Nonempty) :
    IsProbabilityMeasure (uniformOn G.cycles) ∧
      (uniformOn G.cycles).real {C | cycleSign G.sign C = 1} = G.degree := by
  classical
  have hfin := G.finite_cycles
  refine ⟨isProbabilityMeasure_uniformOn hfin hne, ?_⟩
  have h : uniformOn G.cycles {C | cycleSign G.sign C = 1} =
      ({C ∈ hfin.toFinset | cycleSign G.sign C = 1}.card : ENNReal) / hfin.toFinset.card := by
    rw [← uniformOn_inter_self hfin]
    have := uniformOn_apply_finset (s := hfin.toFinset)
      (t := {C ∈ hfin.toFinset | cycleSign G.sign C = 1})
    rw [Finset.inter_eq_right.2 (Finset.filter_subset _ _), hfin.coe_toFinset] at this
    rw [← this]
    congr 1
    ext C
    simp
  have hsep : {C ∈ G.cycles | cycleSign G.sign C = 1} =
      ↑({C ∈ hfin.toFinset | cycleSign G.sign C = 1}) := by ext C; simp
  rw [measureReal_def, h, ENNReal.toReal_div, SGraph.degree, positiveRatio, hsep,
    Set.ncard_coe_finset, Set.ncard_eq_toFinset_card _ hfin]
  push_cast
  rfl

/-- The **degree of balance of an s-digraph** (p. 288): the ratio of the number of positive semicycles
to the total number of semicycles. -/
noncomputable def SDigraph.degree (G : SDigraph V) : ℚ := positiveRatio G.sign G.semicycles

/-- **P. 288** (`p288:degree-digraph`). The degree of balance of an s-digraph lies between 0 and 1, and is
1 if and only if the s-digraph is balanced, when it has a semicycle. The paper defines this degree, and
states these properties for s-graphs only. -/
theorem SDigraph.degree_spec [Finite V] (G : SDigraph V) : G.degree ∈ Set.Icc 0 1 ∧
    (G.semicycles.Nonempty → (G.degree = 1 ↔ G.Balanced)) :=
  ⟨positiveRatio_mem_Icc _ G.finite_semicycles, positiveRatio_eq_one_iff _ G.finite_semicycles⟩

end Cartwright1956
