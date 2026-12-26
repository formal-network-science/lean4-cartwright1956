module

public import Cartwright1956.Balance.Signs
public import Mathlib.Probability.UniformOn

/-! # The degree of balance (p. 288) -/

@[expose] public section

namespace Cartwright1956

open MeasureTheory ProbabilityTheory

variable {V L : Type*}

/-- The number of positive cycles of a finite collection ranges from zero to the number of cycles. -/
theorem ncard_positive_le (σ : L → ℤˣ) {S : Set (Finset L)} (hS : S.Finite) :
    {C ∈ S | cycleSign σ C = 1}.ncard ≤ S.ncard := by
  sorry

/-- The ratio of positive cycles is between 0 and 1. -/
theorem positiveRatio_mem_Icc (σ : L → ℤˣ) {S : Set (Finset L)} (hS : S.Finite) :
    positiveRatio σ S ∈ Set.Icc 0 1 := by
  sorry

/-- The ratio of positive cycles is 1 exactly when all are positive, for a finite collection with at
least one cycle. -/
theorem positiveRatio_eq_one_iff (σ : L → ℤˣ) {S : Set (Finset L)} (hS : S.Finite)
    (hne : S.Nonempty) : positiveRatio σ S = 1 ↔ AllPositive σ S := by
  sorry

/-- **P. 288** (`p288:degree-range`). The number `c₊(G)` ranges from zero to `c(G)`, and `b(G)` lies
between 0 and 1. -/
theorem SGraph.degree_mem_Icc [Finite V] (G : SGraph V) :
    {C ∈ G.cycles | cycleSign G.sign C = 1}.ncard ≤ G.cycles.ncard ∧ G.degree ∈ Set.Icc 0 1 := by
  sorry

/-- **P. 288** (`p288:degree-one`). `b(G) = 1` if and only if `G` is balanced, for an s-graph with at
least one cycle: without cycles, `b(G)` is `0 / 0`. -/
theorem SGraph.degree_eq_one_iff [Finite V] {G : SGraph V} (hne : G.cycles.Nonempty) :
    G.degree = 1 ↔ G.Balanced := by
  sorry

/-- **P. 288** (`p288:probability`). The degree of balance of an s-graph is the probability that a
randomly chosen cycle, uniform among the cycles, is positive. -/
theorem SGraph.degree_eq_probability [Finite V] [MeasurableSpace (Finset (Sym2 V))]
    [MeasurableSingletonClass (Finset (Sym2 V))] {G : SGraph V} (hne : G.cycles.Nonempty) :
    IsProbabilityMeasure (uniformOn G.cycles) ∧
      (uniformOn G.cycles).real {C | cycleSign G.sign C = 1} = G.degree := by
  sorry

/-- The **degree of balance of an s-digraph** (p. 288): the ratio of the number of positive semicycles
to the total number of semicycles. -/
noncomputable def SDigraph.degree (G : SDigraph V) : ℚ := positiveRatio G.sign G.semicycles

/-- **P. 288** (`p288:degree-digraph`). The degree of balance of an s-digraph lies between 0 and 1, and is
1 if and only if the s-digraph is balanced, when it has a semicycle. -/
theorem SDigraph.degree_spec [Finite V] (G : SDigraph V) : G.degree ∈ Set.Icc 0 1 ∧
    (G.semicycles.Nonempty → (G.degree = 1 ↔ G.Balanced)) := by
  sorry

end Cartwright1956
