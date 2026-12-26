module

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
the s-graph is `N`-balanced, when it has a cycle of length at most `N`. -/
theorem SGraph.degreeN_spec [Finite V] (G : SGraph V) (N : ℕ) : G.degreeN N ∈ Set.Icc 0 1 ∧
    ({C ∈ G.cycles | C.card ≤ N}.Nonempty → (G.degreeN N = 1 ↔ G.NBalanced N)) := by
  sorry

/-- **Fig. 10** (`p289:fig10`). The s-graph of Fig. 10 is 3-balanced, since all of its 3-cycles are
positive, but it has a negative 4-cycle: it is not 4-balanced, and not balanced. -/
theorem fig10_spec : fig10.NBalanced 3 ∧
    (∃ C ∈ fig10.cycles, C.card = 4 ∧ cycleSign fig10.sign C = -1) ∧
    ¬fig10.NBalanced 4 ∧ ¬fig10.Balanced := by
  sorry

/-- The ratio of positive cycles in which a cycle of length `n` has the **weight** `w n` (footnote
10). -/
noncomputable def weightedRatio (w : ℕ → ℚ) (σ : L → ℤˣ) (S : Set (Finset L)) : ℚ :=
  (∑ᶠ C ∈ {C ∈ S | cycleSign σ C = 1}, w C.card) / ∑ᶠ C ∈ S, w C.card

/-- **Footnote 10** (`p289:weights`). One way of viewing `N`-balance is to regard the cycles of length at
most `N` as having weight 1, and all longer cycles as of weight 0. -/
theorem weightedRatio_eq_degreeN [Finite V] (G : SGraph V) (N : ℕ) :
    weightedRatio (fun n ↦ if n ≤ N then 1 else 0) G.sign G.cycles = G.degreeN N := by
  sorry

end Cartwright1956
