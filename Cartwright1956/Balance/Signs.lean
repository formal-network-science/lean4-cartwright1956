module

public import Cartwright1956.Defs

/-! # The signs of cycles (pp. 283-284) -/

@[expose] public section

namespace Cartwright1956

variable {V L : Type*}

/-- **P. 284** (`p284:even`). A cycle is positive if it contains an even number of negative lines, and
negative otherwise. -/
theorem cycleSign_eq [DecidableEq L] (σ : L → ℤˣ) (C : Finset L) :
    cycleSign σ C = if Even {l ∈ C | σ l = -1}.card then 1 else -1 := by
  sorry

/-- **P. 284** (`p284:positive-lines`). A cycle containing only positive lines is positive. -/
theorem cycleSign_eq_one_of_forall {σ : L → ℤˣ} {C : Finset L} (h : ∀ l ∈ C, σ l = 1) :
    cycleSign σ C = 1 := by
  sorry

/-- **Footnote 8** (`p284:vacuous`). An s-graph with no cycles is balanced, "vacuously". -/
theorem SGraph.balanced_of_cycles_eq_empty {G : SGraph V} (h : G.cycles = ∅) : G.Balanced := by
  sorry

end Cartwright1956
