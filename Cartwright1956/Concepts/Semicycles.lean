module

public import Cartwright1956.Defs

/-! # Cycles and semicycles of a digraph (p. 283) -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- The **cycles of a digraph** with the set of lines `lines` (p. 283): the directed lines AB, BC, …, DE
and EA, where the points A, B, C, …, D, E are distinct. -/
def dicyclesOf (lines : Set (V × V)) : Set (Finset (V × V)) :=
  {C | ↑C ⊆ lines ∧ ∃ (n : ℕ) (v : Fin (n + 2) → V), Function.Injective v ∧
    (C : Set (V × V)) = Set.range fun i ↦ (v i, v (i + 1))}

/-- **P. 283** (`p283:cycle-semicycle`). Every cycle is a semicycle. -/
theorem dicyclesOf_subset (lines : Set (V × V)) : dicyclesOf lines ⊆ cyclesOf dirEnds lines := by
  sorry

/-- **P. 283** (`p283:semicycle-two`). A semicycle of length 2 is necessarily a cycle. -/
theorem mem_dicyclesOf_of_card_two {lines : Set (V × V)} {C : Finset (V × V)}
    (hC : C ∈ cyclesOf dirEnds lines) (h2 : C.card = 2) : C ∈ dicyclesOf lines := by
  sorry

end Cartwright1956
