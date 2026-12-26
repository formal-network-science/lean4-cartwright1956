module

public import Cartwright1956.Balance.SmallCycles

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
  rintro C ⟨hsub, n, v, hv, hC⟩
  exact ⟨hsub, n, v, _, hv, fun i j hij ↦ hv (congrArg Prod.fst hij), fun i ↦ rfl, hC⟩

/-- **P. 283** (`p283:semicycle-two`). A semicycle of length 2 is necessarily a cycle. -/
theorem mem_dicyclesOf_of_card_two {lines : Set (V × V)} {C : Finset (V × V)}
    (hC : C ∈ cyclesOf dirEnds lines) (h2 : C.card = 2) : C ∈ dicyclesOf lines := by
  classical
  obtain ⟨hsub, hC⟩ := hC
  obtain ⟨A, B, l, l', hAB, hl, h, h', rfl⟩ := isCycle_two_iff.1 ⟨hC, h2⟩
  have key {l : V × V} (h : dirEnds l = s(A, B)) : l = (A, B) ∨ l = (B, A) := by
    rcases Sym2.eq_iff.1 h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact .inl (Prod.ext h₁ h₂)
    · exact .inr (Prod.ext h₁ h₂)
  have hpair : ({l, l'} : Finset (V × V)) = {(A, B), (B, A)} := by
    rcases key h with rfl | rfl <;> rcases key h' with rfl | rfl
    · exact absurd rfl hl
    · rfl
    · exact Finset.pair_comm _ _
    · exact absurd rfl hl
  refine ⟨hsub, 0, ![A, B], ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;> simp [hAB, hAB.symm]
  · rw [hpair]
    ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]; simp [eq_comm]

end Cartwright1956
