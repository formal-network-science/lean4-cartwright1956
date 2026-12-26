module

public import Cartwright1956.Concepts.Points
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Int.Order.Units

/-! # The signs of cycles (pp. 283-284) -/

@[expose] public section

namespace Cartwright1956

variable {V L : Type*}

/-- **P. 284** (`p284:even`). A cycle is positive if it contains an even number of negative lines, and
negative otherwise. -/
theorem cycleSign_eq [DecidableEq L] (σ : L → ℤˣ) (C : Finset L) :
    cycleSign σ C = if Even {l ∈ C | σ l = -1}.card then 1 else -1 := by
  have h : ∀ l ∈ C, σ l = if σ l = -1 then -1 else 1 := fun l _ ↦ by
    rcases Int.units_eq_one_or (σ l) with h | h <;> rw [h] <;> decide
  rw [cycleSign, Finset.prod_congr rfl h, Finset.prod_ite, Finset.prod_const, Finset.prod_const_one,
    mul_one]
  split_ifs with hC
  · exact hC.neg_one_pow
  · exact (Nat.not_even_iff_odd.1 hC).neg_one_pow

/-- **P. 284** (`p284:positive-lines`). A cycle containing only positive lines is positive, since the number
of its negative lines is zero, an even number. -/
theorem cycleSign_eq_one_of_forall {σ : L → ℤˣ} {C : Finset L} (h : ∀ l ∈ C, σ l = 1) :
    cycleSign σ C = 1 := by
  classical
  have h₀ : {l ∈ C | σ l = -1} = ∅ := Finset.filter_eq_empty_iff.2 fun l hl ↦ by rw [h l hl]; decide
  rw [cycleSign_eq, h₀, Finset.card_empty, ite_eq_left Even.zero]

/-- **Footnote 8** (`p284:vacuous`). An s-graph with no cycles is balanced, "vacuously". -/
theorem SGraph.balanced_of_cycles_eq_empty {G : SGraph V} (h : G.cycles = ∅) : G.Balanced := by
  simp [SGraph.Balanced, AllPositive, h]

/-- The sign of a line, as a computation. -/
theorem SGraph.sign_eq (G : SGraph V) [DecidablePred (· ∈ G.neg.edgeSet)] :
    G.sign = fun e ↦ if e ∈ G.neg.edgeSet then -1 else 1 := by
  funext e; simp only [SGraph.sign]; congr

/-- An s-graph with one cycle is balanced exactly when this cycle is positive. -/
theorem SGraph.balanced_iff_of_cycles_eq_singleton {G : SGraph V} {C : Finset (Sym2 V)}
    (h : G.cycles = {C}) : G.Balanced ↔ cycleSign G.sign C = 1 := by
  simp [SGraph.Balanced, AllPositive, h]

/-- The sign of a cycle, when its lines are the values of an injective family. -/
theorem cycleSign_eq_prod {ι : Type*} [Fintype ι] {l : ι → L} (hl : Function.Injective l)
    (σ : L → ℤˣ) {C : Finset L} (hC : (C : Set L) = Set.range l) : cycleSign σ C = ∏ i, σ (l i) := by
  classical
  have : C = Finset.univ.image l := by ext; simp [← Finset.mem_coe, hC]
  rw [cycleSign, this, Finset.prod_image hl.injOn]

/-- The signs of the cycles do not depend on the names of the lines. -/
theorem allPositive_cyclesOf_iff {L' : Type*} {ends : L → Sym2 V} {ends' : L' → Sym2 V} (φ : L ↪ L')
    (hends : ∀ l, ends' (φ l) = ends l) {σ : L → ℤˣ} {σ' : L' → ℤˣ} (hσ : ∀ l, σ' (φ l) = σ l)
    {E : Set L} {E' : Set L'} (hE : E' = φ '' E) :
    AllPositive σ' (cyclesOf ends' E') ↔ AllPositive σ (cyclesOf ends E) := by
  classical
  subst hE
  have hsign (C : Finset L) : cycleSign σ' (C.map φ) = cycleSign σ C := by
    simp [cycleSign, Finset.prod_map, hσ]
  constructor
  · rintro h C ⟨hsub, n, v, l, hv, hl, hl', hC⟩
    rw [← hsign]
    refine h _ ⟨?_, n, v, φ ∘ l, hv, φ.injective.comp hl, fun i ↦ ?_, ?_⟩
    · rw [Finset.coe_map]; exact Set.image_mono hsub
    · rw [Function.comp_apply, hends, hl']
    · rw [Finset.coe_map, hC, Set.range_comp]
  · rintro h C ⟨hsub, n, v, l, hv, hl, hl', hC⟩
    have hrange (i) : ∃ m ∈ E, φ m = l i := hsub (by rw [hC]; exact Set.mem_range_self i)
    choose m hm hφ using hrange
    have hinj : Function.Injective m := fun i j hij ↦ hl (by rw [← hφ i, ← hφ j, hij])
    have hC' : C = (Finset.univ.image m).map φ := by
      ext x; simp [← Finset.mem_coe, hC, hφ]
    rw [hC', hsign]
    refine h _ ⟨?_, n, v, m, hv, hinj, fun i ↦ ?_, by simp⟩
    · rintro x hx
      obtain ⟨i, rfl⟩ : x ∈ Set.range m := by simpa using hx
      exact hm i
    · rw [← hends, hφ, hl']

/-- If the points have labels `1` and `-1`, and the sign of each line of a cycle is the product of the
labels of the two points that it joins, then the cycle is positive: each label occurs twice. -/
theorem IsCycle.cycleSign_eq_one {ends : L → Sym2 V} {σ : L → ℤˣ} {C : Finset L} (hC : IsCycle ends C)
    (s : V → ℤˣ) (h : ∀ l ∈ C, ∀ A B, ends l = s(A, B) → σ l = s A * s B) : cycleSign σ C = 1 := by
  classical
  obtain ⟨n, v, l, -, hl, hends, hrange⟩ := hC
  have hmem (i) : l i ∈ C := by rw [← Finset.mem_coe, hrange]; exact Set.mem_range_self i
  have hC : C = Finset.univ.image l := by ext; simp [← Finset.mem_coe, hrange]
  rw [cycleSign, hC, Finset.prod_image hl.injOn,
    Finset.prod_congr rfl fun i _ ↦ h (l i) (hmem i) _ _ (hends i), Finset.prod_mul_distrib,
    Fintype.prod_equiv (Equiv.addRight (1 : Fin (n + 2))) (fun i ↦ s (v (i + 1))) (fun i ↦ s (v i))
      fun i ↦ rfl]
  exact Int.units_mul_self _

end Cartwright1956
