module

public import Cartwright1956.Balance.CycleWalk
public import Cartwright1956.Balance.Signs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-! # Cycles with two, three and four lines

The figures of the paper have few points, so that their cycles have few lines. The cycles with a given
small number of lines are listed here by their points and lines. -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

variable {V L : Type*} {ends : L → Sym2 V}

/-- A cycle has at least two lines, and no more than there are points. -/
theorem IsCycle.card_mem_Icc [Fintype V] {C : Finset L} (hC : IsCycle ends C) :
    C.card ∈ Set.Icc 2 (Fintype.card V) := by
  obtain ⟨n, v, l, hv, hl, -, hrange⟩ := hC
  rw [card_of_coe_eq_range hl hrange]
  exact ⟨by lia, by simpa using Fintype.card_le_of_injective v hv⟩

/-- The cycles with two lines. -/
theorem isCycle_two_iff [DecidableEq L] {C : Finset L} : IsCycle ends C ∧ C.card = 2 ↔
    ∃ A B l l', A ≠ B ∧ l ≠ l' ∧ ends l = s(A, B) ∧ ends l' = s(A, B) ∧ C = {l, l'} := by
  constructor
  · rintro ⟨⟨n, v, l, hv, hl, hends, hrange⟩, hcard⟩
    obtain rfl : n = 0 := by have := card_of_coe_eq_range hl hrange; lia
    refine ⟨v 0, v 1, l 0, l 1, hv.ne (by decide), hl.ne (by decide), hends 0, ?_, ?_⟩
    · rw [Sym2.eq_swap]; exact hends 1
    · ext x; simp [← Finset.mem_coe, hrange, Fin.exists_fin_two, eq_comm]
  · rintro ⟨A, B, l, l', hAB, hl, h, h', rfl⟩
    refine ⟨⟨0, ![A, B], ![l, l'], ?_, ?_, ?_, ?_⟩, Finset.card_pair hl⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hAB, hAB.symm]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [hl, hl.symm]
    · intro i; fin_cases i
      · exact h
      · rw [Sym2.eq_swap] at h'; exact h'
    · ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]; simp [eq_comm]

/-- The cycles with three lines. -/
theorem isCycle_three_iff [DecidableEq L] {C : Finset L} : IsCycle ends C ∧ C.card = 3 ↔
    ∃ A B D l l' l'', A ≠ B ∧ B ≠ D ∧ D ≠ A ∧ ends l = s(A, B) ∧ ends l' = s(B, D) ∧
      ends l'' = s(D, A) ∧ C = {l, l', l''} := by
  constructor
  · rintro ⟨⟨n, v, l, hv, hl, hends, hrange⟩, hcard⟩
    obtain rfl : n = 1 := by have := card_of_coe_eq_range hl hrange; lia
    refine ⟨v 0, v 1, v 2, l 0, l 1, l 2, hv.ne (by decide), hv.ne (by decide), hv.ne (by decide),
      hends 0, hends 1, hends 2, ?_⟩
    ext x; simp [← Finset.mem_coe, hrange, Fin.exists_fin_succ, eq_comm]
  · rintro ⟨A, B, D, l, l', l'', hAB, hBD, hDA, h, h', h'', rfl⟩
    have h₁ : l ≠ l' := by rintro rfl; grind [Sym2.eq_iff]
    have h₂ : l ≠ l'' := by rintro rfl; grind [Sym2.eq_iff]
    have h₃ : l' ≠ l'' := by rintro rfl; grind [Sym2.eq_iff]
    refine ⟨⟨1, ![A, B, D], ![l, l', l''], ?_, ?_, ?_, ?_⟩, Finset.card_eq_three.2
      ⟨l, l', l'', h₁, h₂, h₃, rfl⟩⟩
    · intro i j; fin_cases i <;> fin_cases j <;> simp [*, Ne.symm, hAB.symm, hBD.symm, hDA.symm]
    · intro i j; fin_cases i <;> fin_cases j <;> simp [*, h₁.symm, h₂.symm, h₃.symm]
    · intro i; fin_cases i
      · exact h
      · exact h'
      · exact h''
    · ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]; simp [eq_comm]

/-- The cycles with four lines. -/
theorem isCycle_four_iff [DecidableEq L] {C : Finset L} : IsCycle ends C ∧ C.card = 4 ↔
    ∃ A B D E l l' l'' l''', A ≠ B ∧ B ≠ D ∧ D ≠ E ∧ E ≠ A ∧ A ≠ D ∧ B ≠ E ∧ ends l = s(A, B) ∧
      ends l' = s(B, D) ∧ ends l'' = s(D, E) ∧ ends l''' = s(E, A) ∧ C = {l, l', l'', l'''} := by
  constructor
  · rintro ⟨⟨n, v, l, hv, hl, hends, hrange⟩, hcard⟩
    obtain rfl : n = 2 := by have := card_of_coe_eq_range hl hrange; lia
    refine ⟨v 0, v 1, v 2, v 3, l 0, l 1, l 2, l 3, hv.ne (by decide), hv.ne (by decide),
      hv.ne (by decide), hv.ne (by decide), hv.ne (by decide), hv.ne (by decide),
      hends 0, hends 1, hends 2, hends 3, ?_⟩
    ext x; simp [← Finset.mem_coe, hrange, Fin.exists_fin_succ, eq_comm]
  · rintro ⟨A, B, D, E, l, l', l'', l''', hAB, hBD, hDE, hEA, hAD, hBE, h, h', h'', h''', rfl⟩
    have h₁ : l ≠ l' := by rintro rfl; grind [Sym2.eq_iff]
    have h₂ : l ≠ l'' := by rintro rfl; grind [Sym2.eq_iff]
    have h₃ : l ≠ l''' := by rintro rfl; grind [Sym2.eq_iff]
    have h₄ : l' ≠ l'' := by rintro rfl; grind [Sym2.eq_iff]
    have h₅ : l' ≠ l''' := by rintro rfl; grind [Sym2.eq_iff]
    have h₆ : l'' ≠ l''' := by rintro rfl; grind [Sym2.eq_iff]
    refine ⟨⟨2, ![A, B, D, E], ![l, l', l'', l'''], ?_, ?_, ?_, ?_⟩, by simp [*]⟩
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [*, hAB.symm, hBD.symm, hDE.symm, hEA.symm, hAD.symm, hBE.symm]
    · intro i j; fin_cases i <;> fin_cases j <;>
        simp [*, h₁.symm, h₂.symm, h₃.symm, h₄.symm, h₅.symm, h₆.symm]
    · intro i; fin_cases i
      · exact h
      · exact h'
      · exact h''
      · exact h'''
    · ext x; simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff, Set.mem_range, Fin.exists_fin_succ]; simp [eq_comm]

/-- Two lines of `E` that join the same points form a cycle. -/
theorem pair_mem_cyclesOf [DecidableEq L] {E : Finset L} (A B : V) {l l' : L} (hE : {l, l'} ⊆ E)
    (h : A ≠ B ∧ l ≠ l' ∧ ends l = s(A, B) ∧ ends l' = s(A, B)) : {l, l'} ∈ cyclesOf ends E :=
  ⟨Finset.coe_subset.2 hE,
    (isCycle_two_iff.2 ⟨A, B, l, l', h.1, h.2.1, h.2.2.1, h.2.2.2, rfl⟩).1⟩

/-- Three lines of `E` that join three points in turn form a cycle. -/
theorem triple_mem_cyclesOf [DecidableEq L] {E : Finset L} (A B D : V) {l l' l'' : L}
    (hE : {l, l', l''} ⊆ E) (h : A ≠ B ∧ B ≠ D ∧ D ≠ A ∧ ends l = s(A, B) ∧ ends l' = s(B, D) ∧
      ends l'' = s(D, A)) : {l, l', l''} ∈ cyclesOf ends E :=
  ⟨Finset.coe_subset.2 hE, (isCycle_three_iff.2 ⟨A, B, D, l, l', l'', h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩).1⟩

/-- To prove a property of the cycles with at most three lines, go through the ones with two and with
three. -/
theorem cyclesOf_induction_three [DecidableEq L] {E : Finset L} {P : Finset L → Prop} {C : Finset L}
    (hC : C ∈ cyclesOf ends E) (hcard : C.card ≤ 3)
    (h₂ : ∀ l ∈ E, ∀ l' ∈ E, l ≠ l' → ends l = ends l' → P {l, l'})
    (h₃ : ∀ A B, A ≠ B → ∀ l ∈ E, ends l = s(A, B) → ∀ D, B ≠ D → D ≠ A → ∀ l' ∈ E,
      ends l' = s(B, D) → ∀ l'' ∈ E, ends l'' = s(D, A) → P {l, l', l''}) : P C := by
  obtain ⟨hsub, hC⟩ := hC
  have h2 : 2 ≤ C.card := by
    obtain ⟨n, v, l, -, hl, -, hrange⟩ := hC
    rw [card_of_coe_eq_range hl hrange]
    lia
  obtain hc | hc : C.card = 2 ∨ C.card = 3 := by lia
  · obtain ⟨A, B, l, l', -, hl, h, h', rfl⟩ := isCycle_two_iff.1 ⟨hC, hc⟩
    exact h₂ l (hsub (by simp)) l' (hsub (by simp)) hl (h.trans h'.symm)
  · obtain ⟨A, B, D, l, l', l'', hAB, hBD, hDA, h, h', h'', rfl⟩ := isCycle_three_iff.1 ⟨hC, hc⟩
    exact h₃ A B hAB l (hsub (by simp)) h D hBD hDA l' (hsub (by simp)) h' l'' (hsub (by simp)) h''

/-- To prove a property of the cycles with at most four lines, go through the ones with two, with three
and with four. -/
theorem cyclesOf_induction_four [DecidableEq L] {E : Finset L} {P : Finset L → Prop} {C : Finset L}
    (hC : C ∈ cyclesOf ends E) (hcard : C.card ≤ 4)
    (h₂ : ∀ l ∈ E, ∀ l' ∈ E, l ≠ l' → ends l = ends l' → P {l, l'})
    (h₃ : ∀ A B, A ≠ B → ∀ l ∈ E, ends l = s(A, B) → ∀ D, B ≠ D → D ≠ A → ∀ l' ∈ E,
      ends l' = s(B, D) → ∀ l'' ∈ E, ends l'' = s(D, A) → P {l, l', l''})
    (h₄ : ∀ A B, A ≠ B → ∀ l ∈ E, ends l = s(A, B) → ∀ D, B ≠ D → A ≠ D → ∀ l' ∈ E,
      ends l' = s(B, D) → ∀ F, D ≠ F → F ≠ A → B ≠ F → ∀ l'' ∈ E, ends l'' = s(D, F) →
        ∀ l''' ∈ E, ends l''' = s(F, A) → P {l, l', l'', l'''}) : P C := by
  rcases hcard.lt_or_eq with hc | hc
  · exact cyclesOf_induction_three hC (by lia) h₂ h₃
  · obtain ⟨hsub, hC⟩ := hC
    obtain ⟨A, B, D, F, l, l', l'', l''', hAB, hBD, hDF, hFA, hAD, hBF, h, h', h'', h''', rfl⟩ :=
      isCycle_four_iff.1 ⟨hC, hc⟩
    exact h₄ A B hAB l (hsub (by simp)) h D hBD hAD l' (hsub (by simp)) h' F hDF hFA hBF
      l'' (hsub (by simp)) h'' l''' (hsub (by simp)) h'''

/-- The number of elements of a finite set with a property, as a computation. -/
theorem ncard_sep_coe {α : Type*} (S : Finset α) (p : α → Prop) [DecidablePred p] :
    {a ∈ (S : Set α) | p a}.ncard = {a ∈ S | p a}.card := by
  rw [← Set.ncard_coe_finset, Finset.coe_filter]; rfl

/-- The number of lines of a finite graph, as a computation. -/
theorem ncard_edgeSet_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.edgeSet.ncard = G.edgeFinset.card := by
  rw [← coe_edgeFinset, Set.ncard_coe_finset]

section Graph

variable {G : SimpleGraph V}

/-- A cycle of a graph has at least three lines. -/
theorem three_le_card_of_mem_cyclesOf {C : Finset (Sym2 V)} (hC : C ∈ cyclesOf id G.edgeSet) :
    3 ≤ C.card := by
  classical
  obtain ⟨-, hC⟩ := hC
  have h2 : 2 ≤ C.card := by
    obtain ⟨n, v, l, -, hl, -, hrange⟩ := hC
    rw [card_of_coe_eq_range hl hrange]
    lia
  refine h2.lt_of_ne fun h ↦ ?_
  obtain ⟨A, B, l, l', -, hl, h, h', -⟩ := isCycle_two_iff.1 ⟨hC, h.symm⟩
  exact hl (h.trans h'.symm)

/-- The cycles with three lines of a graph are the triangles. -/
theorem mem_cyclesOf_three_iff [DecidableEq V] {C : Finset (Sym2 V)} :
    C ∈ cyclesOf id G.edgeSet ∧ C.card = 3 ↔
      ∃ A B D, G.Adj A B ∧ G.Adj B D ∧ G.Adj D A ∧ C = {s(A, B), s(B, D), s(D, A)} := by
  constructor
  · rintro ⟨⟨hsub, hC⟩, hcard⟩
    obtain ⟨A, B, D, l, l', l'', -, -, -, h, h', h'', rfl⟩ := isCycle_three_iff.1 ⟨hC, hcard⟩
    simp only [id] at h h' h''
    subst h h' h''
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff, mem_edgeSet] at hsub
    exact ⟨A, B, D, hsub.1, hsub.2.1, hsub.2.2, rfl⟩
  · rintro ⟨A, B, D, h, h', h'', rfl⟩
    obtain ⟨hC, hcard⟩ := (isCycle_three_iff (ends := id)).2
      ⟨A, B, D, s(A, B), s(B, D), s(D, A), h.ne, h'.ne, h''.ne, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨by simp [Set.insert_subset_iff, h, h', h''], hC⟩, hcard⟩

/-- The cycles with four lines of a graph. -/
theorem mem_cyclesOf_four_iff [DecidableEq V] {C : Finset (Sym2 V)} :
    C ∈ cyclesOf id G.edgeSet ∧ C.card = 4 ↔
      ∃ A B D E, G.Adj A B ∧ G.Adj B D ∧ G.Adj D E ∧ G.Adj E A ∧ A ≠ D ∧ B ≠ E ∧
        C = {s(A, B), s(B, D), s(D, E), s(E, A)} := by
  constructor
  · rintro ⟨⟨hsub, hC⟩, hcard⟩
    obtain ⟨A, B, D, E, l, l', l'', l''', -, -, -, -, hAD, hBE, h, h', h'', h''', rfl⟩ :=
      isCycle_four_iff.1 ⟨hC, hcard⟩
    simp only [id] at h h' h'' h'''
    subst h h' h'' h'''
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff, mem_edgeSet] at hsub
    exact ⟨A, B, D, E, hsub.1, hsub.2.1, hsub.2.2.1, hsub.2.2.2, hAD, hBE, rfl⟩
  · rintro ⟨A, B, D, E, h, h', h'', h''', hAD, hBE, rfl⟩
    obtain ⟨hC, hcard⟩ := (isCycle_four_iff (ends := id)).2 ⟨A, B, D, E, s(A, B), s(B, D), s(D, E), s(E, A),
      h.ne, h'.ne, h''.ne, h'''.ne, hAD, hBE, rfl, rfl, rfl, rfl, rfl⟩
    exact ⟨⟨by simp [Set.insert_subset_iff, h, h', h'', h'''], hC⟩, hcard⟩

/-- Three points joined in turn give a cycle of the graph. -/
theorem triangle_mem_cyclesOf [DecidableEq V] (A B D : V)
    (h : G.Adj A B ∧ G.Adj B D ∧ G.Adj D A) :
    {s(A, B), s(B, D), s(D, A)} ∈ cyclesOf id G.edgeSet :=
  (mem_cyclesOf_three_iff.2 ⟨A, B, D, h.1, h.2.1, h.2.2, rfl⟩).1

/-- Four points joined in turn give a cycle of the graph. -/
theorem square_mem_cyclesOf [DecidableEq V] (A B D F : V)
    (h : G.Adj A B ∧ G.Adj B D ∧ G.Adj D F ∧ G.Adj F A ∧ A ≠ D ∧ B ≠ F) :
    {s(A, B), s(B, D), s(D, F), s(F, A)} ∈ cyclesOf id G.edgeSet :=
  (mem_cyclesOf_four_iff.2
    ⟨A, B, D, F, h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2, rfl⟩).1

/-- The version of `cyclesOf_induction_three` for a graph. -/
theorem graph_induction_three [DecidableEq V] {P : Finset (Sym2 V) → Prop} {C : Finset (Sym2 V)}
    (hC : C ∈ cyclesOf id G.edgeSet) (hcard : C.card ≤ 3)
    (h₃ : ∀ A B, G.Adj A B → ∀ D, G.Adj B D → G.Adj D A → P {s(A, B), s(B, D), s(D, A)}) : P C := by
  have := three_le_card_of_mem_cyclesOf hC
  obtain ⟨A, B, D, h, h', h'', rfl⟩ := mem_cyclesOf_three_iff.1 ⟨hC, by lia⟩
  exact h₃ A B h D h' h''

/-- The version of `cyclesOf_induction_four` for a graph. -/
theorem graph_induction_four [DecidableEq V] {P : Finset (Sym2 V) → Prop} {C : Finset (Sym2 V)}
    (hC : C ∈ cyclesOf id G.edgeSet) (hcard : C.card ≤ 4)
    (h₃ : ∀ A B, G.Adj A B → ∀ D, G.Adj B D → G.Adj D A → P {s(A, B), s(B, D), s(D, A)})
    (h₄ : ∀ A B, G.Adj A B → ∀ D, G.Adj B D → A ≠ D → ∀ F, G.Adj D F → G.Adj F A → B ≠ F →
      P {s(A, B), s(B, D), s(D, F), s(F, A)}) : P C := by
  rcases hcard.lt_or_eq with hc | hc
  · exact graph_induction_three hC (by lia) h₃
  · obtain ⟨A, B, D, F, h, h', h'', h''', hAD, hBF, rfl⟩ := mem_cyclesOf_four_iff.1 ⟨hC, hc⟩
    exact h₄ A B h D h' hAD F h'' h''' hBF

end Graph

end Cartwright1956
