module

public import Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd

/-! # Harary (1953): paths, and the structure theorem

F. Harary, *On the notion of balance of a signed graph*, Michigan Mathematical Journal 2 (1953-54),
143-146, <https://doi.org/10.1307/mmj/1028989917>. A signed graph has a set of points and two disjoint
sets of lines, `L⁺` and `L⁻`; here these are the graphs `pos` and `neg`. -/

@[expose] public section

namespace External.Harary1953

open SimpleGraph

variable {V : Type*}

open Classical in
/-- The sign of a line: `-1` for a line of `L⁻`. -/
noncomputable def lineSign (neg : SimpleGraph V) (e : Sym2 V) : ℤˣ := if e ∈ neg.edgeSet then -1 else 1

/-- A signed graph is in balance if all its cycles are positive (p. 143). -/
def Balanced (pos neg : SimpleGraph V) : Prop :=
  ∀ (u : V) (p : (pos ⊔ neg).Walk u u), p.IsCycle → p.edgeProd (lineSign neg) = 1

/-- **Theorem 2** (`harary1953:theorem2`). A signed graph is balanced if and only if for each pair of
distinct points `A`, `B` all paths joining `A` and `B` have the same sign.

In a balanced graph every closed walk is positive, since removing a detour of a walk keeps its sign
(`SimpleGraph.Walk.edgeProd_bypass`); two paths joining `A` and `B` make a closed walk. Conversely, a
cycle is a line and a path that join the same points.

Harary deletes the lines common to the two paths instead, and splits the rest into cycles. He says that each
of these consists of a subpath of each path, which is false in general: the paths A x y B and A y x B leave
the one cycle A x B y, with two subpaths of each. His conclusion holds, since each line that is left is in
exactly one of the cycles. -/
theorem theorem2 (pos neg : SimpleGraph V) :
    Balanced pos neg ↔ ∀ A B, A ≠ B → ∀ p q : (pos ⊔ neg).Walk A B, p.IsPath → q.IsPath →
      p.edgeProd (lineSign neg) = q.edgeProd (lineSign neg) := by
  refine ⟨fun h A B _ p q _ _ ↦ Walk.edgeProd_eq_of_forall_isCycle _ h p q, fun h u p hp ↦ ?_⟩
  cases p with
  | nil => exact absurd hp Walk.not_isCycle_nil
  | @cons _ v _ huv p =>
    have hpath := ((Walk.cons_isCycle_iff _ _).1 hp).1
    have := h u v huv.ne huv.toWalk p.reverse huv.isPath_toWalk hpath.reverse
    rw [Walk.edgeProd_reverse] at this
    rw [Walk.edgeProd_cons, ← this]
    simp [Adj.toWalk, Int.units_mul_self]

theorem lineSign_of_adj {neg : SimpleGraph V} {A B : V} (h : neg.Adj A B) :
    lineSign neg s(A, B) = -1 := by simp [lineSign, h]

theorem lineSign_of_not_adj {neg : SimpleGraph V} {A B : V} (h : ¬neg.Adj A B) :
    lineSign neg s(A, B) = 1 := by simp [lineSign, h]

/-- When the points are divided as in Theorem 3, a walk is positive exactly when its ends are in the same
subset. -/
theorem edgeProd_eq_one_iff {pos neg : SimpleGraph V} {E₁ E₂ : Set V} (hE : IsCompl E₁ E₂)
    (hpos : ∀ A B, pos.Adj A B → (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂))
    (hneg : ∀ A B, neg.Adj A B → (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) {A B : V}
    (p : (pos ⊔ neg).Walk A B) : p.edgeProd (lineSign neg) = 1 ↔ (A ∈ E₁ ↔ B ∈ E₁) := by
  have hE₂ (C : V) : C ∈ E₂ ↔ C ∉ E₁ := by rw [← hE.compl_eq, Set.mem_compl_iff]
  simp only [hE₂] at hpos hneg
  induction p with
  | nil => simp
  | @cons A C B hAC p ih =>
    rw [Walk.edgeProd_cons]
    by_cases hn : neg.Adj A C
    · have hAC' : A ∈ E₁ ↔ C ∉ E₁ := by have := hneg A C hn; tauto
      have key : (-1 * p.edgeProd (lineSign neg) = 1) ↔ ¬p.edgeProd (lineSign neg) = 1 := by
        rcases Int.units_eq_one_or (p.edgeProd (lineSign neg)) with h | h <;> rw [h] <;> decide
      rw [lineSign_of_adj hn, key]
      tauto
    · have hAC' : A ∈ E₁ ↔ C ∈ E₁ := by
        have := hpos A C ((sup_adj _ _ _ _).1 hAC |>.resolve_right hn)
        tauto
      rw [lineSign_of_not_adj hn, one_mul]
      tauto

/-- **Theorem 3** (`harary1953:theorem3`). A signed graph is balanced if and only if its point set can
be partitioned into two disjoint subsets `E₁`, `E₂` in such a way that each positive line joins two
points of the same subset and each negative line joins two points of different subsets.

`E₁` has the points that a positive walk joins to a chosen point of their component. Harary first proves
the theorem for complete graphs, and then adds lines to a balanced graph until it is complete. -/
theorem theorem3 {pos neg : SimpleGraph V} (h : Disjoint pos neg) :
    Balanced pos neg ↔ ∃ E₁ E₂ : Set V, IsCompl E₁ E₂ ∧
      (∀ A B, pos.Adj A B → (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)) ∧
      (∀ A B, neg.Adj A B → (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) := by
  classical
  refine ⟨fun hb ↦ ?_, ?_⟩
  · let G := pos ⊔ neg
    let root (A : V) : V := (G.connectedComponentMk A).out
    have hroot (A : V) : G.Reachable (root A) A :=
      ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk A))
    let s (A : V) : ℤˣ := (hroot A).some.edgeProd (lineSign neg)
    have hs {A B : V} (hAB : G.Adj A B) : s B = s A * lineSign neg s(A, B) := by
      have hr : root A = root B := by
        simp only [root, ConnectedComponent.sound hAB.reachable]
      have := Walk.edgeProd_eq_of_forall_isCycle _ hb (hroot B).some
        (((hroot A).some.append hAB.toWalk).copy hr rfl)
      rw [show s B = _ from this]
      simp [s, Walk.edgeProd, Adj.toWalk]
    refine ⟨{A | s A = 1}, {A | s A = 1}ᶜ, isCompl_compl, fun A B hAB ↦ ?_, fun A B hAB ↦ ?_⟩
    · have hn : ¬neg.Adj A B := fun hn ↦ (SimpleGraph.disjoint_left.1 h) A B hAB hn
      have := hs (Or.inl hAB : G.Adj A B)
      rw [lineSign_of_not_adj hn, mul_one] at this
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, this]
      tauto
    · have := hs (Or.inr hAB : G.Adj A B)
      rw [lineSign_of_adj hAB] at this
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, this]
      rcases Int.units_eq_one_or (s A) with hA | hA <;> rw [hA] <;> decide
  · rintro ⟨E₁, E₂, hE, hpos, hneg⟩ u p -
    exact (edgeProd_eq_one_iff hE hpos hneg p).2 Iff.rfl

end External.Harary1953
