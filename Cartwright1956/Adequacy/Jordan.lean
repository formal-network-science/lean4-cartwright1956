module

public import Cartwright1956.Balance.SmallCycles
public import Cartwright1956.Balance.Types
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.DeriveFintype

/-! # Jordan's 64 situations (p. 291)

Jordan (1953) presented 64 hypothetical situations with three entities, P, O and X. Each pair of
entities has one relation: L ("like"), its opposite ~L ("dislike"), U ("has some sort of bond or
relationship with") or ~U ("has no sort of bond or relationship with"). He took ~U as a negative
relation. The paper represents it as the absence of a line. -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The four relations that Jordan's situations specify. -/
inductive JordanRelation | L | notL | U | notU
  deriving DecidableEq, Fintype

/-- A situation gives the relations between P and O, between O and X, and between P and X. -/
abbrev Situation : Type := JordanRelation × JordanRelation × JordanRelation

namespace Situation

/-- The pairs of entities that have the relation `r` in the situation. -/
def pairs (S : Situation) (r : JordanRelation) : Set (Sym2 POX) :=
  {e | (S.1 = r ∧ e = s(.P, .O)) ∨ (S.2.1 = r ∧ e = s(.O, .X)) ∨ (S.2.2 = r ∧ e = s(.P, .X))}

theorem disjoint_pairs (S : Situation) {r r' : JordanRelation} (h : r ≠ r') :
    Disjoint (fromEdgeSet (S.pairs r)) (fromEdgeSet (S.pairs r')) := by
  rw [fromEdgeSet_disjoint, edgeSet_fromEdgeSet, Set.disjoint_left]
  rintro e he ⟨he', -⟩
  have h₁ : s(POX.P, .O) ≠ s(.O, .X) := by decide
  have h₂ : s(POX.P, .O) ≠ s(.P, .X) := by decide
  have h₃ : s(POX.O, .X) ≠ s(.P, .X) := by decide
  simp only [pairs, Set.mem_ofPred_eq] at he he'
  grind

/-- The situation as an s-graph of type 2, with the lines of type L and those of type U, where ~L and ~U
are negative lines: Jordan's reading. -/
def jordanGraph (S : Situation) : TypedSGraph 2 POX :=
  ![⟨fromEdgeSet (S.pairs .L), fromEdgeSet (S.pairs .notL), S.disjoint_pairs (by decide)⟩,
    ⟨fromEdgeSet (S.pairs .U), fromEdgeSet (S.pairs .notU), S.disjoint_pairs (by decide)⟩]

/-- The situation as an s-graph of type 2 where ~L is a negative line and ~U is the absence of a line:
the paper's reading. -/
def revisedGraph (S : Situation) : TypedSGraph 2 POX :=
  ![⟨fromEdgeSet (S.pairs .L), fromEdgeSet (S.pairs .notL), S.disjoint_pairs (by decide)⟩,
    ⟨fromEdgeSet (S.pairs .U), ⊥, disjoint_bot_right⟩]

/-- The situation contains a ~U relation. -/
def HasNotU (S : Situation) : Prop := S.1 = .notU ∨ S.2.1 = .notU ∨ S.2.2 = .notU

/-- The type of the line that a relation gives: 0 for L and ~L, 1 for U and ~U. -/
def color : JordanRelation → Fin 2
  | .L => 0
  | .notL => 0
  | .U => 1
  | .notU => 1

/-- The sign that Jordan gives to a relation. -/
def relSign : JordanRelation → ℤˣ
  | .L => 1
  | .notL => -1
  | .U => 1
  | .notU => -1

/-- The three lines of a situation: PO, OX and PX, with their types. -/
def triangle (c₁ c₂ c₃ : Fin 2) : Finset (Fin 2 × Sym2 POX) :=
  {(c₁, s(.P, .O)), (c₂, s(.O, .X)), (c₃, s(.P, .X))}

theorem color_eq_zero_iff (r : JordanRelation) : color r = 0 ↔ r = .L ∨ r = .notL := by
  cases r <;> decide

theorem color_eq_one_iff (r : JordanRelation) : color r = 1 ↔ r = .U ∨ r = .notU := by
  cases r <;> decide

theorem mem_edgeSet_pairs (S : Situation) (r : JordanRelation) (e : Sym2 POX) :
    e ∈ (fromEdgeSet (S.pairs r)).edgeSet ↔ (S.1 = r ∧ e = s(.P, .O)) ∨ (S.2.1 = r ∧ e = s(.O, .X)) ∨
      (S.2.2 = r ∧ e = s(.P, .X)) := by
  rw [edgeSet_fromEdgeSet, Set.mem_sdiff]
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, ?_⟩⟩
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp

/-- The lines of Jordan's s-graph. -/
theorem jordanGraph_lines (S : Situation) :
    S.jordanGraph.lines = triangle (color S.1) (color S.2.1) (color S.2.2) := by
  ext ⟨c, e⟩
  have h : (c, e) ∈ (triangle (color S.1) (color S.2.1) (color S.2.2) : Set (Fin 2 × Sym2 POX)) ↔
      (color S.1 = c ∧ e = s(.P, .O)) ∨ (color S.2.1 = c ∧ e = s(.O, .X)) ∨
        (color S.2.2 = c ∧ e = s(.P, .X)) := by
    simp [triangle, eq_comm]
  have h' : (c, e) ∈ S.jordanGraph.lines ↔ e ∈ (S.jordanGraph c).pos.edgeSet ∨
      e ∈ (S.jordanGraph c).neg.edgeSet := by
    simp [TypedSGraph.lines, SGraph.graph]
  rw [h, h']
  obtain rfl | rfl := (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) c
  · simp only [jordanGraph, Matrix.cons_val_zero, mem_edgeSet_pairs, color_eq_zero_iff]
    simp only [or_and_right]
    apply iff_of_eq
    ac_rfl
  · simp only [jordanGraph, Matrix.cons_val_one, Matrix.cons_val_fin_one, mem_edgeSet_pairs,
      color_eq_one_iff]
    simp only [or_and_right]
    apply iff_of_eq
    ac_rfl

/-- The signs of the lines of Jordan's s-graph. -/
theorem jordanGraph_sign (S : Situation) :
    S.jordanGraph.sign (color S.1, s(.P, .O)) = relSign S.1 ∧
      S.jordanGraph.sign (color S.2.1, s(.O, .X)) = relSign S.2.1 ∧
      S.jordanGraph.sign (color S.2.2, s(.P, .X)) = relSign S.2.2 := by
  have h₁ : s(POX.P, .O) ≠ s(.O, .X) := by decide
  have h₂ : s(POX.P, .O) ≠ s(.P, .X) := by decide
  have h₃ : s(POX.O, .X) ≠ s(.P, .X) := by decide
  obtain ⟨r₁, r₂, r₃⟩ := S
  refine ⟨?_, ?_, ?_⟩
  · cases r₁ <;>
      simp only [TypedSGraph.sign, SGraph.sign, color, jordanGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_edgeSet_pairs] <;> simp [relSign, h₁, h₂]
  · cases r₂ <;>
      simp only [TypedSGraph.sign, SGraph.sign, color, jordanGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_edgeSet_pairs] <;> simp [relSign, h₁.symm, h₃]
  · cases r₃ <;>
      simp only [TypedSGraph.sign, SGraph.sign, color, jordanGraph, Matrix.cons_val_zero,
        Matrix.cons_val_one, mem_edgeSet_pairs] <;> simp [relSign, h₂.symm, h₃.symm]

set_option synthInstance.maxSize 1024 in
/-- Three lines, one for each pair of entities, form one cycle. -/
theorem cyclesOf_triangle (c₁ c₂ c₃ : Fin 2) :
    cyclesOf Prod.snd (triangle c₁ c₂ c₃ : Set (Fin 2 × Sym2 POX)) = {triangle c₁ c₂ c₃} := by
  refine Set.Subset.antisymm (fun C hC ↦ ?_) ?_
  · refine cyclesOf_induction_three (P := (· = _)) hC hC.2.card_mem_Icc.2 ?_ ?_
    · clear hC; revert c₁ c₂ c₃; decide +kernel
    · clear hC; revert c₁ c₂ c₃; decide +kernel
  · rintro C rfl
    have : triangle c₁ c₂ c₃ = {(c₁, s(.P, .O)), (c₂, s(.O, .X)), (c₃, s(.P, .X))} := rfl
    exact triple_mem_cyclesOf POX.P POX.O POX.X subset_rfl
      ⟨by decide, by decide, by decide, rfl, rfl, Sym2.eq_swap⟩

/-- A situation is balanced, by Jordan's definition, exactly when the product of the signs of its three
relations is `1`. -/
theorem jordanGraph_balanced_iff (S : Situation) :
    S.jordanGraph.Balanced ↔ relSign S.1 * (relSign S.2.1 * relSign S.2.2) = 1 := by
  have hsign := S.jordanGraph_sign
  rw [TypedSGraph.Balanced, AllPositive, TypedSGraph.cycles, jordanGraph_lines, cyclesOf_triangle]
  simp only [Set.mem_singleton_iff, forall_eq, cycleSign, triangle]
  rw [Finset.prod_insert (by simp), Finset.prod_insert (by simp), Finset.prod_singleton, hsign.1,
    hsign.2.1, hsign.2.2]

/-- Without ~U relations, the two readings are the same. -/
theorem revisedGraph_eq {S : Situation} (h : ¬S.HasNotU) : S.revisedGraph = S.jordanGraph := by
  have : fromEdgeSet (S.pairs .notU) = ⊥ := by
    have : S.pairs .notU = ∅ := by
      refine Set.eq_empty_iff_forall_notMem.2 fun e he ↦ h ?_
      rcases he with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ <;> simp [HasNotU, h]
    rw [this, fromEdgeSet_empty]
  simp only [revisedGraph, jordanGraph, this]

/-- The lines of the paper's s-graph are the ones of Jordan's that are not ~U relations. -/
theorem revisedGraph_lines_subset (S : Situation) : S.revisedGraph.lines ⊆ S.jordanGraph.lines := by
  rintro ⟨c, e⟩ h
  obtain rfl | rfl := (by decide : ∀ c : Fin 2, c = 0 ∨ c = 1) c
  · exact h
  · have h : e ∈ (fromEdgeSet (S.pairs .U) ⊔ ⊥).edgeSet := h
    rw [sup_bot_eq] at h
    exact edgeSet_mono (le_sup_left (a := fromEdgeSet (S.pairs .U)) (b := fromEdgeSet (S.pairs .notU))) h

end Situation

/-- **P. 291** (`p291:no-line`). All of Jordan's situations containing ~U relations are vacuously balanced
by the paper's definition, since there are no cycles. -/
theorem revisedGraph_cycles_eq_empty {S : Situation} (h : S.HasNotU) :
    S.revisedGraph.cycles = ∅ ∧ S.revisedGraph.Balanced := by
  suffices h' : S.revisedGraph.cycles = ∅ by
    refine ⟨h', fun C hC ↦ ?_⟩
    rw [h'] at hC
    exact absurd hC (Set.notMem_empty C)
  refine Set.eq_empty_iff_forall_notMem.2 fun C hC ↦ ?_
  have hC' : C ∈ cyclesOf Prod.snd S.jordanGraph.lines :=
    ⟨hC.1.trans S.revisedGraph_lines_subset, hC.2⟩
  rw [Situation.jordanGraph_lines, Situation.cyclesOf_triangle, Set.mem_singleton_iff] at hC'
  subst hC'
  have hU (e) : ((1 : Fin 2), e) ∈ S.revisedGraph.lines → e ∈ S.pairs .U := fun h ↦ by
    have h : e ∈ (fromEdgeSet (S.pairs .U) ⊔ ⊥).edgeSet := h
    rw [sup_bot_eq] at h
    exact (S.mem_edgeSet_pairs .U e).1 h
  have h₁ : s(POX.P, .O) ≠ s(.O, .X) := by decide
  have h₂ : s(POX.P, .O) ≠ s(.P, .X) := by decide
  have h₃ : s(POX.O, .X) ≠ s(.P, .X) := by decide
  rcases h with h | h | h
  · have := hU s(.P, .O) (hC.1 (by simp [Situation.triangle, h, Situation.color]))
    simp [Situation.pairs, h, h₁, h₂] at this
  · have := hU s(.O, .X) (hC.1 (by simp [Situation.triangle, h, Situation.color]))
    simp [Situation.pairs, h, h₁.symm, h₃] at this
  · have := hU s(.P, .X) (hC.1 (by simp [Situation.triangle, h, Situation.color]))
    simp [Situation.pairs, h, h₂.symm, h₃.symm] at this

/-- **P. 291** (`p291:remain`). The situations with no ~U relation remain balanced, or remain imbalanced,
and have a cycle. -/
theorem revisedGraph_balanced_iff {S : Situation} (h : ¬S.HasNotU) :
    S.revisedGraph.cycles.Nonempty ∧ (S.revisedGraph.Balanced ↔ S.jordanGraph.Balanced) := by
  rw [Situation.revisedGraph_eq h]
  refine ⟨?_, Iff.rfl⟩
  rw [TypedSGraph.cycles, Situation.jordanGraph_lines, Situation.cyclesOf_triangle]
  exact Set.singleton_nonempty _

/-- **P. 291** (`p291:counts`). Of the 64 situations, half are "balanced" and half "imbalanced" by Jordan's
definition. Of the 32 "balanced" ones 14 have no ~U relation and 18 have at least one; of the 32
"imbalanced" ones 13 have none and 19 at least one. -/
theorem jordan_counts : Fintype.card Situation = 64 ∧
    {S : Situation | S.jordanGraph.Balanced}.ncard = 32 ∧
    {S : Situation | ¬S.jordanGraph.Balanced}.ncard = 32 ∧
    {S : Situation | S.jordanGraph.Balanced ∧ ¬S.HasNotU}.ncard = 14 ∧
    {S : Situation | S.jordanGraph.Balanced ∧ S.HasNotU}.ncard = 18 ∧
    {S : Situation | ¬S.jordanGraph.Balanced ∧ S.HasNotU}.ncard = 19 ∧
    {S : Situation | ¬S.jordanGraph.Balanced ∧ ¬S.HasNotU}.ncard = 13 := by
  have key (p : Situation → Prop) [DecidablePred p] :
      {S | p S}.ncard = (Finset.univ.filter p).card := by
    rw [← Set.ncard_coe_finset, Finset.coe_filter]
    simp
  simp only [Situation.jordanGraph_balanced_iff, Situation.HasNotU, key]
  decide +kernel

end Cartwright1956
