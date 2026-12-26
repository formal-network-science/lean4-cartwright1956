module

public import Cartwright1956.Balance.SmallCycles
public import Mathlib.Tactic.DeriveFintype

/-! # Three entities: Figure 4 and Heider's definition (pp. 283-284) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The points of Fig. 4. -/
inductive Point3 | A | B | C
  deriving DecidableEq, Fintype

/-- The s-graph of Fig. 4 a: three positive lines. -/
def fig4a : SGraph Point3 where
  pos := ⊤
  neg := ⊥
  disjoint := disjoint_bot_right

/-- The s-graph of Fig. 4 b: AB is positive, BC and CA are negative. -/
def fig4b : SGraph Point3 where
  pos := fromEdgeSet {s(.A, .B)}
  neg := fromEdgeSet {s(.B, .C), s(.C, .A)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The s-graph of Fig. 4 c: AB and BC are positive, CA is negative. -/
def fig4c : SGraph Point3 where
  pos := fromEdgeSet {s(.A, .B), s(.B, .C)}
  neg := fromEdgeSet {s(.C, .A)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The s-graph of Fig. 4 d: three negative lines. -/
def fig4d : SGraph Point3 where
  pos := ⊥
  neg := ⊤
  disjoint := disjoint_bot_left

/-- A complete graph with three points has one cycle. -/
theorem cyclesOf_top_of_card_three {V : Type*} [Fintype V] [DecidableEq V] {A B D : V}
    (huniv : (Finset.univ : Finset V) = {A, B, D}) (hAB : A ≠ B) (hBD : B ≠ D) (hDA : D ≠ A) :
    cyclesOf id (⊤ : SimpleGraph V).edgeSet = {{s(A, B), s(B, D), s(D, A)}} := by
  have hcard : Fintype.card V = 3 := by
    rw [← Finset.card_univ, huniv]
    exact Finset.card_eq_three.2 ⟨A, B, D, hAB, hDA.symm, hBD, rfl⟩
  refine Set.Subset.antisymm (fun C hC ↦ ?_) ?_
  · refine graph_induction_three (P := (· ∈ _)) hC (hcard ▸ hC.2.card_mem_Icc.2)
      fun A' B' h D' h' h'' ↦ ?_
    have hmem (Q : V) : Q = A ∨ Q = B ∨ Q = D := by simpa [huniv] using Finset.mem_univ Q
    rw [Set.mem_singleton_iff]
    have := Sym2.eq_swap (a := A) (b := B)
    have := Sym2.eq_swap (a := B) (b := D)
    have := Sym2.eq_swap (a := D) (b := A)
    rcases hmem A' with rfl | rfl | rfl <;> rcases hmem B' with rfl | rfl | rfl <;>
      rcases hmem D' with rfl | rfl | rfl <;>
      first | exact absurd rfl h.ne | exact absurd rfl h'.ne | exact absurd rfl h''.ne |
        (ext e; grind)
  · rintro C rfl
    exact (mem_cyclesOf_three_iff.2 ⟨A, B, D, hAB, hBD, hDA, rfl⟩).1

/-- **Fig. 4** (`p283:fig4-cycle`). Each of these s-graphs contains one cycle: AB, BC, CA. -/
theorem fig4_cycles : ∀ G ∈ ({fig4a, fig4b, fig4c, fig4d} : Set (SGraph Point3)),
    G.cycles = {{s(.A, .B), s(.B, .C), s(.C, .A)}} := by
  have h : ∀ G ∈ ({fig4a, fig4b, fig4c, fig4d} : Set (SGraph Point3)), G.graph = ⊤ := by
    rintro G (rfl | rfl | rfl | rfl)
    · simp [fig4a, SGraph.graph]
    · simp only [fig4b, SGraph.graph]; ext a b; revert a b; decide
    · simp only [fig4c, SGraph.graph]; ext a b; revert a b; decide
    · simp [fig4d, SGraph.graph]
  intro G hG
  rw [SGraph.cycles, h G hG]
  exact cyclesOf_top_of_card_three (by decide) (by decide) (by decide) (by decide)

/-- **Fig. 4** (`p283:fig4`). The cycle AB, BC, CA is positive in the s-graphs a and b, which are
balanced, and negative in c and d, which are not. -/
theorem fig4_balanced :
    (cycleSign fig4a.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = 1 ∧ fig4a.Balanced) ∧
    (cycleSign fig4b.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = 1 ∧ fig4b.Balanced) ∧
    (cycleSign fig4c.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1 ∧ ¬fig4c.Balanced) ∧
    cycleSign fig4d.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = -1 ∧ ¬fig4d.Balanced := by
  rw [SGraph.balanced_iff_of_cycles_eq_singleton (fig4_cycles fig4a (by simp)),
    SGraph.balanced_iff_of_cycles_eq_singleton (fig4_cycles fig4b (by simp)),
    SGraph.balanced_iff_of_cycles_eq_singleton (fig4_cycles fig4c (by simp)),
    SGraph.balanced_iff_of_cycles_eq_singleton (fig4_cycles fig4d (by simp))]
  simp only [SGraph.sign_eq, fig4a, fig4b, fig4c, fig4d]
  decide

/-- **P. 284** (`p284:heider3`). When there are three entities, each related to the others, a balanced
state exists exactly when all three relations are positive, or two are negative and one is positive:
the definition of balance agrees with Heider's. -/
theorem heider_three_entities {V : Type*} [Fintype V] (hV : Fintype.card V = 3) (G : SGraph V)
    (hG : G.graph = ⊤) :
    G.Balanced ↔ (G.pos.edgeSet.ncard = 3 ∧ G.neg.edgeSet.ncard = 0) ∨
      (G.neg.edgeSet.ncard = 2 ∧ G.pos.edgeSet.ncard = 1) := by
  classical
  obtain ⟨A, B, D, hAB, hAD, hBD, huniv⟩ := Finset.card_eq_three.1 (Finset.card_univ.trans hV)
  have hcycles : G.cycles = {{s(A, B), s(B, D), s(D, A)}} := by
    rw [SGraph.cycles, hG]
    exact cyclesOf_top_of_card_three huniv hAB hBD hAD.symm
  have h₁ : s(A, B) ≠ s(B, D) := by grind [Sym2.eq_iff]
  have h₂ : s(A, B) ≠ s(D, A) := by grind [Sym2.eq_iff]
  have h₃ : s(B, D) ≠ s(D, A) := by grind [Sym2.eq_iff]
  have hone : (1 : ℤˣ) ≠ -1 := by decide
  have hlines : (⊤ : SimpleGraph V).edgeSet = {s(A, B), s(B, D), s(D, A)} := by
    have hmem (Q : V) : Q = A ∨ Q = B ∨ Q = D := by simpa [huniv] using Finset.mem_univ Q
    ext e
    induction e with | _ Q R
    simp only [mem_edgeSet, top_adj, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    rcases hmem Q with rfl | rfl | rfl <;> rcases hmem R with rfl | rfl | rfl <;>
      simp [hAB, hAB.symm, hAD, hAD.symm, hBD, hBD.symm]
  have hneg : G.neg.edgeSet = ↑({e ∈ ({s(A, B), s(B, D), s(D, A)} : Finset (Sym2 V)) |
      G.sign e = -1}) := by
    ext e
    have hle : e ∈ G.neg.edgeSet → e ∈ (⊤ : SimpleGraph V).edgeSet := fun h ↦
      edgeSet_mono le_top h
    rw [hlines] at hle
    by_cases he : e ∈ G.neg.edgeSet
    · simpa [he, SGraph.sign] using hle he
    · simp [he, SGraph.sign, hone]
  have hpos : G.pos.edgeSet = ↑({e ∈ ({s(A, B), s(B, D), s(D, A)} : Finset (Sym2 V)) |
      G.sign e = 1}) := by
    ext e
    have hiff : e ∈ G.pos.edgeSet ∨ e ∈ G.neg.edgeSet ↔ e ∈ (⊤ : SimpleGraph V).edgeSet := by
      rw [← hG, SGraph.graph, edgeSet_sup, Set.mem_union]
    have hdisj : ¬(e ∈ G.pos.edgeSet ∧ e ∈ G.neg.edgeSet) := fun h ↦
      Set.disjoint_left.1 (disjoint_edgeSet.2 G.disjoint) h.1 h.2
    rw [hlines] at hiff
    by_cases he : e ∈ G.neg.edgeSet
    · simp [he, SGraph.sign, hone.symm, show e ∉ G.pos.edgeSet from fun h ↦ hdisj ⟨h, he⟩]
    · simpa [he, SGraph.sign] using hiff
  rw [SGraph.balanced_iff_of_cycles_eq_singleton hcycles, hneg, hpos, Set.ncard_coe_finset,
    Set.ncard_coe_finset, cycleSign, Finset.prod_insert (by simp [h₁, h₂]),
    Finset.prod_insert (by simp [h₃]), Finset.prod_singleton]
  simp only [Finset.filter_insert, Finset.filter_singleton]
  rcases Int.units_eq_one_or (G.sign s(A, B)) with h | h <;>
    rcases Int.units_eq_one_or (G.sign s(B, D)) with h' | h' <;>
    rcases Int.units_eq_one_or (G.sign s(D, A)) with h'' | h'' <;>
    simp [h, h', h'', h₁, h₂, h₃, hone, hone.symm]

end Cartwright1956
