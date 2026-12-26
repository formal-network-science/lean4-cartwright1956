module

public import Cartwright1956.Balance.SmallCycles
public import Cartwright1956.Basic.Combinatorics.SimpleGraph.InducePreconnected
public import Cartwright1956.External.Harary1955.LocalBalance
public import Cartwright1956.Further.NBalance

/-! # Local balance (p. 289) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

variable {V : Type*}

/-- A cycle passes through the points of its closed walk. -/
theorem passesThrough_iff {G : SimpleGraph V} {A Q : V} {p : G.Walk A A} (hp : p.IsCycle)
    {C : Finset (Sym2 V)} (hC : (C : Set (Sym2 V)) = {e | e ∈ p.edges}) :
    PassesThrough id C Q ↔ Q ∈ p.support := by
  have hmem (e) : e ∈ C ↔ e ∈ p.edges := by rw [← Finset.mem_coe, hC, Set.mem_ofPred_eq]
  rw [Walk.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil]
  simp [PassesThrough, hmem]

/-- The cycles through `P` are the sets of lines of the closed walks from `P` that are cycles. -/
theorem mem_cyclesAt_iff {G : SGraph V} {P : V} {C : Finset (Sym2 V)} : C ∈ G.cyclesAt P ↔
    ∃ p : G.graph.Walk P P, p.IsCycle ∧ (C : Set (Sym2 V)) = {e | e ∈ p.edges} := by
  classical
  constructor
  · rintro ⟨hC, hP⟩
    obtain ⟨A, p, hp, hCp, -⟩ := mem_cycles_iff_exists_walk.1 hC
    have hPp := (passesThrough_iff hp hCp).1 hP
    refine ⟨p.rotate P hPp, (Walk.isCycle_rotate hPp).2 hp, ?_⟩
    rw [hCp]
    ext e
    exact (p.rotate_edges P hPp).perm.mem_iff.symm
  · rintro ⟨p, hp, hCp⟩
    refine ⟨mem_cycles_iff_exists_walk.2 ⟨P, p, hp, hCp, ?_⟩,
      (passesThrough_iff hp hCp).2 p.start_mem_support⟩
    have : C = p.edges.toFinset := by ext; simp [← Finset.mem_coe, hCp]
    rw [this, List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]

/-- An s-graph is balanced at `P` exactly when the closed walks from `P` that are cycles are positive. -/
theorem balancedAt_iff {G : SGraph V} {P : V} :
    G.BalancedAt P ↔ ∀ p : G.graph.Walk P P, p.IsCycle → p.edgeProd G.sign = 1 := by
  classical
  constructor
  · intro h p hp
    have hC : (p.edges.toFinset : Set (Sym2 V)) = {e | e ∈ p.edges} := by ext; simp
    rw [← cycleSign_eq_edgeProd G.sign hp hC]
    exact h _ (mem_cyclesAt_iff.2 ⟨p, hp, hC⟩)
  · intro h C hC
    obtain ⟨p, hp, hC⟩ := mem_cyclesAt_iff.1 hC
    rw [cycleSign_eq_edgeProd G.sign hp hC, h p hp]

/-- **Theorem** on local balance (`p289:thm-local`). If a connected s-graph `G` is balanced at `P`, and
`Q` is a point on a cycle passing through `P`, where `Q` is not an articulation point, then `G` is also
balanced at `Q`. The paper cites Harary (1955) for it, without proof. The other hypotheses imply that
`G` is connected. -/
theorem theorem_local_balance {G : SGraph V} {P Q : V} (hP : G.BalancedAt P)
    (hPQ : ∃ C ∈ G.cyclesAt P, PassesThrough id C Q) (hQ : ¬IsArticulationPoint G.graph Q) :
    G.BalancedAt Q := by
  rw [balancedAt_iff] at hP ⊢
  obtain ⟨C, hC, hCQ⟩ := hPQ
  obtain ⟨z, hz, hCz⟩ := mem_cyclesAt_iff.1 hC
  exact External.Harary1955.localBalance G.sign hP ⟨z, hz, (passesThrough_iff hz hCz).1 hCQ⟩
    (not_not.1 hQ)

/-- **Fig. 11** (`p289:fig11-articulation`). The graph of Fig. 11 is connected, and the point D is its
only articulation point. -/
theorem fig11_articulation : fig11.graph.Connected ∧
    ∀ Q, IsArticulationPoint fig11.graph Q ↔ Q = .D := by
  have hQ : ∀ Q ≠ Point6.D, (fig11.graph.induce {Q}ᶜ).Preconnected := by
    intro Q hQ
    refine preconnected_induce_of_iterate .D
      (fun v ↦ if v = .A then (if Q = .B then .C else .B) else .D) 2 ?_ ?_
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff, fig11, SGraph.graph]
      revert Q; decide
    · revert Q; simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; decide
  refine ⟨?_, fun Q ↦ ⟨fun h ↦ by_contra fun hne ↦ h (hQ Q hne), ?_⟩⟩
  · -- `D` is joined to `C`, and the other points are connected without `C`.
    rw [connected_iff_exists_forall_reachable]
    refine ⟨.D, fun Q ↦ ?_⟩
    by_cases hC : Q = .C
    · subst hC
      refine Adj.reachable ?_
      simp only [fig11, SGraph.graph]; decide
    · exact (hQ .C (by decide) ⟨.D, by simp⟩ ⟨Q, hC⟩).map (Embedding.induce _).toHom
  · rintro rfl
    refine not_preconnected_induce {.A, .B, .C} ?_ (a := .A) (b := .E) (by simp) (by simp) (by simp)
      (by simp)
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_insert_iff, fig11, SGraph.graph]
    decide

set_option synthInstance.maxSize 1024 in
/-- The cycle of Fig. 11 with the line EF is the triangle DEF: it does not pass through A, B or C. -/
theorem fig11_cycle_of_mem {C : Finset (Sym2 Point6)} (hC : C ∈ fig11.cycles)
    (hEF : s(.E, .F) ∈ C) {Q : Point6} (hQ : PassesThrough id C Q) : Q = .D ∨ Q = .E ∨ Q = .F := by
  have hcard := three_le_card_of_mem_cyclesOf hC
  obtain ⟨hsub, n, v, l, hv, hl, hends, hrange⟩ := hC
  rw [card_of_coe_eq_range hl hrange] at hcard
  have hadj (j) : fig11.graph.Adj (v j) (v (j + 1)) := by
    have : l j ∈ fig11.graph.edgeSet := hsub (by rw [hrange]; exact Set.mem_range_self j)
    rwa [show l j = s(v j, v (j + 1)) from hends j] at this
  obtain ⟨i, hi⟩ : s(.E, .F) ∈ Set.range l := by rw [← hrange]; exact hEF
  have hi' : s(v i, v (i + 1)) = s(.E, .F) := (hends i).symm.trans hi
  -- The points before E, F and after them are both D.
  have hnbr : ∀ a b c : Point6, s(a, b) = s(.E, .F) → c ≠ a → fig11.graph.Adj b c → c = .D := by
    simp only [fig11, SGraph.graph]; decide
  have hafter : v (i + 1 + 1) = .D := by
    refine hnbr _ _ _ hi' (fun h ↦ ?_) (hadj (i + 1))
    have := hv h
    rw [add_assoc, add_eq_left, Fin.ext_iff, Fin.val_add] at this
    simp at this
    have h2 : n + 2 ≤ 2 := Nat.le_of_dvd (by lia) (Nat.dvd_of_mod_eq_zero this)
    lia
  have hbefore : v (i - 1) = .D := by
    have hadj' := hadj (i - 1)
    rw [sub_add_cancel] at hadj'
    refine hnbr _ _ _ (Sym2.eq_swap.trans hi') (fun h ↦ ?_) hadj'.symm
    have := hv h
    rw [sub_eq_iff_eq_add, add_assoc, left_eq_add, Fin.ext_iff, Fin.val_add] at this
    simp at this
    have h2 : n + 2 ≤ 2 := Nat.le_of_dvd (by lia) (Nat.dvd_of_mod_eq_zero this)
    lia
  have hn : n = 1 := by
    have := hv (hafter.trans hbefore.symm)
    rw [eq_sub_iff_add_eq, add_assoc, add_assoc, add_eq_left, Fin.ext_iff, Fin.val_add,
      Fin.val_add] at this
    simp at this
    have h3 : n + 2 ≤ 3 := Nat.le_of_dvd (by lia) (Nat.dvd_of_mod_eq_zero this)
    lia
  subst hn
  obtain ⟨k, rfl⟩ : ∃ k, Q = v k := by
    obtain ⟨e, he, hQe⟩ := hQ
    obtain ⟨j, rfl⟩ : e ∈ Set.range l := by rw [← hrange]; exact he
    rw [hends j, Sym2.mem_iff] at hQe
    rcases hQe with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  rcases (by decide : ∀ i k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 1 + 1) i k with rfl | rfl | rfl
  · rcases Sym2.eq_iff.1 hi' with h | h <;> simp [h.1]
  · rcases Sym2.eq_iff.1 hi' with h | h <;> simp [h.2]
  · exact .inl hafter

set_option synthInstance.maxSize 1024 in
/-- **Fig. 11** (`p289:fig11`). The s-graph of Fig. 11 is locally balanced at the points A, B, C, and not
at D, E, F. -/
theorem fig11_balancedAt : ∀ Q, fig11.BalancedAt Q ↔ Q = .A ∨ Q = .B ∨ Q = .C := by
  intro Q
  constructor
  · intro h
    by_contra hQ
    have hC : ({s(.D, .E), s(.E, .F), s(.F, .D)} : Finset (Sym2 Point6)) ∈ fig11.cycles := by
      refine triangle_mem_cyclesOf (G := fig11.graph) Point6.D Point6.E Point6.F ?_
      simp only [fig11, SGraph.graph]; decide
    have := h _ ⟨hC, by
      have : Q = .D ∨ Q = .E ∨ Q = .F := by cases Q <;> simp_all
      simp only [PassesThrough, id]
      rcases this with rfl | rfl | rfl <;> decide⟩
    simp only [SGraph.sign_eq, fig11] at this
    exact absurd this (by decide)
  · rintro hQ C ⟨hC, hCQ⟩
    -- Without the line EF, the signs come from labels of the points.
    have hEF : s(.E, .F) ∉ C := fun h ↦ by
      rcases hQ with rfl | rfl | rfl <;> exact absurd (fig11_cycle_of_mem hC h hCQ) (by decide)
    refine hC.2.cycleSign_eq_one (fun Q ↦ if Q = .A ∨ Q = .B then 1 else -1) ?_
    rintro e he a b rfl
    have hab : fig11.graph.Adj a b := hC.1 he
    have hne : s(a, b) ≠ s(.E, .F) := fun h ↦ hEF (h ▸ he)
    clear he
    revert a b
    simp only [SGraph.sign_eq, fig11, SGraph.graph]
    decide

set_option synthInstance.maxSize 1024 in
/-- **Fig. 11** (`p289:fig11-cycle`). A cycle through A passes through B and through D. The s-graph is
balanced at A, and also at B, but not at D: the theorem on local balance needs its condition on
articulation points. -/
theorem fig11_cycle : (∃ C ∈ fig11.cyclesAt .A, PassesThrough id C .B ∧ PassesThrough id C .D) ∧
    fig11.BalancedAt .A ∧ fig11.BalancedAt .B ∧ ¬fig11.BalancedAt .D := by
  refine ⟨⟨{s(.A, .B), s(.B, .D), s(.D, .C), s(.C, .A)}, ⟨?_, ?_⟩, ?_⟩, ?_, ?_, ?_⟩
  · refine square_mem_cyclesOf (G := fig11.graph) Point6.A Point6.B Point6.D Point6.C ?_
    simp only [fig11, SGraph.graph]; decide
  · simp only [PassesThrough, id]; decide
  · simp only [PassesThrough, id]; decide
  · simp [fig11_balancedAt]
  · simp [fig11_balancedAt]
  · simp [fig11_balancedAt]

/-- An s-graph is **locally `N`-balanced at `P`** if all cycles of length not exceeding `N` and passing
through `P` are positive (p. 289). -/
def SGraph.NBalancedAt (G : SGraph V) (N : ℕ) (P : V) : Prop :=
  AllPositive G.sign {C ∈ G.cyclesAt P | C.card ≤ N}

/-- The **degree of local `N`-balance** (p. 289), defined analogously to the degree of balance. -/
noncomputable def SGraph.degreeNAt (G : SGraph V) (N : ℕ) (P : V) : ℚ :=
  positiveRatio G.sign {C ∈ G.cyclesAt P | C.card ≤ N}

/-- **P. 289** (`p289:local-N`). The degree of local `N`-balance lies between 0 and 1, and is 1 if and only
if the s-graph is locally `N`-balanced at the point, when there is such a cycle. The paper says only that
this degree "can be defined analogously to the degree of balance". -/
theorem SGraph.degreeNAt_spec [Finite V] (G : SGraph V) (N : ℕ) (P : V) :
    G.degreeNAt N P ∈ Set.Icc 0 1 ∧
      ({C ∈ G.cyclesAt P | C.card ≤ N}.Nonempty → (G.degreeNAt N P = 1 ↔ G.NBalancedAt N P)) :=
  have hfin : {C ∈ G.cyclesAt P | C.card ≤ N}.Finite := G.finite_cycles.subset fun _ hC ↦ hC.1.1
  ⟨positiveRatio_mem_Icc _ hfin, positiveRatio_eq_one_iff _ hfin⟩

/-- How the notions of balance relate: an s-graph is balanced exactly when it is locally balanced at every
point, and locally balanced at `P` exactly when it is locally `N`-balanced at `P` for every `N`. This is
a remark on the definitions, not a claim of the paper. -/
theorem SGraph.balanced_iff_forall_balancedAt (G : SGraph V) :
    (G.Balanced ↔ ∀ P, G.BalancedAt P) ∧ ∀ P, G.BalancedAt P ↔ ∀ N, G.NBalancedAt N P := by
  refine ⟨⟨fun h P C hC ↦ h C hC.1, fun h C hC ↦ ?_⟩,
    fun P ↦ ⟨fun h N C hC ↦ h C hC.1, fun h C hC ↦ h C.card C ⟨hC, le_rfl⟩⟩⟩
  obtain ⟨-, n, v, l, -, -, hends, hrange⟩ := id hC
  refine h (v 0) C ⟨hC, l 0, ?_, ?_⟩
  · rw [← Finset.mem_coe, hrange]; exact Set.mem_range_self 0
  · rw [hends 0]; exact Sym2.mem_mk_left _ _

end Cartwright1956
