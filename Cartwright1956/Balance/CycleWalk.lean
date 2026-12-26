module

public import Cartwright1956.Defs
public import Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd

/-! # The cycles of an s-graph are the cycles of Mathlib

A cycle of an s-graph is a set of lines (`SGraph.cycles`). It is the set of lines of a closed walk
without repeated points, `SimpleGraph.Walk.IsCycle` in Mathlib. -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

variable {V : Type*}

/-- The points `v 0, v 1, …, v m` of a cycle are the points of a path. -/
theorem exists_path_of_cycle {G : SimpleGraph V} {n : ℕ} {v : Fin (n + 2) → V}
    (hv : Function.Injective v) (hadj : ∀ i, G.Adj (v i) (v (i + 1))) (m : ℕ) (hm : m < n + 2) :
    ∃ p : G.Walk (v 0) (v ⟨m, hm⟩), p.IsPath ∧ p.length = m ∧
      (∀ x ∈ p.support, ∃ i : Fin (n + 2), i.val ≤ m ∧ x = v i) ∧
      ∀ e, e ∈ p.edges ↔ ∃ i : Fin (n + 2), i.val < m ∧ e = s(v i, v (i + 1)) := by
  induction m with
  | zero => exact ⟨.nil, by simp, by simp, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨p, hp, hlen, hsupp, hedges⟩ := ih (by lia)
    have hsucc : (⟨m, by lia⟩ + 1 : Fin (n + 2)) = ⟨m + 1, hm⟩ := by
      ext; simp [Fin.val_add, Nat.mod_eq_of_lt hm]
    have h : G.Adj (v ⟨m, by lia⟩) (v ⟨m + 1, hm⟩) := hsucc ▸ hadj ⟨m, by lia⟩
    refine ⟨p.concat h, hp.concat (fun hmem ↦ ?_) h, by simp [hlen], fun x hx ↦ ?_, fun e ↦ ?_⟩
    · obtain ⟨i, hi, hvi⟩ := hsupp _ hmem
      have := congrArg Fin.val (hv hvi)
      simp only at this
      lia
    · rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | rfl
      · obtain ⟨i, hi, rfl⟩ := hsupp x hx
        exact ⟨i, by lia, rfl⟩
      · exact ⟨_, le_rfl, rfl⟩
    · rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton, hedges]
      constructor
      · rintro (⟨i, hi, rfl⟩ | rfl)
        · exact ⟨i, by lia, rfl⟩
        · exact ⟨⟨m, by lia⟩, by simp, by rw [hsucc]⟩
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
        · exact .inl ⟨i, hi, rfl⟩
        · obtain rfl : i = ⟨m, by lia⟩ := Fin.ext hi
          exact .inr (by rw [hsucc])

/-- The number of lines of a cycle is its number of points. -/
theorem card_of_coe_eq_range {L : Type*} {n : ℕ} {l : Fin n → L} (hl : Function.Injective l)
    {C : Finset L} (hC : (C : Set L) = Set.range l) : C.card = n := by
  classical
  have : C = Finset.univ.image l := by ext; simp [← Finset.mem_coe, hC]
  rw [this, Finset.card_image_of_injective _ hl, Finset.card_univ, Fintype.card_fin]

/-- **P. 283** (`p283:cycle`). The cycles of an s-graph are the sets of lines of the walks that are
cycles in Mathlib's sense. The length of the walk is the number of lines. -/
theorem mem_cycles_iff_exists_walk {G : SGraph V} {C : Finset (Sym2 V)} :
    C ∈ G.cycles ↔ ∃ (A : V) (p : G.graph.Walk A A),
      p.IsCycle ∧ (C : Set (Sym2 V)) = {e | e ∈ p.edges} ∧ C.card = p.length := by
  constructor
  · rintro ⟨hsub, n, v, l, hv, hl, hends, hC⟩
    simp only [id] at hends
    have hadj (i) : G.graph.Adj (v i) (v (i + 1)) := by
      rw [← mem_edgeSet, ← hends i]
      exact hsub (hC ▸ Set.mem_range_self i)
    obtain ⟨p, hp, hlen, -, hedges⟩ := exists_path_of_cycle hv hadj (n + 1) (by lia)
    have hlast : (⟨n + 1, by lia⟩ + 1 : Fin (n + 2)) = 0 := by ext; simp [Fin.val_add]
    have h : G.graph.Adj (v ⟨n + 1, by lia⟩) (v 0) := hlast ▸ hadj ⟨n + 1, by lia⟩
    have hll : l ⟨n + 1, by lia⟩ = s(v ⟨n + 1, by lia⟩, v 0) := by rw [hends, hlast]
    refine ⟨_, .cons h p, (Walk.cons_isCycle_iff _ _).2 ⟨hp, fun hmem ↦ ?_⟩, ?_, ?_⟩
    · obtain ⟨i, hi, he⟩ := (hedges _).1 hmem
      rw [← hll, ← hends i] at he
      have := congrArg Fin.val (hl he)
      simp only at this
      lia
    · ext e
      simp only [hC, Set.mem_range, Set.mem_ofPred_eq, Walk.edges_cons, List.mem_cons, hedges]
      constructor
      · rintro ⟨i, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hi | hi
        · exact .inr ⟨i, hi, hends i⟩
        · obtain rfl : i = ⟨n + 1, by lia⟩ := Fin.ext hi
          exact .inl hll
      · rintro (rfl | ⟨i, -, rfl⟩)
        · exact ⟨_, hll⟩
        · exact ⟨i, hends i⟩
    · rw [card_of_coe_eq_range hl hC, Walk.length_cons, hlen]
  · rintro ⟨A, p, hp, hC, hcard⟩
    refine ⟨fun e he ↦ p.edges_subset_edgeSet (by simpa [hC] using he), ?_⟩
    obtain ⟨n, hn⟩ : ∃ n, p.length = n + 2 := ⟨p.length - 2, by have := hp.three_le_length; lia⟩
    have hvert (i : Fin (n + 2)) : p.getVert (i + 1 : Fin (n + 2)).val = p.getVert (i.val + 1) := by
      rcases Nat.lt_succ_iff_lt_or_eq.1 i.isLt with hi | hi
      · rw [Fin.val_add]
        simp [Nat.mod_eq_of_lt (show i.val + 1 < n + 2 by lia)]
      · obtain rfl : i = ⟨n + 1, by lia⟩ := Fin.ext hi
        simp [Fin.val_add, ← hn]
    have hget (i : ℕ) (hi : i < p.edges.length) :
        p.edges[i] = s(p.getVert i, p.getVert (i + 1)) := by
      simp [Walk.edges, Walk.darts_getElem_eq_getVert]
    have hlen : p.edges.length = n + 2 := by rw [Walk.length_edges, hn]
    refine ⟨n, fun i ↦ p.getVert i, fun i ↦ p.edges[i.val]'(by lia), fun i j hij ↦ ?_,
      fun i j hij ↦ ?_, fun i ↦ ?_, ?_⟩
    · exact Fin.ext (hp.getVert_injOn' (by simp [hn]) (by simp [hn]) hij)
    · exact Fin.ext ((List.Nodup.getElem_inj_iff hp.edges_nodup).1 hij)
    · simp only [id, hget, hvert]
    · ext e
      simp only [hC, Set.mem_ofPred_eq, List.mem_iff_getElem, Set.mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨⟨i, by lia⟩, rfl⟩
      · rintro ⟨i, rfl⟩
        exact ⟨i, by lia, rfl⟩

/-- The sign of a cycle is the product of the signs of the lines of the walk. -/
theorem cycleSign_eq_edgeProd {G : SimpleGraph V} (σ : Sym2 V → ℤˣ) {C : Finset (Sym2 V)} {A : V}
    {p : G.Walk A A} (hp : p.IsCycle) (hC : (C : Set (Sym2 V)) = {e | e ∈ p.edges}) :
    cycleSign σ C = p.edgeProd σ := by
  classical
  have : C = p.edges.toFinset := by ext; simp [← Finset.mem_coe, hC]
  rw [cycleSign, this, List.prod_toFinset _ hp.edges_nodup, Walk.edgeProd]

/-- A closed walk that is a cycle gives a cycle of the s-graph. -/
theorem SGraph.toFinset_mem_cycles [DecidableEq V] {G : SGraph V} {A : V} {p : G.graph.Walk A A}
    (hp : p.IsCycle) : p.edges.toFinset ∈ G.cycles :=
  mem_cycles_iff_exists_walk.2 ⟨A, p, hp, by ext; simp, by
    rw [List.toFinset_card_of_nodup hp.edges_nodup, Walk.length_edges]⟩

/-- An s-graph is balanced exactly when the product of the signs along each closed walk that is a cycle
is `1`. -/
theorem SGraph.balanced_iff_forall_isCycle {G : SGraph V} :
    G.Balanced ↔ ∀ (A : V) (p : G.graph.Walk A A), p.IsCycle → p.edgeProd G.sign = 1 := by
  classical
  refine ⟨fun h A p hp ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [← cycleSign_eq_edgeProd G.sign hp (C := p.edges.toFinset) (by ext; simp)]
    exact h _ (G.toFinset_mem_cycles hp)
  · obtain ⟨A, p, hp, hC, -⟩ := mem_cycles_iff_exists_walk.1 hC
    rw [cycleSign_eq_edgeProd G.sign hp hC, h A p hp]

end Cartwright1956
