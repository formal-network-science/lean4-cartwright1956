module

public import Mathlib.Combinatorics.SimpleGraph.Paths

/-! # The part of a path before it enters a set -/

@[expose] public section

namespace SimpleGraph.Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A path whose last vertex is in `S` has an initial part that meets `S` only in its own last vertex. If
that vertex is the last one of the path, the part is the whole path. -/
theorem IsPath.exists_first_mem {u v : V} {p : G.Walk u v} (hp : p.IsPath) (S : Set V) (hv : v ∈ S) :
    ∃ x ∈ S, ∃ q : G.Walk u x, q.IsPath ∧ q.support ⊆ p.support ∧ (∀ y ∈ q.support, y ∈ S → y = x) ∧
      (x = v → q.support = p.support) := by
  induction p with
  | nil => exact ⟨_, hv, Walk.nil, by simp, by simp, by simp, by simp⟩
  | @cons u w v h p ih =>
    obtain ⟨hp', hu⟩ := (cons_isPath_iff h p).1 hp
    by_cases huS : u ∈ S
    · refine ⟨u, huS, Walk.nil, by simp, by simp, by simp, ?_⟩
      rintro rfl
      exact absurd p.end_mem_support hu
    · obtain ⟨x, hx, q, hq, hqp, hqS, hxv⟩ := ih hp' hv
      refine ⟨x, hx, cons h q, hq.cons fun hmem ↦ hu (hqp hmem), ?_, ?_, fun hxv' ↦ ?_⟩
      · rw [support_cons, support_cons]
        exact List.cons_subset_cons u hqp
      · intro y hy hyS
        rw [support_cons, List.mem_cons] at hy
        rcases hy with rfl | hy
        · exact absurd hyS huS
        · exact hqS y hy hyS
      · rw [support_cons, support_cons, hxv hxv']

/-- The first vertex of a path does not come again. -/
theorem IsPath.start_notMem_tail_support {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    u ∉ p.support.tail := by
  have := hp.support_nodup
  rw [← p.cons_tail_support, List.nodup_cons] at this
  exact this.1

/-- Two paths that meet only where the first ends and the second starts form a path. -/
theorem IsPath.append_of_forall_eq {u v w : V} {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ y ∈ p.support, y ∈ q.support → y = v) : (p.append q).IsPath := by
  rw [isPath_def, support_append, List.nodup_append']
  refine ⟨hp.support_nodup, hq.support_nodup.tail, fun y hyp hyq ↦ ?_⟩
  obtain rfl := h y hyp (List.mem_of_mem_tail hyq)
  exact hq.start_notMem_tail_support hyq

/-- Two paths with the same ends, in opposite directions, that meet nowhere else form a cycle, unless
both are a single edge. -/
theorem IsPath.isCycle_append_of_forall {u v : V} {p : G.Walk u v} {q : G.Walk v u} (hp : p.IsPath)
    (hq : q.IsPath) (h : ∀ y ∈ p.support, y ∈ q.support → y = u ∨ y = v)
    (hn : 1 < p.length ∨ 1 < q.length) : (p.append q).IsCycle := by
  refine hp.isCycle_append hq (fun y hyp hyq ↦ ?_) hn
  rcases h y (List.mem_of_mem_tail hyp) (List.mem_of_mem_tail hyq) with rfl | rfl
  · exact hp.start_notMem_tail_support hyp
  · exact hq.start_notMem_tail_support hyq

/-- A path through a vertex other than its ends has at least two edges. -/
theorem one_lt_length_of_mem_support {u v x : V} {p : G.Walk u v} (hx : x ∈ p.support) (hu : x ≠ u)
    (hv : x ≠ v) : 1 < p.length := by
  match p with
  | .nil => simp_all
  | .cons _ .nil => simp_all
  | .cons _ (.cons _ _) => simp

end SimpleGraph.Walk
