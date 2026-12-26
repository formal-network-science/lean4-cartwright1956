module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Int.Order.Units

/-! # The product of labels along a walk

`SimpleGraph.Walk.edgeProd σ p` is the product of the labels `σ e` of the edges of the walk `p`. For
labels in `ℤˣ`, that is, for a signed graph, the product along every closed walk is `1` as soon as it is
`1` along every cycle (`edgeProd_eq_one_of_forall_isCycle`). -/

@[expose] public section

namespace SimpleGraph.Walk

variable {V M : Type*} {G : SimpleGraph V}

section Monoid

variable [Monoid M]

/-- The product of the labels `σ e` of the edges of a walk, in order. For labels `1` and `-1` it is the
sign of the walk. -/
def edgeProd (σ : Sym2 V → M) {u v : V} (p : G.Walk u v) : M := (p.edges.map σ).prod

variable (σ : Sym2 V → M) {u v w : V}

@[simp]
theorem edgeProd_nil : (nil : G.Walk u u).edgeProd σ = 1 := by simp [edgeProd]

@[simp]
theorem edgeProd_cons (h : G.Adj u v) (p : G.Walk v w) :
    (cons h p).edgeProd σ = σ s(u, v) * p.edgeProd σ := by simp [edgeProd]

@[simp]
theorem edgeProd_append (p : G.Walk u v) (q : G.Walk v w) :
    (p.append q).edgeProd σ = p.edgeProd σ * q.edgeProd σ := by simp [edgeProd]

end Monoid

section CommMonoid

variable [CommMonoid M] (σ : Sym2 V → M) {u v w : V}

@[simp]
theorem edgeProd_reverse (p : G.Walk u v) : p.reverse.edgeProd σ = p.edgeProd σ := by
  simp [edgeProd, List.prod_reverse]

theorem edgeProd_rotate [DecidableEq V] (p : G.Walk v v) (h : u ∈ p.support) :
    (p.rotate u h).edgeProd σ = p.edgeProd σ :=
  ((p.rotate_edges u h).perm.map σ).prod_eq

end CommMonoid

section Sign

variable (σ : Sym2 V → ℤˣ) {u v : V}

/-- If every cycle has the product `1`, then removing the detours of a walk does not change its
product. -/
theorem edgeProd_bypass [DecidableEq V]
    (h : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.edgeProd σ = 1) (p : G.Walk u v) :
    p.bypass.edgeProd σ = p.edgeProd σ := by
  induction p with
  | nil => simp [bypass]
  | @cons u v w huv p ih =>
    rw [edgeProd_cons, ← ih, bypass]
    dsimp only
    split_ifs with hu
    · have hp := p.bypass_isPath
      have key : σ s(u, v) * (p.bypass.takeUntil u hu).edgeProd σ = 1 := by
        by_cases he : s(v, u) ∈ (p.bypass.takeUntil u hu).edges
        · rw [(hp.takeUntil hu).eq_adj_toWalk_of_mem_edges he]
          simp [Adj.toWalk, Sym2.eq_swap (a := v) (b := u), Int.units_mul_self]
        · rw [← edgeProd_cons σ huv]
          refine h u _ ((cons_isCycle_iff _ _).2 ⟨hp.takeUntil hu, ?_⟩)
          rwa [Sym2.eq_swap]
      conv_rhs => rw [← p.bypass.take_spec hu, edgeProd_append, ← mul_assoc, key, one_mul]
    · rw [edgeProd_cons]

/-- If every cycle has the product `1`, then so has every closed walk. -/
theorem edgeProd_eq_one_of_forall_isCycle
    (h : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.edgeProd σ = 1) (p : G.Walk u u) :
    p.edgeProd σ = 1 := by
  classical
  rw [← edgeProd_bypass σ h, (isPath_iff_nil.1 p.bypass_isPath).eq_nil, edgeProd_nil]

/-- If every cycle has the product `1`, then two walks with the same ends have the same product. -/
theorem edgeProd_eq_of_forall_isCycle
    (h : ∀ (u : V) (p : G.Walk u u), p.IsCycle → p.edgeProd σ = 1) (p q : G.Walk u v) :
    p.edgeProd σ = q.edgeProd σ := by
  have := edgeProd_eq_one_of_forall_isCycle σ h (p.append q.reverse)
  rw [edgeProd_append, edgeProd_reverse] at this
  rw [← inv_eq_of_mul_eq_one_right this, Int.units_inv_eq_self]

end Sign

end SimpleGraph.Walk
