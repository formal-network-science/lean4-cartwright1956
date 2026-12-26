module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # Criteria for an induced graph to be connected, or not -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {s : Set V}

/-- If `f` moves each vertex of `s` other than `r` along an edge in `s`, and `n` moves lead every vertex
of `s` to `r`, then the graph induced on `s` is preconnected. -/
theorem preconnected_induce_of_iterate (r : V) (f : V → V) (n : ℕ)
    (h : ∀ v ∈ s, v = r ∨ (f v ∈ s ∧ G.Adj v (f v))) (hn : ∀ v ∈ s, f^[n] v = r) :
    (G.induce s).Preconnected := by
  have key : ∀ m v, v ∈ s → f^[m] v = r → ∃ (hv : v ∈ s) (hr : r ∈ s),
      (G.induce s).Reachable ⟨v, hv⟩ ⟨r, hr⟩ := by
    intro m
    induction m with
    | zero =>
      rintro v hv rfl
      exact ⟨hv, hv, .refl _⟩
    | succ m ih =>
      intro v hv hvr
      rcases h v hv with rfl | ⟨hfv, hadj⟩
      · exact ⟨hv, hv, .refl _⟩
      · obtain ⟨_, hr, hreach⟩ := ih (f v) hfv (by rwa [Function.iterate_succ_apply] at hvr)
        exact ⟨hv, hr, .trans (Adj.reachable (by simpa using hadj)) hreach⟩
  rintro ⟨v, hv⟩ ⟨w, hw⟩
  obtain ⟨_, _, h₁⟩ := key n v hv (hn v hv)
  obtain ⟨_, _, h₂⟩ := key n w hw (hn w hw)
  exact h₁.trans h₂.symm

/-- If no edge in `s` leaves `t`, and `s` has vertices in `t` and outside `t`, then the graph induced on
`s` is not preconnected. -/
theorem not_preconnected_induce (t : Set V) (h : ∀ v ∈ s, ∀ w ∈ s, G.Adj v w → v ∈ t → w ∈ t)
    {a b : V} (ha : a ∈ s) (hat : a ∈ t) (hb : b ∈ s) (hbt : b ∉ t) :
    ¬(G.induce s).Preconnected := by
  intro hconn
  obtain ⟨p⟩ := hconn ⟨a, ha⟩ ⟨b, hb⟩
  have key : ∀ {x y : s} (_ : (G.induce s).Walk x y), x.1 ∈ t → y.1 ∈ t := by
    intro x y p
    induction p with
    | nil => exact id
    | @cons x z y hadj _ ih => exact fun hx ↦ ih (h x x.2 z z.2 (by simpa using hadj) hx)
  exact hbt (key p hat)

end SimpleGraph
