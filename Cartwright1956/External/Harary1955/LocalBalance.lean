module

public import Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd
public import Cartwright1956.Basic.Combinatorics.SimpleGraph.FirstHit

/-! # Harary (1955): the theorem on local balance

F. Harary, *On local balance and N-balance in signed graphs*, Michigan Mathematical Journal 3
(1955-56), 37-41, <https://doi.org/10.1307/mmj/1031710532>. The theorem is stated as Cartwright and
Harary (1956, p. 289) state it. The lines have the signs `σ`, and the signed graph is locally balanced at
a point if all cycles through it are positive.

The proof finds a path through `P` that joins two points of a given cycle through `Q` and meets that
cycle nowhere else. The path and each of the two arcs of the cycle form a cycle through `P`, which is
positive, so the two arcs have the same sign and the cycle is positive. -/

@[expose] public section

namespace External.Harary1955

open SimpleGraph Walk

variable {V : Type*} {G : SimpleGraph V}

/-- If a path through `P` joins two points of a cycle and meets it nowhere else, and all cycles through
`P` are positive, then the cycle is positive. -/
theorem edgeProd_eq_one_of_path (σ : Sym2 V → ℤˣ) {P Q x y : V}
    (hP : ∀ (u : V) (p : G.Walk u u), p.IsCycle → P ∈ p.support → p.edgeProd σ = 1)
    {c : G.Walk Q Q} (hc : c.IsCycle) (hx : x ∈ c.support) (hy : y ∈ c.support) (hxy : x ≠ y)
    {b : G.Walk x y} (hb : b.IsPath) (hPb : P ∈ b.support)
    (hbc : ∀ z ∈ b.support, z ∈ c.support → z = x ∨ z = y) : c.edgeProd σ = 1 := by
  classical
  by_cases hPc : P ∈ c.support
  · exact hP Q c hc hPc
  have hPx : P ≠ x := fun h ↦ hPc (h ▸ hx)
  have hPy : P ≠ y := fun h ↦ hPc (h ▸ hy)
  have hlen := one_lt_length_of_mem_support hPb hPx hPy
  have hc' : (c.rotate x hx).IsCycle := (isCycle_rotate hx).2 hc
  have hy' : y ∈ (c.rotate x hx).support := (c.mem_support_rotate_iff x hx).2 hy
  have hspec := (c.rotate x hx).take_spec hy'
  set c₁ := (c.rotate x hx).takeUntil y hy' with hc₁
  set c₂ := (c.rotate x hx).dropUntil y hy' with hc₂
  have hs₁ : ∀ z ∈ c₁.support, z ∈ c.support := fun z hz ↦
    (c.mem_support_rotate_iff x hx).1 (support_takeUntil_subset_support _ _ hz)
  have hs₂ : ∀ z ∈ c₂.support, z ∈ c.support := fun z hz ↦
    (c.mem_support_rotate_iff x hx).1 (support_dropUntil_subset_support _ _ hz)
  have hp₁ : c₁.IsPath := hc'.isPath_takeUntil hy'
  have hp₂ : c₂.IsPath := by
    rw [← hspec] at hc'
    exact hc'.isPath_of_append_right fun h ↦ hxy h.eq
  have h₁ := hP x (b.append c₂) (hb.isCycle_append_of_forall hp₂
    (fun z hz hz' ↦ hbc z hz (hs₂ z hz')) (.inl hlen)) (support_subset_support_append_left _ _ hPb)
  have h₂ := hP x (c₁.append b.reverse) (hp₁.isCycle_append_of_forall hb.reverse
    (fun z hz hz' ↦ hbc z (by simpa using hz') (hs₁ z hz)) (.inr (by simpa using hlen)))
    (support_subset_support_append_right _ _ (by simpa using hPb))
  rw [← edgeProd_rotate σ c hx, ← hspec, edgeProd_append]
  rw [edgeProd_append] at h₁ h₂
  rw [edgeProd_reverse] at h₂
  calc c₁.edgeProd σ * c₂.edgeProd σ
      = (c₁.edgeProd σ * b.edgeProd σ) * (b.edgeProd σ * c₂.edgeProd σ) := by
        rw [mul_assoc, ← mul_assoc (b.edgeProd σ), Int.units_mul_self, one_mul]
    _ = 1 := by rw [h₁, h₂, one_mul]

/-- Two points of a cycle are joined by a path in the cycle through any third point of it. -/
theorem exists_arc {A P r Q : V} {z : G.Walk A A} (hz : z.IsCycle) (hP : P ∈ z.support)
    (hr : r ∈ z.support) (hQ : Q ∈ z.support) (hrQ : r ≠ Q) :
    ∃ e : G.Walk r Q, e.IsPath ∧ P ∈ e.support ∧ e.support ⊆ z.support := by
  classical
  have hz' : (z.rotate r hr).IsCycle := (isCycle_rotate hr).2 hz
  have hQ' : Q ∈ (z.rotate r hr).support := (z.mem_support_rotate_iff r hr).2 hQ
  have hP' : P ∈ (z.rotate r hr).support := (z.mem_support_rotate_iff r hr).2 hP
  have hspec := (z.rotate r hr).take_spec hQ'
  rw [← hspec, mem_support_append_iff] at hP'
  rcases hP' with hP' | hP'
  · exact ⟨_, hz'.isPath_takeUntil hQ', hP', fun y hy ↦
      (z.mem_support_rotate_iff r hr).1 (support_takeUntil_subset_support _ _ hy)⟩
  · refine ⟨((z.rotate r hr).dropUntil Q hQ').reverse, ?_, by simpa using hP', fun y hy ↦ ?_⟩
    · rw [← hspec] at hz'
      exact (hz'.isPath_of_append_right fun h ↦ hrQ h.eq).reverse
    · exact (z.mem_support_rotate_iff r hr).1
        (support_dropUntil_subset_support _ hQ' (by simpa using hy))

/-- **The theorem on local balance** (`harary1955:local-balance`). If a connected signed graph `G` is
balanced at `P`, and `Q` is a point on a cycle passing through `P`, where `Q` is not an articulation
point, then `G` is also balanced at `Q`. The other hypotheses imply that `G` is connected: `Q` is on a
cycle, and the graph without `Q` is connected.

The argument is not Harary's, whose article was not read. Let `c` be a cycle through `Q` but not `P`. The two
arcs, from `P`, of a cycle `z` through `P` and `Q` give a path through `P` that joins two points of `c` and
meets `c` nowhere else, or else `c` and `z` meet only in `Q`. In the second case a path that avoids `Q` joins `z`
to `c`, and an arc of `z` through `P` continues it to `Q`. Then `edgeProd_eq_one_of_path` applies. -/
theorem localBalance (σ : Sym2 V → ℤˣ) {P Q : V}
    (hP : ∀ p : G.Walk P P, p.IsCycle → p.edgeProd σ = 1)
    (hPQ : ∃ z : G.Walk P P, z.IsCycle ∧ Q ∈ z.support) (hQ : (G.induce {Q}ᶜ).Preconnected)
    (c : G.Walk Q Q) (hc : c.IsCycle) : c.edgeProd σ = 1 := by
  classical
  have hP' (u : V) (p : G.Walk u u) (hp : p.IsCycle) (hu : P ∈ p.support) : p.edgeProd σ = 1 := by
    rw [← edgeProd_rotate σ p hu]
    exact hP _ ((isCycle_rotate hu).2 hp)
  by_cases hPc : P ∈ c.support
  · exact hP' Q c hc hPc
  obtain ⟨z, hz, hQz⟩ := hPQ
  have hPQ : P ≠ Q := fun h ↦ hPc (h ▸ c.start_mem_support)
  have hQc : Q ∈ {y | y ∈ c.support} := c.start_mem_support
  -- The two arcs of `z` from `P` to `Q`, up to the first point of `c` on each.
  have hspec := z.take_spec hQz
  set a₁ := z.takeUntil Q hQz with ha₁
  set a₂ := z.dropUntil Q hQz with ha₂
  have hp₁ : a₁.IsPath := hz.isPath_takeUntil hQz
  have hp₂ : a₂.IsPath := by
    rw [← hspec] at hz
    exact hz.isPath_of_append_right fun h ↦ hPQ h.eq
  have harcs (y : V) (h₁ : y ∈ a₁.support) (h₂ : y ∈ a₂.support) : y = P ∨ y = Q := by
    by_contra hne
    rw [not_or] at hne
    have hnd := hz.support_nodup
    rw [← hspec, tail_support_append, List.nodup_append'] at hnd
    rw [← a₁.cons_tail_support, List.mem_cons] at h₁
    rw [← a₂.cons_tail_support, List.mem_cons] at h₂
    exact hnd.2.2 (h₁.resolve_left hne.1) (h₂.resolve_left hne.2)
  obtain ⟨x₁, hx₁, b₁, hb₁, hba₁, hbc₁, hQ₁⟩ := hp₁.exists_first_mem {y | y ∈ c.support} hQc
  obtain ⟨x₂, hx₂, b₂, hb₂, hba₂, hbc₂, hQ₂⟩ :=
    hp₂.reverse.exists_first_mem {y | y ∈ c.support} hQc
  have hba₂' (y : V) (hy : y ∈ b₂.support) : y ∈ a₂.support := by simpa using hba₂ hy
  by_cases hx : x₁ = x₂
  · -- Both arcs meet `c` only at `Q`. A path that avoids `Q` joins `P` to another point of `c`.
    have hx₁Q : x₁ = Q :=
      (harcs x₁ (hba₁ b₁.end_mem_support) (hba₂' _ (hx ▸ b₂.end_mem_support))).resolve_left
        fun h ↦ hPc (h ▸ hx₁)
    have hzc (y : V) (hy : y ∈ z.support) (hyc : y ∈ c.support) : y = Q := by
      rw [← hspec, mem_support_append_iff] at hy
      rcases hy with hy | hy
      · exact (hbc₁ y (hQ₁ hx₁Q ▸ hy) hyc).trans hx₁Q
      · refine (hbc₂ y ?_ hyc).trans (hx ▸ hx₁Q)
        rw [hQ₂ (hx ▸ hx₁Q)]
        simpa using hy
    obtain ⟨w, hw, hwQ⟩ : ∃ w : G.Walk P c.snd, w.IsPath ∧ Q ∉ w.support := by
      obtain ⟨w⟩ := hQ ⟨P, hPQ⟩ ⟨c.snd, (c.adj_snd hc.not_nil).ne'⟩
      let w' : G.Walk P c.snd := w.map (Embedding.induce _).toHom
      have hs : w'.support = w.support.map Subtype.val := Walk.support_map _ _
      refine ⟨w'.bypass, w'.bypass_isPath, fun h ↦ ?_⟩
      obtain ⟨y, -, hy⟩ := List.mem_map.1 (hs ▸ support_bypass_subset_support _ h)
      exact y.2 hy
    obtain ⟨x, hx, w₁, hw₁, hww₁, hwc₁, -⟩ :=
      hw.exists_first_mem {y | y ∈ c.support} (c.getVert_mem_support 1)
    obtain ⟨r, hr, d, hd, hdw, hdz, -⟩ :=
      hw₁.reverse.exists_first_mem {y | y ∈ z.support} z.start_mem_support
    have hdw' (y : V) (hy : y ∈ d.support) : y ∈ w₁.support := by simpa using hdw hy
    have hQd : Q ∉ d.support := fun h ↦ hwQ (hww₁ (hdw' Q h))
    have hrQ : r ≠ Q := fun h ↦ hQd (h ▸ d.end_mem_support)
    have hxQ : x ≠ Q := fun h ↦ hQd (h ▸ d.start_mem_support)
    obtain ⟨e, he, hPe, hez⟩ := exists_arc hz z.start_mem_support hr hQz hrQ
    refine edgeProd_eq_one_of_path σ hP' hc hx c.start_mem_support hxQ
      (hd.append_of_forall_eq he fun y hy hy' ↦ hdz y hy (hez hy'))
      (support_subset_support_append_right _ _ hPe) fun y hy hyc ↦ ?_
    rcases (mem_support_append_iff _ _).1 hy with hy | hy
    · exact .inl (hwc₁ y (hdw' y hy) hyc)
    · exact .inr (hzc y (hez hy) hyc)
  · -- The two arcs form a path through `P` that meets `c` only at its ends.
    refine edgeProd_eq_one_of_path σ hP' hc hx₁ hx₂ hx
      (hb₁.reverse.append_of_forall_eq hb₂ fun y hy hy' ↦ ?_)
      (support_subset_support_append_right _ _ b₂.start_mem_support) fun y hy hyc ↦ ?_
    · have hy : y ∈ b₁.support := by simpa using hy
      refine (harcs y (hba₁ hy) (hba₂' y hy')).resolve_right fun h ↦ hx ?_
      rw [← hbc₁ y hy (h ▸ hQc), ← hbc₂ y hy' (h ▸ hQc)]
    · rcases (mem_support_append_iff _ _).1 hy with hy | hy
      · exact .inl (hbc₁ y (by simpa using hy) hyc)
      · exact .inr (hbc₂ y hy hyc)

end External.Harary1955
