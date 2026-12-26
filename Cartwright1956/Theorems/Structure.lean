module

public import Cartwright1956.Theorems.Paths

/-! # The structure theorem and its consequences (pp. 286-287) -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **Structure theorem** (`p286:thm-structure`). An s-graph is balanced if and only if its points can be
separated into two mutually exclusive subsets such that each positive line joins two points of the same
subset and each negative line joins points from different subsets. The paper cites Harary (1953),
Theorem 3, for it. -/
theorem structure_theorem (G : SGraph V) : G.Balanced ↔ ∃ E₁ E₂ : Set V, G.IsSeparation E₁ E₂ := by
  rw [G.balanced_iff_harary, External.Harary1953.theorem3 G.disjoint]
  exact ⟨fun ⟨E₁, E₂, h, hpos, hneg⟩ ↦ ⟨E₁, E₂, h, hpos, hneg⟩,
    fun ⟨E₁, E₂, h⟩ ↦ ⟨E₁, E₂, h.isCompl, h.pos, h.neg⟩⟩

/-- An s-graph with subsets that satisfy the condition of the structure theorem is balanced. -/
theorem SGraph.IsSeparation.balanced {G : SGraph V} {E₁ E₂ : Set V} (h : G.IsSeparation E₁ E₂) :
    G.Balanced := (structure_theorem G).2 ⟨E₁, E₂, h⟩

/-- A walk is positive exactly when its two ends are in the same subset. -/
theorem SGraph.IsSeparation.pathSign_eq_one_iff {G : SGraph V} {E₁ E₂ : Set V}
    (hE : G.IsSeparation E₁ E₂) {A B : V} (p : G.graph.Walk A B) :
    G.pathSign p = 1 ↔ (A ∈ E₁ ↔ B ∈ E₁) :=
  External.Harary1953.edgeProd_eq_one_iff hE.isCompl hE.pos hE.neg p

/-- **P. 287** (`p287:empty`). The structure theorem does not preclude that one of the two subsets is
empty: when a graph contains only positive lines, all points and no point are such subsets. -/
theorem isSeparation_univ_empty {G : SGraph V} (h : G.neg = ⊥) : G.IsSeparation Set.univ ∅ where
  isCompl := isCompl_top_bot
  pos _ _ _ := .inl ⟨trivial, trivial⟩
  neg A B hAB := by simp [h] at hAB

/-- **P. 287** (`p287:empty-connected`). When a connected graph contains only positive lines, one of the
two subsets of the structure theorem is empty, however they are chosen. -/
theorem SGraph.IsSeparation.eq_empty_or_eq_empty {G : SGraph V} (hconn : G.graph.Connected) (h : G.neg = ⊥)
    {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂) : E₁ = ∅ ∨ E₂ = ∅ := by
  by_contra hne
  rw [not_or, ← ne_eq, ← ne_eq, Set.ne_empty_iff_nonempty, Set.ne_empty_iff_nonempty] at hne
  obtain ⟨⟨A, hA⟩, B, hB⟩ := hne
  obtain ⟨p⟩ := hconn.preconnected A B
  have hp : G.pathSign p = 1 := by
    refine List.prod_eq_one fun x hx ↦ ?_
    obtain ⟨e, -, rfl⟩ := List.mem_map.1 hx
    simp [SGraph.sign, h]
  have := (hE.pathSign_eq_one_iff p).1 hp |>.1 hA
  exact Set.disjoint_left.1 hE.isCompl.disjoint this hB

/-- A line that joins two points of the same subset is positive, and a line that joins points of
different subsets is negative. -/
theorem SGraph.IsSeparation.line_sign {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂)
    {A B : V} (h : G.graph.Adj A B) :
    ((A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂) → G.pos.Adj A B) ∧
      ((A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁) → G.neg.Adj A B) := by
  have h₂ {C : V} (hC : C ∈ E₂) : C ∉ E₁ := Set.disjoint_right.1 hE.isCompl.disjoint hC
  constructor
  · intro h'
    refine h.resolve_right fun hn ↦ ?_
    have := hE.neg A B hn
    grind
  · intro h'
    refine h.resolve_left fun hp ↦ ?_
    have := hE.pos A B hp
    grind

/-- A walk that joins two points of the same subset is positive, even if it leaves the subset. -/
theorem SGraph.IsSeparation.pathSign_eq_one {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂)
    {A B : V} (p : G.graph.Walk A B) (h : (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)) :
    G.pathSign p = 1 := by
  have h₂ {C : V} (hC : C ∈ E₂) : C ∉ E₁ := Set.disjoint_right.1 hE.isCompl.disjoint hC
  rw [hE.pathSign_eq_one_iff]
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact iff_of_true hA hB
  · exact iff_of_false (h₂ hA) (h₂ hB)

/-- A walk that joins points of different subsets is negative. -/
theorem SGraph.IsSeparation.pathSign_eq_neg_one {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂)
    {A B : V} (p : G.graph.Walk A B) (h : (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) :
    G.pathSign p = -1 := by
  have h₂ {C : V} (hC : C ∈ E₂) : C ∉ E₁ := Set.disjoint_right.1 hE.isCompl.disjoint hC
  refine (Int.units_eq_one_or _).resolve_left fun hp ↦ ?_
  rw [hE.pathSign_eq_one_iff] at hp
  rcases h with ⟨hA, hB⟩ | ⟨hA, hB⟩
  · exact h₂ hB (hp.1 hA)
  · exact h₂ hA (hp.2 hB)

/-- **P. 287** (`p287:cliques`). A balanced group is decomposed into two subgroups, the cliques, within
which the relationships that occur are positive and between which they are negative. The paper reads it
off the structure theorem. -/
theorem SGraph.Balanced.exists_cliques {G : SGraph V} (h : G.Balanced) :
    ∃ E₁ E₂ : Set V, IsCompl E₁ E₂ ∧ ∀ A B, G.graph.Adj A B →
      ((A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂) → G.pos.Adj A B) ∧
      ((A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁) → G.neg.Adj A B) :=
  let ⟨E₁, E₂, hE⟩ := (structure_theorem G).1 h
  ⟨E₁, E₂, hE.isCompl, fun _ _ hAB ↦ hE.line_sign hAB⟩

/-- **P. 287** (`p287:influence-cliques`). In a balanced group any influence from one point to another
within the same clique is positive, even if it passes through individuals outside of the clique, and it
is negative if it goes from a person in one clique to a person in the other. The influence along a path
has the sign of the path, and the cliques are the subsets of the structure theorem. -/
theorem SGraph.Balanced.exists_influence {G : SGraph V} (h : G.Balanced) :
    ∃ E₁ E₂ : Set V, G.IsSeparation E₁ E₂ ∧ ∀ (A B : V) (p : G.graph.Walk A B), p.IsPath →
      ((A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂) → G.pathSign p = 1) ∧
      ((A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁) → G.pathSign p = -1) :=
  let ⟨E₁, E₂, hE⟩ := (structure_theorem G).1 h
  ⟨E₁, E₂, hE, fun _ _ p _ ↦ ⟨hE.pathSign_eq_one p, hE.pathSign_eq_neg_one p⟩⟩

end Cartwright1956
