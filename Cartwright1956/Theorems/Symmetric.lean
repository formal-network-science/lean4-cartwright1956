module

public import Cartwright1956.Balance.Signs
public import Cartwright1956.Theorems.Structure

/-! # Symmetric relations in s-digraphs (p. 290)

"By stating the definition of balance in terms of s-digraphs, we are able to include in one conceptual
scheme both symmetric and unsymmetric relationships" (p. 290). -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **P. 290** (`p290:three-situations`). Two distinct points are in exactly one of three situations: a
positive line joins them, a negative line, or no line. -/
theorem three_situations (G : SGraph V) (A B : V) :
    (G.pos.Adj A B ∧ ¬G.neg.Adj A B ∧ G.graph.Adj A B) ∨
      (¬G.pos.Adj A B ∧ G.neg.Adj A B ∧ G.graph.Adj A B) ∨
      (¬G.pos.Adj A B ∧ ¬G.neg.Adj A B ∧ ¬G.graph.Adj A B) := by
  have h : G.pos.Adj A B → ¬G.neg.Adj A B := fun h h' ↦ SimpleGraph.disjoint_left.1 G.disjoint A B h h'
  have h' : G.graph.Adj A B ↔ G.pos.Adj A B ∨ G.neg.Adj A B := Iff.rfl
  tauto

/-- The s-digraph of a symmetric relation: a line AB of the s-graph gives the two directed lines AB and
BA, with its sign. -/
def SGraph.toSDigraph (G : SGraph V) : SDigraph V where
  pos := {l | G.pos.Adj l.1 l.2}
  neg := {l | G.neg.Adj l.1 l.2}
  ne_of_mem := by rintro l (h | h) <;> exact h.ne
  disjoint := Set.disjoint_left.2 fun l ↦ SimpleGraph.disjoint_left.1 G.disjoint l.1 l.2

/-- **P. 290** (`p290:symmetric`). For a symmetric relation, balance as an s-digraph is balance as an
s-graph. The paper says only that s-digraphs include symmetric and unsymmetric relationships "in one
conceptual scheme". -/
theorem SGraph.toSDigraph_balanced_iff (G : SGraph V) : G.toSDigraph.Balanced ↔ G.Balanced := by
  classical
  have hsign (l : V × V) : G.toSDigraph.sign l = G.sign s(l.1, l.2) := rfl
  constructor
  · rintro h C ⟨hsub, n, v, l, hv, hl, hends, hC⟩
    have hinj : Function.Injective fun i ↦ (v i, v (i + 1)) := fun i j hij ↦
      hv (congrArg Prod.fst hij)
    have := h (Finset.univ.image fun i ↦ (v i, v (i + 1)))
      ⟨?_, n, v, _, hv, hinj, fun i ↦ rfl, by simp⟩
    · rw [cycleSign_eq_prod hinj _ (by simp)] at this
      rw [cycleSign_eq_prod hl _ hC, ← this]
      exact Finset.prod_congr rfl fun i _ ↦ by rw [hsign, ← hends i]; rfl
    · rintro x hx
      obtain ⟨i, rfl⟩ : x ∈ Set.range fun i ↦ (v i, v (i + 1)) := by simpa using hx
      have : l i ∈ G.graph.edgeSet := hsub (by rw [hC]; exact Set.mem_range_self i)
      rw [show l i = s(v i, v (i + 1)) from hends i] at this
      exact this
  · intro h
    obtain ⟨E₁, E₂, hE⟩ := (structure_theorem G).1 h
    have h₂ {C : V} (hC : C ∈ E₂) : C ∉ E₁ := Set.disjoint_right.1 hE.isCompl.disjoint hC
    rintro C ⟨hsub, hC⟩
    refine hC.cycleSign_eq_one (fun Q ↦ if Q ∈ E₁ then 1 else -1) ?_
    rintro ⟨P, R⟩ hl A B hAB
    have key : G.sign s(P, R) = (if P ∈ E₁ then 1 else -1) * if R ∈ E₁ then 1 else -1 := by
      rcases (hsub hl : G.graph.Adj P R) with hpos | hneg
      · have hn : ¬G.neg.Adj P R := SimpleGraph.disjoint_left.1 G.disjoint P R hpos
        rcases hE.pos P R hpos with ⟨hP, hR⟩ | ⟨hP, hR⟩
        · simp [SGraph.sign, hn, hP, hR]
        · simp [SGraph.sign, hn, h₂ hP, h₂ hR]
      · have hn : G.neg.Adj P R := hneg
        rcases hE.neg P R hn with ⟨hP, hR⟩ | ⟨hP, hR⟩
        · simp [SGraph.sign, hn, hP, h₂ hR]
        · simp [SGraph.sign, hn, h₂ hP, hR]
    rw [hsign, key]
    rcases Sym2.eq_iff.1 hAB with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact mul_comm _ _

end Cartwright1956
