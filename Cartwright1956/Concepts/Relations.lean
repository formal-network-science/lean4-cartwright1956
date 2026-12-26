module

public import Cartwright1956.Defs
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-! # Graphs, relations and matrices

"From the viewpoint of the theory of binary relations, a graph corresponds to an irreflexive symmetric
relation on points A, B, C, … Alternatively a graph may be represented as a matrix" (p. 281). -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **P. 281** (`p281:relation`). A graph corresponds to an irreflexive symmetric relation on its
points: the relation of being joined by a line. -/
def graphEquivRelation : SimpleGraph V ≃ {r : V → V → Prop // Std.Symm r ∧ Std.Irrefl r} where
  toFun G := ⟨G.Adj, G.symm, G.loopless⟩
  invFun r := ⟨r.1, r.2.1, r.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

@[simp]
theorem graphEquivRelation_apply (G : SimpleGraph V) : (graphEquivRelation G).1 = G.Adj := rfl

/-- **P. 281** (`p281:matrix`). A graph may be represented as a matrix: the symmetric matrices with
entries 0 and 1 and a zero diagonal correspond to the graphs. -/
theorem graph_matrix [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) :
    A.IsAdjMatrix ↔ ∃! G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.adjMatrix ℕ = A := by
  classical
  constructor
  · intro h
    refine ⟨h.toGraph, ⟨inferInstance, ?_⟩, ?_⟩
    · ext i j
      rcases h.zero_or_one i j with hij | hij <;> simp [hij]
    · rintro G ⟨_, rfl⟩
      ext i j
      simp
  · rintro ⟨G, ⟨_, rfl⟩, -⟩
    exact G.isAdjMatrix_adjMatrix ℕ

end Cartwright1956
