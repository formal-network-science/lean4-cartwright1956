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
points. -/
def graphEquivRelation : SimpleGraph V ≃ {r : V → V → Prop // Std.Symm r ∧ Std.Irrefl r} := sorry

/-- **P. 281** (`p281:matrix`). A graph may be represented as a matrix: the symmetric matrices with
entries 0 and 1 and a zero diagonal correspond to the graphs. -/
theorem graph_matrix [Fintype V] [DecidableEq V] (A : Matrix V V ℕ) :
    A.IsAdjMatrix ↔ ∃! G : SimpleGraph V, ∃ _ : DecidableRel G.Adj, G.adjMatrix ℕ = A := by
  sorry

end Cartwright1956
