module

public import Cartwright1956.Balance.CycleWalk
public import Cartwright1956.External.Harary1953.Theorems

/-! # The theorem on paths (p. 286) -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **Theorem** (`p286:thm-paths`). An s-graph is balanced if and only if all paths joining the same pair
of points have the same sign. -/
theorem theorem_paths (G : SGraph V) :
    G.Balanced ↔ ∀ (A B : V) (p q : G.graph.Walk A B), p.IsPath → q.IsPath →
      G.pathSign p = G.pathSign q := by
  sorry

end Cartwright1956
