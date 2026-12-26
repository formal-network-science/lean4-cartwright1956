module

public import Cartwright1956.Balance.CycleWalk
public import Cartwright1956.External.Harary1953.Theorems

/-! # The theorem on paths (p. 286) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

variable {V : Type*}

/-- The sign of a line is the one of Harary (1953). -/
theorem SGraph.sign_eq_lineSign (G : SGraph V) : G.sign = External.Harary1953.lineSign G.neg := rfl

/-- Balance is the balance of `External.Harary1953`, which is stated with Mathlib's cycles: closed walks
instead of sets of lines. -/
theorem SGraph.balanced_iff_harary {G : SGraph V} :
    G.Balanced ↔ External.Harary1953.Balanced G.pos G.neg := G.balanced_iff_forall_isCycle

/-- **Theorem** (`p286:thm-paths`). An s-graph is balanced if and only if all paths joining the same pair
of points have the same sign. The paper cites Harary (1953), Theorem 2, for it. -/
theorem theorem_paths (G : SGraph V) :
    G.Balanced ↔ ∀ (A B : V) (p q : G.graph.Walk A B), p.IsPath → q.IsPath →
      G.pathSign p = G.pathSign q := by
  rw [G.balanced_iff_harary, External.Harary1953.theorem2]
  refine ⟨fun h A B p q hp hq ↦ ?_, fun h A B _ p q hp hq ↦ h A B p q hp hq⟩
  by_cases hAB : A = B
  · subst hAB
    rw [(Walk.isPath_iff_nil.1 hp).eq_nil, (Walk.isPath_iff_nil.1 hq).eq_nil]
  · exact h A B hAB p q hp hq

/-- **P. 287** (`p287:influence-any`). In a balanced s-graph the sign of the influence exerted by any
point upon any other is the same, no matter what path is followed. The paper reads it off the theorem
on paths. -/
theorem SGraph.Balanced.pathSign_eq {G : SGraph V} (h : G.Balanced) {A B : V} {p q : G.graph.Walk A B}
    (hp : p.IsPath) (hq : q.IsPath) : G.pathSign p = G.pathSign q :=
  (theorem_paths G).1 h A B p q hp hq

end Cartwright1956
