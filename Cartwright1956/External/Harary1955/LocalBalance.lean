module

public import Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd

/-! # Harary (1955): the theorem on local balance

F. Harary, *On local balance and N-balance in signed graphs*, Michigan Mathematical Journal 3
(1955-56), 37-41, <https://doi.org/10.1307/mmj/1031710532>. The statement is the one that Cartwright and
Harary (1956, p. 289) quote. The lines have the signs `σ`, and the signed graph is locally balanced at
a point if all cycles through it are positive. -/

@[expose] public section

namespace External.Harary1955

variable {V : Type*}

/-- **The theorem on local balance** (`harary1955:local-balance`). If a connected signed graph `G` is
balanced at `P`, and `Q` is a point on a cycle passing through `P`, where `Q` is not an articulation
point, then `G` is also balanced at `Q`. -/
theorem localBalance {G : SimpleGraph V} (σ : Sym2 V → ℤˣ) {P Q : V}
    (hP : ∀ p : G.Walk P P, p.IsCycle → p.edgeProd σ = 1)
    (hPQ : ∃ z : G.Walk P P, z.IsCycle ∧ Q ∈ z.support) (hQ : (G.induce {Q}ᶜ).Preconnected)
    (c : G.Walk Q Q) (hc : c.IsCycle) : c.edgeProd σ = 1 := by
  sorry

end External.Harary1955
