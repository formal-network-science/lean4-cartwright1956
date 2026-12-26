module

public import Cartwright1956.Balance.ThreePoints
public import Cartwright1956.Balance.FourPoints
public import Cartwright1956.Further.Degree

/-! # The possible values of the degree of balance (p. 288) -/

@[expose] public section

namespace Cartwright1956

/-- **P. 288** (`p288:k3`). If `G` is the complete graph of 3 points and `G` is not balanced, then the
only possible value is `b(G) = 0`, since there is only one cycle. -/
theorem degree_complete_three {V : Type*} [Fintype V] (hV : Fintype.card V = 3) {G : SGraph V}
    (hG : G.graph = ⊤) : G.cycles.ncard = 1 ∧ (¬G.Balanced → G.degree = 0) := by
  sorry

/-- **Fig. 9** (`p288:fig9`). If the lines of `G` are as in Fig. 9, some of which may be negative, and if
`G` is not balanced, then the only possible value is `b(G) = 1/3`. -/
theorem fig9_degree {G : SGraph Point4} (hG : G.graph = fig9) (h : ¬G.Balanced) :
    G.degree = 1 / 3 := by
  sorry

/-- **Fig. 9** (`p288:fig9-values`). The graph of Fig. 9 can acquire degrees of balance of only 1/3 and 1,
regardless of the assignment of positive and negative signs to its five lines. In particular
`b(G) = 50%` does not occur. -/
theorem fig9_values : {b : ℚ | ∃ G : SGraph Point4, G.graph = fig9 ∧ G.degree = b} = {1 / 3, 1} := by
  sorry

end Cartwright1956
