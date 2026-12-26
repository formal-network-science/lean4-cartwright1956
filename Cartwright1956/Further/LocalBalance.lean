module

public import Cartwright1956.Balance.CycleWalk
public import Cartwright1956.External.Harary1955.LocalBalance
public import Cartwright1956.Further.NBalance

/-! # Local balance (p. 289) -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **Theorem** on local balance (`p289:thm-local`). If a connected s-graph `G` is balanced at `P`, and
`Q` is a point on a cycle passing through `P`, where `Q` is not an articulation point, then `G` is also
balanced at `Q`. -/
theorem theorem_local_balance {G : SGraph V} {P Q : V} (hP : G.BalancedAt P)
    (hPQ : ∃ C ∈ G.cyclesAt P, PassesThrough id C Q) (hQ : ¬IsArticulationPoint G.graph Q) :
    G.BalancedAt Q := by
  sorry

/-- **Fig. 11** (`p289:fig11-articulation`). The graph of Fig. 11 is connected, and the point D is its
only articulation point. -/
theorem fig11_articulation : fig11.graph.Connected ∧
    ∀ Q, IsArticulationPoint fig11.graph Q ↔ Q = .D := by
  sorry

/-- **Fig. 11** (`p289:fig11`). The s-graph of Fig. 11 is locally balanced at the points A, B, C, and not
at D, E, F. -/
theorem fig11_balancedAt : ∀ Q, fig11.BalancedAt Q ↔ Q = .A ∨ Q = .B ∨ Q = .C := by
  sorry

/-- **Fig. 11** (`p289:fig11-cycle`). The point D is on a cycle through A, though the s-graph is balanced
at A and not at D: the theorem on local balance fails for articulation points. -/
theorem fig11_cycle : ∃ C ∈ fig11.cyclesAt .A, PassesThrough id C .B ∧ PassesThrough id C .D := by
  sorry

/-- An s-graph is **locally `N`-balanced at `P`** if all cycles of length not exceeding `N` and passing
through `P` are positive (p. 289). -/
def SGraph.NBalancedAt (G : SGraph V) (N : ℕ) (P : V) : Prop :=
  AllPositive G.sign {C ∈ G.cyclesAt P | C.card ≤ N}

/-- The **degree of local `N`-balance** (p. 289), defined analogously to the degree of balance. -/
noncomputable def SGraph.degreeNAt (G : SGraph V) (N : ℕ) (P : V) : ℚ :=
  positiveRatio G.sign {C ∈ G.cyclesAt P | C.card ≤ N}

/-- **P. 289** (`p289:local-N`). The degree of local `N`-balance lies between 0 and 1, and is 1 if and only
if the s-graph is locally `N`-balanced at the point, when there is such a cycle. -/
theorem SGraph.degreeNAt_spec [Finite V] (G : SGraph V) (N : ℕ) (P : V) :
    G.degreeNAt N P ∈ Set.Icc 0 1 ∧
      ({C ∈ G.cyclesAt P | C.card ≤ N}.Nonempty → (G.degreeNAt N P = 1 ↔ G.NBalancedAt N P)) := by
  sorry

/-- **P. 289** (`p289:local-all`). An s-graph is balanced exactly when it is locally balanced at every
point, and locally balanced at `P` exactly when it is locally `N`-balanced at `P` for every `N`. -/
theorem SGraph.balanced_iff_forall_balancedAt (G : SGraph V) :
    (G.Balanced ↔ ∀ P, G.BalancedAt P) ∧ ∀ P, G.BalancedAt P ↔ ∀ N, G.NBalancedAt N P := by
  sorry

end Cartwright1956
