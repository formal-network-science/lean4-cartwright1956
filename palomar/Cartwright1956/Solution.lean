module

public import Cartwright1956.Adequacy.Jordan
public import Cartwright1956.Balance.CycleWalk
public import Cartwright1956.Balance.Digraphs
public import Cartwright1956.Balance.Types
public import Cartwright1956.Further.LocalBalance
public import Cartwright1956.Further.NBalance
public import Cartwright1956.Further.Values
public import Cartwright1956.Theorems.Figures
public import Cartwright1956.Theorems.Symmetric

/-! # Cartwright and Harary 1956: the proofs of the statements of record

Restates each theorem of `Cartwright1956.Challenge` word for word, in the namespace
`Cartwright1956Challenge`, and proves it from the library. It is the entry point of the library. -/

@[expose] public section

namespace Cartwright1956Challenge

open Cartwright1956

variable {V : Type*}

/-- **The cycles of an s-graph** (p. 283) are the sets of lines of Mathlib's cycles. -/
theorem mem_cycles_iff_exists_walk [Finite V] {G : SGraph V} {C : Finset (Sym2 V)} :
    C ∈ G.cycles ↔ ∃ (A : V) (p : G.graph.Walk A A),
      p.IsCycle ∧ (C : Set (Sym2 V)) = {e | e ∈ p.edges} ∧ C.card = p.length :=
  Cartwright1956.mem_cycles_iff_exists_walk

/-- **Theorem** (p. 286). An s-graph is balanced if and only if all paths joining the same pair of points
have the same sign. -/
theorem theorem_paths [Finite V] (G : SGraph V) :
    G.Balanced ↔ ∀ (A B : V) (p q : G.graph.Walk A B), p.IsPath → q.IsPath →
      G.pathSign p = G.pathSign q :=
  Cartwright1956.theorem_paths G

/-- **Structure theorem** (p. 286). An s-graph is balanced if and only if its points can be separated
into two mutually exclusive subsets such that each positive line joins two points of the same subset
and each negative line joins points from different subsets. -/
theorem structure_theorem [Finite V] (G : SGraph V) :
    G.Balanced ↔ ∃ E₁ E₂ : Set V, G.IsSeparation E₁ E₂ :=
  Cartwright1956.structure_theorem G

/-- **Influence within a clique** (p. 287). For two points of the same subset of the structure theorem,
every path that joins them is positive, even if it leaves the subset. -/
theorem influence_within [Finite V] {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂) {A B : V}
    (h : (A ∈ E₁ ∧ B ∈ E₁) ∨ (A ∈ E₂ ∧ B ∈ E₂)) (p : G.graph.Walk A B) (hp : p.IsPath) :
    G.pathSign p = 1 :=
  have _ := hp; hE.pathSign_eq_one p h

/-- **Influence between cliques** (p. 287). For two points of different subsets of the structure theorem,
every path that joins them is negative. -/
theorem influence_between [Finite V] {G : SGraph V} {E₁ E₂ : Set V} (hE : G.IsSeparation E₁ E₂) {A B : V}
    (h : (A ∈ E₁ ∧ B ∈ E₂) ∨ (A ∈ E₂ ∧ B ∈ E₁)) (p : G.graph.Walk A B) (hp : p.IsPath) :
    G.pathSign p = -1 :=
  have _ := hp; hE.pathSign_eq_neg_one p h

/-- **Theorem** on local balance (p. 289). If a connected s-graph `G` is balanced at `P`, and `Q` is a
point on a cycle passing through `P`, where `Q` is not an articulation point, then `G` is also balanced
at `Q`. -/
theorem theorem_local_balance [Finite V] {G : SGraph V} (hG : G.graph.Connected) {P Q : V}
    (hP : G.BalancedAt P) (hPQ : ∃ C ∈ G.cyclesAt P, PassesThrough id C Q)
    (hQ : ¬IsArticulationPoint G.graph Q) : G.BalancedAt Q :=
  have _ := hG; Cartwright1956.theorem_local_balance hP hPQ hQ

/-- **Fig. 11** (p. 289). The graph is connected, D is its only articulation point, the s-graph is
locally balanced at the points A, B, C and not at D, E, F, and a cycle through A passes through B and
through D. -/
theorem fig11_spec : fig11.graph.Connected ∧
    (∀ Q, IsArticulationPoint fig11.graph Q ↔ Q = .D) ∧
    (∀ Q, fig11.BalancedAt Q ↔ Q = .A ∨ Q = .B ∨ Q = .C) ∧
    ∃ C ∈ fig11.cyclesAt .A, PassesThrough id C .B ∧ PassesThrough id C .D :=
  ⟨fig11_articulation.1, fig11_articulation.2, fig11_balancedAt, fig11_cycle.1⟩

/-- **The degree of balance** (p. 288) lies between 0 and 1. -/
theorem degree_mem_Icc [Finite V] (G : SGraph V) : G.degree ∈ Set.Icc 0 1 :=
  G.degree_mem_Icc.2

/-- **The degree of balance** (p. 288) is 1 if and only if the s-graph is balanced, for an s-graph with at
least one cycle. -/
theorem degree_eq_one_iff [Finite V] {G : SGraph V} (hne : G.cycles.Nonempty) :
    G.degree = 1 ↔ G.Balanced :=
  SGraph.degree_eq_one_iff hne

/-- **The complete graph of 3 points** (p. 288) has one cycle, and if an s-graph on it is not balanced,
then its degree of balance is 0. -/
theorem degree_complete_three [Fintype V] (hV : Fintype.card V = 3) {G : SGraph V}
    (hG : G.graph = ⊤) : G.cycles.ncard = 1 ∧ (¬G.Balanced → G.degree = 0) :=
  Cartwright1956.degree_complete_three hV hG

/-- **Fig. 9** (p. 288). If the lines of `G` are as in Fig. 9 and `G` is not balanced, then
`b(G) = 1/3`. -/
theorem fig9_degree {G : SGraph Point4} (hG : G.graph = fig9) (h : ¬G.Balanced) :
    G.degree = 1 / 3 :=
  Cartwright1956.fig9_degree hG h

/-- **Fig. 9** (p. 288). The graph can acquire degrees of balance of only 1/3 and 1, regardless of the
assignment of positive and negative signs to its five lines. -/
theorem fig9_values : {b : ℚ | ∃ G : SGraph Point4, G.graph = fig9 ∧ G.degree = b} = {1 / 3, 1} :=
  Cartwright1956.fig9_values

/-- **Fig. 10** (p. 288). The s-graph is 3-balanced, but it has a negative 4-cycle: it is not 4-balanced,
and not balanced. -/
theorem fig10_spec : fig10.NBalanced 3 ∧
    (∃ C ∈ fig10.cycles, C.card = 4 ∧ cycleSign fig10.sign C = -1) ∧
    ¬fig10.NBalanced 4 ∧ ¬fig10.Balanced :=
  Cartwright1956.fig10_spec

/-- **Three entities** (p. 284). When each is related to the others, a balanced state exists exactly when
all three relations are positive, or two are negative and one is positive, as in Heider's definition. -/
theorem heider_three_entities [Fintype V] (hV : Fintype.card V = 3) (G : SGraph V)
    (hG : G.graph = ⊤) :
    G.Balanced ↔ (G.pos.edgeSet.ncard = 3 ∧ G.neg.edgeSet.ncard = 0) ∨
      (G.neg.edgeSet.ncard = 2 ∧ G.pos.edgeSet.ncard = 1) :=
  Cartwright1956.heider_three_entities hV G hG

/-- **Two entities** with relations of `τ` types (p. 285). A balanced state exists exactly when all
relations between them have the same sign, as in Heider's definition. -/
theorem heider_two_entities {τ : ℕ} [Fintype V] (hV : Fintype.card V = 2) (G : TypedSGraph τ V) :
    G.Balanced ↔ ∀ l ∈ G.lines, ∀ l' ∈ G.lines, G.sign l = G.sign l' :=
  Cartwright1956.heider_two_entities hV G

/-- **The P-O-X units** of Fig. 6 (p. 285) have three semicycles: PO, OP; PO, OX, XP; and OP, OX, XP. -/
theorem pox_semicycles {G : SDigraph POX} (hG : G.lines = poxLines) :
    G.semicycles = {{(.P, .O), (.O, .P)}, {(.P, .O), (.O, .X), (.P, .X)},
      {(.O, .P), (.O, .X), (.P, .X)}} :=
  Cartwright1956.pox_semicycles hG

/-- **The P-O-X units** of Fig. 6 (p. 285). When P and O like each other, the unit is balanced exactly when
both like X or both dislike X. When they dislike each other, it is balanced exactly when one likes X and
the other dislikes X. -/
theorem pox_balanced {G : SDigraph POX} (hG : G.lines = poxLines) :
    ((.P, .O) ∈ G.pos → (.O, .P) ∈ G.pos → (G.Balanced ↔
      ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.pos) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.neg))) ∧
    ((.P, .O) ∈ G.neg → (.O, .P) ∈ G.neg → (G.Balanced ↔
      ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.neg) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.pos))) :=
  ⟨fun hPO hOP ↦ pox_balanced_of_like hG hPO hOP, fun hPO hOP ↦ pox_balanced_of_dislike hG hPO hOP⟩

/-- **Unsymmetric relations** (pp. 285, 290). Whenever the lines PO and OP are of different signs, the
s-digraph containing them is not balanced. -/
theorem not_balanced_of_unsymmetric [Finite V] {G : SDigraph V} {P O : V} (hPO : (P, O) ∈ G.pos)
    (hOP : (O, P) ∈ G.neg) : ¬G.Balanced :=
  Cartwright1956.not_balanced_of_unsymmetric hPO hOP

end Cartwright1956Challenge
