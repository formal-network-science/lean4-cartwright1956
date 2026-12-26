module

public import Cartwright1956.Balance.Signs

/-! # S-digraphs: Figure 6 and the P-O-X units (p. 285) -/

@[expose] public section

namespace Cartwright1956

/-- **P. 285** (`p285:fig6-semicycles`). In each s-digraph with the lines of Fig. 6 there are three
semicycles: PO, OP; PO, OX, XP; and OP, OX, XP. -/
theorem pox_semicycles {G : SDigraph POX} (hG : G.lines = poxLines) :
    G.semicycles = {{(.P, .O), (.O, .P)}, {(.P, .O), (.O, .X), (.P, .X)},
      {(.O, .P), (.O, .X), (.P, .X)}} := by
  sorry

/-- **P. 285** (`p285:pox-like`). When P and O like each other, the s-digraph is balanced only if both
persons like X or both dislike X; and then it is. -/
theorem pox_balanced_of_like {G : SDigraph POX} (hG : G.lines = poxLines) (hPO : (.P, .O) ∈ G.pos)
    (hOP : (.O, .P) ∈ G.pos) :
    G.Balanced ↔ ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.pos) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.neg) := by
  sorry

/-- **P. 285** (`p285:pox-dislike`). When P and O dislike each other, the s-digraph is balanced only if
one person likes X and the other person dislikes X; and then it is. -/
theorem pox_balanced_of_dislike {G : SDigraph POX} (hG : G.lines = poxLines)
    (hPO : (.P, .O) ∈ G.neg) (hOP : (.O, .P) ∈ G.neg) :
    G.Balanced ↔ ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.neg) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.pos) := by
  sorry

/-- **P. 290** (`p290:unsymmetric`). Whenever the lines PO and OP are of different signs, the s-digraph
containing them is not balanced. For the units of Fig. 6 this is the last claim of p. 285. -/
theorem not_balanced_of_unsymmetric {V : Type*} {G : SDigraph V} {P O : V} (hPO : (P, O) ∈ G.pos)
    (hOP : (O, P) ∈ G.neg) : ¬G.Balanced := by
  sorry

/-- **P. 285** (`p285:pox-mixed`). When one person likes the other but the other dislikes him, the
s-digraph must be not balanced. -/
theorem pox_not_balanced {G : SDigraph POX}
    (h : ((.P, .O) ∈ G.pos ∧ (.O, .P) ∈ G.neg) ∨ ((.P, .O) ∈ G.neg ∧ (.O, .P) ∈ G.pos)) :
    ¬G.Balanced := by
  sorry

/-- The s-digraph of Fig. 6 a: P and O like each other, P dislikes X and O likes X. -/
def fig6a : SDigraph POX where
  pos := {(.P, .O), (.O, .P), (.O, .X)}
  neg := {(.P, .X)}
  ne_of_mem := by simp
  disjoint := by simp

/-- The s-digraph of Fig. 6 b: P and O dislike each other, P dislikes X and O likes X. -/
def fig6b : SDigraph POX where
  pos := {(.O, .X)}
  neg := {(.P, .O), (.O, .P), (.P, .X)}
  ne_of_mem := by simp
  disjoint := by simp

/-- The s-digraph of Fig. 6 c: P likes O, O dislikes P, P dislikes X and O likes X. -/
def fig6c : SDigraph POX where
  pos := {(.P, .O), (.O, .X)}
  neg := {(.O, .P), (.P, .X)}
  ne_of_mem := by simp
  disjoint := by simp

/-- **Fig. 6** (`p285:fig6`). Of the three s-digraphs of Fig. 6, only b is balanced. -/
theorem fig6_balanced : fig6a.lines = poxLines ∧ fig6b.lines = poxLines ∧ fig6c.lines = poxLines ∧
    ¬fig6a.Balanced ∧ fig6b.Balanced ∧ ¬fig6c.Balanced := by
  sorry

/-- An **object** (footnote 9): a point with zero output, from which no line goes. -/
def SDigraph.IsObject {V : Type*} (G : SDigraph V) (Q : V) : Prop := ∀ R, (Q, R) ∉ G.lines

/-- **Footnote 9** (`p285:object`). In the units of Fig. 6, X is an object, and P and O are not. -/
theorem pox_isObject_iff {G : SDigraph POX} (hG : G.lines = poxLines) (Q : POX) :
    G.IsObject Q ↔ Q = .X := by
  sorry

end Cartwright1956
