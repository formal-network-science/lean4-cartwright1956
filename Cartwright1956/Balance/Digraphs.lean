module

public import Cartwright1956.Balance.SmallCycles

/-! # S-digraphs: Figure 6 and the P-O-X units (p. 285) -/

@[expose] public section

namespace Cartwright1956

/-- The sign of a line, as a computation. -/
theorem SDigraph.sign_eq {V : Type*} (G : SDigraph V) [DecidablePred (· ∈ G.neg)] :
    G.sign = fun l ↦ if l ∈ G.neg then -1 else 1 := by
  funext l; simp only [SDigraph.sign]; congr

theorem SDigraph.sign_of_mem_neg {V : Type*} {G : SDigraph V} {l : V × V} (h : l ∈ G.neg) :
    G.sign l = -1 := ite_eq_left h

theorem SDigraph.sign_of_mem_pos {V : Type*} {G : SDigraph V} {l : V × V} (h : l ∈ G.pos) :
    G.sign l = 1 := ite_eq_right fun h' ↦ Set.disjoint_left.1 G.disjoint h h'

/-- The lines PO, OP, PX and OX, as a finite set. -/
def poxLineSet : Finset (POX × POX) := {(.P, .O), (.O, .P), (.P, .X), (.O, .X)}

theorem poxLines_eq : poxLines = ↑poxLineSet := by simp [poxLines, poxLineSet]

/-- The three semicycles of the P-O-X units, as a finite set. -/
def poxSemicycles : Finset (Finset (POX × POX)) :=
  {{(.P, .O), (.O, .P)}, {(.P, .O), (.O, .X), (.P, .X)}, {(.O, .P), (.O, .X), (.P, .X)}}

/-- **P. 285** (`p285:fig6-semicycles`). In each s-digraph with the lines of Fig. 6 there are three
semicycles: PO, OP; PO, OX, XP; and OP, OX, XP. -/
theorem pox_semicycles {G : SDigraph POX} (hG : G.lines = poxLines) :
    G.semicycles = {{(.P, .O), (.O, .P)}, {(.P, .O), (.O, .X), (.P, .X)},
      {(.O, .P), (.O, .X), (.P, .X)}} := by
  rw [SDigraph.semicycles, hG, poxLines_eq]
  refine Set.Subset.antisymm (fun C hC ↦ ?_) ?_
  · suffices C ∈ poxSemicycles by simpa [poxSemicycles] using this
    exact cyclesOf_induction_three hC hC.2.card_mem_Icc.2 (by decide) (by decide)
  · rintro C (rfl | rfl | rfl)
    · exact pair_mem_cyclesOf POX.P POX.O (by decide) (by decide)
    · exact triple_mem_cyclesOf POX.P POX.O POX.X (by decide) (by decide)
    · exact triple_mem_cyclesOf POX.P POX.O POX.X (by decide) (by decide)

/-- An s-digraph with the lines of Fig. 6 is balanced exactly when the products of the signs along its
three semicycles are `1`. -/
theorem pox_balanced_iff {G : SDigraph POX} (hG : G.lines = poxLines) :
    G.Balanced ↔ G.sign (.P, .O) * G.sign (.O, .P) = 1 ∧
      G.sign (.P, .O) * (G.sign (.O, .X) * G.sign (.P, .X)) = 1 ∧
      G.sign (.O, .P) * (G.sign (.O, .X) * G.sign (.P, .X)) = 1 := by
  rw [SDigraph.Balanced, AllPositive, pox_semicycles hG]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq, cycleSign]
  rw [Finset.prod_pair (by decide), Finset.prod_insert (by decide), Finset.prod_pair (by decide),
    Finset.prod_insert (by decide), Finset.prod_pair (by decide)]

theorem pox_mem_pos_or_neg {G : SDigraph POX} (hG : G.lines = poxLines) {l : POX × POX}
    (h : l ∈ poxLines) : (l ∈ G.pos ∧ l ∉ G.neg) ∨ (l ∈ G.neg ∧ l ∉ G.pos) := by
  have h' : l ∈ G.pos ∪ G.neg := by rw [← SDigraph.lines, hG]; exact h
  rcases h' with h' | h'
  · exact .inl ⟨h', Set.disjoint_left.1 G.disjoint h'⟩
  · exact .inr ⟨h', Set.disjoint_right.1 G.disjoint h'⟩

/-- **P. 285** (`p285:pox-like`). When P and O like each other, the s-digraph is balanced only if both
persons like X or both dislike X; and then it is. -/
theorem pox_balanced_of_like {G : SDigraph POX} (hG : G.lines = poxLines) (hPO : (.P, .O) ∈ G.pos)
    (hOP : (.O, .P) ∈ G.pos) :
    G.Balanced ↔ ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.pos) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.neg) := by
  have hone : (1 : ℤˣ) ≠ -1 := by decide
  rw [pox_balanced_iff hG]
  rcases pox_mem_pos_or_neg hG (l := (.P, .X)) (by simp [poxLines]) with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases pox_mem_pos_or_neg hG (l := (.O, .X)) (by simp [poxLines]) with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    simp [SDigraph.sign_of_mem_pos, SDigraph.sign_of_mem_neg, *, hone.symm]

/-- **P. 285** (`p285:pox-dislike`). When P and O dislike each other, the s-digraph is balanced only if
one person likes X and the other person dislikes X; and then it is. -/
theorem pox_balanced_of_dislike {G : SDigraph POX} (hG : G.lines = poxLines)
    (hPO : (.P, .O) ∈ G.neg) (hOP : (.O, .P) ∈ G.neg) :
    G.Balanced ↔ ((.P, .X) ∈ G.pos ∧ (.O, .X) ∈ G.neg) ∨ ((.P, .X) ∈ G.neg ∧ (.O, .X) ∈ G.pos) := by
  have hone : (1 : ℤˣ) ≠ -1 := by decide
  rw [pox_balanced_iff hG]
  rcases pox_mem_pos_or_neg hG (l := (.P, .X)) (by simp [poxLines]) with ⟨h₁, h₁'⟩ | ⟨h₁, h₁'⟩ <;>
    rcases pox_mem_pos_or_neg hG (l := (.O, .X)) (by simp [poxLines]) with ⟨h₂, h₂'⟩ | ⟨h₂, h₂'⟩ <;>
    simp [SDigraph.sign_of_mem_pos, SDigraph.sign_of_mem_neg, *, hone.symm]

/-- **P. 290** (`p290:unsymmetric`). Whenever the lines PO and OP are of different signs, the s-digraph
containing them is not balanced. For the units of Fig. 6 this is the last of the three
conclusions of p. 285. -/
theorem not_balanced_of_unsymmetric {V : Type*} {G : SDigraph V} {P O : V} (hPO : (P, O) ∈ G.pos)
    (hOP : (O, P) ∈ G.neg) : ¬G.Balanced := by
  classical
  intro h
  have hne : P ≠ O := G.ne_of_mem _ (.inl hPO)
  have hl : (P, O) ≠ (O, P) := fun h ↦ hne (congrArg Prod.fst h)
  have hC : ({(P, O), (O, P)} : Finset (V × V)) ∈ G.semicycles := by
    refine ⟨?_, (isCycle_two_iff.2 ⟨P, O, _, _, hne, hl, rfl, Sym2.eq_swap, rfl⟩).1⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨.inl hPO, .inr hOP⟩
  have := h _ hC
  rw [cycleSign, Finset.prod_pair hl, SDigraph.sign_of_mem_pos hPO, SDigraph.sign_of_mem_neg hOP]
    at this
  exact absurd this (by decide)

/-- **P. 285** (`p285:pox-mixed`). When one person likes the other but the other dislikes him, the
s-digraph must be not balanced. -/
theorem pox_not_balanced {G : SDigraph POX}
    (h : ((.P, .O) ∈ G.pos ∧ (.O, .P) ∈ G.neg) ∨ ((.P, .O) ∈ G.neg ∧ (.O, .P) ∈ G.pos)) :
    ¬G.Balanced := by
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩
  · exact not_balanced_of_unsymmetric h h'
  · exact not_balanced_of_unsymmetric h' h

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
  have ha : fig6a.lines = poxLines := by
    ext l; simp [fig6a, SDigraph.lines, poxLines]; tauto
  have hb : fig6b.lines = poxLines := by
    ext l; simp [fig6b, SDigraph.lines, poxLines]
  have hc : fig6c.lines = poxLines := by
    ext l; simp [fig6c, SDigraph.lines, poxLines]; tauto
  refine ⟨ha, hb, hc, ?_, ?_, ?_⟩
  · rw [pox_balanced_of_like ha (by simp [fig6a]) (by simp [fig6a])]
    simp [fig6a]
  · rw [pox_balanced_of_dislike hb (by simp [fig6b]) (by simp [fig6b])]
    simp [fig6b]
  · exact pox_not_balanced (.inl ⟨by simp [fig6c], by simp [fig6c]⟩)

/-- An **object** (footnote 9): a point with zero output, from which no line goes. -/
def SDigraph.IsObject {V : Type*} (G : SDigraph V) (Q : V) : Prop := ∀ R, (Q, R) ∉ G.lines

/-- **Footnote 9** (`p285:object`). In the units of Fig. 6, X is an object, and P and O are not. -/
theorem pox_isObject_iff {G : SDigraph POX} (hG : G.lines = poxLines) (Q : POX) :
    G.IsObject Q ↔ Q = .X := by
  rw [SDigraph.IsObject, hG]
  constructor
  · intro h
    cases Q
    · exact absurd (h .X) (by simp [poxLines])
    · exact absurd (h .X) (by simp [poxLines])
    · rfl
  · rintro rfl R
    simp [poxLines]

end Cartwright1956
