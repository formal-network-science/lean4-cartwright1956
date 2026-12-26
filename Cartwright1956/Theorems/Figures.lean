module

public import Cartwright1956.Balance.SmallCycles
public import Cartwright1956.Basic.Combinatorics.SimpleGraph.InducePreconnected
public import Cartwright1956.Theorems.Structure
public import Mathlib.Tactic.DeriveFintype

/-! # Figures 7 and 8 (pp. 286-287) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The points of Figs. 7 and 8 a. -/
inductive Point8 | A | B | C | D | E | F | G | H
  deriving DecidableEq, Fintype

/-- The s-graph of Fig. 7. -/
def fig7 : SGraph Point8 where
  pos := fromEdgeSet {s(.A, .B), s(.B, .C), s(.C, .D), s(.A, .D), s(.H, .G), s(.G, .F), s(.F, .E)}
  neg := fromEdgeSet {s(.A, .H), s(.A, .G), s(.B, .F), s(.D, .H), s(.D, .F), s(.D, .E)}
  disjoint := by simp [Set.disjoint_left]

/-- The two subsets of Fig. 7. -/
theorem fig7_isSeparation : fig7.IsSeparation {.A, .B, .C, .D} {.E, .F, .G, .H} where
  isCompl := by
    rw [show ({.E, .F, .G, .H} : Set Point8) = {.A, .B, .C, .D}ᶜ by ext Q; cases Q <;> simp]
    exact isCompl_compl
  pos := by
    simp only [fig7, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  neg := by
    simp only [fig7, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

set_option synthInstance.maxSize 1024 in
/-- **Fig. 7** (`p286:fig7`). The s-graph has eight points and thirteen lines, and A, B, C, D and
E, F, G, H are two subsets that satisfy the conditions of the structure theorem. Hence it is
balanced. -/
theorem fig7_balanced : Fintype.card Point8 = 8 ∧ fig7.graph.edgeSet.ncard = 13 ∧
    fig7.IsSeparation {.A, .B, .C, .D} {.E, .F, .G, .H} ∧ fig7.Balanced := by
  refine ⟨rfl, ?_, fig7_isSeparation, fig7_isSeparation.balanced⟩
  simp only [fig7, SGraph.graph]
  rw [ncard_edgeSet_eq]
  decide

/-- **Fig. 7** (`p286:fig7-paths`). All paths between A and E are negative, and all paths joining A and C
are positive. -/
theorem fig7_paths : (∀ p : fig7.graph.Walk .A .E, p.IsPath → fig7.pathSign p = -1) ∧
    ∀ p : fig7.graph.Walk .A .C, p.IsPath → fig7.pathSign p = 1 :=
  ⟨fun p _ ↦ fig7_isSeparation.pathSign_eq_neg_one p (.inl (by simp)),
    fun p _ ↦ fig7_isSeparation.pathSign_eq_one p (.inl (by simp))⟩

/-- **Fig. 7** (`p287:fig7-influence`). A's influence upon H is negative, H's influence upon G is positive,
and A's indirect influence upon G, through H, is negative. -/
theorem fig7_influence : fig7.neg.Adj .A .H ∧ fig7.pos.Adj .H .G ∧
    ∃ p : fig7.graph.Walk .A .G, p.IsPath ∧ p.support = [.A, .H, .G] ∧ fig7.pathSign p = -1 := by
  have h₁ : fig7.neg.Adj .A .H := by simp [fig7]
  have h₂ : fig7.pos.Adj .H .G := by simp [fig7]
  have h₁' : fig7.graph.Adj .A .H := .inr h₁
  have h₂' : fig7.graph.Adj .H .G := .inl h₂
  refine ⟨h₁, h₂, .cons h₁' (.cons h₂' .nil), ?_, rfl, ?_⟩
  · rw [Walk.isPath_def]
    simp
  · have e₁ : fig7.sign s(.A, .H) = -1 := by simp [SGraph.sign_eq, fig7]
    have e₂ : fig7.sign s(.H, .G) = 1 := by simp [SGraph.sign_eq, fig7]
    rw [SGraph.pathSign, Walk.edges_cons, Walk.edges_cons, Walk.edges_nil]
    simp [e₁, e₂]

/-- **Fig. 7** (`p287:fig7-influence-any`). A's influence upon G is negative, regardless of the path along
which the influence passes, since the s-graph is balanced. The proof is the one of the paper: the path
through H is negative, and the theorem on paths gives the others the same sign. -/
theorem fig7_influence_any (p : fig7.graph.Walk .A .G) (hp : p.IsPath) : fig7.pathSign p = -1 := by
  obtain ⟨-, -, q, hq, -, hqs⟩ := fig7_influence
  rw [← hqs]
  exact (theorem_paths fig7).1 fig7_balanced.2.2.2 _ _ p q hp hq

/-- The s-graph of Fig. 8 a. -/
def fig8a : SGraph Point8 where
  pos := fromEdgeSet {s(.A, .H), s(.B, .C), s(.D, .E), s(.F, .G)}
  neg := fromEdgeSet {s(.A, .B), s(.C, .D), s(.E, .F), s(.G, .H)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- The two subsets of Fig. 8 a. -/
theorem fig8a_isSeparation : fig8a.IsSeparation {.A, .D, .E, .H} {.B, .C, .F, .G} where
  isCompl := by
    rw [show ({.B, .C, .F, .G} : Set Point8) = {.A, .D, .E, .H}ᶜ by ext Q; cases Q <;> simp]
    exact isCompl_compl
  pos := by
    simp only [fig8a, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  neg := by
    simp only [fig8a, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

set_option synthInstance.maxSize 1024 in
/-- **Fig. 8** (`p286:fig8a`). The first s-graph of Fig. 8 is balanced, with the subsets A, D, E, H and
B, C, F, G, though neither of them is a connected subgraph. -/
theorem fig8a_balanced : fig8a.IsSeparation {.A, .D, .E, .H} {.B, .C, .F, .G} ∧ fig8a.Balanced ∧
    ¬(fig8a.graph.induce {.A, .D, .E, .H}).Connected ∧
    ¬(fig8a.graph.induce {.B, .C, .F, .G}).Connected := by
  refine ⟨fig8a_isSeparation, fig8a_isSeparation.balanced, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine not_preconnected_induce {.A, .H} ?_ (a := .A) (b := .D) (by simp) (by simp) (by simp)
      (by simp) h.preconnected
    simp only [fig8a, SGraph.graph, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide
  · refine not_preconnected_induce {.B, .C} ?_ (a := .B) (b := .F) (by simp) (by simp) (by simp)
      (by simp) h.preconnected
    simp only [fig8a, SGraph.graph, Set.mem_insert_iff, Set.mem_singleton_iff]
    decide

/-- The points of Fig. 8 b: `A₁, …, A₅` and `B₁, …, B₅`, with indices from 0. -/
inductive Ladder | A (i : Fin 5) | B (i : Fin 5)
  deriving DecidableEq, Fintype

/-- The s-graph of Fig. 8 b: the lines `Aᵢ Bᵢ` are positive, the lines `Aᵢ Aᵢ₊₁` and `Bᵢ Bᵢ₊₁`
negative. -/
def fig8b : SGraph Ladder where
  pos := fromEdgeSet (Set.range fun i : Fin 5 ↦ s(.A i, .B i))
  neg := fromEdgeSet ((Set.range fun i : Fin 4 ↦ s(.A i.castSucc, .A i.succ)) ∪
    Set.range fun i : Fin 4 ↦ s(.B i.castSucc, .B i.succ))
  disjoint := by
    rw [fromEdgeSet_disjoint, edgeSet_fromEdgeSet, Set.disjoint_left]
    rintro _ ⟨i, rfl⟩ ⟨⟨j, hj⟩ | ⟨j, hj⟩, -⟩ <;> simp at hj

/-- The positive lines of Fig. 8 b. -/
theorem fig8b_pos_iff (P Q : Ladder) :
    fig8b.pos.Adj P Q ↔ ∃ i, (P = .A i ∧ Q = .B i) ∨ (P = .B i ∧ Q = .A i) := by
  simp only [fig8b, fromEdgeSet_adj, Set.mem_range, Sym2.eq_iff]
  constructor
  · rintro ⟨⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, -⟩
    · exact ⟨i, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨i, .inr ⟨rfl, rfl⟩⟩
  · rintro ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨⟨i, .inl ⟨rfl, rfl⟩⟩, by simp⟩
    · exact ⟨⟨i, .inr ⟨rfl, rfl⟩⟩, by simp⟩

/-- The negative lines of Fig. 8 b join points of consecutive indices. -/
theorem fig8b_neg_cases {P Q : Ladder} (h : fig8b.neg.Adj P Q) :
    ∃ i : Fin 4, (P = .A i.castSucc ∧ Q = .A i.succ) ∨ (P = .A i.succ ∧ Q = .A i.castSucc) ∨
      (P = .B i.castSucc ∧ Q = .B i.succ) ∨ (P = .B i.succ ∧ Q = .B i.castSucc) := by
  simp only [fig8b, fromEdgeSet_adj, Set.mem_union, Set.mem_range, Sym2.eq_iff] at h
  rcases h with ⟨⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩, -⟩ <;>
    exact ⟨i, by simp⟩

/-- The two subsets of Fig. 8 b. -/
theorem fig8b_isSeparation :
    fig8b.IsSeparation {.A 0, .B 0, .A 2, .B 2, .A 4, .B 4} {.A 1, .B 1, .A 3, .B 3} where
  isCompl := by
    rw [show ({.A 1, .B 1, .A 3, .B 3} : Set Ladder) =
        {.A 0, .B 0, .A 2, .B 2, .A 4, .B 4}ᶜ by
      ext Q; rcases Q with i | i <;> fin_cases i <;> simp]
    exact isCompl_compl
  pos P Q h := by
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (fig8b_pos_iff P Q).1 h <;> fin_cases i <;> simp
  neg P Q h := by
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := fig8b_neg_cases h <;>
      fin_cases i <;> simp

/-- **Fig. 8** (`p286:fig8b`). The second s-graph of Fig. 8 is balanced, with the subsets
`A₁, B₁, A₃, B₃, A₅, B₅` and `A₂, B₂, A₄, B₄`, though neither of them is a connected subgraph. -/
theorem fig8b_balanced :
    fig8b.IsSeparation {.A 0, .B 0, .A 2, .B 2, .A 4, .B 4} {.A 1, .B 1, .A 3, .B 3} ∧
    fig8b.Balanced ∧
    ¬(fig8b.graph.induce {.A 0, .B 0, .A 2, .B 2, .A 4, .B 4}).Connected ∧
    ¬(fig8b.graph.induce {.A 1, .B 1, .A 3, .B 3}).Connected := by
  refine ⟨fig8b_isSeparation, fig8b_isSeparation.balanced, fun h ↦ ?_, fun h ↦ ?_⟩
  · refine not_preconnected_induce {.A 0, .B 0} ?_ (a := .A 0) (b := .A 2) (by simp) (by simp)
      (by simp) (by simp) h.preconnected
    intro P hP Q hQ hPQ hP'
    have hpos : fig8b.pos.Adj P Q := (fig8b_isSeparation.line_sign hPQ).1 (.inl ⟨hP, hQ⟩)
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (fig8b_pos_iff P Q).1 hpos <;> simpa using hP'
  · refine not_preconnected_induce {.A 1, .B 1} ?_ (a := .A 1) (b := .A 3) (by simp) (by simp)
      (by simp) (by simp) h.preconnected
    intro P hP Q hQ hPQ hP'
    have hpos : fig8b.pos.Adj P Q := (fig8b_isSeparation.line_sign hPQ).1 (.inr ⟨hP, hQ⟩)
    obtain ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := (fig8b_pos_iff P Q).1 hpos <;> simpa using hP'

end Cartwright1956
