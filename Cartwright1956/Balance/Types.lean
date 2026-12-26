module

public import Cartwright1956.Balance.SmallCycles

/-! # Relations of different types (pp. 285-286, 291-292) -/

@[expose] public section

namespace Cartwright1956

variable {τ : ℕ} {V : Type*}

/-- **P. 292** (`p292:two-cycles`). Two lines of different types that join the same two points form a
cycle of length 2, whose sign is the product of their signs. In particular a positive liking relation
forms a positive cycle with a positive unit relation, and a negative liking relation a negative one. -/
theorem TypedSGraph.pair_mem_cycles [DecidableEq V] (G : TypedSGraph τ V) {c c' : Fin τ}
    (hc : c ≠ c') {e : Sym2 V} (h : e ∈ (G c).graph.edgeSet) (h' : e ∈ (G c').graph.edgeSet) :
    ({(c, e), (c', e)} : Finset (Fin τ × Sym2 V)) ∈ G.cycles ∧
      cycleSign G.sign {(c, e), (c', e)} = (G c).sign e * (G c').sign e := by
  have hne : ((c, e) : Fin τ × Sym2 V) ≠ (c', e) := fun h ↦ hc (congrArg Prod.fst h)
  refine ⟨⟨?_, ?_⟩, by rw [cycleSign, Finset.prod_pair hne]; rfl⟩
  · simp only [Finset.coe_insert, Finset.coe_singleton, Set.insert_subset_iff,
      Set.singleton_subset_iff]
    exact ⟨h, h'⟩
  · induction e with | _ A B
    exact (isCycle_two_iff.2 ⟨A, B, _, _, (show (G c).graph.Adj A B from h).ne, hne, rfl, rfl, rfl⟩).1

/-- **P. 285** (`p285:type2`). In a situation containing two entities, an s-graph of type `τ` is
balanced exactly when all relations between them have the same sign, as in Heider's definition. -/
theorem heider_two_entities [Fintype V] (hV : Fintype.card V = 2) (G : TypedSGraph τ V) :
    G.Balanced ↔ ∀ l ∈ G.lines, ∀ l' ∈ G.lines, G.sign l = G.sign l' := by
  classical
  obtain ⟨A, B, hAB, huniv⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hV)
  have hends : ∀ l ∈ G.lines, l.2 = s(A, B) := by
    rintro ⟨c, e⟩ hl
    have hmem (Q : V) : Q = A ∨ Q = B := by simpa [huniv] using Finset.mem_univ Q
    induction e with | _ Q R
    have hQR : Q ≠ R := (show (G c).graph.Adj Q R from hl).ne
    rcases hmem Q with rfl | rfl <;> rcases hmem R with rfl | rfl
    · exact absurd rfl hQR
    · rfl
    · exact Sym2.eq_swap
    · exact absurd rfl hQR
  constructor
  · rintro h ⟨c, e⟩ hl ⟨c', e'⟩ hl'
    obtain rfl : e = e' := (hends _ hl).trans (hends _ hl').symm
    by_cases hc : c = c'
    · rw [hc]
    · obtain ⟨hC, hsign⟩ := G.pair_mem_cycles hc hl hl'
      have : G.sign (c, e) * G.sign (c', e) = 1 := hsign.symm.trans (h _ hC)
      rw [← Int.units_inv_eq_self (G.sign (c', e))] at this
      exact mul_inv_eq_one.1 this
  · rintro h C ⟨hsub, hC⟩
    have hcard : C.card = 2 := le_antisymm (hV ▸ hC.card_mem_Icc.2) hC.card_mem_Icc.1
    obtain ⟨-, -, l, l', -, hl, -, -, rfl⟩ := isCycle_two_iff.1 ⟨hC, hcard⟩
    rw [cycleSign, Finset.prod_pair hl, h l (hsub (by simp)) l' (hsub (by simp)),
      Int.units_mul_self]

/-- **Digraphs of type `τ`** (p. 283). The lines have `τ` colors, and the lines of each color form an
s-digraph on the same points; a P-O-X unit with the relations L and U is an s-digraph of type 2. -/
abbrev TypedSDigraph (τ : ℕ) (V : Type*) : Type _ := Fin τ → SDigraph V

/-- An s-digraph of type `τ` is **balanced** if all of its semicycles, whatever the types of their lines,
are positive. The paper names the s-digraphs of type 2 (p. 283); this definition combines the ones that
it gives for s-digraphs (p. 285) and for s-graphs of type `τ` (pp. 285-286). -/
def TypedSDigraph.Balanced (G : TypedSDigraph τ V) : Prop :=
  AllPositive (fun l : Fin τ × V × V ↦ (G l.1).sign l.2)
    (cyclesOf (fun l ↦ dirEnds l.2) {l | l.2 ∈ (G l.1).lines})

/-- **P. 283** (`p283:type1`). An s-digraph of type 1 is an s-digraph, with the same balance. -/
theorem typedSDigraph_balanced_one (G : SDigraph V) :
    TypedSDigraph.Balanced (fun _ : Fin 1 ↦ G) ↔ G.Balanced := by
  refine allPositive_cyclesOf_iff ⟨fun l ↦ (0, l), fun _ _ h ↦ congrArg Prod.snd h⟩ (fun _ ↦ rfl)
    (fun _ ↦ rfl) ?_
  ext ⟨c, l⟩
  obtain rfl := Fin.fin_one_eq_zero c
  refine ⟨fun h ↦ ⟨l, h, rfl⟩, fun ⟨_, h, h'⟩ ↦ ?_⟩
  cases h'
  exact h

/-- **P. 283** (`p283:type1-graph`). An s-graph of type 1 is an s-graph, with the same balance. -/
theorem typedSGraph_balanced_one (G : SGraph V) :
    TypedSGraph.Balanced (fun _ : Fin 1 ↦ G) ↔ G.Balanced := by
  refine allPositive_cyclesOf_iff ⟨fun l ↦ (0, l), fun _ _ h ↦ congrArg Prod.snd h⟩ (fun _ ↦ rfl)
    (fun _ ↦ rfl) ?_
  ext ⟨c, e⟩
  obtain rfl := Fin.fin_one_eq_zero c
  refine ⟨fun h ↦ ⟨e, h, rfl⟩, fun ⟨_, h, h'⟩ ↦ ?_⟩
  cases h'
  exact h

/-- If the points have labels `1` and `-1` such that the positive lines join points with the same label,
and the negative lines points with different labels, then the s-graph of type `τ` is balanced. -/
theorem TypedSGraph.balanced_of_labels {G : TypedSGraph τ V} (s : V → ℤˣ)
    (hpos : ∀ c A B, (G c).pos.Adj A B → s A = s B)
    (hneg : ∀ c A B, (G c).neg.Adj A B → s A = -s B) : G.Balanced := by
  rintro C ⟨hsub, hC⟩
  refine hC.cycleSign_eq_one s ?_
  rintro ⟨c, e⟩ hl A B rfl
  by_cases hn : (G c).neg.Adj A B
  · simp [TypedSGraph.sign, SGraph.sign, hn, hneg c A B hn, Int.units_mul_self]
  · have hp : (G c).pos.Adj A B := (hsub hl : (G c).graph.Adj A B).resolve_right hn
    simp [TypedSGraph.sign, SGraph.sign, hn, hpos c A B hp, Int.units_mul_self]

/-- The s-graph of type 2 on P, O and X with the given positive and negative lines of type L, and the
given positive lines of type U. -/
def heiderGraph (L notL U : Set (Sym2 POX)) (h : Disjoint L notL) : TypedSGraph 2 POX :=
  ![⟨SimpleGraph.fromEdgeSet L, SimpleGraph.fromEdgeSet notL, by
      rw [SimpleGraph.fromEdgeSet_disjoint, SimpleGraph.edgeSet_fromEdgeSet]
      exact h.mono_right Set.sdiff_subset⟩,
    ⟨SimpleGraph.fromEdgeSet U, ⊥, disjoint_bot_right⟩]

/-- **P. 278** (`p278:examples`). The five examples of balanced states, after Heider: P likes something
he made (PUX, PLX); P likes what his friend likes (PLO, OLX, PLX); P dislikes what his friend dislikes
(PLO, O~LX, P~LX); P likes what his enemy dislikes (P~LO, O~LX, PLX); and P's son likes what P likes
(PUO, PLX, OLX). They are balanced by the paper's definition. The cycles of a signed graph with directed
lines ignore the directions (p. 285), so the relations are taken without them. -/
theorem heider_examples :
    (heiderGraph {s(.P, .X)} ∅ {s(.P, .X)} (by simp)).Balanced ∧
    (heiderGraph {s(.P, .O), s(.O, .X), s(.P, .X)} ∅ ∅ (by simp)).Balanced ∧
    (heiderGraph {s(.P, .O)} {s(.O, .X), s(.P, .X)} ∅ (by simp)).Balanced ∧
    (heiderGraph {s(.P, .X)} {s(.P, .O), s(.O, .X)} ∅ (by simp)).Balanced ∧
    (heiderGraph {s(.P, .X), s(.O, .X)} ∅ {s(.P, .O)} (by simp)).Balanced := by
  refine ⟨TypedSGraph.balanced_of_labels (fun _ ↦ 1) ?_ ?_,
    TypedSGraph.balanced_of_labels (fun _ ↦ 1) ?_ ?_,
    TypedSGraph.balanced_of_labels (fun Q ↦ if Q = .X then -1 else 1) ?_ ?_,
    TypedSGraph.balanced_of_labels (fun Q ↦ if Q = .O then -1 else 1) ?_ ?_,
    TypedSGraph.balanced_of_labels (fun _ ↦ 1) ?_ ?_⟩ <;>
  · simp only [heiderGraph, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    decide

end Cartwright1956
