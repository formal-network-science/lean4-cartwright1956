module

public import Cartwright1956.Balance.Signs

/-! # Relations of different types (pp. 285-286, 291-292) -/

@[expose] public section

namespace Cartwright1956

variable {τ : ℕ} {V : Type*}

/-- **P. 292** (`p292:two-cycles`). Two lines of different types that join the same two points form a
cycle of length 2, whose sign is the product of their signs. In particular a positive liking relation
forms a positive cycle with a positive unit relation, and a negative liking relation a negative one. -/
theorem TypedSGraph.pair_mem_cycles [DecidableEq V] (G : TypedSGraph τ V) {c c' : Fin τ} (hc : c ≠ c') {e : Sym2 V}
    (h : e ∈ (G c).graph.edgeSet) (h' : e ∈ (G c').graph.edgeSet) :
    ({(c, e), (c', e)} : Finset (Fin τ × Sym2 V)) ∈ G.cycles ∧
      cycleSign G.sign {(c, e), (c', e)} = (G c).sign e * (G c').sign e := by
  sorry

/-- **P. 285** (`p285:type2`). In a situation containing two entities, an s-graph of type `τ` is
balanced exactly when all relations between them have the same sign, as in Heider's definition. -/
theorem heider_two_entities [Fintype V] (hV : Fintype.card V = 2) (G : TypedSGraph τ V) :
    G.Balanced ↔ ∀ l ∈ G.lines, ∀ l' ∈ G.lines, G.sign l = G.sign l' := by
  sorry

/-- **Digraphs of type `τ`** (p. 283). The lines have `τ` colors, and the lines of each color form an
s-digraph on the same points; a P-O-X unit with the relations L and U is an s-digraph of type 2. -/
abbrev TypedSDigraph (τ : ℕ) (V : Type*) : Type _ := Fin τ → SDigraph V

/-- An s-digraph of type `τ` is **balanced** if all of its semicycles, whatever the types of their lines,
are positive (pp. 283, 285-286). -/
def TypedSDigraph.Balanced (G : TypedSDigraph τ V) : Prop :=
  AllPositive (fun l : Fin τ × V × V ↦ (G l.1).sign l.2)
    (cyclesOf (fun l ↦ dirEnds l.2) {l | l.2 ∈ (G l.1).lines})

/-- **P. 283** (`p283:type1`). An s-digraph of type 1 is an s-digraph, with the same balance. -/
theorem typedSDigraph_balanced_one (G : SDigraph V) :
    TypedSDigraph.Balanced (fun _ : Fin 1 ↦ G) ↔ G.Balanced := by
  sorry

/-- **P. 283** (`p283:type1-graph`). An s-graph of type 1 is an s-graph, with the same balance. -/
theorem typedSGraph_balanced_one (G : SGraph V) :
    TypedSGraph.Balanced (fun _ : Fin 1 ↦ G) ↔ G.Balanced := by
  sorry

end Cartwright1956
