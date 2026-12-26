module

public import Cartwright1956.Adequacy.Jordan
public import Cartwright1956.Further.Values

/-! # The units that the review of Heider's theory describes (pp. 277-280)

Each unit has one relation, of type L or U, between any two of its three entities, and is balanced or not by
the paper's definition for s-graphs of type 2. The three relations are given in the order PO, OX, PX. The
two persons of Newcomb's A-B-X model are P and O here. The cycles of a signed graph with directed lines
ignore the directions (p. 285), so the relations are taken without them. -/

@[expose] public section

namespace Cartwright1956

open JordanRelation

/-- **P. 277** (`p277:bad-event`). If P has a relation of affection for O, O is responsible for X, and P
evaluates X as bad, then the P-O-X unit is in a state of imbalance. -/
theorem unit_not_balanced_of_bad : ¬(Situation.jordanGraph (L, U, notL)).Balanced := by
  rw [Situation.jordanGraph_balanced_iff]
  decide

/-- **P. 278** (`p278:event`). When O has produced the event X, the P-O-X unit is balanced exactly when P's
evaluations of O and of X have the same sign. -/
theorem unit_balanced_of_event :
    ∀ r ∈ ({L, notL} : Set JordanRelation), ∀ r' ∈ ({L, notL} : Set JordanRelation),
      ((Situation.jordanGraph (r, U, r')).Balanced ↔ Situation.relSign r = Situation.relSign r') := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Situation.jordanGraph_balanced_iff]
  decide

/-- **P. 279** (`p279:four`). Horowitz, Lyons and Perlmutter "seem to imply" that the P-O-Q-X unit is balanced
if the units P-O-X and P-Q-X are both balanced. Each of these units has one cycle. For the relations that
they consider, those of P, O and Q to X and of P to O and Q, this is true: the lines are those of Fig. 9, with
A, B, C, D for P, O, X, Q. With a relation between Q and O, which they do not consider, it is false. -/
theorem unit_four :
    (∀ G : SGraph Point4, G.graph = fig9 → cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = 1 →
      cycleSign G.sign {s(.A, .C), s(.C, .D), s(.D, .A)} = 1 → G.Balanced) ∧
    ∃ G : SGraph Point4, G.graph = ⊤ ∧ cycleSign G.sign {s(.A, .B), s(.B, .C), s(.C, .A)} = 1 ∧
      cycleSign G.sign {s(.A, .C), s(.C, .D), s(.D, .A)} = 1 ∧ ¬G.Balanced := by
  refine ⟨fun G hG h h' ↦ (fig9_balanced_iff hG).2.2 ⟨h, h'⟩, ?_⟩
  let G : SGraph Point4 :=
    { pos := fig9
      neg := SimpleGraph.fromEdgeSet {s(.B, .D)}
      disjoint := by rw [SimpleGraph.disjoint_left, fig9]; decide }
  have hG : G.graph = ⊤ := by
    simp only [G, SGraph.graph, fig9]; ext a b; revert a b; decide
  refine ⟨G, hG, ?_, ?_, fun h ↦ ?_⟩
  · simp only [SGraph.sign_eq, G]; decide
  · simp only [SGraph.sign_eq, G]; decide
  · have := h {s(.A, .B), s(.B, .D), s(.D, .A)} (by
      rw [SGraph.cycles, hG]
      exact triangle_mem_cyclesOf Point4.A Point4.B Point4.D (by decide))
    simp only [SGraph.sign_eq, G] at this
    exact absurd this (by decide)

/-- **P. 280** (`p280:newcomb`). Newcomb's outcome a, attraction and attitudes of the same sign toward X, is
a balanced state. If little attraction means a negative L relation, then his outcome b, with attitudes of
different signs toward X, is balanced too. -/
theorem newcomb_outcomes :
    ∀ r ∈ ({L, notL} : Set JordanRelation), ∀ r' ∈ ({L, notL} : Set JordanRelation),
      (Situation.relSign r = Situation.relSign r' → (Situation.jordanGraph (L, r, r')).Balanced) ∧
      (Situation.relSign r ≠ Situation.relSign r' → (Situation.jordanGraph (notL, r, r')).Balanced) := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Situation.jordanGraph_balanced_iff]
  decide

end Cartwright1956
