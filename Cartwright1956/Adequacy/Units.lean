module

public import Cartwright1956.Adequacy.Jordan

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
