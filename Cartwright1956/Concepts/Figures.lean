module

public import Cartwright1956.Concepts.Semicycles

/-! # Figures 1, 2 and 3 (pp. 281-283) -/

@[expose] public section

namespace Cartwright1956

open SimpleGraph

/-- The graph of Fig. 1 (p. 282). -/
def fig1 : SimpleGraph Point4 := fromEdgeSet {s(.A, .B), s(.A, .D), s(.B, .D), s(.C, .D)}

/-- **Fig. 1** (`p281:fig1`). The graph has four points and four lines. D is in the relation with all
other persons, while C is in the relation only with D. -/
theorem fig1_spec : Fintype.card Point4 = 4 ∧ fig1.edgeSet.ncard = 4 ∧
    (∀ Q, fig1.Adj .D Q ↔ Q ≠ .D) ∧ ∀ Q, fig1.Adj .C Q ↔ Q = .D := by
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [fig1, ncard_edgeSet_eq]; decide
  · rw [fig1]; decide
  · rw [fig1]; decide

/-- The directed lines of Fig. 2 (p. 282). The points A, B, C and D are the ones of Fig. 1. -/
def fig2 : Set (Point4 × Point4) := {(.A, .B), (.A, .D), (.D, .A), (.D, .B), (.C, .D)}

/-- The lines of Fig. 2, as a finite set. -/
def fig2Lines : Finset (Point4 × Point4) := {(.A, .B), (.A, .D), (.D, .A), (.D, .B), (.C, .D)}

theorem coe_fig2Lines : fig2 = ↑fig2Lines := by simp [fig2, fig2Lines]

/-- The three semicycles of Fig. 2, as a finite set. -/
def fig2Semicycles : Finset (Finset (Point4 × Point4)) :=
  {{(.A, .D), (.D, .A)}, {(.A, .D), (.D, .B), (.A, .B)}, {(.D, .A), (.D, .B), (.A, .B)}}

set_option synthInstance.maxSize 512 in
/-- **Fig. 2** (`p283:fig2`). There are three semicycles in the digraph of Fig. 2, which has five
directed lines. The paper prints the third as DA, BD, AB, with a reversed arrow: Fig. 2 has the line
DB and no line BD. -/
theorem fig2_semicycles : fig2.ncard = 5 ∧ cyclesOf dirEnds fig2 =
    {{(.A, .D), (.D, .A)}, {(.A, .D), (.D, .B), (.A, .B)}, {(.D, .A), (.D, .B), (.A, .B)}} := by
  rw [coe_fig2Lines, Set.ncard_coe_finset]
  refine ⟨by decide, Set.Subset.antisymm (fun C hC ↦ ?_) ?_⟩
  · suffices C ∈ fig2Semicycles by simpa [fig2Semicycles] using this
    exact cyclesOf_induction_four hC hC.2.card_mem_Icc.2 (by decide) (by decide) (by decide)
  · rintro C (rfl | rfl | rfl)
    · exact pair_mem_cyclesOf .A .D (by decide) (by decide)
    · exact triple_mem_cyclesOf .A .D .B (by decide) (by decide)
    · exact triple_mem_cyclesOf .A .D .B (by decide) (by decide)

/-- **Fig. 2** (`p283:fig2-cycles`). The last two of these semicycles are not cycles; the first is. -/
theorem fig2_dicycles : dicyclesOf fig2 = {{(.A, .D), (.D, .A)}} := by
  refine Set.Subset.antisymm (fun C hC ↦ ?_) ?_
  · have hC' := fig2_semicycles.2 ▸ dicyclesOf_subset _ hC
    obtain ⟨-, n, v, hv, hrange⟩ := hC
    -- In a cycle, no two lines go to the same point, and no two start at the same one.
    have h₁ : ∀ l ∈ C, ∀ l' ∈ C, l.1 = l'.1 → l = l' := by
      intro l hl l' hl' h
      rw [← Finset.mem_coe, hrange] at hl hl'
      obtain ⟨i, rfl⟩ := hl
      obtain ⟨j, rfl⟩ := hl'
      rw [hv h]
    rcases hC' with rfl | rfl | rfl
    · rfl
    · exact absurd h₁ (by decide)
    · exact absurd h₁ (by decide)
  · rintro C rfl
    exact mem_dicyclesOf_of_card_two (by rw [fig2_semicycles.2]; exact .inl rfl) rfl

/-- The s-graph of Fig. 3 (p. 283). -/
def fig3 : SGraph Point4 where
  pos := fromEdgeSet {s(.A, .B), s(.C, .D), s(.A, .D)}
  neg := fromEdgeSet {s(.B, .C), s(.A, .C)}
  disjoint := by rw [SimpleGraph.disjoint_left]; decide

/-- **Fig. 3** (`p283:fig3`). The s-graph has five lines. A and B like each other, A and C dislike each
other, and B and D have a relationship of indifference: no line joins them. -/
theorem fig3_spec : fig3.graph.edgeSet.ncard = 5 ∧ fig3.pos.Adj .A .B ∧ fig3.neg.Adj .A .C ∧
    ¬fig3.graph.Adj .B .D := by
  simp only [fig3, SGraph.graph]
  exact ⟨by rw [ncard_edgeSet_eq]; decide, by decide, by decide, by decide⟩

end Cartwright1956
