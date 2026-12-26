module

public import Cartwright1956.Defs
public import Mathlib.Data.Fintype.Basic

/-! # The points of the figures form finite types -/

@[expose] public section

namespace Cartwright1956

instance : Fintype POX := ⟨{.P, .O, .X}, fun Q ↦ by cases Q <;> decide⟩

instance : Fintype Point4 := ⟨{.A, .B, .C, .D}, fun Q ↦ by cases Q <;> decide⟩

instance : Fintype Point6 := ⟨{.A, .B, .C, .D, .E, .F}, fun Q ↦ by cases Q <;> decide⟩

end Cartwright1956
