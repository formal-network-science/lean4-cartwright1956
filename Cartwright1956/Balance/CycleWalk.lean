module

public import Cartwright1956.Defs
public import Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-! # The cycles of an s-graph are the cycles of Mathlib

A cycle of an s-graph is a set of lines (`SGraph.cycles`). It is the set of lines of a closed walk
without repeated points, `SimpleGraph.Walk.IsCycle` in Mathlib. -/

@[expose] public section

namespace Cartwright1956

variable {V : Type*}

/-- **P. 283** (`p283:cycle`). The cycles of an s-graph are the sets of lines of the walks that are
cycles in Mathlib's sense. The length of the walk is the number of lines. -/
theorem mem_cycles_iff_exists_walk {G : SGraph V} {C : Finset (Sym2 V)} :
    C ∈ G.cycles ↔ ∃ (A : V) (p : G.graph.Walk A A),
      p.IsCycle ∧ (C : Set (Sym2 V)) = {e | e ∈ p.edges} ∧ C.card = p.length := by
  sorry

end Cartwright1956
