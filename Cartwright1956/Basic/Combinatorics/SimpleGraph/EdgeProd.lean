module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-! # The product of labels along a walk -/

@[expose] public section

namespace SimpleGraph.Walk

variable {V M : Type*} {G : SimpleGraph V} [Monoid M]

/-- The product of the labels `σ e` of the edges of a walk, in order. For labels `1` and `-1` it is the
sign of the walk. -/
def edgeProd (σ : Sym2 V → M) {u v : V} (p : G.Walk u v) : M := (p.edges.map σ).prod

end SimpleGraph.Walk
