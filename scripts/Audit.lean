module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Cartwright1956/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, but not the
-- Challenge, which holds a copy of the paper's definitions under the library's names, and every
-- module of the libraries that this repository requires. Generate the lines with
--   { find Cartwright1956 -name '*.lean'; (cd palomar && find . -name Solution.lean)
--     for p in NetworkScience NetSciSignedNetworks; do
--       (cd .lake/packages/$p && find $p -name '*.lean' && ls $p.lean); done; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort -u
import all Cartwright1956.Adequacy.Jordan
import all Cartwright1956.Adequacy.Units
import all Cartwright1956.Balance.CycleWalk
import all Cartwright1956.Balance.Digraphs
import all Cartwright1956.Balance.FourPoints
import all Cartwright1956.Balance.Signs
import all Cartwright1956.Balance.SmallCycles
import all Cartwright1956.Balance.ThreePoints
import all Cartwright1956.Balance.Types
import all Cartwright1956.Basic.Combinatorics.SimpleGraph.EdgeProd
import all Cartwright1956.Basic.Combinatorics.SimpleGraph.FirstHit
import all Cartwright1956.Basic.Combinatorics.SimpleGraph.InducePreconnected
import all Cartwright1956.Concepts.Figures
import all Cartwright1956.Concepts.Points
import all Cartwright1956.Concepts.Relations
import all Cartwright1956.Concepts.Semicycles
import all Cartwright1956.Defs
import all Cartwright1956.External.Harary1953.Theorems
import all Cartwright1956.External.Harary1955.LocalBalance
import all Cartwright1956.Further.Degree
import all Cartwright1956.Further.LocalBalance
import all Cartwright1956.Further.NBalance
import all Cartwright1956.Further.Values
import all Cartwright1956.Solution
import all Cartwright1956.Theorems.Figures
import all Cartwright1956.Theorems.Paths
import all Cartwright1956.Theorems.Structure
import all Cartwright1956.Theorems.Symmetric
import all NetSciSignedNetworks
import all NetworkScience
import all NetworkScience.ForMathlib.Algebra.BigOperators.DyadSum
import all NetworkScience.ForMathlib.Algebra.BigOperators.FinPairs
import all NetworkScience.ForMathlib.Algebra.BigOperators.Sym2
import all NetworkScience.ForMathlib.Analysis.GeneralizedIterativeScaling
import all NetworkScience.ForMathlib.Combinatorics.ClassCount
import all NetworkScience.ForMathlib.Combinatorics.Pairing
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.SupEdge
import all NetworkScience.ForMathlib.Combinatorics.SimpleGraph.Switching
import all NetworkScience.ForMathlib.Data.Multiset.MapEq
import all NetworkScience.ForMathlib.Data.Nat.DigitsUnique
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Irreducible
import all NetworkScience.ForMathlib.LinearAlgebra.Matrix.Spectrum
import all NetworkScience.ForMathlib.MeasureTheory.Integral.Dirichlet
import all NetworkScience.ForMathlib.Order.EventuallyConst
import all NetworkScience.ForMathlib.Probability.Binomial
import all NetworkScience.ForMathlib.Probability.ChiSquared
import all NetworkScience.ForMathlib.Probability.FiniteExponentialFamily
import all NetworkScience.ForMathlib.Probability.Poisson
import all NetworkScience.ForMathlib.Probability.PoissonSplitting
import all NetworkScience.ForMathlib.Probability.SetBernoulli
import all NetworkScience.Multigraph.Basic
import all NetworkScience.Multigraph.Blocks
import all NetworkScience.Multigraph.Configuration
import all NetworkScience.Multigraph.Directed
import all NetworkScience.Partition.Basic

/-!
# Axiom and dependency audit

Run with `lake env lean scripts/Audit.lean` after `lake build`.

For every numbered result of the paper, this prints the axioms it depends on and the results from
prior work (`External/`) that it uses, whether proved there or, in a conditional formalization,
assumed as hypotheses of its statement. It then checks every declaration of the library and the
theorems that Palomar's comparator checks. The run fails if any of them depends on an axiom other
than Lean's standard `propext`, `Classical.choice` and `Quot.sound` (a `sorry` shows up as the
axiom `sorryAx`). Its table of results is the source of the report's dependency table.

It also writes the *route* of every numbered result to `.lake/route_deps.tsv`: the other
numbered results that its proof uses, found by following the proof through the library's helper
lemmas and stopping at numbered results, together with the TeX label that the result's docstring
names in backticks. `scripts/route_check.py` compares these routes with the
results that the paper's proofs cite.

The library's modules are imported with `import all`, which makes the proofs of their theorems
available: the module system does not export them otherwise. The traversal tests membership in a
precomputed set of the library's constants; looking up each constant's module instead
(`Environment.getModuleIdxFor?`) makes the interpreted script take minutes.

Keep one `import all` line per module of the libraries, each on its own line: a module that is
missing is still imported through the others, but without its proofs, and the audit then misses the
axioms and the routes inside them. The CI template checks the list.
-/

open Lean Elab Command

namespace Audit

/-- The results from prior work, proved in `External/`: the two theorems of Harary (1953) and the theorem on
local balance of Harary (1955). The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Harary (1953), Theorem 2", ``External.Harary1953.theorem2),
   ("Harary (1953), Theorem 3", ``External.Harary1953.theorem3),
   ("Harary (1955), local balance", ``External.Harary1955.localBalance)]

/-- The results of the paper's references and the claims of the paper, in the order of
`docs/Cartwright1956/paper_routes.tsv`, whose labels they have. -/
meta def paperResults : List (String × Name) :=
  [("harary1953:theorem2", ``External.Harary1953.theorem2),
   ("harary1953:theorem3", ``External.Harary1953.theorem3),
   ("harary1955:local-balance", ``External.Harary1955.localBalance),
   ("p277:bad-event", ``Cartwright1956.unit_not_balanced_of_bad),
   ("p278:examples", ``Cartwright1956.heider_examples),
   ("p278:event", ``Cartwright1956.unit_balanced_of_event),
   ("p279:four", ``Cartwright1956.unit_four),
   ("p280:newcomb", ``Cartwright1956.newcomb_outcomes),
   ("p281:relation", ``Cartwright1956.graphEquivRelation),
   ("p281:matrix", ``Cartwright1956.graph_matrix),
   ("p281:fig1", ``Cartwright1956.fig1_spec),
   ("p283:fig2", ``Cartwright1956.fig2_semicycles),
   ("p283:fig2-cycles", ``Cartwright1956.fig2_dicycles),
   ("p283:fig3", ``Cartwright1956.fig3_spec),
   ("p283:cycle", ``Cartwright1956.mem_cycles_iff_exists_walk),
   ("p283:cycle-semicycle", ``Cartwright1956.dicyclesOf_subset),
   ("p283:semicycle-two", ``Cartwright1956.mem_dicyclesOf_of_card_two),
   ("p283:type1", ``Cartwright1956.typedSDigraph_balanced_one),
   ("p283:type1-graph", ``Cartwright1956.typedSGraph_balanced_one),
   ("p283:fig4-cycle", ``Cartwright1956.fig4_cycles),
   ("p283:fig4", ``Cartwright1956.fig4_balanced),
   ("p284:even", ``Cartwright1956.cycleSign_eq),
   ("p284:positive-lines", ``Cartwright1956.cycleSign_eq_one_of_forall),
   ("p284:vacuous", ``Cartwright1956.SGraph.balanced_of_cycles_eq_empty),
   ("p284:heider3", ``Cartwright1956.heider_three_entities),
   ("p284:fig5-cycles", ``Cartwright1956.fig5_cycles),
   ("p284:fig5", ``Cartwright1956.fig5_balanced),
   ("p285:fig6-semicycles", ``Cartwright1956.pox_semicycles),
   ("p285:pox-like", ``Cartwright1956.pox_balanced_of_like),
   ("p285:pox-dislike", ``Cartwright1956.pox_balanced_of_dislike),
   ("p285:pox-mixed", ``Cartwright1956.pox_not_balanced),
   ("p285:fig6", ``Cartwright1956.fig6_balanced),
   ("p285:object", ``Cartwright1956.pox_isObject_iff),
   ("p285:type2", ``Cartwright1956.heider_two_entities),
   ("p286:thm-paths", ``Cartwright1956.theorem_paths),
   ("p286:fig7-paths", ``Cartwright1956.fig7_paths),
   ("p286:thm-structure", ``Cartwright1956.structure_theorem),
   ("p286:fig7", ``Cartwright1956.fig7_balanced),
   ("p286:fig8a", ``Cartwright1956.fig8a_balanced),
   ("p286:fig8b", ``Cartwright1956.fig8b_balanced),
   ("p287:cliques", ``Cartwright1956.SGraph.Balanced.exists_cliques),
   ("p287:empty", ``Cartwright1956.isSeparation_univ_empty),
   ("p287:empty-connected", ``Cartwright1956.SGraph.IsSeparation.eq_empty_or_eq_empty),
   ("p287:fig7-influence", ``Cartwright1956.fig7_influence),
   ("p287:fig7-influence-any", ``Cartwright1956.fig7_influence_any),
   ("p287:influence-any", ``Cartwright1956.SGraph.Balanced.pathSign_eq),
   ("p287:influence-cliques", ``Cartwright1956.SGraph.Balanced.exists_influence),
   ("p288:degree-range", ``Cartwright1956.SGraph.degree_mem_Icc),
   ("p288:degree-one", ``Cartwright1956.SGraph.degree_eq_one_iff),
   ("p288:probability", ``Cartwright1956.SGraph.degree_eq_probability),
   ("p288:k3", ``Cartwright1956.degree_complete_three),
   ("p288:fig9", ``Cartwright1956.fig9_degree),
   ("p288:fig9-values", ``Cartwright1956.fig9_values),
   ("p288:degree-digraph", ``Cartwright1956.SDigraph.degree_spec),
   ("p289:degree-N", ``Cartwright1956.SGraph.degreeN_spec),
   ("p289:fig10", ``Cartwright1956.fig10_spec),
   ("p289:weights", ``Cartwright1956.weightedRatio_eq_degreeN),
   ("p289:thm-local", ``Cartwright1956.theorem_local_balance),
   ("p289:fig11-articulation", ``Cartwright1956.fig11_articulation),
   ("p289:fig11", ``Cartwright1956.fig11_balancedAt),
   ("p289:fig11-cycle", ``Cartwright1956.fig11_cycle),
   ("p289:local-N", ``Cartwright1956.SGraph.degreeNAt_spec),
   ("p290:unsymmetric", ``Cartwright1956.not_balanced_of_unsymmetric),
   ("p290:symmetric", ``Cartwright1956.SGraph.toSDigraph_balanced_iff),
   ("p290:three-situations", ``Cartwright1956.three_situations),
   ("p291:no-line", ``Cartwright1956.revisedGraph_cycles_eq_empty),
   ("p291:remain", ``Cartwright1956.revisedGraph_balanced_iff),
   ("p291:counts", ``Cartwright1956.jordan_counts),
   ("p292:two-cycles", ``Cartwright1956.TypedSGraph.pair_mem_cycles)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Cartwright1956/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Cartwright1956Challenge.mem_cycles_iff_exists_walk,
   ``Cartwright1956Challenge.theorem_paths,
   ``Cartwright1956Challenge.structure_theorem,
   ``Cartwright1956Challenge.influence_within,
   ``Cartwright1956Challenge.influence_between,
   ``Cartwright1956Challenge.theorem_local_balance,
   ``Cartwright1956Challenge.fig11_spec,
   ``Cartwright1956Challenge.degree_mem_Icc,
   ``Cartwright1956Challenge.degree_eq_one_iff,
   ``Cartwright1956Challenge.degree_complete_three,
   ``Cartwright1956Challenge.fig9_degree,
   ``Cartwright1956Challenge.fig9_values,
   ``Cartwright1956Challenge.fig10_spec,
   ``Cartwright1956Challenge.heider_three_entities,
   ``Cartwright1956Challenge.heider_two_entities,
   ``Cartwright1956Challenge.pox_semicycles,
   ``Cartwright1956Challenge.pox_balanced,
   ``Cartwright1956Challenge.not_balanced_of_unsymmetric]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Cartwright1956` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or of a library that this repository
requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Cartwright1956).isPrefixOf m && m != `Cartwright1956.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciSignedNetworks).isPrefixOf m

/-- The constants declared in the library. -/
meta def libraryConstants (env : Environment) : NameSet := Id.run do
  let mut s : NameSet := {}
  for m in env.header.moduleNames, d in env.header.moduleData do
    if isLibraryModule m then
      for c in d.constNames do
        s := s.insert c
  return s

/-- The constants used by the type and the value of `c`. -/
meta def usedConstants (env : Environment) (c : Name) : Array Name :=
  match env.find? c with
  | some (.thmInfo t) => t.type.getUsedConstants ++ t.value.getUsedConstants
  | some (.defnInfo d) => d.type.getUsedConstants ++ d.value.getUsedConstants
  | some (.opaqueInfo o) => o.type.getUsedConstants ++ o.value.getUsedConstants
  | some (.inductInfo i) => i.type.getUsedConstants ++ i.ctors.toArray
  | some ci => ci.type.getUsedConstants
  | none => #[]

/-- The external results reached from `root` through constants of the library, without looking
inside the proofs of the external results themselves. `deps` caches the constants of the library
that each constant uses, across calls. -/
meta def externalUses (env : Environment) (library : NameSet) (deps : NameMap (Array Name))
    (root : Name) :
    List Name × NameMap (Array Name) := Id.run do
  let externals := externalResults.map (·.2)
  let mut deps := deps
  let mut visited : NameSet := {}
  let mut stack : List Name := [root]
  let mut found : NameSet := {}
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c then continue
      visited := visited.insert c
      if c != root && externals.contains c then
        found := found.insert c
        continue
      let ds := match deps.find? c with
        | some ds => ds
        | none => (usedConstants env c).filter library.contains
      deps := deps.insert c ds
      for d in ds do
        if !visited.contains d then stack := d :: stack
  return (externalResults.filterMap fun (_, n) => if found.contains n then some n else none, deps)

/-- Where `#audit` writes the routes, relative to the project root (`.lake/` is not committed). -/
meta def routeFile : System.FilePath := ".lake/route_deps.tsv"

/-- The numbered results that the proof of `root` uses: those reached from it through constants
of the library, without looking inside the proofs of numbered results themselves. -/
meta def resultUses (env : Environment) (library results : NameSet) (root : Name) :
    Array Name := Id.run do
  let mut visited : NameSet := {}
  let mut stack : List Name := (usedConstants env root).toList
  let mut found : Array Name := #[]
  while true do
    match stack with
    | [] => break
    | c :: rest =>
      stack := rest
      if visited.contains c || c == root then continue
      visited := visited.insert c
      if results.contains c then
        found := found.push c
        continue
      if !library.contains c then continue
      for d in usedConstants env c do
        if !visited.contains d then stack := d :: stack
  return found

/-- The code spans of the docstring of `c` that contain no space or comma: the candidates for its
TeX label. -/
meta def docLabels (env : Environment) (c : Name) : IO (Array String) := do
  let some doc ← findDocString? env c | return #[]
  let mut out : Array String := #[]
  let mut inside := false
  for part in doc.splitOn "`" do
    if inside && !part.isEmpty && !part.any (fun ch => ch.isWhitespace || ch == ',') then
      out := out.push part
    inside := !inside
  return out

elab "#audit" : command => do
  let env ← getEnv
  let mut bad : Array Name := #[]
  let library := libraryConstants env
  let mut deps : NameMap (Array Name) := {}
  let mut rows : Array String := #["| Result | Lean | Results from prior work used | Axioms |",
    "| --- | --- | --- | --- |"]
  for (label, n) in paperResults do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
    let (uses, deps') := externalUses env library deps n
    deps := deps'
    let usesStr := if uses.isEmpty then "–" else ", ".intercalate (uses.map fun u => s!"`{u}`")
    let axStr := ", ".intercalate (axs.toList.map toString)
    rows := rows.push s!"| {label} | `{n}` | {usesStr} | {axStr} |"
  for n in solutionResults ++ externalResults.map (·.2) do
    let axs ← liftCoreM <| collectAxioms n
    if axs.any (!standardAxioms.contains ·) then bad := bad.push n
  -- Every declaration of the library, including private and auxiliary ones.
  for c in library do
    let axs ← liftCoreM <| collectAxioms c
    if axs.any (!standardAxioms.contains ·) then bad := bad.push c
  -- The routes: for each numbered result, its docstring's labels and the results it uses.
  let results : NameSet := paperResults.foldl (fun s p => s.insert p.2) {}
  let mut routes : Array String := #[]
  for (label, n) in paperResults do
    let labels ← docLabels env n
    let uses := resultUses env library results n
    routes := routes.push (s!"{label}\t{n}\t{",".intercalate labels.toList}\t" ++
      ",".intercalate (uses.map toString).toList)
  IO.FS.createDirAll ".lake"
  IO.FS.writeFile routeFile ("\n".intercalate routes.toList ++ "\n")
  logInfo ("\n".intercalate rows.toList ++
    s!"\n\nChecked {library.size} declarations of the library: " ++
    (if bad.isEmpty then "all use only the standard axioms." else "see the error."))
  unless bad.isEmpty do
    throwError m!"non-standard axioms used by: {bad}"

end Audit

#audit
