module

public meta import Lean.Elab.Command
public meta import Lean.DocString
-- One `import all` line per module of the libraries, so that proofs are visible to the dependency
-- traversal (the module system hides them from a plain `import`): every module of `Fortunato2007/`
-- (`Basic/`, `External/` and the paper's library), the paper's Solution in `palomar/`, and every
-- module of the libraries this repository requires, but no Challenge, which holds a copy of the
-- paper's definitions under the library's names. Generate the lines of this repository with
--   { find Fortunato2007 -name '*.lean'; cd palomar && find . -name Solution.lean; } |
--     sed 's#^\./##; s/\.lean$//; s#/#.#g; s/^/import all /' | sort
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
import all NetSciCommunityDetection
import all Fortunato2007.Basic.Combinatorics.SimpleGraph.Quotient
import all Fortunato2007.Bridge
import all Fortunato2007.Cliques
import all Fortunato2007.Conclusions
import all Fortunato2007.Consequences.FourCliques
import all Fortunato2007.Consequences.FourCliquesNetwork
import all Fortunato2007.Consequences.Merging
import all Fortunato2007.Consequences.RingOfCliques
import all Fortunato2007.Consequences.TwoCliques
import all Fortunato2007.Counts
import all Fortunato2007.Defs
import all Fortunato2007.Explicit
import all Fortunato2007.External.DanonEtAl2005.DisjointComponents
import all Fortunato2007.External.GuimeraEtAl2004.OneDimensionalLattice
import all Fortunato2007.External.NewmanGirvan2004.Modularity
import all Fortunato2007.External.RadicchiEtAl2004.WeakCommunity
import all Fortunato2007.Introduction
import all Fortunato2007.Labellings
import all Fortunato2007.Modularity
import all Fortunato2007.MostModular.Bounds
import all Fortunato2007.MostModular.Bridgeless
import all Fortunato2007.MostModular.Connected
import all Fortunato2007.MostModular.Disconnected
import all Fortunato2007.MostModular.Lattice
import all Fortunato2007.MostModular.Nodes
import all Fortunato2007.MostModular.OptimalNumber
import all Fortunato2007.MostModular.Ring
import all Fortunato2007.MostModular.RingGroups
import all Fortunato2007.MostModular.RingNetwork
import all Fortunato2007.NullModel
import all Fortunato2007.Partitions
import all Fortunato2007.ResolutionLimit.Components
import all Fortunato2007.ResolutionLimit.Merge
import all Fortunato2007.ResolutionLimit.Thresholds
import all Fortunato2007.ResolutionLimit.WeakModules
import all Fortunato2007.ResolutionLimit.WholeNetwork
import all Fortunato2007.Solution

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
names in backticks. `route_check.py` (in the skill's `scripts/`) compares these routes with the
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

/-- The results from prior work, with a short label: the theorems proved in `External/` or, when
general, in `Basic/`, and, in a conditional formalization, the propositions assumed as hypotheses.
The traversal stops at them. -/
meta def externalResults : List (String × Name) :=
  [("Newman, Girvan 2004, Eq. (5)", ``External.NewmanGirvan2004.equation5),
   ("Guimerà et al. 2004, Eq. (4)", ``External.GuimeraEtAl2004.equation4),
   ("Danon et al. 2005, disjoint components", ``External.DanonEtAl2005.modularity_disjointComponents),
   ("Danon et al. 2005, limit", ``External.DanonEtAl2005.tendsto_modularity)]

/-- The numbered results of the paper, in the order of the paper. -/
meta def paperResults : List (String × Name) :=
  [("sec1:partitions", ``Fortunato2007.pow_le_card_finpartition),
   ("eq:mod", ``Fortunato2007.equation1),
   ("sec2:nullModel", ``Fortunato2007.expectedFraction_independent),
   ("sec2:nullModel", ``Fortunato2007.expectedFraction_pairing),
   ("sec2:nullModel", ``Fortunato2007.expectedFraction_sub),
   ("eq2", ``Fortunato2007.IsModule),
   ("sec2:degree", ``Fortunato2007.totalDegree_eq_mul),
   ("eq2bis", ``Fortunato2007.equation3),
   ("eq2ter", ``Fortunato2007.equation4),
   ("sec2:disconnected", ``Fortunato2007.externalLinks_eq_zero_iff),
   ("sec2:disconnected", ``Fortunato2007.isModule_iff_of_externalLinks_eq_zero),
   ("sec2:upperLimit", ``Fortunato2007.IsModule.lt_upperLimit),
   ("sec2:weak", ``Fortunato2007.isWeakCommunity_iff),
   ("sec2:weak", ``Fortunato2007.isWeakCommunity_iff_lt_two),
   ("sec2:interval", ``Fortunato2007.upperLimit_mem_Icc),
   ("eq2quater", ``Fortunato2007.equation5),
   ("sec2:positive", ``Fortunato2007.modularity_pos),
   ("sec2:negative", ``Fortunato2007.modularity_bot_neg),
   ("sec2:single", ``Fortunato2007.modularity_single),
   ("sec2:differs", ``Fortunato2007.modularity_lattice_lt),
   ("sec2:upperLimitOne", ``Fortunato2007.modularity_lt_one),
   ("sec2:upperLimitOne", ``Fortunato2007.exists_modularity_gt),
   ("eq3", ``Fortunato2007.equation6),
   ("eq3", ``Fortunato2007.equation6_cliques),
   ("sec3:maximalValue", ``Fortunato2007.modularity_le_one_sub_inv_card),
   ("sec3:cliquesLimit", ``Fortunato2007.tendsto_equation6),
   ("sec3:nodesFree", ``Fortunato2007.modularity_congr),
   ("sec3:forest", ``Fortunato2007.internalLinks_tree_lt_clique),
   ("sec3:forest", ``Fortunato2007.modularity_forest),
   ("sec3:interLinks", ``Fortunato2007.card_parts_le_interLinks_add_one),
   ("eq4", ``Fortunato2007.equation7),
   ("eq5", ``Fortunato2007.equation8),
   ("eq6", ``Fortunato2007.equation9),
   ("sec3:attained", ``Fortunato2007.modularity_ringOf),
   ("eq7", ``Fortunato2007.equation10),
   ("sec3:zero", ``Fortunato2007.deriv_maxModularity_eq_zero_iff),
   ("sec3:absoluteMax", ``Fortunato2007.maxModularity_le),
   ("sec3:lattice", ``Fortunato2007.latticeModularity_eq_maxModularity),
   ("sec3:lattice", ``Fortunato2007.modularity_lattice),
   ("sec3:lattice", ``Fortunato2007.isOptimal_lattice),
   ("sec3:integer", ``Fortunato2007.maxModularity_natCast_le),
   ("eq8", ``Fortunato2007.equation11),
   ("sec3:limit", ``Fortunato2007.tendsto_equation11),
   ("sec3:links", ``Fortunato2007.links_per_module),
   ("sec3:nodes", ``Fortunato2007.card_le_internalLinks_add_one),
   ("sec3:nodes", ``Fortunato2007.card_le_sqrt),
   ("sec3:lessModular", ``Fortunato2007.maxModularity_lt_max),
   ("sec3:anyNetwork", ``Fortunato2007.modularity_le_one_sub_inv),
   ("sec3:manyModules", ``Fortunato2007.modularity_lt_of_many),
   ("sec3:connected", ``Fortunato2007.modularity_le_of_connected),
   ("sec3:connectedMax", ``Fortunato2007.modularity_le_sq_of_connected),
   ("sec3:path", ``Fortunato2007.path_modularity),
   ("sec3:exists", ``Fortunato2007.exists_modularity_eq),
   ("sec3:bridgeless", ``Fortunato2007.modularity_le_of_two_le_externalLinks),
   ("sec3:bridgeless", ``Fortunato2007.modularity_le_of_bridgeless),
   ("eq9", ``Fortunato2007.equation12),
   ("eq10", ``Fortunato2007.equation13),
   ("eq11", ``Fortunato2007.equation14),
   ("eq12", ``Fortunato2007.equation15),
   ("sec4:noLinks", ``Fortunato2007.modularity_lt_of_noLink),
   ("sec4:deltaPos", ``Fortunato2007.modularity_le_iff),
   ("sec4:deltaPos", ``Fortunato2007.modularity_lt_iff),
   ("sec4:smallModules", ``Fortunato2007.modularity_lt_iff_linkCount),
   ("sec4:lessThanTwo", ``Fortunato2007.LinkRatios.lt_two),
   ("sec4:coefficient", ``Fortunato2007.coefficient_le),
   ("sec4:firstCase", ``Fortunato2007.coefficient_firstCase),
   ("eq14", ``Fortunato2007.equation16),
   ("eq14", ``Fortunato2007.equation16_iff),
   ("eq14", ``Fortunato2007.equation16_le_iff),
   ("eq15", ``Fortunato2007.equation17_unequal),
   ("eq15", ``Fortunato2007.equation17),
   ("eq15", ``Fortunato2007.equation17_lt),
   ("eq15", ``Fortunato2007.lt_sqrt_of_equation17),
   ("sec4:threshold", ``Fortunato2007.IsRingOfCliques.equation17_counterexample),
   ("sec4:scales", ``Fortunato2007.sqrt_lt_iff),
   ("sec4:unequal", ``Fortunato2007.equation16_unequal),
   ("sec5:nodes", ``Fortunato2007.IsRingOfCliques.card_eq),
   ("sec5:links", ``Fortunato2007.IsRingOfCliques.internalLinks_eq),
   ("sec5:links", ``Fortunato2007.IsRingOfCliques.linkCount_eq),
   ("eq17", ``Fortunato2007.IsRingOfCliques.equation18),
   ("eq16", ``Fortunato2007.IsRingOfCliques.equation19),
   ("eq18", ``Fortunato2007.IsRingOfCliques.equation20),
   ("sec5:sqrt", ``Fortunato2007.IsRingOfCliques.equation20_sqrt),
   ("sec5:independent", ``Fortunato2007.isRingOfCliques_ringOf),
   ("sec5:example", ``Fortunato2007.IsRingOfCliques.example_values),
   ("sec5:difference", ``Fortunato2007.IsRingOfCliques.modularity_pairs_sub),
   ("sec5:difference", ``Fortunato2007.IsRingOfCliques.difference_strictMono),
   ("sec5:cliquesAreModules", ``Fortunato2007.IsRingOfCliques.isModule_block),
   ("sec5:singleOptimal", ``Fortunato2007.IsRingOfCliques.isOptimal_single),
   ("sec5:pairsOptimal", ``Fortunato2007.IsRingOfCliques.isOptimal_pairs),
   ("sec5:pairsOptimal", ``Fortunato2007.IsRingOfCliques.eq_pair_of_isOptimal),
   ("sec5:groups", ``Fortunato2007.IsRingOfCliques.two_le_card_labelsIn),
   ("sec5:firstGeneration", ``Fortunato2007.IsRingOfCliques.eq_labelPartition_of_pair),
   ("sec5:fourCliques", ``Fortunato2007.IsFourCliques.linkCount_eq),
   ("sec5:fourCliques", ``Fortunato2007.IsFourCliques.merge_iff),
   ("sec5:fourCliques", ``Fortunato2007.IsFourCliques.isOptimal_merged),
   ("sec5:fourCliquesExample", ``Fortunato2007.IsFourCliques.isOptimal_example),
   ("sec5:interconnected", ``Fortunato2007.modularity_le_of_weak),
   ("sec5:interconnected", ``Fortunato2007.modularity_le_of_le_sqrt),
   ("sec5:interconnected", ``Fortunato2007.twoTriangles_modularity),
   ("eq19", ``Fortunato2007.equation21_iff),
   ("sec5:component", ``Fortunato2007.IsOptimal.exists_superset_of_component),
   ("sec5:component", ``Fortunato2007.modularity_le_iff_of_component),
   ("sec5:largest", ``Fortunato2007.sqrt_le_of_halves),
   ("sec5:arbitraryPartition", ``Fortunato2007.modularity_le_of_split),
   ("sec5:supermodule", ``Fortunato2007.coefficient_lt),
   ("sec5:wholeNetwork", ``Fortunato2007.modularity_eq_of_halves),
   ("sec5:wholeNetwork", ``Fortunato2007.twoFuzzy_counts),
   ("sec6:inconsistent", ``Fortunato2007.IsRingOfCliques.not_isOptimal),
   ("sec6:terms", ``Fortunato2007.term_lt)]

/-- The theorems that Palomar's comparator checks (`theorem_names` of
`palomar/Fortunato2007/comparator.json`), as the Solution restates them. -/
meta def solutionResults : List Name :=
  [``Fortunato2007Challenge.equation4,
   ``Fortunato2007Challenge.modularity_lt_one,
   ``Fortunato2007Challenge.exists_modularity_gt,
   ``Fortunato2007Challenge.equation6,
   ``Fortunato2007Challenge.equation9,
   ``Fortunato2007Challenge.equation11,
   ``Fortunato2007Challenge.exists_modularity_eq,
   ``Fortunato2007Challenge.modularity_le_of_connected,
   ``Fortunato2007Challenge.modularity_le_of_bridgeless,
   ``Fortunato2007Challenge.equation14,
   ``Fortunato2007Challenge.equation15,
   ``Fortunato2007Challenge.equation16,
   ``Fortunato2007Challenge.equation16_iff,
   ``Fortunato2007Challenge.equation17,
   ``Fortunato2007Challenge.equation21,
   ``Fortunato2007Challenge.modularity_le_of_le_sqrt,
   ``Fortunato2007Challenge.equation21_component,
   ``Fortunato2007Challenge.exists_isRingOfCliques,
   ``Fortunato2007Challenge.equation18,
   ``Fortunato2007Challenge.equation19,
   ``Fortunato2007Challenge.equation20,
   ``Fortunato2007Challenge.not_isOptimal,
   ``Fortunato2007Challenge.isOptimal_pairs,
   ``Fortunato2007Challenge.example_values,
   ``Fortunato2007Challenge.exists_isFourCliques,
   ``Fortunato2007Challenge.isOptimal_merged]

/-- Lean's standard axioms. -/
meta def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Whether `m` is a module of the libraries: under the root `Fortunato2007` (`Basic/`, `External/`,
the paper's library and the Solution) but not the Challenge, or a module of a library this
repository requires. -/
meta def isLibraryModule (m : Name) : Bool :=
  ((`Fortunato2007).isPrefixOf m && m != `Fortunato2007.Challenge) || (`NetworkScience).isPrefixOf m ||
    (`NetSciCommunityDetection).isPrefixOf m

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
