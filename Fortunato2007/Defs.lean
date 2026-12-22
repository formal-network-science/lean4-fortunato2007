module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Partition.Finpartition

/-! # The definitions of the Challenge

The definitions that the Challenge states its theorems with, between the markers of
`scripts/sync_challenge_defs.py`, which copies them word for word into the Challenge,
`palomar/Fortunato2007/Challenge.lean`.

This module imports exactly what the Challenge imports: Lean, Mathlib, and nothing from this
project, from `NetworkScience` or from any other repository of the collection.
`Fortunato2007.Bridge` proves that these definitions agree with those of `NetworkScience`. -/

@[expose] public section

-- BEGIN SHARED DEFINITIONS

namespace Fortunato2007

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

open scoped Classical in
/-- `L`, the total number of links of the network. -/
noncomputable def linkCount (G : SimpleGraph V) : ℕ := #G.edgeFinset

open scoped Classical in
/-- `l_s`, the number of links inside the module `s`: the links with both ends in `s`. -/
noncomputable def internalLinks (G : SimpleGraph V) (s : Finset V) : ℕ :=
  #{e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ s}

open scoped Classical in
/-- `d_s`, the total degree of the nodes in the module `s`. -/
noncomputable def totalDegree (G : SimpleGraph V) (s : Finset V) : ℕ := ∑ v ∈ s, G.degree v

open scoped Classical in
/-- The number of links between two disjoint sets of nodes: the pairs of linked nodes, the first
in `s` and the second in `t`. -/
noncomputable def linksBetween (G : SimpleGraph V) (s t : Finset V) : ℕ := #(G.interedges s t)

/-- `l_s^out`, the number of links joining nodes of the module `s` to the rest of the network. -/
noncomputable def externalLinks (G : SimpleGraph V) (s : Finset V) : ℕ := linksBetween G s sᶜ

/-- The term of the module `s` in the modularity, `l_s / L - (d_s / 2L)²`. -/
noncomputable def moduleTerm (G : SimpleGraph V) (s : Finset V) : ℝ :=
  internalLinks G s / linkCount G - (totalDegree G s / (2 * linkCount G)) ^ 2

/-- The modularity of a partition of the network into modules, Eq. (1):
`Q = ∑_s [l_s / L - (d_s / 2L)²]`, the sum over the modules of the partition. -/
noncomputable def modularity (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) : ℝ :=
  ∑ s ∈ P.parts, moduleTerm G s

/-- A partition of maximal modularity: no partition of the network has a larger one. -/
def IsOptimal (G : SimpleGraph V) (P : Finpartition (univ : Finset V)) : Prop :=
  ∀ P' : Finpartition (univ : Finset V), modularity G P' ≤ modularity G P

/-- The module `i` of a labelling `c` of the nodes: the nodes with the label `i`. -/
def block {ι : Type*} [DecidableEq ι] (c : V → ι) (i : ι) : Finset V := {v | c v = i}

open scoped Classical in
/-- The partition of the nodes into the modules of a labelling: two nodes are in one module when
they have the same label. -/
noncomputable def labelPartition {ι : Type*} (c : V → ι) : Finpartition (univ : Finset V) :=
  Finpartition.ofSetoid (Setoid.ker c)

/-- The partition `B` is obtained from the partition `A` by merging its modules `M₁` and `M₂`; the
other modules are the same in both. -/
structure IsMerge (A B : Finpartition (univ : Finset V)) (M₁ M₂ : Finset V) : Prop where
  left_mem : M₁ ∈ A.parts
  right_mem : M₂ ∈ A.parts
  ne : M₁ ≠ M₂
  parts_eq : B.parts = insert (M₁ ∪ M₂) ((A.parts.erase M₁).erase M₂)

/-- The numbers of external links of two modules in terms of their numbers `l₁`, `l₂` of internal
links: `l_int = a₁ l₁ = a₂ l₂` links between the two modules, and `l₁^out = b₁ l₁`,
`l₂^out = b₂ l₂` links between each of them and the rest of the network. -/
structure LinkRatios (G : SimpleGraph V) (M₁ M₂ : Finset V) (a₁ a₂ b₁ b₂ : ℝ) : Prop where
  int_left : (linksBetween G M₁ M₂ : ℝ) = a₁ * internalLinks G M₁
  int_right : (linksBetween G M₁ M₂ : ℝ) = a₂ * internalLinks G M₂
  out_left : (linksBetween G M₁ (M₁ ∪ M₂)ᶜ : ℝ) = b₁ * internalLinks G M₁
  out_right : (linksBetween G M₂ (M₁ ∪ M₂)ᶜ : ℝ) = b₂ * internalLinks G M₂

/-- The ring-like configuration of Fig. 1: `n ≥ 3` modules in cyclic order, with one link between
each module and the next one, and no other link between modules. -/
structure IsRing {n : ℕ} (G : SimpleGraph V) (c : V → ZMod n) : Prop where
  three_le : 3 ≤ n
  link : ∀ i, linksBetween G (block c i) (block c (i + 1)) = 1
  noLink : ∀ i j, j ≠ i → j ≠ i + 1 → i ≠ j + 1 → linksBetween G (block c i) (block c j) = 0

/-- The ring of cliques of Fig. 3A: a ring whose `n` modules are complete graphs with `m` nodes. -/
structure IsRingOfCliques {n : ℕ} (G : SimpleGraph V) (m : ℕ) (c : V → ZMod n) : Prop
    extends IsRing G c where
  clique : ∀ i, G.IsNClique m (block c i)

/-- The network of Fig. 3B: four complete graphs, `0` and `1` with `m` nodes, `2` and `3` with `p`
nodes, with one link in each of the pairs `01`, `12`, `13`, `23`, and none in `02` and `03`. -/
structure IsFourCliques (G : SimpleGraph V) (m p : ℕ) (c : V → Fin 4) : Prop where
  clique : ∀ i, G.IsNClique (if i ≤ 1 then m else p) (block c i)
  link01 : linksBetween G (block c 0) (block c 1) = 1
  link12 : linksBetween G (block c 1) (block c 2) = 1
  link13 : linksBetween G (block c 1) (block c 3) = 1
  link23 : linksBetween G (block c 2) (block c 3) = 1
  noLink02 : linksBetween G (block c 0) (block c 2) = 0
  noLink03 : linksBetween G (block c 0) (block c 3) = 0

end Fortunato2007

-- END SHARED DEFINITIONS
