module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Order.Partition.Finpartition

/-! # Fortunato, Barthélemy 2007: the statements of record

Santo Fortunato and Marc Barthélemy, *Resolution limit in community detection*, PNAS 104 (2007),
36–41, <https://doi.org/10.1073/pnas.0605965104>. Equation numbers are those of the published
version.

A network is a finite simple graph `G` on the nodes `V`, with `L` links. A partition of the nodes
into modules is a `Finpartition` of `univ`, or `labelPartition c` for a labelling `c`, whose modules
are the sets `block c i` of the nodes with the same label. For a set `s` of nodes, `l_s` is the
number of links inside `s`, `d_s` the total degree and `l_s^out` the number of links between `s` and
its complement. The modularity of a partition is `∑_s [l_s / L - (d_s / 2L)²]`, a real number, `0`
for a network without links, and `IsOptimal G P` says that no partition of `G` has a larger
modularity than `P`.

The theorems, in the order of the paper:

- which subgraphs have a positive term in the modularity, Eq. (4);
- the least upper bound `1` of the modularity, and the maximum `1 - 1/m` for `m` disjoint cliques,
  Eq. (6);
- the bound `1 - 2/√L` for the ring-like configurations of Fig. 1, Eqs. (9) and (11), attained when
  `L` is a square. It is also an upper bound for connected networks without bridges, and connected
  networks in general have the upper bound `(1 - 1/√L)²`;
- the change of the modularity when two modules are merged, Eqs. (14) and (15), and the numbers of
  internal links at which it is not negative, Eqs. (16), (17) and (21). For two modules with single
  links, the case of Eq. (17), the exact thresholds of Eqs. (17) and (21) are smaller by `1` than
  the printed ones. Eq. (21) holds as printed for a connected component. For two modules with any
  numbers of external links allowed by Eq. (5), the threshold is `√(L/8)`;
- the ring of cliques of Fig. 3A, Eqs. (18) to (20), where the cliques are merged into pairs in the
  partitions of maximal modularity when their number is even and in a certain range, and the four
  cliques of Fig. 3B, where merging the two small ones gives the maximal modularity. -/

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

namespace Fortunato2007Challenge

open Finset Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- **Eq. (4)**: a subgraph with at least one internal link and `l_s^out = a l_s` external links has
a positive term in the modularity, Eq. (2), if and only if `l_s < 4L / (a + 2)²`. -/
theorem equation4 {s : Finset V} {a : ℝ} (hs : 0 < internalLinks G s)
    (ha : (externalLinks G s : ℝ) = a * internalLinks G s) (ha0 : 0 ≤ a) :
    0 < moduleTerm G s ↔ (internalLinks G s : ℝ) < 4 * linkCount G / (a + 2) ^ 2 := by
  sorry

/-- The modularity of a partition of a network is smaller than `1`. -/
theorem modularity_lt_one (P : Finpartition (univ : Finset V)) : modularity G P < 1 := by
  sorry

/-- `1` is the least upper bound of the modularity, already for connected networks. -/
theorem exists_modularity_gt {x : ℝ} (hx : x < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), G.Connected ∧ x < modularity G P := by
  sorry

/-- **Eq. (6)**: for `m` disjoint cliques with `k ≥ 2` nodes each, the partition into the cliques
has maximal modularity, and its modularity is `1 - 1/m`. -/
theorem equation6 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : V → ι} {k : ℕ}
    (hk : 2 ≤ k) (hc : ∀ i, G.IsNClique k (block c i)) (h0 : ∀ u v, G.Adj u v → c u = c v) :
    IsOptimal G (labelPartition c) ∧
      modularity G (labelPartition c) = 1 - 1 / Fintype.card ι := by
  sorry

/-- **Eq. (9)**: the modularity of a ring-like configuration of `n` modules with `L` links is at
most `Q_M(n, L) = 1 - n/L - 1/n`, with equality if and only if every module has `L/n - 1` links. -/
theorem equation9 {n : ℕ} {c : V → ZMod n} (h : IsRing G c) :
    modularity G (labelPartition c) ≤ 1 - n / linkCount G - 1 / n ∧
      (modularity G (labelPartition c) = 1 - n / linkCount G - 1 / n ↔
        ∀ i, (internalLinks G (block c i) : ℝ) = linkCount G / n - 1) := by
  sorry

/-- **Eq. (11)**: over the real numbers `m > 0`, the maximum of `Q_M(m, L) = 1 - m/L - 1/m` is
`Q_M(L) = 1 - 2/√L`, attained at `m = √L` only. -/
theorem equation11 {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    1 - m / L - 1 / m ≤ 1 - 2 / √L ∧ (1 - m / L - 1 / m = 1 - 2 / √L ↔ m = √L) := by
  sorry

/-- For every `k ≥ 3` there is a connected network with `L = k²` links and a partition of it into
`√L` modules, with `√L - 1` internal links each, that has the modularity `Q_M(L) = 1 - 2/√L`. -/
theorem exists_modularity_eq {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), G.Connected ∧ linkCount G = k ^ 2 ∧ #P.parts = k ∧
        (∀ s ∈ P.parts, internalLinks G s = k - 1) ∧
          modularity G P = 1 - 2 / √(linkCount G) := by
  sorry

/-- The modularity of a partition of a connected network is at most `(1 - 1/√L)²`, which exceeds
`Q_M(L)` by `1/L`. -/
theorem modularity_le_of_connected (hG : G.Connected) (hL : 0 < linkCount G)
    (P : Finpartition (univ : Finset V)) :
    modularity G P ≤ (1 - 1 / √(linkCount G)) ^ 2 := by
  sorry

/-- The modularity of a partition of a connected network without bridges is at most
`Q_M(L) = 1 - 2/√L`, for `L ≥ 4`. -/
theorem modularity_le_of_bridgeless (hL : 4 ≤ linkCount G) (hG : G.IsEdgeConnected 2)
    (P : Finpartition (univ : Finset V)) : modularity G P ≤ 1 - 2 / √(linkCount G) := by
  sorry

section Merging

variable {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V}

/-- **Eq. (14)**: `Q_B - Q_A = [2 L a₁ l₁ - (a₁ + b₁ + 2)(a₂ + b₂ + 2) l₁ l₂] / (2 L²)`, where the
partition `B` merges the modules `M₁` and `M₂` of the partition `A`. -/
theorem equation14 {a₁ a₂ b₁ b₂ : ℝ} (h : IsMerge A B M₁ M₂)
    (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) :
    modularity G B - modularity G A =
      (2 * linkCount G * a₁ * internalLinks G M₁ -
        (a₁ + b₁ + 2) * (a₂ + b₂ + 2) * internalLinks G M₁ * internalLinks G M₂) /
          (2 * linkCount G ^ 2) := by
  sorry

/-- **Eq. (15)**: for `l₁ > 0`, the partition where `M₁` and `M₂` are separate has the larger
modularity if and only if `l₂ > 2 L a₁ / [(a₁ + b₁ + 2)(a₂ + b₂ + 2)]`. -/
theorem equation15 {a₁ a₂ b₁ b₂ : ℝ} (h : IsMerge A B M₁ M₂)
    (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hl₁ : 0 < internalLinks G M₁) :
    modularity G B < modularity G A ↔
      2 * linkCount G * a₁ / ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) < (internalLinks G M₂ : ℝ) := by
  sorry

/-- **Eq. (16)**: if merging two modules with `l` internal links each raises the modularity, then
`l < l_R^max = L/4`. -/
theorem equation16 (h : IsMerge A B M₁ M₂) (hl : internalLinks G M₁ = internalLinks G M₂)
    (hQ : modularity G A < modularity G B) : (internalLinks G M₁ : ℝ) < linkCount G / 4 := by
  sorry

/-- The value `L/4` of Eq. (16) cannot be lowered: for `a₁ = a₂ = 2`, `b₁ = b₂ = 0` and `l > 0`, the
merger raises the modularity if and only if `l < L/4`. -/
theorem equation16_iff (h : IsMerge A B M₁ M₂) (hr : LinkRatios G M₁ M₂ 2 2 0 0)
    (hl₁ : 0 < internalLinks G M₁) :
    modularity G A < modularity G B ↔ (internalLinks G M₁ : ℝ) < linkCount G / 4 := by
  sorry

/-- **Eq. (17)**: for two modules with `l` internal links each, joined by one link and each with one
link to the rest of the network, the merger does not lower the modularity if and only if
`l ≤ √(L/2) - 1`. The paper prints `l < √(L/2)`. -/
theorem equation17 (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
    (hout₁ : linksBetween G M₁ (M₁ ∪ M₂)ᶜ = 1) (hout₂ : linksBetween G M₂ (M₁ ∪ M₂)ᶜ = 1)
    (hl : internalLinks G M₁ = internalLinks G M₂) :
    modularity G A ≤ modularity G B ↔
      (internalLinks G M₁ : ℝ) ≤ √(linkCount G / 2) - 1 := by
  sorry

/-- **Eq. (21)**: in the case of Eq. (17), with the number `l_S = 2 l + 1` of internal links of the
merged module, the condition is `l_S ≤ √(2L) - 1`. The paper gives `l_S < √(2L)`, as a condition
under which a module `S` may be a combination of smaller ones. -/
theorem equation21 (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
    (hout₁ : linksBetween G M₁ (M₁ ∪ M₂)ᶜ = 1) (hout₂ : linksBetween G M₂ (M₁ ∪ M₂)ᶜ = 1)
    (hl : internalLinks G M₁ = internalLinks G M₂) :
    modularity G A ≤ modularity G B ↔
      (internalLinks G (M₁ ∪ M₂) : ℝ) ≤ √(2 * linkCount G) - 1 := by
  sorry

/-- Merging two interconnected modules `M` with `l_M^out ≤ 2 l_M` and at most `√(L/8)` internal
links each does not lower the modularity. Here `l_M^out` counts all the links from `M` to other
nodes, those between the two modules included. The paper has `√(L/2)` in place of `√(L/8)`. -/
theorem modularity_le_of_le_sqrt (h : IsMerge A B M₁ M₂) (hint : 0 < linksBetween G M₁ M₂)
    (h₁ : externalLinks G M₁ ≤ 2 * internalLinks G M₁)
    (h₂ : externalLinks G M₂ ≤ 2 * internalLinks G M₂)
    (hl₁ : (internalLinks G M₁ : ℝ) ≤ √(linkCount G / 8))
    (hl₂ : (internalLinks G M₂ : ℝ) ≤ √(linkCount G / 8)) :
    modularity G A ≤ modularity G B := by
  sorry

/-- **Eq. (21)** for a connected component `S`, a set of nodes that induces a connected subnetwork
and has no external links: if `l_S < √(2L)`, then every partition of maximal modularity has `S`
inside one module, whatever the structure of `S`. -/
theorem equation21_component {P : Finpartition (univ : Finset V)} (hP : IsOptimal G P)
    {S : Finset V} (hS : (G.induce (S : Set V)).Connected) (hout : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hl : (internalLinks G S : ℝ) < √(2 * linkCount G)) : ∃ s ∈ P.parts, S ⊆ s := by
  sorry

end Merging

section RingOfCliques

variable {n m : ℕ} {c : V → ZMod n}

/-- A connected ring of `n` cliques with `m` nodes exists for all `n ≥ 3` and `m ≥ 1`. -/
theorem exists_isRingOfCliques (hn : 3 ≤ n) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (c : V → ZMod n),
      IsRingOfCliques G m c ∧ G.Connected := by
  sorry

/-- **Eq. (18)**: `Q_single = 1 - 2 / (m (m - 1) + 2) - 1/n`, the modularity of the partition into
the cliques. -/
theorem equation18 (h : IsRingOfCliques G m c) :
    modularity G (labelPartition c) = 1 - 2 / (m * (m - 1) + 2) - 1 / n := by
  sorry

/-- **Eq. (19)**: for an even number `n` of cliques,
`Q_pairs = 1 - 1 / (m (m - 1) + 2) - 2/n`, the modularity of the partition into pairs of consecutive
cliques, the cliques `0` and `1`, `2` and `3`, and so on. -/
theorem equation19 (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (labelPartition fun v => (c v).val / 2) =
      1 - 1 / (m * (m - 1) + 2) - 2 / n := by
  sorry

/-- **Eq. (20)**: `Q_single > Q_pairs` if and only if `m (m - 1) + 2 > n`. -/
theorem equation20 (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (labelPartition fun v => (c v).val / 2) < modularity G (labelPartition c) ↔
      (n : ℝ) < m * (m - 1) + 2 := by
  sorry

/-- Every clique of a ring of more than `m (m - 1) + 2` cliques, `m ≥ 3`, satisfies Eqs. (2) and
(5): it is a module. But the partition into the cliques does not have maximal modularity. -/
theorem not_isOptimal (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : m * (m - 1) + 2 < n) :
    (∀ i, 0 < moduleTerm G (block c i) ∧ (internalLinks G (block c i) : ℝ) < linkCount G / 4 ∧
      externalLinks G (block c i) < 2 * internalLinks G (block c i)) ∧
        ¬ IsOptimal G (labelPartition c) := by
  sorry

/-- For an even number `n` of cliques with `m (m - 1) + 2 < n < 3 (m (m - 1) + 2)` and `m ≥ 3`, the
partition into pairs of consecutive cliques has maximal modularity, and the modules of every
partition of maximal modularity are pairs of consecutive cliques. For `m = 5` this holds for `n =
30`, the example of the paper. -/
theorem isOptimal_pairs (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : Even n)
    (h₁ : m * (m - 1) + 2 < n) (h₂ : n < 3 * (m * (m - 1) + 2)) :
    IsOptimal G (labelPartition fun v => (c v).val / 2) ∧
      ∀ P, IsOptimal G P → ∀ s ∈ P.parts, ∃ i, s = block c i ∪ block c (i + 1) := by
  sorry

/-- For `m = 5` and `n = 30`, `Q_single = 0.876` and `Q_pairs = 0.888` up to rounding. -/
theorem example_values {c : V → ZMod 30} (h : IsRingOfCliques G 5 c) :
    |modularity G (labelPartition c) - 0.876| < 0.0005 ∧
      |modularity G (labelPartition fun v => (c v).val / 2) - 0.888| < 0.0005 := by
  sorry

end RingOfCliques

section FourCliques

variable {m p : ℕ}

/-- The network of Fig. 3B exists for all sizes `m`, `p ≥ 1` of its cliques. -/
theorem exists_isFourCliques (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (c : V → Fin 4),
      IsFourCliques G m p c := by
  sorry

/-- In the network of Fig. 3B with `p ≥ 3`, when `m` is large enough with respect to `p`,
`(p (p - 1) + 2)² ≤ 2 L`, as for the paper's `m = 20` and `p = 5`, the partition that merges the two
small cliques has maximal modularity. -/
theorem isOptimal_merged {c : V → Fin 4} (h : IsFourCliques G m p c) (hp : 3 ≤ p)
    (hmp : (p * (p - 1) + 2) ^ 2 ≤ 2 * (m * (m - 1) + p * (p - 1) + 4)) :
    IsOptimal G (labelPartition fun v => if c v = 3 then 2 else c v) := by
  sorry

end FourCliques

end Fortunato2007Challenge
