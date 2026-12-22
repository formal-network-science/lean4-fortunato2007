module

public import Fortunato2007.External.GuimeraEtAl2004.OneDimensionalLattice
public import Fortunato2007.MostModular.Bridgeless
public import Fortunato2007.MostModular.RingGroups
public import Mathlib.Combinatorics.SimpleGraph.Circulant

/-! # The one-dimensional lattice

The maximum of Eq. (11) coincides with the one that Guimerà, Sales-Pardo and Amaral found for a
one-dimensional lattice, a ring of `S` nodes where each node is linked to its two neighbors. The
lattice has `L = S` links, and its partition into `r` modules of contiguous nodes of the same size
has the modularity `(S - r)/S - 1/r = Q_M(r, S)`. For `S = k²` the partition into `k` modules is the
best among all partitions, with modularity `1 - 2/√S`: the assumption of the source, that the
modules have the same size, is not needed. McDiarmid and Skerman, *Modularity of regular and
treelike graphs*, Journal of Complex Networks 6 (2018), 596–619, show in this way that their bound
for networks without bridges is reached. For every number of nodes, the partitions of maximal
modularity of the lattice are given by Proposition 6.5, Lemma 6.6 and Theorem 6.7 of Brandes et al.,
*On modularity clustering*, IEEE Transactions on Knowledge and Data Engineering 20 (2008),
172–188. -/

@[expose] public section

open Finset External

namespace Fortunato2007

/-- `M_1D(S; r)` of Guimerà et al. is `Q_M(r, S)`, so its maximum `1 - 2/√S`, at `r = √S`, coincides
with that of Eq. (11) (`sec3:lattice`). -/
theorem latticeModularity_eq_maxModularity {S r : ℝ} (hS : S ≠ 0) :
    GuimeraEtAl2004.latticeModularity S r = maxModularity r S := by
  rw [GuimeraEtAl2004.latticeModularity, maxModularity, sub_div, div_self hS]

/-- The one-dimensional lattice with `S` nodes and periodic boundary: the node `i` is linked to
`i + 1` and `i - 1`. -/
abbrev lattice (S : ℕ) : SimpleGraph (ZMod S) := SimpleGraph.circulantGraph {1}

variable {S : ℕ} [NeZero S]

omit [NeZero S] in
theorem lattice_adj {i j : ZMod S} : (lattice S).Adj i j ↔ i ≠ j ∧ (i = j + 1 ∨ j = i + 1) := by
  rw [lattice, SimpleGraph.circulantGraph, SimpleGraph.fromRel_adj, Set.mem_singleton_iff,
    Set.mem_singleton_iff, sub_eq_iff_eq_add', sub_eq_iff_eq_add', add_comm j, add_comm i]

theorem block_id (i : ZMod S) : block (id : ZMod S → ZMod S) i = {i} := by
  ext j
  simp

/-- The lattice is a ring-like configuration whose modules are single nodes. -/
theorem isRing_lattice (hS : 3 ≤ S) : IsRing (lattice S) (id : ZMod S → ZMod S) where
  three_le := hS
  link i := by
    classical
    have h1 : i ≠ i + 1 := by
      have : Fact (1 < S) := ⟨by omega⟩
      simp
    rw [linksBetween_eq_sum, block_id, block_id, sum_singleton, sum_singleton,
      ite_eq_left (lattice_adj.2 ⟨h1, Or.inr rfl⟩)]
  noLink i j h1 h2 h3 := by
    classical
    rw [linksBetween_eq_sum, block_id, block_id, sum_singleton, sum_singleton]
    refine ite_eq_right fun h => ?_
    rcases (lattice_adj.1 h).2 with h | h
    · exact h3 h
    · exact h2 h

theorem internalLinks_lattice (i : ZMod S) :
    internalLinks (lattice S) (block (id : ZMod S → ZMod S) i) = 0 := by
  have h := two_mul_internalLinks_clique (G := lattice S) (K := {i}) (by simp)
  rw [block_id]
  simpa using h

/-- The lattice has as many links as nodes. -/
theorem linkCount_lattice (hS : 3 ≤ S) : linkCount (lattice S) = S := by
  rw [(isRing_lattice hS).linkCount_eq internalLinks_lattice, zero_add, mul_one]

/-- The partition of the lattice into `r ≥ 2` modules of `t = S/r` contiguous nodes has the
modularity `M_1D(S; r) = (S - r)/S - 1/r` of Guimerà et al. (`sec3:lattice`). -/
theorem modularity_lattice (hS : 3 ≤ S) {r t : ℕ} (hr : 2 ≤ r) (ht : 0 < t) (hrt : S = r * t) :
    modularity (lattice S) (groups id t) = GuimeraEtAl2004.latticeModularity S r := by
  have h2 : 2 * t ≤ S := hrt ▸ Nat.mul_le_mul_right t hr
  rw [(isRing_lattice hS).modularity_groups internalLinks_lattice ht ⟨r, by rw [hrt, mul_comm]⟩
    (by omega), GuimeraEtAl2004.latticeModularity]
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have h3 : (S : ℝ) = r * t := by exact_mod_cast hrt
  rw [h3]
  push_cast
  field_simp
  ring

/-- Every set of nodes of the lattice other than the empty set and the whole lattice has at least
two external links. -/
theorem two_le_externalLinks_lattice (hS : 3 ≤ S) {s : Finset (ZMod S)} (h0 : s.Nonempty)
    (h1 : s ≠ univ) : 2 ≤ externalLinks (lattice S) s := by
  have h := isRing_lattice hS
  have hs : s.biUnion (block (id : ZMod S → ZMod S)) = s := by
    ext j
    simp
  have h2 := h.totalDegree_biUnion internalLinks_lattice s
  have h3 := h.internalLinks_biUnion internalLinks_lattice s
  rw [hs] at h2 h3
  have h4 := totalDegree_eq_add (lattice S) s
  have h5 := ringLinks_lt h0 h1
  omega

/-- For a lattice with `S = k²` nodes, `k ≥ 2`, the partition into `k = √S` modules of `k`
contiguous nodes has maximal modularity among all partitions, and its modularity is `1 - 2/√S`
(`sec3:lattice`). In particular the bound of `modularity_le_of_two_le_externalLinks` is attained
(`sec3:bridgeless`). -/
theorem isOptimal_lattice {k : ℕ} (hk : 2 ≤ k) (hS : S = k ^ 2) :
    IsOptimal (lattice S) (groups id k) ∧
      modularity (lattice S) (groups id k) = 1 - 2 / √(linkCount (lattice S)) := by
  have hS4 : 4 ≤ S := by
    rw [hS]
    exact Nat.pow_le_pow_left hk 2
  have hL := linkCount_lattice (S := S) (by omega)
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsqrt : √(S : ℝ) = k := by
    rw [hS]
    push_cast
    exact Real.sqrt_sq hk0.le
  have hval : modularity (lattice S) (groups id k) = 1 - 2 / √(linkCount (lattice S)) := by
    have hS0 : (0 : ℝ) < S := by exact_mod_cast (by omega : 0 < S)
    rw [modularity_lattice (by omega) hk (by omega) (by rw [hS, sq]), hL,
      ← (GuimeraEtAl2004.equation4 hS0).1, hsqrt]
  refine ⟨fun P => ?_, hval⟩
  rw [hval]
  exact modularity_le_of_two_le_externalLinks (by omega) fun s h0 h1 =>
    two_le_externalLinks_lattice (by omega) h0 h1

end Fortunato2007
