module

public import Fortunato2007.Cliques
public import Fortunato2007.Explicit
public import Fortunato2007.External.DanonEtAl2005.DisjointComponents
public import Fortunato2007.Labellings
public import Fortunato2007.MostModular.Bounds
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Tactic.FinCases

/-! # Networks with no links between the modules

Eq. (6) of the paper: a network made of `m` disjoint cliques has its maximal modularity `1 - 1/m`
for the partition into the cliques. The value `1 - 1/m` is that of every partition into `m` modules
with `L/m` links each and no intercommunity links, and no partition into `m` modules has a larger
one. For modules other than cliques, a partition into more modules can have a larger modularity:
`doubleStars` is a network of two disjoint copies of a tree where this happens. -/

@[expose] public section

open Finset Filter Topology

namespace Fortunato2007

section General

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : Finpartition (univ : Finset V)}

/-- A partition has no intercommunity links when linked nodes are in the same module. -/
theorem interLinks_eq_zero (h : ∀ u v, G.Adj u v → P.part u = P.part v) : interLinks G P = 0 := by
  classical
  rw [interLinks, card_eq_zero, filter_eq_empty_iff]
  intro e
  induction e with
  | h u v =>
    intro he H
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
    refine H _ (P.part_mem.2 (mem_univ u)) fun w hw => ?_
    rcases Sym2.mem_iff.1 hw with rfl | rfl
    · exact P.mem_part (mem_univ w)
    · exact h _ _ he ▸ P.mem_part (mem_univ w)

/-- The members of Eq. (6): `m [l/L - (2l/2L)²] = m (1/m - 1/m²) = 1 - 1/m`, with `l = L/m`. -/
theorem equation6_terms {m L : ℝ} (hm : m ≠ 0) (hL : L ≠ 0) :
    m * ((L / m) / L - (2 * (L / m) / (2 * L)) ^ 2) = m * (1 / m - 1 / m ^ 2) ∧
      m * (1 / m - 1 / m ^ 2) = 1 - 1 / m := by
  constructor <;> field_simp

/-- **Eq. (6)** (`eq3`): the modularity of a partition into `m` modules that have `L/m` links each
and no links between them is `1 - 1/m`. The modules need not be cliques. -/
theorem equation6 (hL : 0 < linkCount G) (h0 : interLinks G P = 0)
    (hl : ∀ s ∈ P.parts, (internalLinks G s : ℝ) = linkCount G / #P.parts) :
    modularity G P = 1 - 1 / #P.parts := by
  have h1 : ∀ s ∈ P.parts, externalLinks G s = 0 := by
    have := two_mul_interLinks G P
    rw [h0, mul_zero, eq_comm, sum_eq_zero_iff] at this
    exact this
  have hL' : (linkCount G : ℝ) ≠ 0 := by exact_mod_cast hL.ne'
  have hm : (#P.parts : ℝ) ≠ 0 := by exact_mod_cast (card_parts_pos_of_linkCount_pos hL).ne'
  have hterm : ∀ s ∈ P.parts, moduleTerm G s = (linkCount G / #P.parts : ℝ) / linkCount G -
      (2 * (linkCount G / #P.parts) / (2 * linkCount G)) ^ 2 := fun s hs => by
    rw [moduleTerm, totalDegree_eq_add, h1 s hs, add_zero, Nat.cast_mul, Nat.cast_two, hl s hs]
  rw [modularity, sum_congr rfl hterm, sum_const, nsmul_eq_mul, (equation6_terms hm hL').1,
    (equation6_terms hm hL').2]

/-- No partition of a network into `m` modules has a modularity larger than `1 - 1/m`
(`sec3:maximalValue`). -/
theorem modularity_le_one_sub_inv_card (hL : 0 < linkCount G) :
    modularity G P ≤ 1 - 1 / #P.parts := by
  have h1 := modularity_le (P := P) hL
  have h2 : (0 : ℝ) ≤ interLinks G P / linkCount G := by positivity
  linarith

/-- The value `1 - 1/m` of Eq. (6) converges to `1` when the number of cliques goes to infinity
(`sec3:cliquesLimit`), as Danon et al. note. -/
theorem tendsto_equation6 : Tendsto (fun m : ℕ => 1 - 1 / (m : ℝ)) atTop (𝓝 1) :=
  External.DanonEtAl2005.tendsto_modularity

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : V → ι}

/-- **Eq. (6)** (`eq3`), for `m` disjoint cliques with `k ≥ 2` nodes: the partition into the cliques
has maximal modularity, and its modularity is `1 - 1/m`. This is also Corollary 6.4 of Brandes et
al., *On modularity clustering*, IEEE Transactions on Knowledge and Data Engineering 20 (2008),
172–188. -/
theorem equation6_cliques [Nonempty ι] {k : ℕ} (hk : 2 ≤ k) (hc : ∀ i, G.IsNClique k (block c i))
    (h0 : ∀ u v, G.Adj u v → c u = c v) :
    IsOptimal G (labelPartition c) ∧
      modularity G (labelPartition c) = 1 - 1 / Fintype.card ι := by
  have hsurj : Function.Surjective c := fun i => by
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [(hc i).card_eq]; omega : 0 < #(block c i))
    exact ⟨v, by simpa using hv⟩
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hl : ∀ i, (internalLinks G (block c i) : ℝ) = k * (k - 1) / 2 := fun i =>
    internalLinks_isNClique (hc i)
  have hinter : interLinks G (labelPartition c) = 0 := interLinks_eq_zero fun u v h => by
    rw [labelPartition_part_eq, labelPartition_part_eq, h0 u v h]
  have hcard := card_parts_labelPartition c hsurj
  have hsum : (linkCount G : ℝ) = Fintype.card ι * (k * (k - 1) / 2) := by
    have := sum_internalLinks_add_interLinks G (labelPartition c)
    rw [hinter, add_zero, sum_labelPartition c _ (internalLinks_empty G)] at this
    rw [← this, Nat.cast_sum]
    simp only [hl, sum_const, card_univ, nsmul_eq_mul]
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hL : (0 : ℝ) < linkCount G := by
    rw [hsum]
    have : (0 : ℝ) < k - 1 := by linarith
    positivity
  have hL' : 0 < linkCount G := by exact_mod_cast hL
  have hval : modularity G (labelPartition c) = 1 - 1 / Fintype.card ι := by
    rw [equation6 hL' hinter fun s hs => ?_, hcard]
    rw [parts_labelPartition] at hs
    obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    rw [hl, hcard, hsum]
    field_simp
  refine ⟨fun P' => ?_, hval⟩
  obtain ⟨P, hP⟩ := exists_isOptimal G
  refine (hP P').trans ?_
  have hblocks : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s := fun i => by
    refine exists_superset_of_isOptimal G (hc i) (by omega) (e := 0) ?_ ?_ hP
    · classical
      rw [externalLinks, linksBetween_eq_sum]
      refine sum_eq_zero fun u hu => sum_eq_zero fun v hv => ite_eq_right fun h => ?_
      rw [mem_compl, mem_block] at hv
      rw [mem_block] at hu
      exact hv (h0 u v h ▸ hu)
    · have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos
      rw [hsum]
      push_cast
      have h2 : (0 : ℝ) < k - 1 := by linarith
      nlinarith [mul_pos h2 h2, mul_nonneg (sub_nonneg.2 h1) (mul_pos (mul_pos h2 h2)
        (by linarith : (0 : ℝ) < k)).le]
  have hPm : (#P.parts : ℝ) ≤ Fintype.card ι := by exact_mod_cast card_parts_le_of_blocks hblocks
  have hP0 : (0 : ℝ) < #P.parts := by exact_mod_cast card_parts_pos_of_linkCount_pos hL'
  have := modularity_le_one_sub_inv_card (P := P) hL'
  have := one_div_le_one_div_of_le hP0 hPm
  rw [hval]
  linarith

end General

section DoubleStars

/-- Two disjoint copies of a tree with six nodes: in each copy, two linked nodes, `(i, false, 0)`
and `(i, true, 0)`, each of them linked to two more nodes. -/
def doubleStars : SimpleGraph (Fin 2 × Bool × Fin 3) where
  Adj u v := u.1 = v.1 ∧ ((u.2.1 = v.2.1 ∧ (u.2.2 = 0 ∧ v.2.2 ≠ 0 ∨ u.2.2 ≠ 0 ∧ v.2.2 = 0)) ∨
    (u.2.1 ≠ v.2.1 ∧ u.2.2 = 0 ∧ v.2.2 = 0))
  symm := ⟨by decide +kernel⟩
  loopless := ⟨by decide +kernel⟩

instance : DecidableRel doubleStars.Adj := fun _ _ => inferInstanceAs (Decidable (_ ∧ _))

/-- The partition of `doubleStars` into its two trees is not of maximal modularity: its modularity
is `1/2 = 1 - 1/m`, and that of the partition into the four stars is `11/20`. -/
theorem doubleStars_modularity :
    modularity doubleStars (labelPartition fun v => v.1) = 1 / 2 ∧
      modularity doubleStars (labelPartition fun v => finProdFinEquiv (v.1, finTwoEquiv.symm v.2.1))
        = 11 / 20 := by
  constructor
  · rw [modularity_of_counts _ _ (fun _ => 5) (fun _ => 10) 10 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    norm_num
  · rw [modularity_of_counts _ _ (fun _ => 2) (fun _ => 5) 10 (by decide +kernel)
      (by decide +kernel) (by decide +kernel)]
    norm_num

end DoubleStars

end Fortunato2007
