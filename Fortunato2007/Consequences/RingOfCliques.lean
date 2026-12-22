module

public import Fortunato2007.Cliques
public import Fortunato2007.MostModular.RingGroups
public import Fortunato2007.MostModular.RingNetwork
public import Mathlib.Analysis.Real.Sqrt

/-! # The ring of cliques

Fig. 3A and Eqs. (18) to (20) of the paper: `n` complete graphs with `m` nodes, arranged in a ring
and connected by single links. The partition into pairs of consecutive cliques has a larger
modularity than the partition into the cliques exactly when `n > m (m - 1) + 2`, and it is then of
maximal modularity as long as `n ≤ 3 (m (m - 1) + 2)` and `m ≥ 3`. The cliques with `m ≤ 2` nodes
are not modules in the sense of Eq. (5), and for `m = 2` this fails. -/

@[expose] public section

open Finset

namespace Fortunato2007

namespace IsRingOfCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n m : ℕ} {c : V → ZMod n}
  {P : Finpartition (univ : Finset V)}

/-- The ring of cliques has `N = n m` nodes (`sec5:nodes`). -/
theorem card_eq (h : IsRingOfCliques G m c) : Fintype.card V = n * m := by
  have := h.neZero
  rw [← card_univ, ← biUnion_block c, card_biUnion fun i _ j _ hij => block_disjoint c hij]
  simp [(h.clique _).card_eq, ZMod.card]

/-- Each clique has `m (m - 1) / 2` links (`sec5:links`). -/
theorem internalLinks_eq (h : IsRingOfCliques G m c) (i : ZMod n) :
    internalLinks G (block c i) = m * (m - 1) / 2 := by
  have := two_mul_internalLinks_clique (h.clique i).isClique
  rw [(h.clique i).card_eq] at this
  omega

theorem cast_links (m : ℕ) : ((m * (m - 1) / 2 : ℕ) : ℝ) + 1 = (m * (m - 1) + 2) / 2 := by
  have h1 : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have h2 : ((m * (m - 1) : ℕ) : ℝ) = m * (m - 1) := by
    rcases m with _ | m
    · simp
    · push_cast
      ring
  have h3 : (2 : ℝ) * ((m * (m - 1) / 2 : ℕ) : ℝ) = m * (m - 1) := by
    rw [← h2]
    exact_mod_cast h1
  linarith

/-- The ring of cliques has `L = n m (m - 1) / 2 + n` links (`sec5:links`). -/
theorem linkCount_eq (h : IsRingOfCliques G m c) :
    (linkCount G : ℝ) = n * m * (m - 1) / 2 + n := by
  rw [h.toIsRing.linkCount_eq h.internalLinks_eq]
  push_cast
  rw [cast_links]
  ring

theorem modularity_groups (h : IsRingOfCliques G m c) {t : ℕ} (ht : 0 < t) (htn : t ∣ n)
    (hlt : t < n) : modularity G (groups c t) = 1 - 2 / (t * (m * (m - 1) + 2)) - t / n := by
  rw [h.toIsRing.modularity_groups h.internalLinks_eq ht htn hlt, cast_links, mul_div_assoc',
    one_div_div]
  ring

/-- **Eq. (18)** (`eq17`): the modularity of the partition into the cliques,
`Q_single = 1 - 2 / (m (m - 1) + 2) - 1/n`. -/
theorem equation18 (h : IsRingOfCliques G m c) :
    modularity G (labelPartition c) = 1 - 2 / (m * (m - 1) + 2) - 1 / n := by
  have := h.neZero
  have h1 : labelPartition c = groups c 1 := labelPartition_congr fun u v => by
    rw [Nat.div_one, Nat.div_one, (ZMod.val_injective n).eq_iff]
  rw [h1, h.modularity_groups one_pos (one_dvd n) (by have := h.three_le; omega)]
  simp

/-- **Eq. (19)** (`eq16`): for an even number `n` of cliques, the modularity of the partition into
pairs of consecutive cliques, `Q_pairs = 1 - 1 / (m (m - 1) + 2) - 2/n`. -/
theorem equation19 (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (groups c 2) = 1 - 1 / (m * (m - 1) + 2) - 2 / n := by
  rw [h.modularity_groups two_pos hn.two_dvd (by have := h.three_le; omega)]
  push_cast
  rw [← div_div, div_self two_ne_zero]

theorem two_le (m : ℕ) : (2 : ℝ) ≤ m * (m - 1) + 2 := by
  rcases m with _ | m
  · simp
  · push_cast
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    nlinarith

/-- **Eq. (20)** (`eq18`): `Q_single > Q_pairs` if and only if `m (m - 1) + 2 > n`. -/
theorem equation20 (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (groups c 2) < modularity G (labelPartition c) ↔
      (n : ℝ) < m * (m - 1) + 2 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := h.three_le; omega : 0 < n)
  have hM := two_le m
  rw [h.equation18, h.equation19 hn]
  generalize (m * (m - 1) + 2 : ℝ) = M at *
  have hM0 : 0 < M := by linarith
  have h1 : 1 - 2 / M - 1 / n - (1 - 1 / M - 2 / n) = (M - n) / (M * n) := by
    field_simp
    ring
  rw [← sub_pos, h1, div_pos_iff_of_pos_right (by positivity), sub_pos]

/-- `Q_pairs - Q_single = 1 / (m (m - 1) + 2) - 1/n` (`sec5:difference`). -/
theorem modularity_pairs_sub (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (groups c 2) - modularity G (labelPartition c) =
      1 / (m * (m - 1) + 2) - 1 / n := by
  rw [h.equation18, h.equation19 hn]
  ring

/-- The difference `Q_pairs - Q_single` is larger for more cliques of the same size
(`sec5:difference`). -/
theorem difference_strictMono (m : ℕ) {n n' : ℕ} (hn : 0 < n) (h : n < n') :
    (1 / (m * (m - 1) + 2) - 1 / n : ℝ) < 1 / (m * (m - 1) + 2) - 1 / n' := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) < n' := by exact_mod_cast h
  have := one_div_lt_one_div_of_lt hn0 h1
  linarith

/-- For `m = 5` and `n = 30`, `Q_single = 0.876` and `Q_pairs = 0.888`, up to rounding
(`sec5:example`). -/
theorem example_values {c : V → ZMod 30} (h : IsRingOfCliques G 5 c) :
    |modularity G (labelPartition c) - 0.876| < 0.0005 ∧
      |modularity G (groups c 2) - 0.888| < 0.0005 := by
  rw [h.equation18, h.equation19 (by decide)]
  norm_num [abs_lt]

/-- The number of cliques is larger than `m (m - 1) + 2` exactly when `n > √(2L)`. -/
theorem lt_iff_sqrt (h : IsRingOfCliques G m c) :
    (m * (m - 1) + 2 : ℝ) < n ↔ √(2 * linkCount G) < n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := h.three_le; omega : 0 < n)
  rw [Real.sqrt_lt' hn0, h.linkCount_eq, sq]
  have h1 : (2 * (n * m * (m - 1) / 2 + n) : ℝ) = n * (m * (m - 1) + 2) := by ring
  rw [h1, mul_lt_mul_iff_right₀ hn0]

/-- In terms of the number `L` of links (`sec5:sqrt`), the inequality opposite to Eq. (20),
`Q_pairs > Q_single`, holds if and only if `n > √(2L)`. The caption of Fig. 3 of the paper says
"larger than about `√L`". -/
theorem equation20_sqrt (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (labelPartition c) < modularity G (groups c 2) ↔ √(2 * linkCount G) < n := by
  have hne : modularity G (groups c 2) = modularity G (labelPartition c) ↔
      (n : ℝ) = m * (m - 1) + 2 := by
    have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by have := h.three_le; omega : n ≠ 0)
    have hM : (m * (m - 1) + 2 : ℝ) ≠ 0 := by have := two_le m; positivity
    rw [← sub_eq_zero, h.equation18, h.equation19 hn]
    constructor
    · intro H
      field_simp at H
      linarith
    · intro H
      rw [← H]
      ring
  rw [← h.lt_iff_sqrt, ← not_le, ← not_le, not_iff_not, le_iff_lt_or_eq, le_iff_lt_or_eq,
    h.equation20 hn, hne]

section Optimal

/-- A partition of maximal modularity does not split the cliques. -/
theorem exists_superset (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hP : IsOptimal G P)
    (i : ZMod n) : ∃ s ∈ P.parts, block c i ⊆ s := by
  refine exists_superset_of_isOptimal G (h.clique i) (by omega) (h.externalLinks_eq i) ?_ hP
  rw [h.linkCount_eq]
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast h.three_le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  push_cast
  -- both sides are multiples of the total degree `M = m (m - 1) + 2` of a clique
  have h1 : (0 : ℝ) < (3 + j) * (3 + j - 1) + 2 := by nlinarith
  have h2 : (0 : ℝ) ≤ (n - 3) * (j * ((3 + j) * (3 + j - 1) + 2) + 2 * (3 + j)) := by
    refine mul_nonneg (by linarith) (add_nonneg (mul_nonneg hj h1.le) (by linarith))
  have h3 : (2 * (3 + j - 1) ^ 2 * (3 + j - 1 + 2) + 2 * (2 - 1) : ℝ) <
      2 * n * (j * ((3 + j) * (3 + j - 1) + 2) + 2 * (3 + j)) := by
    have h4 : (0 : ℝ) < 4 * j ^ 3 + 14 * j ^ 2 + 20 * j + 2 := by positivity
    linarith
  refine (mul_lt_mul_of_pos_right h3 h1).trans_eq ?_
  ring

theorem links_pos (hm : 2 ≤ m) : 0 < m * (m - 1) / 2 := by
  have : 2 * 1 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
  omega

/-- The partition of a ring of `n` cliques with `m ≥ 3` nodes into groups of `t` consecutive
cliques has maximal modularity when `t` divides `n` and
`t (t - 1) (m (m - 1) + 2) ≤ 2 n ≤ t (t + 1) (m (m - 1) + 2)`. -/
theorem isOptimal_groups (h : IsRingOfCliques G m c) (hm : 3 ≤ m) {t : ℕ}
    (ht : 0 < t) (htn : t ∣ n) (hlt : t < n) (h₁ : t * (t - 1) * (m * (m - 1) + 2) ≤ 2 * n)
    (h₂ : 2 * n ≤ t * (t + 1) * (m * (m - 1) + 2)) : IsOptimal G (groups c t) := by
  have := h.neZero
  have hl : 2 * (m * (m - 1) / 2 + 1) = m * (m - 1) + 2 := by
    have := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  rw [← hl] at h₁ h₂
  have htn2 : 2 * t ≤ n := by
    obtain ⟨q, hq⟩ := htn
    have h2 : 2 ≤ q := by
      by_contra! H
      have := Nat.mul_le_mul_left t (Nat.le_of_lt_succ H)
      omega
    rw [hq, mul_comm]
    exact Nat.mul_le_mul_left t h2
  intro P'
  obtain ⟨P, hP⟩ := exists_isOptimal G
  refine (hP P').trans ?_
  rw [h.toIsRing.modularity_groups h.internalLinks_eq ht htn hlt]
  exact h.toIsRing.modularity_le_groups h.internalLinks_eq (links_pos (by omega)) ht htn2
    (h.exists_superset hm hP) (by linarith) (by linarith)

/-- For at most `m (m - 1) + 2` cliques with `m ≥ 3` nodes, the partition into the cliques has
maximal modularity (`sec5:singleOptimal`). -/
theorem isOptimal_single (h : IsRingOfCliques G m c) (hm : 3 ≤ m)
    (hM : n ≤ m * (m - 1) + 2) : IsOptimal G (labelPartition c) := by
  have := h.neZero
  have h1 : labelPartition c = groups c 1 := labelPartition_congr fun u v => by
    rw [Nat.div_one, Nat.div_one, (ZMod.val_injective n).eq_iff]
  rw [h1]
  have := h.three_le
  exact h.isOptimal_groups hm one_pos (one_dvd n) (by omega) (by simp) (by omega)

/-- For an even number `n` of cliques with `m ≥ 3` nodes, `m (m - 1) + 2 ≤ n ≤ 3 (m (m - 1) + 2)`,
the partition into pairs of consecutive cliques has maximal modularity (`sec5:pairsOptimal`). -/
theorem isOptimal_pairs (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : Even n)
    (h₁ : m * (m - 1) + 2 ≤ n) (h₂ : n ≤ 3 * (m * (m - 1) + 2)) : IsOptimal G (groups c 2) := by
  have := h.three_le
  exact h.isOptimal_groups hm two_pos hn.two_dvd (by omega) (by omega) (by omega)

/-- For an even number `n` of cliques with `m ≥ 3` nodes, `m (m - 1) + 2 < n < 3 (m (m - 1) + 2)`,
every module of a partition of maximal modularity is a pair of consecutive cliques
(`sec5:pairsOptimal`). -/
theorem eq_pair_of_isOptimal (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : Even n)
    (h₁ : m * (m - 1) + 2 < n) (h₂ : n < 3 * (m * (m - 1) + 2)) (hP : IsOptimal G P) :
    ∀ s ∈ P.parts, ∃ i, s = block c i ∪ block c (i + 1) := by
  have := h.neZero
  have h4 : 4 ≤ n := by
    have := h.three_le
    obtain ⟨k, rfl⟩ := hn
    omega
  have hl : 2 * (m * (m - 1) / 2 + 1) = m * (m - 1) + 2 := by
    have := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    omega
  rw [← hl] at h₁ h₂
  have hsub := h.exists_superset hm hP
  have hQ : modularity G P = 1 - (2 : ℕ) / n - 1 / ((2 : ℕ) * ((m * (m - 1) / 2 : ℕ) + 1)) := by
    refine le_antisymm (h.toIsRing.modularity_le_groups h.internalLinks_eq (links_pos (by omega))
      two_pos (by omega) hsub (by omega) (by omega)) ?_
    rw [← h.toIsRing.modularity_groups h.internalLinks_eq two_pos hn.two_dvd (by omega)]
    exact hP _
  intro s hs
  obtain ⟨hcard, hring⟩ := h.toIsRing.card_labelsIn_eq h.internalLinks_eq (links_pos (by omega))
    two_pos (by omega) hsub (by omega) (by omega) hQ s hs
  have h5 : 0 < ringLinks (labelsIn c s) := by omega
  obtain ⟨i, hi⟩ := card_pos.1 h5
  rw [mem_filter] at hi
  have h6 : i ≠ i + 1 := by simpa using h.one_ne_zero
  have h7 : labelsIn c s = {i, i + 1} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · intro j hj
      rcases mem_insert.1 hj with rfl | hj
      · exact hi.1
      · exact mem_singleton.1 hj ▸ hi.2
    · rw [hcard, card_pair h6]
  refine ⟨i, ?_⟩
  have h8 := eq_biUnion_labelsIn hsub hs
  rw [h7, biUnion_insert, singleton_biUnion] at h8
  exact h8

end Optimal

end IsRingOfCliques

/-- A ring of `n ≥ 3` cliques with `m ≥ 1` nodes exists for all `n` and `m`, and it is connected:
the two numbers are independent (`sec5:independent`). -/
theorem isRingOfCliques_ringOf {n m : ℕ} [NeZero n] (hn : 3 ≤ n) (r : Fin m) :
    IsRingOfCliques (ringOf (⊤ : SimpleGraph (Fin m)) r n) m Prod.fst ∧
      (ringOf (⊤ : SimpleGraph (Fin m)) r n).Connected := by
  have : Nonempty (Fin m) := ⟨r⟩
  refine ⟨{ toIsRing := isRing_ringOf hn, clique := fun i => ⟨?_, ?_⟩ },
    connected_ringOf hn SimpleGraph.connected_top⟩
  · rintro ⟨i', x⟩ hx ⟨j', y⟩ hy hxy
    simp only [mem_coe, mem_block] at hx hy
    subst hx hy
    rw [ringOf_adj_same, SimpleGraph.top_adj]
    rintro rfl
    exact hxy rfl
  · rw [card_eq_sum_ones, sum_block_fst]
    simp

end Fortunato2007
