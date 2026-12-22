module

public import Fortunato2007.Labellings
public import Fortunato2007.MostModular.Bounds
public import Mathlib.Tactic.LinearCombination

/-! # The ring-like configuration

Eqs. (7) to (9) of the paper: the modularity of the ring-like configuration of Fig. 1, whose `m`
modules are connected by `m` links, and its maximum over the numbers of links inside the modules,
`Q_M(m, L) = 1 - m/L - 1/m`. -/

@[expose] public section

open Finset

namespace Fortunato2007

/-- `Q_M(m, L) = 1 - m/L - 1/m`, the maximal modularity of Eq. (9) for a ring-like configuration of
`m` modules with `L` links. -/
noncomputable def maxModularity (m L : ℝ) : ℝ := 1 - m / L - 1 / m

namespace IsRing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {c : V → ZMod n}

omit [DecidableEq V] in
theorem neZero (h : IsRing G c) : NeZero n := ⟨by have := h.three_le; omega⟩

omit [DecidableEq V] in
theorem one_ne_zero (h : IsRing G c) : (1 : ZMod n) ≠ 0 := by
  have := h.three_le
  have : Fact (1 < n) := ⟨by omega⟩
  exact _root_.one_ne_zero

omit [DecidableEq V] in
theorem two_ne_zero (h : IsRing G c) : (2 : ZMod n) ≠ 0 := by
  have h3 := h.three_le
  intro h2
  have : ((2 : ℕ) : ZMod n) = 0 := by exact_mod_cast h2
  rw [ZMod.natCast_eq_zero_iff] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega

omit [DecidableEq V] in
theorem surjective (h : IsRing G c) : Function.Surjective c := by
  intro i
  by_contra! hi
  have h0 : block c i = ∅ := by
    ext v
    simpa using hi v
  have := h.link i
  rw [h0, linksBetween_empty_left] at this
  omega

/-- Each module of the ring has two links to the other modules. -/
theorem externalLinks_eq (h : IsRing G c) (i : ZMod n) : externalLinks G (block c i) = 2 := by
  have := h.neZero
  have h1 : i + 1 ≠ i := by simpa using h.one_ne_zero
  have h2 : i - 1 ≠ i := by simpa using h.one_ne_zero
  have h12 : i + 1 ≠ i - 1 := fun e => h.two_ne_zero (by linear_combination e)
  rw [externalLinks_block, ← sum_subset (s₁ := {i + 1, i - 1}), sum_pair h12, h.link,
    linksBetween_comm]
  · have := h.link (i - 1)
    rw [sub_add_cancel] at this
    rw [this]
  · intro j hj
    rcases mem_insert.1 hj with rfl | hj
    · simpa using h1
    · rw [mem_singleton.1 hj]
      simpa using h2
  · intro j hj hj'
    simp only [mem_insert, mem_singleton, not_or] at hj'
    exact h.noLink i j (ne_of_mem_erase hj) hj'.1 fun e => hj'.2 (by rw [e, add_sub_cancel_right])

theorem totalDegree_eq (h : IsRing G c) (i : ZMod n) :
    totalDegree G (block c i) = 2 * internalLinks G (block c i) + 2 := by
  rw [totalDegree_eq_add, h.externalLinks_eq]

theorem card_parts (h : IsRing G c) : #(labelPartition c).parts = n := by
  have := h.neZero
  rw [card_parts_labelPartition c h.surjective, ZMod.card]

/-- The ring has as many links between its modules as it has modules. -/
theorem interLinks_eq (h : IsRing G c) : interLinks G (labelPartition c) = n := by
  have := h.neZero
  have := two_mul_interLinks G (labelPartition c)
  rw [sum_labelPartition c _ (by simp [externalLinks])] at this
  simp only [h.externalLinks_eq, sum_const, card_univ, ZMod.card, smul_eq_mul] at this
  omega

theorem linkCount_pos (h : IsRing G c) : 0 < linkCount G := by
  have h1 := sum_internalLinks_add_interLinks G (labelPartition c)
  have h2 := h.interLinks_eq
  have := h.three_le
  omega

end IsRing

section Real

variable {ι : Type*} [Fintype ι]

/-- **Eq. (9)** for real numbers of links: under the constraint `∑_s l_s = L - m` of Eq. (8), the
expression of Eq. (7) is `Q_M(m, L)` minus a sum of squares, which vanishes when every
`l_s = L/m - 1`. -/
theorem ringExpression_eq {l : ι → ℝ} {L : ℝ} (hL : 0 < L) (hι : 0 < Fintype.card ι)
    (hl : ∑ i, l i = L - Fintype.card ι) :
    ∑ i, (l i / L - ((2 * l i + 2) / (2 * L)) ^ 2) =
      maxModularity (Fintype.card ι) L - ∑ i, ((l i + 1) / L - 1 / Fintype.card ι) ^ 2 := by
  have hm : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hι
  have h1 : ∑ i, (l i + 1) / L = 1 := by
    rw [← sum_div, sum_add_distrib, hl]
    simp [hL.ne']
  have h2 : (∑ i, ((l i + 1) / L - 1 / Fintype.card ι) ^ 2 : ℝ) =
      ∑ i, ((l i + 1) / L) ^ 2 - 1 / Fintype.card ι := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1, sum_const,
      card_univ, nsmul_eq_mul]
    field_simp
    ring
  have h3 : ∀ i, (2 * l i + 2) / (2 * L) = (l i + 1) / L := fun i => by
    rw [← mul_add_one, mul_div_mul_left _ _ two_ne_zero]
  simp only [h3]
  rw [h2, sum_sub_distrib, ← sum_div, hl, maxModularity, sub_div, div_self hL.ne']
  ring

end Real

section Equations

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ} [NeZero n]
  {c : V → ZMod n}

/-- **Eq. (7)** (`eq4`): the modularity of the ring-like configuration,
`Q = ∑_s [l_s / L - ((2 l_s + 2) / 2L)²]`. -/
theorem equation7 (h : IsRing G c) : modularity G (labelPartition c) =
    ∑ i, ((internalLinks G (block c i) : ℝ) / linkCount G -
      ((2 * internalLinks G (block c i) + 2) / (2 * linkCount G)) ^ 2) := by
  rw [modularity_labelPartition]
  refine sum_congr rfl fun i _ => ?_
  rw [moduleTerm, h.totalDegree_eq]
  push_cast
  rfl

/-- **Eq. (8)** (`eq5`): `∑_s l_s = L - m`. -/
theorem equation8 (h : IsRing G c) :
    ∑ i, (internalLinks G (block c i) : ℝ) = linkCount G - n := by
  have h1 := sum_internalLinks_add_interLinks G (labelPartition c)
  rw [h.interLinks_eq, sum_labelPartition c _ (internalLinks_empty G)] at h1
  rw [← h1]
  push_cast
  ring

/-- **Eq. (9)** (`eq6`): the modularity of a ring-like configuration of `m` modules with `L` links
is at most `Q_M(m, L) = 1 - m/L - 1/m`, with equality if and only if all the modules contain the
same number of links, `l_s = L/m - 1`. -/
theorem equation9 (h : IsRing G c) :
    modularity G (labelPartition c) ≤ maxModularity n (linkCount G) ∧
      (modularity G (labelPartition c) = maxModularity n (linkCount G) ↔
        ∀ i, (internalLinks G (block c i) : ℝ) = linkCount G / n - 1) := by
  have hL : (0 : ℝ) < linkCount G := by exact_mod_cast h.linkCount_pos
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have key := ringExpression_eq (l := fun i => (internalLinks G (block c i) : ℝ)) hL
    (by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne n)) (by rw [equation8 h, ZMod.card])
  rw [ZMod.card] at key
  rw [equation7 h, key]
  constructor
  · linarith [sum_nonneg fun i (_ : i ∈ univ) =>
      sq_nonneg (((internalLinks G (block c i) : ℝ) + 1) / linkCount G - 1 / n)]
  · rw [sub_eq_self, sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _]
    refine ⟨fun H i => ?_, fun H i _ => ?_⟩
    · have := H i (mem_univ i)
      rw [sq_eq_zero_iff, sub_eq_zero, div_eq_iff hL.ne'] at this
      rw [eq_sub_iff_add_eq, this]
      ring
    · rw [H i]
      field_simp
      ring

/-- The two expressions of `Q_M(m, L)` in Eq. (9). -/
theorem maxModularity_eq {m L : ℝ} (hm : m ≠ 0) (hL : L ≠ 0) :
    m * ((L / m - 1) / L - (L / m / L) ^ 2) = maxModularity m L := by
  rw [maxModularity]
  field_simp

end Equations

end Fortunato2007
