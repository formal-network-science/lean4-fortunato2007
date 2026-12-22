module

public import Fortunato2007.Partitions
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity

/-! # Merging two modules

Eqs. (12) to (15) of the paper: the modularities `Q_A` and `Q_B` of two partitions that differ only
in that two modules `M₁` and `M₂` of `A` are a single module of `B`, and the sign of their
difference. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V} {a₁ a₂ b₁ b₂ : ℝ}

/-- A partition that another one exceeds in modularity is not of maximal modularity. -/
theorem not_isOptimal_of_lt (hQ : modularity G A < modularity G B) : ¬ IsOptimal G A := fun hA =>
  (hA B).not_gt hQ

theorem exists_isMerge (h₁ : M₁ ∈ A.parts) (h₂ : M₂ ∈ A.parts) (hne : M₁ ≠ M₂) :
    ∃ B, IsMerge A B M₁ M₂ := by
  classical
  have hdisj : ∀ r ∈ (A.parts.erase M₁).erase M₂, Disjoint r (M₁ ∪ M₂) := fun r hr => by
    simp only [mem_erase] at hr
    exact disjoint_union_right.2 ⟨A.disjoint hr.2.2 h₁ hr.2.1, A.disjoint hr.2.2 h₂ hr.1⟩
  refine ⟨Finpartition.ofErase (insert (M₁ ∪ M₂) ((A.parts.erase M₁).erase M₂)) ?_ ?_, ⟨h₁, h₂, hne,
    ?_⟩⟩
  · rw [supIndep_iff_pairwiseDisjoint, coe_insert, Set.pairwiseDisjoint_insert]
    refine ⟨fun s hs t ht hst => A.disjoint (mem_of_mem_erase (mem_of_mem_erase hs))
      (mem_of_mem_erase (mem_of_mem_erase ht)) hst, fun r hr _ => (hdisj r hr).symm⟩
  · have e := A.sup_parts
    rw [← insert_erase h₁, sup_insert, ← insert_erase (mem_erase.2 ⟨hne.symm, h₂⟩), sup_insert,
      ← sup_assoc] at e
    rw [sup_insert]
    exact e
  · rw [Finpartition.ofErase_parts, erase_eq_of_notMem]
    simp only [bot_eq_empty, mem_insert, not_or]
    refine ⟨fun h => A.ne_bot h₁ ?_, fun h => A.bot_notMem (mem_of_mem_erase (mem_of_mem_erase h))⟩
    exact subset_empty.1 (h ▸ subset_union_left)

namespace IsMerge

variable (h : IsMerge A B M₁ M₂)
include h

theorem disjoint : Disjoint M₁ M₂ := A.disjoint h.left_mem h.right_mem h.ne

theorem notMem : M₁ ∪ M₂ ∉ (A.parts.erase M₁).erase M₂ := fun hm => by
  simp only [mem_erase] at hm
  obtain ⟨v, hv⟩ := A.nonempty_of_mem_parts h.left_mem
  exact hm.2.1 (A.disjoint.elim_finset hm.2.2 h.left_mem v (mem_union_left _ hv) hv)

/-- The contribution `Q₀` of the rest of the network to `Q_A`. -/
theorem modularity_left (G : SimpleGraph V) : modularity G A =
    ∑ r ∈ (A.parts.erase M₁).erase M₂, moduleTerm G r + moduleTerm G M₁ + moduleTerm G M₂ := by
  rw [modularity, ← add_sum_erase _ _ h.left_mem,
    ← add_sum_erase _ _ (mem_erase.2 ⟨h.ne.symm, h.right_mem⟩)]
  ring

/-- The contribution `Q₀` of the rest of the network to `Q_B` is the same as to `Q_A`. -/
theorem modularity_right (G : SimpleGraph V) : modularity G B =
    ∑ r ∈ (A.parts.erase M₁).erase M₂, moduleTerm G r + moduleTerm G (M₁ ∪ M₂) := by
  rw [modularity, h.parts_eq, sum_insert h.notMem, add_comm]

/-- `ΔQ = Q_B - Q_A = l_int / L - d₁ d₂ / (2 L²)`. -/
theorem modularity_sub (G : SimpleGraph V) : modularity G B - modularity G A =
    linksBetween G M₁ M₂ / linkCount G -
      totalDegree G M₁ * totalDegree G M₂ / (2 * linkCount G ^ 2) := by
  rw [h.modularity_left, h.modularity_right, ← moduleTerm_union G h.disjoint]
  ring

end IsMerge

theorem totalDegree_eq_int_add_out (hd : Disjoint M₁ M₂) : totalDegree G M₁ =
    2 * internalLinks G M₁ + linksBetween G M₁ M₂ + linksBetween G M₁ (M₁ ∪ M₂)ᶜ := by
  have h1 : M₁ᶜ = M₂ ∪ (M₁ ∪ M₂)ᶜ := by
    ext v
    have : v ∈ M₁ → v ∉ M₂ := fun hv => disjoint_left.1 hd hv
    simp only [mem_compl, mem_union]
    tauto
  have h2 : Disjoint M₂ (M₁ ∪ M₂)ᶜ :=
    disjoint_compl_right.mono_left subset_union_right |>.mono_right subset_rfl
  rw [totalDegree_eq_add, externalLinks, h1, linksBetween_union_right G _ h2, add_assoc]

namespace LinkRatios

theorem symm (h : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) : LinkRatios G M₂ M₁ a₂ a₁ b₂ b₁ where
  int_left := by rw [linksBetween_comm]; exact h.int_right
  int_right := by rw [linksBetween_comm]; exact h.int_left
  out_left := by rw [union_comm]; exact h.out_right
  out_right := by rw [union_comm]; exact h.out_left

/-- `d₁ = (a₁ + b₁ + 2) l₁`. -/
theorem totalDegree_left (h : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (hd : Disjoint M₁ M₂) :
    (totalDegree G M₁ : ℝ) = (a₁ + b₁ + 2) * internalLinks G M₁ := by
  rw [totalDegree_eq_int_add_out hd]
  push_cast
  rw [h.int_left, h.out_left]
  ring

/-- `d₂ = (a₂ + b₂ + 2) l₂`. -/
theorem totalDegree_right (h : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (hd : Disjoint M₁ M₂) :
    (totalDegree G M₂ : ℝ) = (a₂ + b₂ + 2) * internalLinks G M₂ :=
  h.symm.totalDegree_left hd.symm

/-- "Each of the coefficients `a₁`, `a₂`, `b₁` and `b₂` must be less than two" (`sec4:lessThanTwo`):
for a module `M₁` with `l₁^out < 2 l₁`, as in Eq. (5), `a₁ + b₁ < 2`. The same holds for `M₂`, by
`LinkRatios.symm`. -/
theorem lt_two (h : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (hd : Disjoint M₁ M₂) (ha₁ : 0 ≤ a₁)
    (hb₁ : 0 ≤ b₁) (hM : externalLinks G M₁ < 2 * internalLinks G M₁) :
    a₁ + b₁ < 2 ∧ a₁ < 2 ∧ b₁ < 2 := by
  have h1 := h.totalDegree_left hd
  rw [totalDegree_eq_add] at h1
  have h2 : (externalLinks G M₁ : ℝ) < 2 * internalLinks G M₁ := by exact_mod_cast hM
  push_cast at h1
  have h3 : a₁ + b₁ < 2 := by
    by_contra! H
    nlinarith [mul_nonneg (sub_nonneg.2 H) (Nat.cast_nonneg (internalLinks G M₁) : (0 : ℝ) ≤ _)]
  exact ⟨h3, by linarith, by linarith⟩

/-- Two modules with internal links have ratios of external to internal links. -/
theorem exists_of_pos (h₁ : 0 < internalLinks G M₁) (h₂ : 0 < internalLinks G M₂) :
    ∃ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ 0 ≤ b₁ ∧ 0 ≤ b₂ ∧ LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂ := by
  have h₁' : (internalLinks G M₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂' : (internalLinks G M₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
  exact ⟨linksBetween G M₁ M₂ / internalLinks G M₁, linksBetween G M₁ M₂ / internalLinks G M₂,
    linksBetween G M₁ (M₁ ∪ M₂)ᶜ / internalLinks G M₁,
    linksBetween G M₂ (M₁ ∪ M₂)ᶜ / internalLinks G M₂, by positivity, by positivity, by positivity,
    by positivity, (div_mul_cancel₀ _ h₁').symm, (div_mul_cancel₀ _ h₂').symm,
    (div_mul_cancel₀ _ h₁').symm, (div_mul_cancel₀ _ h₂').symm⟩

end LinkRatios

section Equations

variable (h : IsMerge A B M₁ M₂) (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂)
include h hr

/-- **Eq. (12)** (`eq9`): the modularity `Q_A` of the partition where `M₁` and `M₂` are separate
modules. The first term is the contribution `Q₀` of the rest of the network. -/
theorem equation12 : modularity G A =
    ∑ r ∈ (A.parts.erase M₁).erase M₂, moduleTerm G r + internalLinks G M₁ / linkCount G -
      ((a₁ + b₁ + 2) * internalLinks G M₁ / (2 * linkCount G)) ^ 2 +
        internalLinks G M₂ / linkCount G -
          ((a₂ + b₂ + 2) * internalLinks G M₂ / (2 * linkCount G)) ^ 2 := by
  rw [h.modularity_left, moduleTerm, moduleTerm, hr.totalDegree_left h.disjoint,
    hr.totalDegree_right h.disjoint]
  ring

/-- **Eq. (13)** (`eq10`): the modularity `Q_B` of the partition where `M₁` and `M₂` are a single
module. The first term is the contribution `Q₀` of the rest of the network, the same as in
Eq. (12). -/
theorem equation13 : modularity G B =
    ∑ r ∈ (A.parts.erase M₁).erase M₂, moduleTerm G r +
      (internalLinks G M₁ + internalLinks G M₂ + a₁ * internalLinks G M₁) / linkCount G -
        (((2 * a₁ + b₁ + 2) * internalLinks G M₁ + (b₂ + 2) * internalLinks G M₂) /
          (2 * linkCount G)) ^ 2 := by
  have h1 : ((2 * a₁ + b₁ + 2) * internalLinks G M₁ + (b₂ + 2) * internalLinks G M₂ : ℝ) =
      totalDegree G M₁ + totalDegree G M₂ := by
    rw [hr.totalDegree_left h.disjoint, hr.totalDegree_right h.disjoint]
    linear_combination hr.int_left.symm.trans hr.int_right
  rw [h.modularity_right, moduleTerm, internalLinks_union G h.disjoint,
    totalDegree_union G h.disjoint, h1]
  push_cast
  rw [hr.int_left]
  ring

/-- **Eq. (14)** (`eq11`):
`ΔQ = Q_B - Q_A = [2 L a₁ l₁ - (a₁ + b₁ + 2)(a₂ + b₂ + 2) l₁ l₂] / (2 L²)`. -/
theorem equation14 : modularity G B - modularity G A =
    (2 * linkCount G * a₁ * internalLinks G M₁ -
      (a₁ + b₁ + 2) * (a₂ + b₂ + 2) * internalLinks G M₁ * internalLinks G M₂) /
        (2 * linkCount G ^ 2) := by
  have he : a₁ * internalLinks G M₁ = a₂ * internalLinks G M₂ := hr.int_left.symm.trans hr.int_right
  have h1 : (2 * a₁ + b₁ + 2) * internalLinks G M₁ + (b₂ + 2) * internalLinks G M₂ =
      (a₁ + b₁ + 2) * internalLinks G M₁ + (a₂ + b₂ + 2) * internalLinks G M₂ := by
    linear_combination he
  rw [equation13 h hr, equation12 h hr, h1]
  rcases (linkCount G).eq_zero_or_pos with h0 | h0
  · simp [h0]
  · have : (0 : ℝ) < linkCount G := by exact_mod_cast h0
    field_simp
    ring

variable (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hl₁ : 0 < internalLinks G M₁)
include ha₁ ha₂ hb₁ hb₂ hl₁

/-- **Eq. (15)** (`eq12`): the partition where `M₁` and `M₂` are separate has the larger modularity
exactly when `l₂ > 2 L a₁ / [(a₁ + b₁ + 2)(a₂ + b₂ + 2)]`. -/
theorem equation15 : modularity G B < modularity G A ↔
    2 * linkCount G * a₁ / ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) < (internalLinks G M₂ : ℝ) := by
  have hl : (0 : ℝ) < internalLinks G M₁ := by exact_mod_cast hl₁
  have hL : (0 : ℝ) < linkCount G := by
    exact_mod_cast hl₁.trans_le (internalLinks_le_linkCount G M₁)
  have hd : 0 < (a₁ + b₁ + 2) * (a₂ + b₂ + 2) := by positivity
  rw [← sub_neg, equation14 h hr, div_lt_iff₀ hd, div_lt_iff₀ (by positivity), zero_mul]
  constructor
  · intro H
    by_contra! H'
    nlinarith [mul_le_mul_of_nonneg_left H' hl.le]
  · intro H
    nlinarith [mul_lt_mul_of_pos_left H hl]

/-- When inequality (15) is not satisfied, the partition where the two modules are merged has a
modularity at least as large: `ΔQ ≥ 0` (`sec4:deltaPos`). -/
theorem modularity_le_iff : modularity G A ≤ modularity G B ↔
    (internalLinks G M₂ : ℝ) ≤ 2 * linkCount G * a₁ / ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) := by
  rw [← not_lt, equation15 h hr ha₁ ha₂ hb₁ hb₂ hl₁, not_lt]

/-- When inequality (15) is reversed, the partition where the two modules are merged has the larger
modularity: `ΔQ > 0` (`sec4:deltaPos`). -/
theorem modularity_lt_iff : modularity G A < modularity G B ↔
    (internalLinks G M₂ : ℝ) < 2 * linkCount G * a₁ / ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) := by
  have hl : (0 : ℝ) < internalLinks G M₁ := by exact_mod_cast hl₁
  have hL : (0 : ℝ) < linkCount G := by
    exact_mod_cast hl₁.trans_le (internalLinks_le_linkCount G M₁)
  have hd : 0 < (a₁ + b₁ + 2) * (a₂ + b₂ + 2) := by positivity
  rw [← sub_pos, equation14 h hr, lt_div_iff₀ hd, div_pos_iff_of_pos_right (by positivity)]
  constructor
  · intro H
    by_contra! H'
    nlinarith [mul_le_mul_of_nonneg_left H' hl.le]
  · intro H
    nlinarith [mul_lt_mul_of_pos_left H hl]

end Equations

/-- If `a₁ = a₂ = 0`, there are no links between `M₁` and `M₂`, and condition (15) is satisfied: the
partition where they are separate has the larger modularity (`sec4:noLinks`). -/
theorem modularity_lt_of_noLink (h : IsMerge A B M₁ M₂) (hr : LinkRatios G M₁ M₂ 0 0 b₁ b₂)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hl₁ : 0 < internalLinks G M₁) (hl₂ : 0 < internalLinks G M₂) :
    linksBetween G M₁ M₂ = 0 ∧ modularity G B < modularity G A := by
  constructor
  · have := hr.int_left
    rw [zero_mul] at this
    exact_mod_cast this
  · rw [equation15 h hr le_rfl le_rfl hb₁ hb₂ hl₁, mul_zero, zero_div]
    exact_mod_cast hl₂

/-- Two modules joined by at least one link are merged when they are small enough with respect to
the network (`sec4:smallModules`): for given ratios, with `a₁ > 0`, `ΔQ > 0` as soon as
`L > l₂ (a₁ + b₁ + 2)(a₂ + b₂ + 2) / (2 a₁)`. -/
theorem modularity_lt_iff_linkCount (h : IsMerge A B M₁ M₂)
    (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (ha₁ : 0 < a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hl₁ : 0 < internalLinks G M₁) :
    modularity G A < modularity G B ↔
      internalLinks G M₂ * ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) / (2 * a₁) < (linkCount G : ℝ) := by
  rw [modularity_lt_iff h hr ha₁.le ha₂ hb₁ hb₂ hl₁, lt_div_iff₀ (by positivity),
    div_lt_iff₀ (by positivity)]
  constructor <;> intro H <;> linarith

end Fortunato2007
