module

public import Fortunato2007.ResolutionLimit.Merge
public import Mathlib.Analysis.Real.Sqrt

/-! # The sizes at which two modules are merged

Eqs. (16) and (17) of the paper: for two modules with `l` internal links each, merging them can
raise the modularity only if `l < L/4`, the value `l_R^max` reached by two modules whose external
links, twice as many as the internal ones, all join them to each other; and when each module has a
single link to the other and a single link to the rest of the network, merging them raises the
modularity exactly when `l + 1 < √(L/2)`. -/

@[expose] public section

open Finset

namespace Fortunato2007

section Coefficient

variable {a b₁ b₂ : ℝ}

/-- The coefficient of `L` in Eq. (15), for `a₁ = a₂ = a`, is at most `1/4`, and it is `1/4` exactly
when `a = 2` and `b₁ = b₂ = 0` (`sec4:coefficient`). -/
theorem coefficient_le (ha : 0 ≤ a) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) :
    2 * a / ((a + b₁ + 2) * (a + b₂ + 2)) ≤ 1 / 4 ∧
      (2 * a / ((a + b₁ + 2) * (a + b₂ + 2)) = 1 / 4 ↔ a = 2 ∧ b₁ = 0 ∧ b₂ = 0) := by
  have hd : 0 < (a + b₁ + 2) * (a + b₂ + 2) := by positivity
  have h1 : 0 ≤ a * b₂ := by positivity
  have h2 : 0 ≤ b₁ * a := by positivity
  have h3 : 0 ≤ b₁ * b₂ := by positivity
  constructor
  · rw [div_le_div_iff₀ hd (by norm_num)]
    nlinarith [sq_nonneg (a - 2)]
  · rw [div_eq_div_iff hd.ne' (by norm_num)]
    constructor
    · intro h
      have h4 : (a - 2) ^ 2 + 2 * b₁ + 2 * b₂ + a * b₂ + b₁ * a + b₁ * b₂ = 0 := by linarith
      have h5 : (a - 2) ^ 2 = 0 := by nlinarith [sq_nonneg (a - 2)]
      refine ⟨by nlinarith, by nlinarith [sq_nonneg (a - 2)], by nlinarith [sq_nonneg (a - 2)]⟩
    · rintro ⟨rfl, rfl, rfl⟩
      norm_num

/-- In the first extreme case, `a₁ + b₁ = a₂ + b₂ = 2`, the coefficient of `L` in Eq. (15) is
`a₁ / 8` (`sec4:firstCase`). -/
theorem coefficient_firstCase {a₁ a₂ b₁ b₂ : ℝ} (h₁ : a₁ + b₁ = 2) (h₂ : a₂ + b₂ = 2) :
    2 * a₁ / ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) = a₁ / 8 := by
  rw [h₁, h₂]
  ring

/-- The more interconnected the two modules, the larger the sizes at which they are merged
(`sec5:supermodule`): the coefficient of `L` in Eq. (15), for `a₁ = a₂ = a`, increases with `a` in
the range `a ≤ 2` of the paper. -/
theorem coefficient_lt {a' : ℝ} (ha : 0 ≤ a) (h : a < a') (ha' : a' ≤ 2) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) :
    2 * a / ((a + b₁ + 2) * (a + b₂ + 2)) < 2 * a' / ((a' + b₁ + 2) * (a' + b₂ + 2)) := by
  have h0 : 0 < a' := ha.trans_lt h
  rw [← sub_pos]
  have key : 2 * a' / ((a' + b₁ + 2) * (a' + b₂ + 2)) - 2 * a / ((a + b₁ + 2) * (a + b₂ + 2)) =
      2 * ((a' - a) * ((b₁ + 2) * (b₂ + 2) - a * a')) /
        (((a' + b₁ + 2) * (a' + b₂ + 2)) * ((a + b₁ + 2) * (a + b₂ + 2))) := by
    field_simp
    ring
  have h1 : a * a' < 4 := by nlinarith
  have h2 : 4 ≤ (b₁ + 2) * (b₂ + 2) := by nlinarith [mul_nonneg hb₁ hb₂]
  have h3 : 0 < (a' - a) * ((b₁ + 2) * (b₂ + 2) - a * a') :=
    mul_pos (sub_pos.2 h) (by linarith)
  rw [key]
  positivity

end Coefficient

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V}

/-- **Eq. (16)** (`eq14`): if the modularity is larger when two modules with the same number `l` of
internal links are merged, then `l < l_R^max = L/4`. -/
theorem equation16 (h : IsMerge A B M₁ M₂) (hl : internalLinks G M₁ = internalLinks G M₂)
    (hQ : modularity G A < modularity G B) : (internalLinks G M₁ : ℝ) < linkCount G / 4 := by
  have hL : (0 : ℝ) < linkCount G := by
    rcases (linkCount G).eq_zero_or_pos with h0 | h0
    · rw [modularity_of_linkCount_eq_zero h0, modularity_of_linkCount_eq_zero h0] at hQ
      exact absurd hQ (lt_irrefl _)
    · exact_mod_cast h0
  rcases (internalLinks G M₁).eq_zero_or_pos with h0 | h0
  · rw [h0, Nat.cast_zero]
    positivity
  · obtain ⟨a₁, a₂, b₁, b₂, ha₁, ha₂, hb₁, hb₂, hr⟩ := LinkRatios.exists_of_pos h0 (hl ▸ h0)
    have ha : a₂ = a₁ := by
      have h1 := hr.int_left.symm.trans hr.int_right
      rw [← hl] at h1
      exact (mul_right_cancel₀ (by exact_mod_cast h0.ne') h1).symm
    subst ha
    rw [modularity_lt_iff h hr ha₁ ha₂ hb₁ hb₂ h0, ← hl] at hQ
    have h2 := mul_le_mul_of_nonneg_left (coefficient_le ha₁ hb₁ hb₂).1 hL.le
    calc (internalLinks G M₁ : ℝ)
        < 2 * linkCount G * a₂ / ((a₂ + b₁ + 2) * (a₂ + b₂ + 2)) := hQ
      _ = linkCount G * (2 * a₂ / ((a₂ + b₁ + 2) * (a₂ + b₂ + 2))) := by ring
      _ ≤ linkCount G * (1 / 4) := h2
      _ = linkCount G / 4 := by ring

/-- The value `L/4` of Eq. (16) cannot be lowered: for `a₁ = a₂ = 2` and `b₁ = b₂ = 0`, merging the
two modules raises the modularity exactly when `l < L/4` (`eq14`). -/
theorem equation16_iff (h : IsMerge A B M₁ M₂) (hr : LinkRatios G M₁ M₂ 2 2 0 0)
    (hl₁ : 0 < internalLinks G M₁) :
    modularity G A < modularity G B ↔ (internalLinks G M₁ : ℝ) < linkCount G / 4 := by
  have h1 : (internalLinks G M₁ : ℝ) = internalLinks G M₂ := by
    have := hr.int_left.symm.trans hr.int_right
    linarith
  rw [modularity_lt_iff h hr (by norm_num) (by norm_num) le_rfl le_rfl hl₁, h1]
  norm_num
  rw [mul_comm _ (2 : ℝ), ← mul_assoc]
  constructor <;> intro H <;> linarith

/-- **Eq. (16)** (`eq14`), for `a₁ = a₂ = 2` and `b₁ = b₂ = 0`: merging the two modules does not
lower the modularity exactly when `l ≤ L/4`. -/
theorem equation16_le_iff (h : IsMerge A B M₁ M₂) (hr : LinkRatios G M₁ M₂ 2 2 0 0)
    (hl₁ : 0 < internalLinks G M₁) :
    modularity G A ≤ modularity G B ↔ (internalLinks G M₁ : ℝ) ≤ linkCount G / 4 := by
  have h1 : (internalLinks G M₁ : ℝ) = internalLinks G M₂ := by
    have := hr.int_left.symm.trans hr.int_right
    linarith
  rw [modularity_le_iff h hr (by norm_num) (by norm_num) le_rfl le_rfl hl₁, h1]
  norm_num
  rw [mul_comm _ (2 : ℝ), ← mul_assoc]
  constructor <;> intro H <;> linarith

/-- For `l₁ ≠ l₂` the conclusion of Eq. (16) is similar (`sec4:unequal`): if each of two modules has
at most twice as many external links as internal ones, merging them raises the modularity only if
`l₁ + l₂ < L/2`. -/
theorem equation16_unequal {a₁ a₂ b₁ b₂ : ℝ} (h : IsMerge A B M₁ M₂)
    (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (h₁ : a₁ + b₁ ≤ 2) (h₂ : a₂ + b₂ ≤ 2) (hl₁ : 0 < internalLinks G M₁)
    (hQ : modularity G A < modularity G B) :
    (internalLinks G M₁ + internalLinks G M₂ : ℝ) < linkCount G / 2 := by
  have hL : (0 : ℝ) < linkCount G := by
    exact_mod_cast hl₁.trans_le (internalLinks_le_linkCount G M₁)
  have hl : (0 : ℝ) < internalLinks G M₁ := by exact_mod_cast hl₁
  have hl₂ : (0 : ℝ) ≤ internalLinks G M₂ := Nat.cast_nonneg _
  rw [modularity_lt_iff h hr ha₁ ha₂ hb₁ hb₂ hl₁, lt_div_iff₀ (by positivity)] at hQ
  have he := hr.int_left.symm.trans hr.int_right
  generalize (internalLinks G M₁ : ℝ) = l at *
  generalize (internalLinks G M₂ : ℝ) = k at *
  generalize (linkCount G : ℝ) = L at *
  have h3 : k * ((a₁ + 2) * (a₂ + 2)) < 2 * L * a₁ := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left ?_ hl₂) hQ
    apply mul_le_mul <;> linarith
  have ha : 0 < a₁ := by
    by_contra! H
    have : a₁ = 0 := le_antisymm H ha₁
    subst this
    nlinarith [mul_nonneg hl₂ (by positivity : (0 : ℝ) ≤ (0 + 2) * (a₂ + 2))]
  -- `k a₂ = a₁ l`, so `k (a₁ + 2)(a₂ + 2) = a₁² l + 2 a₁ l + 2 a₁ k + 4 k`
  have h4 : k * ((a₁ + 2) * (a₂ + 2)) = a₁ * (a₁ * l + 2 * l + 2 * k) + 4 * k := by
    linear_combination -(a₁ + 2) * he
  have h5 : (2 - a₁) * (2 * k - a₁ * l) ≥ 0 :=
    mul_nonneg (by linarith) (by nlinarith [mul_nonneg hl₂ (by linarith : (0 : ℝ) ≤ 2 - a₂)])
  by_contra! H
  nlinarith [mul_le_mul_of_nonneg_right H ha.le]

omit [DecidableEq V] in
theorem linkCount_pos_of_link (hint : linksBetween G M₁ M₂ = 1) : (0 : ℝ) < linkCount G := by
  classical
  have h1 := linksBetween_mono G (subset_univ M₁) (subset_univ M₂)
  have h2 := two_mul_linkCount G
  exact_mod_cast (by omega : 0 < linkCount G)

section SingleLinks

variable (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
  (hout₁ : linksBetween G M₁ (M₁ ∪ M₂)ᶜ = 1) (hout₂ : linksBetween G M₂ (M₁ ∪ M₂)ᶜ = 1)
include h hint hout₁ hout₂

/-- For two modules with one link to each other and one link each to the rest of the network,
`ΔQ = [L - 2 (l₁ + 1)(l₂ + 1)] / L²`. -/
theorem modularity_sub_singleLinks : modularity G B - modularity G A =
    (linkCount G - 2 * ((internalLinks G M₁ + 1) * (internalLinks G M₂ + 1)) : ℝ) /
      linkCount G ^ 2 := by
  have h1 := totalDegree_eq_int_add_out (G := G) h.disjoint
  have h2 := totalDegree_eq_int_add_out (G := G) h.disjoint.symm
  rw [linksBetween_comm G M₂ M₁, union_comm M₂] at h2
  rw [h.modularity_sub, h1, h2, hint, hout₁, hout₂]
  have hL := linkCount_pos_of_link hint
  push_cast
  field_simp
  ring

omit h in
/-- The ratios of Eq. (13) in the case of single links: `a_i = b_i = 1/l_i`. -/
theorem linkRatios_singleLinks (h₁ : 0 < internalLinks G M₁) (h₂ : 0 < internalLinks G M₂) :
    LinkRatios G M₁ M₂ (1 / internalLinks G M₁) (1 / internalLinks G M₂)
      (1 / internalLinks G M₁) (1 / internalLinks G M₂) := by
  have h₁' : (internalLinks G M₁ : ℝ) ≠ 0 := by exact_mod_cast h₁.ne'
  have h₂' : (internalLinks G M₂ : ℝ) ≠ 0 := by exact_mod_cast h₂.ne'
  constructor
  · rw [hint, one_div_mul_cancel h₁', Nat.cast_one]
  · rw [hint, one_div_mul_cancel h₂', Nat.cast_one]
  · rw [hout₁, one_div_mul_cancel h₁', Nat.cast_one]
  · rw [hout₂, one_div_mul_cancel h₂', Nat.cast_one]

/-- **Eq. (17)** (`eq15`), for modules that need not have the same number of internal links
(`sec4:unequal`): in the case of single links, `ΔQ ≥ 0` exactly when `(l₁ + 1)(l₂ + 1) ≤ L/2`, and
`ΔQ > 0` exactly when the inequality is strict. This is Eq. (15) with `a_i = b_i = 1/l_i`. Departure
from the paper: for a module without internal links these ratios have no meaning, and the proof uses
the formula for `ΔQ` itself. -/
theorem equation17_unequal :
    (modularity G A ≤ modularity G B ↔
      ((internalLinks G M₁ + 1) * (internalLinks G M₂ + 1) : ℝ) ≤ linkCount G / 2) ∧
    (modularity G A < modularity G B ↔
      ((internalLinks G M₁ + 1) * (internalLinks G M₂ + 1) : ℝ) < linkCount G / 2) := by
  have hL := linkCount_pos_of_link hint
  rcases (internalLinks G M₁).eq_zero_or_pos.imp_right fun h₁ =>
      (internalLinks G M₂).eq_zero_or_pos.imp_right fun h₂ => And.intro h₁ h₂ with h0 | h0 | ⟨h₁, h₂⟩
  iterate 2
    rw [← sub_nonneg, ← sub_pos (b := modularity G A),
      modularity_sub_singleLinks h hint hout₁ hout₂, le_div_iff₀ (by positivity),
      lt_div_iff₀ (by positivity), zero_mul]
    constructor <;> constructor <;> intro H <;> linarith
  · have h₁' : (0 : ℝ) < internalLinks G M₁ := by exact_mod_cast h₁
    have h₂' : (0 : ℝ) < internalLinks G M₂ := by exact_mod_cast h₂
    have hr := linkRatios_singleLinks hint hout₁ hout₂ h₁ h₂
    have h3 : (2 * linkCount G * (1 / internalLinks G M₁) /
        ((1 / internalLinks G M₁ + 1 / internalLinks G M₁ + 2) *
          (1 / internalLinks G M₂ + 1 / internalLinks G M₂ + 2)) : ℝ) =
        internalLinks G M₂ * (linkCount G / 2) /
          ((internalLinks G M₁ + 1) * (internalLinks G M₂ + 1)) := by
      field_simp
      ring
    rw [modularity_le_iff h hr (by positivity) (by positivity) (by positivity) (by positivity) h₁,
      modularity_lt_iff h hr (by positivity) (by positivity) (by positivity) (by positivity) h₁,
      h3, le_div_iff₀ (by positivity), mul_le_mul_iff_right₀ h₂', lt_div_iff₀ (by positivity),
      mul_lt_mul_iff_right₀ h₂']
    exact ⟨Iff.rfl, Iff.rfl⟩

variable (hl : internalLinks G M₁ = internalLinks G M₂)
include hl

/-- **Eq. (17)** (`eq15`): for two modules with `l` internal links each, joined by one link and each
with one link to the rest of the network, inequality (15) is not satisfied, that is, `ΔQ ≥ 0`,
exactly when `l ≤ √(L/2) - 1`. The paper has `l < √(L/2)`, which is necessary
(`lt_sqrt_of_equation17`) but not sufficient (`IsRingOfCliques.equation17_counterexample`). -/
theorem equation17 : modularity G A ≤ modularity G B ↔
    (internalLinks G M₁ : ℝ) ≤ √(linkCount G / 2) - 1 := by
  rw [(equation17_unequal h hint hout₁ hout₂).1, ← hl, le_sub_iff_add_le,
    Real.le_sqrt' (by positivity), sq]

/-- Merging the two modules of Eq. (17) raises the modularity exactly when `l < √(L/2) - 1`
(`eq15`). -/
theorem equation17_lt : modularity G A < modularity G B ↔
    (internalLinks G M₁ : ℝ) < √(linkCount G / 2) - 1 := by
  rw [(equation17_unequal h hint hout₁ hout₂).2, ← hl, lt_sub_iff_add_lt,
    Real.lt_sqrt (by positivity), sq]

/-- The bound `l < l_R^min = √(L/2)` of the paper is necessary for a merger that does not lower the
modularity (`eq15`). -/
theorem lt_sqrt_of_equation17 (hQ : modularity G A ≤ modularity G B) :
    (internalLinks G M₁ : ℝ) < √(linkCount G / 2) := by
  have := (equation17 h hint hout₁ hout₂ hl).1 hQ
  linarith

/-- **Eq. (21)** (`eq19`): the merged module of Eq. (17) has `l_S = 2 l + 1` internal links, and the
merger does not lower the modularity exactly when `l_S ≤ √(2L) - 1`. The paper has `l_S < √(2L)`,
which is the exact condition, up to equality, when the merged module has no external links
(`modularity_le_iff_of_component`). -/
theorem equation21_iff : modularity G A ≤ modularity G B ↔
    (internalLinks G (M₁ ∪ M₂) : ℝ) ≤ √(2 * linkCount G) - 1 := by
  have h1 : √(2 * linkCount G : ℝ) = 2 * √(linkCount G / 2) := by
    rw [show (2 * linkCount G : ℝ) = 2 ^ 2 * (linkCount G / 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  rw [equation17 h hint hout₁ hout₂ hl, internalLinks_union G h.disjoint, hint, ← hl, h1]
  push_cast
  constructor <;> intro H <;> linarith

end SingleLinks

/-- The two scales are in the order `l_R^min < l_R^max`, that is, `√(L/2) < L/4`, exactly when
`L > 8` (`sec4:scales`). -/
theorem sqrt_lt_iff {L : ℝ} (hL : 0 ≤ L) : √(L / 2) < L / 4 ↔ 8 < L := by
  constructor
  · intro h
    have h1 := (Real.sqrt_lt' (by linarith [Real.sqrt_nonneg (L / 2)])).1 h
    by_contra! H
    nlinarith
  · intro h
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith

end Fortunato2007
