module

public import Fortunato2007.MostModular.Ring
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The number of modules that maximizes `Q_M(m, L)`

Eqs. (10) and (11) of the paper: `Q_M(m, L) = 1 - m/L - 1/m`, as a function of a real number `m` of
modules, has its absolute maximum `1 - 2/√L` at `m = √L`, where each module has `√L - 1` links. -/

@[expose] public section

open Finset Filter Topology

namespace Fortunato2007

variable {m m' L : ℝ}

/-- **Eq. (10)** (`eq7`): `dQ_M(m, L)/dm = -1/L + 1/m²`. -/
theorem equation10 (L : ℝ) (hm : m ≠ 0) :
    HasDerivAt (fun m => maxModularity m L) (-(1 / L) + 1 / m ^ 2) m := by
  have h1 := (((hasDerivAt_id m).div_const L).const_sub 1).sub (hasDerivAt_inv hm)
  refine (h1.congr_deriv (by rw [one_div (m ^ 2)]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun x => ?_)
  simp [maxModularity]

/-- The derivative of Eq. (10) vanishes exactly at `m = √L` (`sec3:zero`). -/
theorem deriv_maxModularity_eq_zero_iff (hm : 0 < m) (hL : 0 < L) :
    deriv (fun m => maxModularity m L) m = 0 ↔ m = √L := by
  rw [(equation10 L hm.ne').deriv, eq_comm (b := √L), Real.sqrt_eq_iff_eq_sq hL.le hm.le]
  rw [neg_add_eq_zero, div_eq_div_iff hL.ne' (by positivity), one_mul, one_mul, eq_comm]

/-- `Q_M(m, L)` falls short of `1 - 2/√L` by `(m - √L)² / (m L)`. -/
theorem maxModularity_eq_sub (hm : 0 < m) (hL : 0 < L) :
    maxModularity m L = 1 - 2 / √L - (m - √L) ^ 2 / (m * L) := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  have h : L = √L ^ 2 := (Real.sq_sqrt hL.le).symm
  rw [maxModularity]
  generalize √L = s at *
  subst h
  field_simp
  ring

/-- **Eq. (11)** (`eq8`): `Q_M(√L, L) = 1 - 2/√L`. -/
theorem equation11 (hL : 0 < L) : maxModularity (√L) L = 1 - 2 / √L := by
  rw [maxModularity_eq_sub (Real.sqrt_pos.2 hL) hL]
  simp

/-- The point `m = √L` is the absolute maximum of `Q_M(m, L)`, and the only one
(`sec3:absoluteMax`). -/
theorem maxModularity_le (hm : 0 < m) (hL : 0 < L) :
    maxModularity m L ≤ maxModularity (√L) L ∧
      (maxModularity m L = maxModularity (√L) L ↔ m = √L) := by
  rw [equation11 hL, maxModularity_eq_sub hm hL]
  have : 0 < m * L := by positivity
  refine ⟨by linarith [div_nonneg (sq_nonneg (m - √L)) this.le], ?_⟩
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left this.ne', sq_eq_zero_iff, sub_eq_zero]

/-- The difference of two values of `Q_M`. -/
theorem maxModularity_sub (hm : 0 < m) (hm' : 0 < m') (hL : 0 < L) :
    maxModularity m L - maxModularity m' L = (m' - m) * (m * m' - L) / (m * m' * L) := by
  rw [maxModularity, maxModularity]
  field_simp
  ring

/-- A network with more than `√L` modules is less modular: its modularity is lower than the maximum of
Eq. (11) (`sec3:lessModular`). -/
theorem maxModularity_lt_max (hL : 0 < L) (h : √L < m) : maxModularity m L < 1 - 2 / √L := by
  have := maxModularity_le ((Real.sqrt_pos.2 hL).trans h) hL
  rw [← equation11 hL]
  exact this.1.lt_of_ne fun e => h.ne' (this.2.1 e)

/-- For more than `√L` modules, `Q_M(m, L)` decreases with `m`. -/
theorem maxModularity_lt (hL : 0 < L) (hm : √L ≤ m) (h : m < m') :
    maxModularity m' L < maxModularity m L := by
  have h0 : 0 < m := (Real.sqrt_pos.2 hL).trans_le hm
  have h1 : L ≤ m * m := (Real.sqrt_le_left h0.le).1 hm |>.trans_eq (sq m)
  have h2 := maxModularity_sub h0 (h0.trans h) hL
  have : 0 < (m' - m) * (m * m' - L) / (m * m' * L) := by
    have : m * m < m * m' := by gcongr
    have := h0.trans h
    apply div_pos (mul_pos (by linarith) (by linarith)) (by positivity)
  linarith

/-- For fewer than `√L` modules, `Q_M(m, L)` increases with `m`. -/
theorem maxModularity_lt' (hL : 0 < L) (h0 : 0 < m) (h : m < m') (hm : m' ≤ √L) :
    maxModularity m L < maxModularity m' L := by
  have h1 : m' * m' ≤ L := by
    have := (Real.le_sqrt' (h0.trans h)).1 hm
    rwa [sq] at this
  have h2 := maxModularity_sub (h0.trans h) h0 hL
  have : 0 < (m - m') * (m' * m - L) / (m' * m * L) := by
    have : m' * m < m' * m' := by have := h0.trans h; gcongr
    have := h0.trans h
    exact div_pos (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by positivity)
  linarith

/-- Among whole numbers of modules, the maximum is reached at one of the two integers closest to
`√L`, `⌊√L⌋` and `⌊√L⌋ + 1` (`sec3:integer`). -/
theorem maxModularity_natCast_le {k : ℕ} (hk : 0 < k) (hL : 1 ≤ L) :
    maxModularity k L ≤ max (maxModularity ⌊√L⌋₊ L) (maxModularity (⌊√L⌋₊ + 1 : ℕ) L) := by
  have hL0 : 0 < L := by linarith
  rcases le_or_gt k ⌊√L⌋₊ with h | h
  · refine le_max_of_le_left ?_
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (maxModularity_lt' hL0 (by exact_mod_cast hk) (by exact_mod_cast h)
        (Nat.floor_le (Real.sqrt_nonneg L))).le
  · refine le_max_of_le_right ?_
    rcases (Nat.succ_le_of_lt h).eq_or_lt with h | h
    · rw [← h]
    · refine (maxModularity_lt hL0 ?_ (by exact_mod_cast h)).le
      push_cast
      exact (Nat.lt_floor_add_one _).le

/-- The maximal modularity `1 - 2/√L` approaches `1` as `L` goes to infinity (`sec3:limit`). -/
theorem tendsto_equation11 : Tendsto (fun L => maxModularity (√L) L) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => 1 - 2 / √L) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  rw [sub_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with L hL
  rw [equation11 hL]

/-- At `m = √L` the number of links in each module, `L/m - 1`, is `√L - 1` (`sec3:links`). -/
theorem links_per_module : L / √L - 1 = √L - 1 := by
  rw [Real.div_sqrt]

end Fortunato2007
