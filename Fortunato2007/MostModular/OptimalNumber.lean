module

public import Fortunato2007.MostModular.Ring
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Semiring

/-! # The number of modules that maximizes `Q_M(m, L)`

Eqs. (10) and (11) of the paper: `Q_M(m, L) = 1 - m/L - 1/m`, as a function of a real number `m` of
modules, has its absolute maximum `1 - 2/√L` at `m = √L`, where each module has `√L - 1` links. -/

@[expose] public section

open Finset Filter Topology

namespace Fortunato2007

variable {m L : ℝ}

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

/-- The derivative of Eq. (10) is positive below `√L`, so `Q_M(m, L)` increases with `m` up to
there. -/
theorem strictMonoOn_maxModularity (L : ℝ) :
    StrictMonoOn (fun m => maxModularity m L) (Set.Ioc 0 √L) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
    (fun x hx => (equation10 L hx.1.ne').continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ioc] at hx
  rw [(equation10 L hx.1.ne').deriv]
  linarith [one_div_lt_one_div_of_lt (pow_pos hx.1 2) ((Real.lt_sqrt hx.1.le).1 hx.2)]

/-- The derivative of Eq. (10) is negative above `√L`, so `Q_M(m, L)` decreases with `m` from there.
-/
theorem strictAntiOn_maxModularity (hL : 0 < L) :
    StrictAntiOn (fun m => maxModularity m L) (Set.Ici √L) := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun x hx => (equation10 L (hs.trans_le hx).ne').continuousAt.continuousWithinAt) fun x hx => ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hs.trans hx
  rw [(equation10 L hx0.ne').deriv]
  linarith [one_div_lt_one_div_of_lt hL ((Real.sqrt_lt' hx0).1 hx)]

/-- The zero `m = √L` of the derivative is the absolute maximum of `Q_M(m, L)`, and the only one
(`sec3:absoluteMax`): the derivative is positive before it and negative after it. -/
theorem maxModularity_le (hm : 0 < m) (hL : 0 < L) :
    maxModularity m L ≤ maxModularity (√L) L ∧
      (maxModularity m L = maxModularity (√L) L ↔ m = √L) := by
  have hs : 0 < √L := Real.sqrt_pos.2 hL
  rcases lt_trichotomy m √L with h | rfl | h
  · have := strictMonoOn_maxModularity L ⟨hm, h.le⟩ ⟨hs, le_rfl⟩ h
    exact ⟨this.le, iff_of_false this.ne h.ne⟩
  · simp
  · have := strictAntiOn_maxModularity hL Set.self_mem_Ici h.le h
    exact ⟨this.le, iff_of_false this.ne h.ne'⟩

/-- **Eq. (11)** (`eq8`): `Q_M(√L, L) = 1 - 2/√L`. -/
theorem equation11 (L : ℝ) : maxModularity (√L) L = 1 - 2 / √L := by
  rw [maxModularity, Real.sqrt_div_self']
  ring

/-- For more than `√L` modules, `Q_M(m, L)` is lower than the maximum of Eq. (11)
(`sec3:lessModular`): a ring-like configuration with more modules is less modular. -/
theorem maxModularity_lt_max (hL : 0 < L) (h : √L < m) : maxModularity m L < 1 - 2 / √L := by
  have := maxModularity_le ((Real.sqrt_pos.2 hL).trans h) hL
  rw [← equation11 L]
  exact this.1.lt_of_ne fun e => h.ne' (this.2.1 e)

/-- Among whole numbers of modules, the maximum is reached at one of the two integers closest to
`√L`, `⌊√L⌋` and `⌊√L⌋ + 1` (`sec3:integer`). -/
theorem maxModularity_natCast_le {k : ℕ} (hk : 0 < k) (hL : 1 ≤ L) :
    maxModularity k L ≤ max (maxModularity ⌊√L⌋₊ L) (maxModularity (⌊√L⌋₊ + 1 : ℕ) L) := by
  have hL0 : 0 < L := by linarith
  rcases le_or_gt k ⌊√L⌋₊ with h | h
  · refine le_max_of_le_left ?_
    rcases h.eq_or_lt with rfl | h
    · exact le_rfl
    · have hs := Nat.floor_le (Real.sqrt_nonneg L)
      have h' : (k : ℝ) < ⌊√L⌋₊ := by exact_mod_cast h
      have hk' : (0 : ℝ) < k := by exact_mod_cast hk
      exact (strictMonoOn_maxModularity L ⟨hk', h'.le.trans hs⟩ ⟨hk'.trans h', hs⟩ h').le
  · refine le_max_of_le_right ?_
    rcases (Nat.succ_le_of_lt h).eq_or_lt with h | h
    · rw [← h]
    · have hs : √L ≤ (⌊√L⌋₊ + 1 : ℕ) := by
        push_cast
        exact (Nat.lt_floor_add_one _).le
      have h' : ((⌊√L⌋₊ + 1 : ℕ) : ℝ) < k := by exact_mod_cast h
      exact (strictAntiOn_maxModularity hL0 hs (hs.trans h'.le) h').le

/-- The maximal modularity `1 - 2/√L` approaches `1` as `L` goes to infinity (`sec3:limit`). -/
theorem tendsto_equation11 : Tendsto (fun L => maxModularity (√L) L) atTop (𝓝 1) := by
  have h : Tendsto (fun L : ℝ => 1 - 2 / √L) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop)
  rw [sub_zero] at h
  exact h.congr fun L => (equation11 L).symm

/-- At `m = √L` the number of links in each module, `L/m - 1`, is `√L - 1` (`sec3:links`). -/
theorem links_per_module : L / √L - 1 = √L - 1 := by
  rw [Real.div_sqrt]

end Fortunato2007
