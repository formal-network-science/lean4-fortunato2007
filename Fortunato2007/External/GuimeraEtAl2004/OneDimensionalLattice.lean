module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-! # Guimerà, Sales-Pardo and Amaral 2004: the modularity of a one-dimensional lattice

R. Guimerà, M. Sales-Pardo and L. A. N. Amaral, *Modularity from fluctuations in random graphs and
complex networks*, Physical Review E 70, 025101(R) (2004), Eqs. (3) and (4).

For a one-dimensional lattice with `S` nodes, each one connected to its two neighbors, divided into
`r` modules of contiguous nodes of the same size, the modularity is `(S - r)/S - 1/r`. It is largest
for `r = √S`, where it is `1 - 2/√S`. The source only says that "one can show" this; the proof here
is the identity `(S - r)/S - 1/r = 1 - 2/√S - (r - √S)² / (r S)`. -/

@[expose] public section

namespace External.GuimeraEtAl2004

/-- `M_1D(S; r) = (S - r)/S - 1/r`, Eq. (3). -/
noncomputable def latticeModularity (S r : ℝ) : ℝ := (S - r) / S - 1 / r

variable {S r : ℝ}

theorem latticeModularity_eq (hS : 0 < S) (hr : 0 < r) :
    latticeModularity S r = 1 - 2 / √S - (r - √S) ^ 2 / (r * S) := by
  have hs : 0 < √S := Real.sqrt_pos.2 hS
  have h : S = √S ^ 2 := (Real.sq_sqrt hS.le).symm
  rw [latticeModularity]
  generalize √S = s at *
  subst h
  field_simp
  ring

/-- Eq. (4): the optimal number of modules is `r* = √S`, and the modularity is then `1 - 2/√S`. -/
theorem equation4 (hS : 0 < S) : latticeModularity S (√S) = 1 - 2 / √S ∧
    ∀ r, 0 < r → latticeModularity S r ≤ 1 - 2 / √S ∧
      (latticeModularity S r = 1 - 2 / √S ↔ r = √S) := by
  refine ⟨by simp [latticeModularity_eq hS (Real.sqrt_pos.2 hS)], fun r hr => ?_⟩
  have h : 0 < r * S := by positivity
  rw [latticeModularity_eq hS hr]
  refine ⟨by linarith [div_nonneg (sq_nonneg (r - √S)) h.le], ?_⟩
  rw [sub_eq_self, div_eq_zero_iff, or_iff_left h.ne', sq_eq_zero_iff, sub_eq_zero]

end External.GuimeraEtAl2004
