module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.LinearAlgebra.Matrix.Defs

/-! # Danon, Díaz-Guilera, Duch and Arenas 2005: disjoint fully connected components

L. Danon, A. Díaz-Guilera, J. Duch and A. Arenas, *Comparing community structure identification*,
Journal of Statistical Mechanics (2005) P09008, Section 2.

A network comprised of `n_c` fully connected components with no links between them (all of the same
size, which the source leaves implicit), divided into `n_c` communities that correspond exactly to
the components, has the modularity `∑_i (e_ii - a_i²) = 1 - 1/n_c`, which tends to `1` as `n_c` gets
large. Here `e_ij` is the fraction of links between the communities `i` and `j`, so that `e_ii =
1/n_c` and `e_ij = 0` for `i ≠ j`, and `a_i = ∑_j e_ij`. -/

@[expose] public section

open Finset Filter Topology

namespace External.DanonEtAl2005

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `Q = ∑_i (e_ii - a_i²)`, Eq. (1), for the matrix `e` of the fractions of links between the
communities, with `a_i = ∑_j e_ij`. -/
noncomputable def modularity (e : Matrix ι ι ℝ) : ℝ := ∑ i, (e i i - (∑ j, e i j) ^ 2)

omit [DecidableEq ι] in
/-- The modularity of `n_c` disjoint components with the same number of links is `1 - 1/n_c`. -/
theorem modularity_disjointComponents [Nonempty ι] {e : Matrix ι ι ℝ}
    (hdiag : ∀ i, e i i = 1 / Fintype.card ι) (hoff : ∀ i j, i ≠ j → e i j = 0) :
    modularity e = 1 - 1 / Fintype.card ι := by
  have h : ∀ i, ∑ j, e i j = 1 / Fintype.card ι := fun i => by
    rw [sum_eq_single i (fun j _ hj => hoff i j hj.symm) (by simp), hdiag]
  have hc : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [modularity, hdiag, h, sum_const, card_univ, nsmul_eq_mul]
  field_simp

/-- As `n_c` gets large, the value `1 - 1/n_c` tends to `1`. -/
theorem tendsto_modularity : Tendsto (fun n : ℕ => 1 - 1 / (n : ℝ)) atTop (𝓝 1) := by
  simpa using tendsto_const_nhds.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))

end External.DanonEtAl2005
