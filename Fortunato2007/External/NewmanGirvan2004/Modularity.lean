module

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Newman and Girvan 2004: the modularity

M. E. J. Newman and M. Girvan, *Finding and evaluating community structure in networks*, Physical
Review E 69, 026113 (2004), Section IV, Eq. (5).

For a division of a network into communities, `e_ij` is the fraction of all the edges that link
vertices in community `i` to vertices in community `j`, an edge between two communities being split
half and half between `e_ij` and `e_ji` (their note 50), and `a_i = ∑_j e_ij`. The modularity is
`Q = ∑_i (e_ii - a_i²) = Tr e - ‖e²‖`, where `‖x‖` is the sum of the elements of the matrix `x`. -/

@[expose] public section

open Finset

namespace External.NewmanGirvan2004

variable {V ι : Type*} [Fintype V] [DecidableEq ι] (G : SimpleGraph V) (c : V → ι)

open scoped Classical in
/-- `e_ij`, the fraction of the edges that link vertices in community `i` to vertices in community
`j`: an edge between two communities counts for one half in `e_ij` and one half in `e_ji`, and an
edge inside `i` for one in `e_ii`. -/
noncomputable def edgeFraction : Matrix ι ι ℝ :=
  Matrix.of fun i j => (#(G.interedges {v | c v = i} {v | c v = j}) : ℝ) / (2 * #G.edgeFinset)

variable [Fintype ι]

/-- `a_i = ∑_j e_ij`, the fraction of edges that connect to vertices in community `i`. -/
noncomputable def endFraction (i : ι) : ℝ := ∑ j, edgeFraction G c i j

/-- The modularity `Q = ∑_i (e_ii - a_i²)` of Eq. (5). -/
noncomputable def modularity : ℝ := ∑ i, (edgeFraction G c i i - endFraction G c i ^ 2)

/-- Eq. (5): `∑_i (e_ii - a_i²) = Tr e - ‖e²‖`, by the symmetry of `e`. -/
theorem equation5 : modularity G c =
    (edgeFraction G c).trace - ∑ i, ∑ j, (edgeFraction G c * edgeFraction G c) i j := by
  classical
  rw [modularity, sum_sub_distrib, Matrix.trace]
  congr 1
  have hsymm : ∀ i j, edgeFraction G c i j = edgeFraction G c j i := fun i j => by
    simp only [edgeFraction, Matrix.of_apply]
    congr 2
    have : Std.Symm G.Adj := ⟨fun _ _ h => h.symm⟩
    exact Rel.card_interedges_comm _ _
  simp only [Matrix.mul_apply]
  calc ∑ i, endFraction G c i ^ 2
      = ∑ k, ∑ i, ∑ j, edgeFraction G c i k * edgeFraction G c k j := by
        refine sum_congr rfl fun k _ => ?_
        rw [endFraction, sq, sum_mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hsymm k i]
    _ = ∑ i, ∑ j, ∑ k, edgeFraction G c i k * edgeFraction G c k j := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => sum_comm

end External.NewmanGirvan2004
