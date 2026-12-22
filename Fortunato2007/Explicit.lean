module

public import Fortunato2007.Counts

/-! # The modularity of explicit networks

For a network given by a decidable adjacency relation, the counts of links are cardinalities that
the kernel can evaluate. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] [DecidableEq V] in
theorem linksBetween_eq_card [DecidableRel G.Adj] (s t : Finset V) :
    linksBetween G s t = #(G.interedges s t) := by
  rw [linksBetween]
  congr!

/-- The modularity of a labelling, from the numbers of links inside the modules and their total
degrees. -/
theorem modularity_of_counts [DecidableRel G.Adj] {n : ℕ} (c : V → Fin n) (l d : Fin n → ℕ) (L : ℕ)
    (hL : #(G.interedges univ univ) = 2 * L)
    (hl : ∀ i, #(G.interedges (block c i) (block c i)) = 2 * l i)
    (hd : ∀ i, #(G.interedges (block c i) univ) = d i) :
    modularity G (labelPartition c) = ∑ i, ((l i : ℝ) / L - ((d i : ℝ) / (2 * L)) ^ 2) := by
  rw [modularity_labelPartition]
  have h : linkCount G = L := by
    have := two_mul_linkCount G
    rw [linksBetween_eq_card, hL] at this
    omega
  refine sum_congr rfl fun i _ => ?_
  have h1 : internalLinks G (block c i) = l i := by
    have := two_mul_internalLinks G (block c i)
    rw [linksBetween_eq_card, hl] at this
    omega
  rw [moduleTerm, h, h1, totalDegree_eq, linksBetween_eq_card, hd]

end Fortunato2007
