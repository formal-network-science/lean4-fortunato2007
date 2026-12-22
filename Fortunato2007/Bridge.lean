module

public import Fortunato2007.Labellings
public import NetworkScience.Multigraph.Blocks

/-! # The counts of links in the terms of the shared library

The library `NetworkScience` counts the links between the blocks of a labelling of the nodes of a
multigraph: `blockEdges b r s` is the number of ends of links in block `r` whose other end is in
block `s`, and `blockDegree b r` the number of ends of links in block `r`. For a simple graph and
the modules of a labelling they are the counts of this project. -/

@[expose] public section

open Finset NetworkScience

namespace Fortunato2007

variable {V ι : Type*} [Fintype V] [DecidableEq V] [DecidableEq ι] (G : SimpleGraph V)
  [DecidableRel G.Adj] (c : V → ι)

theorem blockEdges_ofSimpleGraph (i j : ι) :
    (Multigraph.ofSimpleGraph G).blockEdges c i j = linksBetween G (block c i) (block c j) := by
  rw [Multigraph.blockEdges, linksBetween_eq_sum]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  rw [Multigraph.adj_ofSimpleGraph]
  congr!

/-- `e_rr = 2 l_r`. -/
theorem blockEdges_self_ofSimpleGraph (i : ι) :
    (Multigraph.ofSimpleGraph G).blockEdges c i i = 2 * internalLinks G (block c i) := by
  rw [blockEdges_ofSimpleGraph, two_mul_internalLinks]

/-- `e_r = d_r`. -/
theorem blockDegree_ofSimpleGraph [Fintype ι] (i : ι) :
    (Multigraph.ofSimpleGraph G).blockDegree c i = totalDegree G (block c i) := by
  rw [Multigraph.blockDegree, totalDegree_block]
  exact sum_congr rfl fun j _ => blockEdges_ofSimpleGraph G c i j

omit [DecidableEq V] in
theorem numEdges_ofSimpleGraph_eq :
    (Multigraph.ofSimpleGraph G).numEdges = linkCount G := by
  rw [Multigraph.numEdges_ofSimpleGraph, linkCount]
  congr!

end Fortunato2007
