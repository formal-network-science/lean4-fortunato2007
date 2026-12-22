module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Radicchi, Castellano, Cecconi, Loreto and Parisi 2004: communities in a weak sense

F. Radicchi, C. Castellano, F. Cecconi, V. Loreto and D. Parisi, *Defining and identifying
communities in networks*, Proceedings of the National Academy of Sciences 101, 2658–2663 (2004),
Eq. (2).

The degree of a node `i` of a subgraph `s` splits as `k_i = k_i^in(s) + k_i^out(s)`, the numbers of
its edges to the nodes of `s` and to the other nodes. The subgraph is a community in a weak sense
when `∑_{i ∈ s} k_i^in(s) > ∑_{i ∈ s} k_i^out(s)`. -/

@[expose] public section

open Finset

namespace External.RadicchiEtAl2004

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

open scoped Classical in
/-- `k_i^in(s)`, the number of edges connecting the node `i` to nodes of the subgraph `s`. -/
noncomputable def innerDegree (s : Finset V) (i : V) : ℕ := #{j ∈ s | G.Adj i j}

open scoped Classical in
/-- `k_i^out(s)`, the number of edges connecting the node `i` to nodes outside `s`. -/
noncomputable def outerDegree (s : Finset V) (i : V) : ℕ := #{j ∈ sᶜ | G.Adj i j}

/-- A community in a weak sense, Eq. (2): the sum of the inner degrees of the nodes of `s` is larger
than the sum of their outer degrees. -/
def IsWeakCommunity (s : Finset V) : Prop :=
  ∑ i ∈ s, outerDegree G s i < ∑ i ∈ s, innerDegree G s i

end External.RadicchiEtAl2004
