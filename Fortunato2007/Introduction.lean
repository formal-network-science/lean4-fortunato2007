module

public import Fortunato2007.Labellings
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Partition.Finpartition

/-! # The number of partitions of a network

The paper's introduction recalls that exhaustive optimization of modularity is out of reach because
the number of partitions of a network increases exponentially with its size. A network with `n`
nodes has at least `k ^ (n - k)` partitions, for every `k`: this is at least exponential in `n`, for
every base `k`. -/

@[expose] public section

open Finset

namespace Fortunato2007

/-- A network with `n` nodes has at least `k ^ (n - k)` partitions into modules, for every `k ≤ n`
(`sec1:partitions`): fix `k` nodes in different modules, and put each of the others in any of these
modules. -/
theorem pow_le_card_finpartition {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (hk : k ≤ Fintype.card V) :
    k ^ (Fintype.card V - k) ≤ Fintype.card (Finpartition (univ : Finset V)) := by
  have hcard : Fintype.card (Fin k ⊕ Fin (Fintype.card V - k)) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  let e : V ≃ Fin k ⊕ Fin (Fintype.card V - k) := (Fintype.equivOfCardEq hcard).symm
  let F : (Fin (Fintype.card V - k) → Fin k) → Finpartition (univ : Finset V) := fun f =>
    labelPartition fun v => Sum.elim id f (e v)
  have hF : Function.Injective F := by
    intro f g hfg
    funext w
    have h1 : (F f).part (e.symm (.inr w)) = (F g).part (e.symm (.inr w)) := by rw [hfg]
    simp only [F, labelPartition_part_eq] at h1
    have h2 : e.symm (.inl (f w)) ∈ block (fun v => Sum.elim id f (e v)) (f w) := by simp
    simp only [Equiv.apply_symm_apply, Sum.elim_inr] at h1
    rw [h1] at h2
    simpa using h2
  have := Fintype.card_le_of_injective F hF
  simpa using this

end Fortunato2007
