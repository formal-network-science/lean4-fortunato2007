module

public import Fortunato2007.MostModular.Disconnected
public import Fortunato2007.MostModular.OptimalNumber
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite

/-! # The number of nodes of a module

Modularity counts links, and the number of nodes of a module enters only through the topological
constraints: a connected module with `l` internal links has at most `l + 1` nodes, and it has
exactly `l + 1` when it is a tree. A network made of `m` identical trees has the partition into the
trees, with the modularity `1 - 1/m` of Eq. (6). -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- The links inside a module are those of the subnetwork that it induces. -/
theorem internalLinks_eq_linkCount_induce (s : Finset V) :
    internalLinks G s = linkCount (G.induce (s : Set V)) := by
  classical
  have h1 := two_mul_internalLinks G s
  have h2 := two_mul_linkCount (G.induce (s : Set V))
  have h3 : linksBetween (G.induce (s : Set V)) univ univ = linksBetween G s s := by
    rw [linksBetween_eq_sum, linksBetween_eq_sum]
    simp only [SimpleGraph.comap_adj, Function.Embedding.subtype_apply]
    rw [← sum_coe_sort s]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_coe_sort s]
    rfl
  omega

variable {G}

/-- A connected module with `l` internal links has at most `l + 1` nodes (`sec3:nodes`). -/
theorem card_le_internalLinks_add_one {s : Finset V} (hs : (G.induce (s : Set V)).Connected) :
    #s ≤ internalLinks G s + 1 := by
  classical
  have h := hs.card_vert_le_card_edgeSet_add_one
  rw [internalLinks_eq_linkCount_induce, linkCount]
  simpa [Nat.card_eq_fintype_card, SimpleGraph.edgeFinset_card] using h

/-- With `l = L/m - 1` internal links for `m = √L`, the number at the maximum of Eq. (11), a connected
module has at most `n = l + 1 = √L` nodes (`sec3:nodes`). -/
theorem card_le_sqrt {s : Finset V} (hs : (G.induce (s : Set V)).Connected)
    (hl : (internalLinks G s : ℝ) = linkCount G / √(linkCount G) - 1) :
    (#s : ℝ) ≤ √(linkCount G) := by
  rw [links_per_module] at hl
  have : (#s : ℝ) ≤ internalLinks G s + 1 := by exact_mod_cast card_le_internalLinks_add_one hs
  linarith

/-- A module that is a tree has one node more than it has internal links. -/
theorem internalLinks_of_isTree {s : Finset V} (hs : (G.induce (s : Set V)).IsTree) :
    internalLinks G s + 1 = #s := by
  classical
  have h := hs.card_edgeFinset
  rw [internalLinks_eq_linkCount_induce, linkCount]
  have h' : Fintype.card (s : Set V) = #s := by simp
  rw [h'] at h
  convert h

/-- For the same number `k ≥ 3` of nodes, a tree has fewer links than a clique: `k - 1` instead of
`k (k - 1) / 2` (`sec3:forest`). -/
theorem internalLinks_tree_lt_clique {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {k : ℕ} (hk : 3 ≤ k) {s : Finset V} (hs : (G.induce (s : Set V)).IsTree) (hsk : #s = k)
    {t : Finset W} (ht : H.IsNClique k t) : internalLinks G s < internalLinks H t := by
  have h1 := internalLinks_of_isTree hs
  have h2 := two_mul_internalLinks_clique ht.isClique
  rw [ht.card_eq] at h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h3 : 3 + j - 1 = j + 2 := by omega
  rw [h3] at h2
  nlinarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {c : V → ι}

/-- A network composed of `m` disjoint trees with `k ≥ 2` nodes each has, for the partition into the
trees, the modularity `1 - 1/m` of Eq. (6), and no partition into at most `m` modules has a larger
one (`sec3:forest`). -/
theorem modularity_forest [Nonempty ι] {k : ℕ} (hk : 2 ≤ k)
    (hc : ∀ i, (G.induce (block c i : Set V)).IsTree) (hck : ∀ i, #(block c i) = k)
    (h0 : ∀ u v, G.Adj u v → c u = c v) :
    modularity G (labelPartition c) = 1 - 1 / Fintype.card ι ∧
      ∀ P : Finpartition (univ : Finset V), #P.parts ≤ Fintype.card ι →
        modularity G P ≤ modularity G (labelPartition c) := by
  have hsurj : Function.Surjective c := fun i => by
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [hck i]; omega : 0 < #(block c i))
    exact ⟨v, by simpa using hv⟩
  have hl : ∀ i, internalLinks G (block c i) = k - 1 := fun i => by
    have := internalLinks_of_isTree (hc i)
    rw [hck] at this
    omega
  have hinter : interLinks G (labelPartition c) = 0 := interLinks_eq_zero fun u v h => by
    rw [labelPartition_part_eq, labelPartition_part_eq, h0 u v h]
  have hcard := card_parts_labelPartition c hsurj
  have hsum : linkCount G = Fintype.card ι * (k - 1) := by
    have := sum_internalLinks_add_interLinks G (labelPartition c)
    rw [hinter, add_zero, sum_labelPartition c _ (internalLinks_empty G)] at this
    rw [← this]
    simp only [hl, sum_const, card_univ, smul_eq_mul]
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  have hL : 0 < linkCount G := by
    rw [hsum]
    exact Nat.mul_pos hm (by omega)
  have hval : modularity G (labelPartition c) = 1 - 1 / Fintype.card ι := by
    rw [equation6 hL hinter fun s hs => ?_, hcard]
    rw [parts_labelPartition] at hs
    obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    have : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
    rw [hl, hcard, hsum]
    push_cast
    field_simp
  refine ⟨hval, fun P hP => ?_⟩
  have h1 := modularity_le_one_sub_inv_card (P := P) hL
  have h2 : (0 : ℝ) < #P.parts := by exact_mod_cast card_parts_pos_of_linkCount_pos hL
  have := one_div_le_one_div_of_le h2 (by exact_mod_cast hP : (#P.parts : ℝ) ≤ Fintype.card ι)
  rw [hval]
  linarith

instance (i : Fin 2) : DecidableRel (doubleStars.induce {v | v.1 = i}).Adj := fun u v =>
  inferInstanceAs (Decidable (doubleStars.Adj u v))

/-- The two components of `doubleStars` are trees with six nodes. -/
theorem doubleStars_isTree (i : Fin 2) : (doubleStars.induce {v | v.1 = i}).IsTree ∧
    #(block Prod.fst i : Finset (Fin 2 × Bool × Fin 3)) = 6 := by
  have h1 : ∀ i, (doubleStars.induce {v | v.1 = i}).Connected := by decide +kernel
  have h2 : ∀ i, Fintype.card (doubleStars.induce {v | v.1 = i}).edgeSet + 1 =
      Fintype.card {v : Fin 2 × Bool × Fin 3 | v.1 = i} := by decide +kernel
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card]
    exact ⟨h1 i, h2 i⟩
  · revert i
    decide +kernel

end Fortunato2007
