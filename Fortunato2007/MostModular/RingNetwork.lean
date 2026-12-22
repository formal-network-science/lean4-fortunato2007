module

public import Fortunato2007.MostModular.Ring

/-! # Rings of copies of a network

The network made of `n` copies of a network `H`, arranged in a ring where one node of each copy is
linked to the same node of the next one. It is a ring-like configuration whose modules, the copies,
all have the same number of links, so it attains the maximum of Eq. (9). -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W) (r : W) (n : ℕ)

/-- `n` copies of the network `H` in a ring, joined through their nodes `r`. -/
def ringOf : SimpleGraph (ZMod n × W) where
  Adj u v := (u.1 = v.1 ∧ H.Adj u.2 v.2) ∨
    (u.1 ≠ v.1 ∧ u.2 = r ∧ v.2 = r ∧ (v.1 = u.1 + 1 ∨ u.1 = v.1 + 1))
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · exact Or.inr ⟨h1.symm, h3, h2, h4.symm⟩⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact H.irrefl h
    · exact h rfl⟩

variable {H r n}

omit [Fintype W] [DecidableEq W] in
theorem ringOf_adj_same {i : ZMod n} {x y : W} :
    (ringOf H r n).Adj (i, x) (i, y) ↔ H.Adj x y := by
  simp [ringOf]

omit [Fintype W] [DecidableEq W] in
theorem ringOf_adj_ne {i j : ZMod n} (hij : i ≠ j) {x y : W} :
    (ringOf H r n).Adj (i, x) (j, y) ↔ x = r ∧ y = r ∧ (j = i + 1 ∨ i = j + 1) := by
  simp [ringOf, hij]

section

variable [NeZero n]

omit [DecidableEq W] in
theorem sum_block_fst {M : Type*} [AddCommMonoid M] (i : ZMod n) (f : ZMod n × W → M) :
    ∑ u ∈ block Prod.fst i, f u = ∑ x, f (i, x) := by
  rw [block, sum_filter, Fintype.sum_prod_type, sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

/-- Each module of the ring has the links of a copy of `H`. -/
theorem internalLinks_ringOf (i : ZMod n) :
    internalLinks (ringOf H r n) (block Prod.fst i) = linkCount H := by
  classical
  have h1 := two_mul_internalLinks (ringOf H r n) (block Prod.fst i)
  have h2 := two_mul_linkCount H
  rw [linksBetween_eq_sum] at h1 h2
  simp only [sum_block_fst, ringOf_adj_same] at h1
  rw [← h2] at h1
  omega

theorem isRing_ringOf (hn : 3 ≤ n) : IsRing (ringOf H r n) (Prod.fst : ZMod n × W → ZMod n) where
  three_le := hn
  link i := by
    classical
    have h1 : i ≠ i + 1 := by
      have : Fact (1 < n) := ⟨by omega⟩
      simp
    rw [linksBetween_eq_sum]
    simp only [sum_block_fst, ringOf_adj_ne h1]
    rw [sum_eq_single r, sum_eq_single r]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
    · intro x _ hx
      simp [hx]
    · simp
  noLink i j h1 h2 h3 := by
    classical
    rw [linksBetween_eq_sum]
    simp only [sum_block_fst, ringOf_adj_ne h1.symm]
    simp [h2, h3]

/-- The ring of `n` copies of `H` has `n (l + 1)` links, where `l` is the number of links of `H`. -/
theorem linkCount_ringOf (hn : 3 ≤ n) :
    linkCount (ringOf H r n) = n * (linkCount H + 1) := by
  have h1 := sum_internalLinks_add_interLinks (ringOf H r n) (labelPartition Prod.fst)
  rw [(isRing_ringOf hn).interLinks_eq, sum_labelPartition _ _ (internalLinks_empty _)] at h1
  simp only [internalLinks_ringOf, sum_const, card_univ, ZMod.card, smul_eq_mul] at h1
  rw [← h1]
  ring

/-- The ring of `n` copies of `H` attains the maximum `Q_M(n, L)` of Eq. (9)
(`sec3:attained`). -/
theorem modularity_ringOf (hn : 3 ≤ n) :
    modularity (ringOf H r n) (labelPartition Prod.fst) =
      maxModularity n (linkCount (ringOf H r n)) := by
  refine (equation9 (isRing_ringOf hn)).2.2 fun i => ?_
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  rw [internalLinks_ringOf, linkCount_ringOf hn]
  push_cast
  field_simp
  ring

omit [Fintype W] [DecidableEq W] in
/-- A ring of copies of a connected network is connected. -/
theorem connected_ringOf (hn : 3 ≤ n) (hH : H.Connected) : (ringOf H r n).Connected := by
  have h1 : ∀ i x, (ringOf H r n).Reachable (i, x) (i, r) := fun i x =>
    (hH.preconnected x r).map ⟨fun x => (i, x), fun h => ringOf_adj_same.2 h⟩
  have h2 : ∀ k : ℕ, (ringOf H r n).Reachable ((k : ZMod n), r) (0, r) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      refine (SimpleGraph.Adj.reachable ?_).trans ih
      have hk : ((k + 1 : ℕ) : ZMod n) ≠ k := by
        have : Fact (1 < n) := ⟨by omega⟩
        push_cast
        simp
      exact (ringOf_adj_ne hk).2 ⟨rfl, rfl, Or.inr (by push_cast; rfl)⟩
  have h3 : ∀ u, (ringOf H r n).Reachable u (0, r) := fun ⟨i, x⟩ => by
    have := h2 i.val
    rw [ZMod.natCast_zmod_val] at this
    exact (h1 i x).trans this
  have : Nonempty (ZMod n × W) := ⟨(0, r)⟩
  exact ⟨fun u v => (h3 u).trans (h3 v).symm⟩

end

end Fortunato2007
