module

public import Fortunato2007.Consequences.RingOfCliques
public import Fortunato2007.Modularity
public import Fortunato2007.ResolutionLimit.Thresholds

/-! # Which cliques of the ring are merged

Two consecutive cliques of a ring are better merged exactly when `n > m (m - 1) + 2`. For
`m = 5` and `n = 20` they are better kept apart although each has fewer than `√(L/2)` links, so the
condition of Eq. (17) has to be `l ≤ √(L/2) - 1`. When `n` is larger than `2 (m (m - 1) + 2)`, or
even and larger than `m (m - 1) + 2`, and `m ≥ 3`, every module of a partition of maximal modularity
contains at least two cliques, although each clique is a module in the sense of Eq. (5). -/

@[expose] public section

open Finset

namespace Fortunato2007

namespace IsRingOfCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n m : ℕ} {c : V → ZMod n}
  {P B : Finpartition (univ : Finset V)}

/-- Merging two consecutive cliques of the ring raises the modularity exactly when there are more
than `m (m - 1) + 2` cliques. -/
theorem merge_iff (h : IsRingOfCliques G m c) {i : ZMod n}
    (hB : IsMerge (labelPartition c) B (block c i) (block c (i + 1))) :
    modularity G (labelPartition c) < modularity G B ↔ (m * (m - 1) + 2 : ℝ) < n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by have := h.three_le; omega : 0 < n)
  have hM := two_le m
  have hd : ∀ i, (totalDegree G (block c i) : ℝ) = m * (m - 1) + 2 := fun i => by
    rw [h.toIsRing.totalDegree_eq, h.internalLinks_eq]
    push_cast
    have := cast_links m
    linarith
  have hL : (linkCount G : ℝ) = n * (m * (m - 1) + 2) / 2 := by
    rw [h.linkCount_eq]
    ring
  rw [← sub_pos, hB.modularity_sub, h.link, hd, hd, hL]
  generalize (m * (m - 1) + 2 : ℝ) = M at *
  have hM0 : 0 < M := by linarith
  have h1 : ((1 : ℕ) : ℝ) / (n * M / 2) - M * M / (2 * (n * M / 2) ^ 2) =
      2 * (n - M) / (n ^ 2 * M) := by
    push_cast
    field_simp
  rw [h1, div_pos_iff_of_pos_right (by positivity)]
  constructor <;> intro H <;> linarith

/-- The inequality `l < √(L/2)` of Eq. (17) does not imply that two modules joined by one link, and
each with one link to the rest of the network, are better merged: in a ring of `20` cliques with
`5` nodes, `l = 10 < √(L/2) = √110`, and merging two consecutive cliques lowers the modularity
(`sec4:threshold`). -/
theorem equation17_counterexample {c : V → ZMod 20} (h : IsRingOfCliques G 5 c) (i : ZMod 20)
    (hB : IsMerge (labelPartition c) B (block c i) (block c (i + 1))) :
    (internalLinks G (block c i) : ℝ) < √(linkCount G / 2) ∧
      modularity G B < modularity G (labelPartition c) := by
  constructor
  · rw [h.internalLinks_eq, h.linkCount_eq, Real.lt_sqrt (by positivity)]
    norm_num
  · have h1 := h.merge_iff hB
    have hd := hB.modularity_sub G
    have hdeg : ∀ i, (totalDegree G (block c i) : ℝ) = 22 := fun i => by
      rw [h.toIsRing.totalDegree_eq, h.internalLinks_eq]
      norm_num
    rw [h.link, hdeg, hdeg, h.linkCount_eq] at hd
    norm_num at hd
    linarith

/-- Every clique of a ring of `n ≥ 4` cliques with `m ≥ 3` nodes is a module in the sense of Eq.
(5): it has fewer than `L/4` internal links, and fewer than twice as many external links. It
satisfies Eq. (2) too (`sec5:cliquesAreModules`). -/
theorem isModule_block (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : 4 ≤ n) (i : ZMod n) :
    (internalLinks G (block c i) : ℝ) < linkCount G / 4 ∧
      externalLinks G (block c i) < 2 * internalLinks G (block c i) ∧
        IsModule G (block c i) := by
  have hl : 3 ≤ m * (m - 1) / 2 := by
    have : 3 * 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
    omega
  have h1 : (internalLinks G (block c i) : ℝ) < linkCount G / 4 := by
    rw [h.toIsRing.linkCount_eq h.internalLinks_eq, h.internalLinks_eq]
    have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
    push_cast
    have : (0 : ℝ) ≤ (m * (m - 1) / 2 : ℕ) := Nat.cast_nonneg _
    nlinarith
  have h2 : externalLinks G (block c i) < 2 * internalLinks G (block c i) := by
    rw [h.externalLinks_eq, h.internalLinks_eq]
    omega
  have hl0 : (internalLinks G (block c i) : ℝ) ≠ 0 := by
    rw [h.internalLinks_eq]
    exact_mod_cast (by omega : m * (m - 1) / 2 ≠ 0)
  have hpos : (0 : ℝ) < internalLinks G (block c i) := lt_of_le_of_ne (Nat.cast_nonneg _) hl0.symm
  refine ⟨h1, h2, (equation5 (a := externalLinks G (block c i) / internalLinks G (block c i))
    (by exact_mod_cast hpos) (div_mul_cancel₀ _ hl0).symm ?_ h1).1⟩
  rw [div_lt_iff₀ hpos]
  exact_mod_cast h2

/-- When there are many cliques with `m ≥ 3` nodes, `n > 2 (m (m - 1) + 2)`, or when their number is
even and larger than `m (m - 1) + 2`, every module of a partition of maximal modularity contains two
or more cliques (`sec5:groups`). -/
theorem two_le_card_labelsIn (h : IsRingOfCliques G m c) [NeZero n] (hm : 3 ≤ m)
    (hn : 2 * (m * (m - 1) + 2) < n ∨ Even n ∧ m * (m - 1) + 2 < n) (hP : IsOptimal G P) :
    ∀ s ∈ P.parts, 2 ≤ #(labelsIn c s) := by
  have hm2 : 3 * 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
  have hsub := h.exists_superset hm hP
  by_cases hbig : 2 * (m * (m - 1) + 2) < n
  swap
  · -- all the modules are pairs of consecutive cliques
    obtain ⟨heven, h₁⟩ := hn.resolve_left hbig
    intro s hs
    obtain ⟨i, hi⟩ := h.eq_pair_of_isOptimal hm heven h₁ (by omega) hP s hs
    have h6 : i ≠ i + 1 := by simpa using h.one_ne_zero
    rw [← card_pair h6]
    refine card_le_card fun j hj => ?_
    rw [labelsIn, mem_filter, hi]
    rcases mem_insert.1 hj with rfl | hj
    · exact ⟨mem_univ _, subset_union_left⟩
    · exact ⟨mem_univ _, mem_singleton.1 hj ▸ subset_union_right⟩
  intro s hs
  by_contra! hlt
  have h1 : #(labelsIn c s) = 1 := by
    have := card_pos.2 (labelsIn_nonempty hsub hs)
    omega
  obtain ⟨i, hi⟩ := card_eq_one.1 h1
  have hsi : s = block c i := by
    have := eq_biUnion_labelsIn hsub hs
    rwa [hi, singleton_biUnion] at this
  -- the module that contains the next clique
  obtain ⟨t, ht, hti⟩ := hsub (i + 1)
  have hst : s ≠ t := by
    rintro rfl
    have : i + 1 ∈ labelsIn c s := by simpa [labelsIn] using hti
    rw [hi, mem_singleton] at this
    simp [h.one_ne_zero] at this
  set T := labelsIn c t with hT
  have htT : t = T.biUnion (block c) := eq_biUnion_labelsIn hsub ht
  have hiT : i + 1 ∈ T := by simpa [hT, labelsIn] using hti
  have hi'T : i ∉ T := fun H => by
    rw [hT, labelsIn, mem_filter, ← hsi] at H
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    exact hst (P.disjoint.elim_finset hs ht v hv (H.2 hv))
  have hterm := h.toIsRing.moduleTerm_biUnion h.internalLinks_eq
  have hK := cast_links m
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hnK : 4 * (((m * (m - 1) / 2 : ℕ) : ℝ) + 1) < n := by
    rw [hK]
    have : ((2 * (m * (m - 1) + 2) : ℕ) : ℝ) < n := by exact_mod_cast hbig
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at this
    linarith
  have hr0 : ringLinks ({i} : Finset (ZMod n)) = 0 := by
    have := ringLinks_lt (singleton_nonempty i) fun e => by
      have := congrArg card e
      rw [card_singleton, card_univ, ZMod.card] at this
      omega
    rw [card_singleton] at this
    omega
  have hs1 := hterm {i}
  rw [singleton_biUnion, ← hsi, hr0, card_singleton] at hs1
  have ht1 := hterm T
  rw [← htT] at ht1
  generalize (m * (m - 1) / 2 : ℕ) = l at *
  have hl0 : (0 : ℝ) ≤ l := Nat.cast_nonneg l
  rcases le_or_gt #T 2 with hT2 | hT2
  · -- merging the two modules raises the modularity
    have h2 := hP.moduleTerm_union_le G hs ht hst
    have h3 : s ∪ t = (insert i T).biUnion (block c) := by rw [biUnion_insert, ← hsi, ← htT]
    have h4 : (ringLinks T : ℝ) + 1 ≤ ringLinks (insert i T) := by
      exact_mod_cast ringLinks_insert hi'T hiT
    rw [h3, hterm, hs1, ht1, card_insert_of_notMem hi'T] at h2
    have h5 : (#T : ℝ) ≤ 2 := by exact_mod_cast hT2
    have h6 : (((#T + 1 : ℕ) * l + ringLinks (insert i T) : ℝ) / (n * (l + 1)) -
        ((#T + 1 : ℕ) / n : ℝ) ^ 2) - (((1 : ℕ) * l + (0 : ℕ) : ℝ) / (n * (l + 1)) -
          ((1 : ℕ) / n : ℝ) ^ 2 + ((#T * l + ringLinks T : ℝ) / (n * (l + 1)) - (#T / n : ℝ) ^ 2)) =
        ((ringLinks (insert i T) - ringLinks T) * n - 2 * #T * (l + 1)) / (n ^ 2 * (l + 1)) := by
      push_cast
      field_simp
      ring
    have h7 : (0 : ℝ) < ((ringLinks (insert i T) - ringLinks T) * n - 2 * #T * (l + 1)) /
        (n ^ 2 * (l + 1)) := by
      refine div_pos ?_ (by positivity)
      nlinarith
    linarith
  · -- moving the next clique to `s` raises the modularity
    have h2 := hP.moduleTerm_move_le G hs ht hst hti
    have hii : i ≠ i + 1 := by simpa using h.one_ne_zero
    have h3 : s ∪ block c (i + 1) = ({i, i + 1} : Finset (ZMod n)).biUnion (block c) := by
      rw [biUnion_insert, singleton_biUnion, hsi]
    have h4 : t \ block c (i + 1) = (T.erase (i + 1)).biUnion (block c) := by
      ext v
      rw [mem_sdiff, htT, mem_biUnion, mem_biUnion, mem_block]
      constructor
      · rintro ⟨⟨j, hj, hv⟩, hv'⟩
        rw [mem_block] at hv
        exact ⟨j, mem_erase.2 ⟨fun e => hv' (hv.trans e), hj⟩, (mem_block c).2 hv⟩
      · rintro ⟨j, hj, hv⟩
        rw [mem_block] at hv
        rw [mem_erase] at hj
        exact ⟨⟨j, hj.2, (mem_block c).2 hv⟩, fun e => hj.1 (hv.symm.trans e)⟩
    have h5 : (1 : ℝ) ≤ ringLinks ({i, i + 1} : Finset (ZMod n)) := by
      have := ringLinks_insert (T := {i + 1}) (i := i) (by simpa using hii) (by simp)
      exact_mod_cast (Nat.le_add_left 1 _).trans this
    have h6 : (ringLinks T : ℝ) ≤ ringLinks (T.erase (i + 1)) + 1 := by
      exact_mod_cast ringLinks_le_erase hi'T
    have h7 : (3 : ℝ) ≤ #T := by exact_mod_cast hT2
    have h8 : ((#(T.erase (i + 1)) : ℕ) : ℝ) = #T - 1 := by
      rw [card_erase_of_mem hiT, Nat.cast_sub (by omega), Nat.cast_one]
    rw [h3, h4, hterm, hterm, hs1, ht1, card_pair hii, h8] at h2
    have h9 : (((2 : ℕ) * l + ringLinks ({i, i + 1} : Finset (ZMod n)) : ℝ) / (n * (l + 1)) -
        ((2 : ℕ) / n : ℝ) ^ 2 + (((#T - 1) * l + ringLinks (T.erase (i + 1)) : ℝ) / (n * (l + 1)) -
          ((#T - 1) / n : ℝ) ^ 2)) - (((1 : ℕ) * l + (0 : ℕ) : ℝ) / (n * (l + 1)) -
            ((1 : ℕ) / n : ℝ) ^ 2 + ((#T * l + ringLinks T : ℝ) / (n * (l + 1)) -
              (#T / n : ℝ) ^ 2)) =
        (ringLinks ({i, i + 1} : Finset (ZMod n)) + ringLinks (T.erase (i + 1)) - ringLinks T) /
          (n * (l + 1)) + (2 * #T - 4) / n ^ 2 := by
      push_cast
      field_simp
      ring
    have h10 : (0 : ℝ) ≤ (ringLinks ({i, i + 1} : Finset (ZMod n)) + ringLinks (T.erase (i + 1)) -
        ringLinks T) / (n * (l + 1)) := div_nonneg (by linarith) (by positivity)
    have h11 : (0 : ℝ) < (2 * #T - 4) / n ^ 2 := div_pos (by linarith) (by positivity)
    linarith

end IsRingOfCliques

end Fortunato2007
