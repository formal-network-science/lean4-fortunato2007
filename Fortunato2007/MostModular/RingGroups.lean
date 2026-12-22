module

public import Fortunato2007.MostModular.Ring
public import Fortunato2007.Partitions

/-! # Groups of modules of a ring

In a ring-like configuration of `n` modules with `l` internal links each, let `M = 2 l + 2` be the
total degree of a module. A union of `t` modules has total degree `t M`, and it contains at most
`t - 1` links between modules, unless it is the whole network. Among the partitions whose modules
are unions of the modules of the ring, the partition into groups of `t` consecutive modules has the
largest modularity when `t (t - 1) M ≤ 2 n ≤ t (t + 1) M`. -/

@[expose] public section

open Finset

namespace Fortunato2007

theorem labelPartition_congr {V ι κ : Type*} [Fintype V] [DecidableEq V] {c : V → ι} {c' : V → κ}
    (h : ∀ u v, c u = c v ↔ c' u = c' v) : labelPartition c = labelPartition c' := by
  have : Setoid.ker c = Setoid.ker c' := Setoid.ext h
  rw [labelPartition, labelPartition]
  congr!

/-- The number of links between modules of the ring that join two modules of the set `T`. -/
def ringLinks {n : ℕ} (T : Finset (ZMod n)) : ℕ := #{i ∈ T | i + 1 ∈ T}

theorem ringLinks_lt {n : ℕ} [NeZero n] {T : Finset (ZMod n)} (h0 : T.Nonempty) (h1 : T ≠ univ) :
    ringLinks T + 1 ≤ #T := by
  by_contra! h
  have h2 : ({i ∈ T | i + 1 ∈ T} : Finset (ZMod n)) = T :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [ringLinks] at h; omega)
  have h3 : ∀ i ∈ T, i + 1 ∈ T := fun i hi => by
    rw [← h2] at hi
    exact (mem_filter.1 hi).2
  obtain ⟨i, hi⟩ := h0
  have h4 : ∀ k : ℕ, i + k ∈ T := by
    intro k
    induction k with
    | zero => simpa
    | succ k ih =>
      have := h3 _ ih
      rwa [add_assoc, ← Nat.cast_succ] at this
  refine h1 (eq_univ_iff_forall.2 fun j => ?_)
  have := h4 (j - i).val
  rwa [ZMod.natCast_zmod_val, add_sub_cancel] at this

theorem ringLinks_univ {n : ℕ} [NeZero n] : ringLinks (univ : Finset (ZMod n)) = n := by
  simp [ringLinks, ZMod.card]

theorem ringLinks_le_erase {n : ℕ} {T : Finset (ZMod n)} {i : ZMod n} (hi : i ∉ T) :
    ringLinks T ≤ ringLinks (T.erase (i + 1)) + 1 := by
  refine (card_le_card (fun j hj => ?_)).trans (card_insert_le (i + 1) _)
  rw [mem_filter] at hj
  rw [mem_insert, mem_filter, mem_erase, mem_erase]
  by_cases h : j = i + 1
  · exact Or.inl h
  · refine Or.inr ⟨⟨h, hj.1⟩, fun e => hi ?_, hj.2⟩
    rw [← add_right_cancel e]
    exact hj.1

theorem ringLinks_insert {n : ℕ} {T : Finset (ZMod n)} {i : ZMod n} (hi : i ∉ T)
    (hi' : i + 1 ∈ T) : ringLinks T + 1 ≤ ringLinks (insert i T) := by
  have h : i ∉ ({j ∈ T | j + 1 ∈ T} : Finset (ZMod n)) := fun h => hi (mem_filter.1 h).1
  rw [ringLinks, ringLinks, ← card_insert_of_notMem h]
  refine card_le_card fun j hj => ?_
  rw [mem_filter, mem_insert, mem_insert]
  rcases mem_insert.1 hj with rfl | hj
  · exact ⟨Or.inl rfl, Or.inr hi'⟩
  · rw [mem_filter] at hj
    exact ⟨Or.inr hj.1, Or.inr hj.2⟩

namespace IsRing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {c : V → ZMod n}
  {l : ℕ}

theorem totalDegree_biUnion (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l)
    (T : Finset (ZMod n)) : totalDegree G (T.biUnion (block c)) = #T * (2 * l + 2) := by
  rw [Fortunato2007.totalDegree_eq, linksBetween_sum_left G _ _ (pairwiseDisjoint_block c _)]
  simp only [← Fortunato2007.totalDegree_eq, h.totalDegree_eq, hl, sum_const, smul_eq_mul]

theorem internalLinks_biUnion (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l)
    (T : Finset (ZMod n)) : internalLinks G (T.biUnion (block c)) = #T * l + ringLinks T := by
  have := h.neZero
  have h1 : ∀ i j, linksBetween G (block c i) (block c j) =
      (if j = i then 2 * l else 0) +
        ((if j = i + 1 then 1 else 0) + if i = j + 1 then 1 else 0) := by
    intro i j
    have h10 : i ≠ i + 1 := by simpa using h.one_ne_zero
    by_cases h2 : j = i
    · subst h2
      rw [← two_mul_internalLinks, hl]
      simp [h.one_ne_zero]
    · by_cases h3 : j = i + 1
      · subst h3
        have h4 : i ≠ i + 1 + 1 := by
          rw [add_assoc, one_add_one_eq_two]
          simpa using h.two_ne_zero
        simp [h.link, h4, h2]
      · by_cases h4 : i = j + 1
        · subst h4
          rw [linksBetween_comm, h.link]
          simp [h2, h3]
        · simp [h.noLink i j h2 h3 h4, h2, h3, h4]
  have h2 := two_mul_internalLinks G (T.biUnion (block c))
  rw [linksBetween_sum_left G _ _ (pairwiseDisjoint_block c _)] at h2
  simp only [linksBetween_sum_right G _ _ (pairwiseDisjoint_block c _), h1, sum_add_distrib] at h2
  have h3 : ∑ i ∈ T, ∑ j ∈ T, (if j = i then 2 * l else 0) = #T * (2 * l) := by
    rw [sum_congr rfl fun i hi => (by simp [hi] : _ = 2 * l), sum_const, smul_eq_mul]
  have h4 : ∑ i ∈ T, ∑ j ∈ T, (if j = i + 1 then 1 else 0) = ringLinks T := by
    rw [ringLinks, card_filter]
    exact sum_congr rfl fun i _ => by simp
  have h5 : ∑ i ∈ T, ∑ j ∈ T, (if i = j + 1 then 1 else 0) = ringLinks T := by
    rw [sum_comm, ringLinks, card_filter]
    exact sum_congr rfl fun i _ => by simp
  rw [h3, h4, h5] at h2
  linarith

/-- `L = n (l + 1)` for a ring of `n` modules with `l` internal links each. -/
theorem linkCount_eq (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l) :
    linkCount G = n * (l + 1) := by
  have := h.neZero
  have h1 := h.internalLinks_biUnion hl univ
  rw [biUnion_block, internalLinks_univ, ringLinks_univ, card_univ, ZMod.card] at h1
  rw [h1]
  ring

/-- The term in the modularity of a union of modules of the ring. -/
theorem moduleTerm_biUnion (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l)
    (T : Finset (ZMod n)) : moduleTerm G (T.biUnion (block c)) =
      (#T * l + ringLinks T : ℝ) / (n * (l + 1)) - (#T / n : ℝ) ^ 2 := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (by have := h.three_le; omega : 0 < n)
  rw [moduleTerm, h.internalLinks_biUnion hl, h.totalDegree_biUnion hl, h.linkCount_eq hl]
  push_cast
  congr 2
  field_simp

end IsRing

/-- The partition into groups of `t` consecutive modules of a ring: the modules `0, …, t - 1`, the
modules `t, …, 2 t - 1`, and so on. -/
noncomputable def groups {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (c : V → ZMod n) (t : ℕ) :
    Finpartition (univ : Finset V) := labelPartition fun v => (c v).val / t

section Groups

variable {n t q j : ℕ} [NeZero n]

theorem card_group (ht : 0 < t) (hq : n = q * t) (hj : j < q) :
    #({i | i.val / t = j} : Finset (ZMod n)) = t := by
  have h1 : j * t + t ≤ n := by
    have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  have h2 : ({i | i.val / t = j} : Finset (ZMod n)) =
      (Ico (j * t) (j * t + t)).image (Nat.cast : ℕ → ZMod n) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_Ico]
    constructor
    · intro hi
      rw [Nat.div_eq_iff ht] at hi
      exact ⟨i.val, ⟨hi.1, by omega⟩, ZMod.natCast_zmod_val i⟩
    · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
      rw [ZMod.val_cast_of_lt (hk2.trans_le h1), Nat.div_eq_iff ht]
      omega
  rw [h2, card_image_of_injOn, Nat.card_Ico]
  · omega
  · intro a ha b hb hab
    simp only [coe_Ico, Set.mem_Ico] at ha hb
    have := congrArg ZMod.val hab
    rwa [ZMod.val_cast_of_lt (ha.2.trans_le h1), ZMod.val_cast_of_lt (hb.2.trans_le h1)] at this

theorem ringLinks_group (ht : 0 < t) (hq : n = q * t) (hlt : t < n) (hj : j < q) :
    ringLinks ({i | i.val / t = j} : Finset (ZMod n)) = t - 1 := by
  have hcard := card_group (n := n) ht hq hj
  have h1 : j * t + t ≤ n := by
    have := Nat.mul_le_mul_right t (Nat.succ_le_of_lt hj)
    rw [Nat.succ_mul] at this
    omega
  apply le_antisymm
  · have := ringLinks_lt (T := ({i | i.val / t = j} : Finset (ZMod n)))
      (card_pos.1 (by rw [hcard]; exact ht)) fun h => by
        rw [h, card_univ, ZMod.card] at hcard
        omega
    omega
  · have hlast : ((j * t + (t - 1) : ℕ) : ZMod n) ∈
        ({i | i.val / t = j} : Finset (ZMod n)) := by
      rw [mem_filter, ZMod.val_cast_of_lt (by omega), Nat.div_eq_iff ht]
      exact ⟨mem_univ _, by omega⟩
    have h5 := card_erase_of_mem hlast
    rw [hcard] at h5
    rw [← h5, ringLinks]
    refine card_le_card fun i hi => ?_
    simp only [mem_erase, mem_filter, mem_univ, true_and] at hi ⊢
    refine ⟨hi.2, ?_⟩
    have h2 := (Nat.div_eq_iff ht).1 hi.2
    have h3 : i.val ≠ j * t + (t - 1) := fun h => hi.1 (by rw [← h, ZMod.natCast_zmod_val])
    have h4 : (i + 1).val = i.val + 1 := by
      have : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by
        push_cast
        rw [ZMod.natCast_zmod_val]
      rw [this, ZMod.val_cast_of_lt (by omega)]
    rw [h4, Nat.div_eq_iff ht]
    omega

end Groups

namespace IsRing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {c : V → ZMod n}
  {l t : ℕ}

/-- The modularity of the partition into groups of `t` consecutive modules:
`1 - t/n - 1/(t (l + 1))`. -/
theorem modularity_groups (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l)
    (ht : 0 < t) (htn : t ∣ n) (hlt : t < n) :
    modularity G (groups c t) = 1 - t / n - 1 / (t * (l + 1)) := by
  have := h.neZero
  obtain ⟨q, hq⟩ := htn
  rw [mul_comm] at hq
  have hn : 0 < n := by omega
  have hlt' : ∀ i : ZMod n, i.val / t < q := fun i =>
    Nat.div_lt_of_lt_mul (by have := ZMod.val_lt i; rw [mul_comm]; omega)
  have hlab : groups c t = labelPartition fun v => (⟨(c v).val / t, hlt' _⟩ : Fin q) :=
    labelPartition_congr fun u v => by simp
  have hblock : ∀ j : Fin q, block (fun v => (⟨(c v).val / t, hlt' _⟩ : Fin q)) j =
        ({i | i.val / t = (j : ℕ)} : Finset (ZMod n)).biUnion (block c) := by
    intro j
    ext v
    simp [Fin.ext_iff]
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ j : Fin q, moduleTerm G (({i | i.val / t = (j : ℕ)} :
      Finset (ZMod n)).biUnion (block c)) = t / n - 1 / (n * (l + 1)) - (t / n : ℝ) ^ 2 := by
    intro j
    rw [h.moduleTerm_biUnion hl, card_group ht hq j.2, ringLinks_group ht hq hlt j.2]
    push_cast [Nat.cast_sub (Nat.succ_le_of_lt ht)]
    field_simp
    ring
  rw [hlab, modularity_labelPartition]
  simp only [hblock, hterm, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hq' : (n : ℝ) = q * t := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by
    by_contra! H
    nlinarith
  rw [hq']
  field_simp
  ring

end IsRing

namespace IsRing

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {n : ℕ} {c : V → ZMod n}
  {l t : ℕ} [NeZero n]

/-- The term of a union of `τ` modules of the ring that is not the whole network and contains `r`
links between them falls short of `τ/n` times the modularity of the groups of `t` modules by
`(τ - t) (τ t (l + 1) - n) / (n² t (l + 1)) + (τ - 1 - r) / (n (l + 1))`. -/
theorem moduleTerm_biUnion_eq_sub (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l)
    (ht : 0 < t) (T : Finset (ZMod n)) : moduleTerm G (T.biUnion (block c)) =
      #T * ((1 - t / n - 1 / (t * (l + 1))) / n) -
        ((#T - t) * (#T * t * (l + 1) - n) / (n ^ 2 * (t * (l + 1))) +
          (#T - 1 - ringLinks T) / (n * (l + 1))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [h.moduleTerm_biUnion hl]
  field_simp
  ring

/-- The term of the whole network is `0`. -/
theorem moduleTerm_biUnion_univ (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l) :
    moduleTerm G ((univ : Finset (ZMod n)).biUnion (block c)) = 0 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  rw [h.moduleTerm_biUnion hl, ringLinks_univ, card_univ, ZMod.card]
  field_simp
  ring

omit [DecidableEq V] in
theorem modularity_groups_pos (h : IsRing G c) (hl0 : 0 < l) (ht : 0 < t) (htn : 2 * t ≤ n) :
    (0 : ℝ) < 1 - t / n - 1 / (t * (l + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hK : (2 : ℝ) ≤ l + 1 := by exact_mod_cast (by omega : 2 ≤ l + 1)
  have h4 : (t : ℝ) / n ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hn' two_pos]
    exact_mod_cast (by omega : t * 2 ≤ 1 * n)
  rcases (Nat.succ_le_of_lt ht).eq_or_lt with h1 | h1
  · have h3 : (3 : ℝ) ≤ n := by exact_mod_cast h.three_le
    have h5 : (1 : ℝ) / (l + 1) ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hK
    have h6 : (1 : ℝ) / n ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) h3
    rw [← h1]
    norm_num at h5 h6 ⊢
    linarith
  · have h2 : (2 : ℝ) ≤ t := by exact_mod_cast h1
    have h5 : (1 : ℝ) / (t * (l + 1)) ≤ 1 / 4 :=
      one_div_le_one_div_of_le (by norm_num) (by nlinarith)
    linarith

variable (h : IsRing G c) (hl : ∀ i, internalLinks G (block c i) = l) (hl0 : 0 < l) (ht : 0 < t)
  (htn : 2 * t ≤ n)
include h hl hl0 ht htn

theorem moduleTerm_le_groups (h₁ : t * (t - 1) * (l + 1) ≤ n) (h₂ : n ≤ t * (t + 1) * (l + 1))
    {T : Finset (ZMod n)} (hT0 : T.Nonempty) : moduleTerm G (T.biUnion (block c)) ≤
      #T * ((1 - t / n - 1 / (t * (l + 1))) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  by_cases hT : T = univ
  · rw [hT, h.moduleTerm_biUnion_univ hl]
    exact mul_nonneg (Nat.cast_nonneg _) (div_nonneg (h.modularity_groups_pos hl0 ht htn).le hn'.le)
  · have h6 : (0 : ℝ) ≤ ((#T : ℝ) - t) * (#T * t * (l + 1) - n) := by
      rcases lt_trichotomy #T t with h7 | h7 | h7
      · refine mul_nonneg_of_nonpos_of_nonpos ?_ ?_
        · have : (#T : ℝ) ≤ t := by exact_mod_cast h7.le
          linarith
        · have h8 : #T * t * (l + 1) ≤ n := by
            refine le_trans ?_ h₁
            rw [mul_comm t]
            gcongr
            omega
          have : (#T * t * (l + 1) : ℝ) ≤ n := by exact_mod_cast h8
          linarith
      · rw [h7]
        simp
      · refine mul_nonneg ?_ ?_
        · have : (t : ℝ) ≤ #T := by exact_mod_cast h7.le
          linarith
        · have h8 : n ≤ #T * t * (l + 1) := by
            refine h₂.trans ?_
            rw [mul_comm t]
            gcongr
            omega
          have : (n : ℝ) ≤ #T * t * (l + 1) := by exact_mod_cast h8
          linarith
    have h2 : (ringLinks T : ℝ) + 1 ≤ #T := by exact_mod_cast ringLinks_lt hT0 hT
    have h3 : (0 : ℝ) ≤ (#T - 1 - ringLinks T) / (n * (l + 1)) :=
      div_nonneg (by linarith) (by positivity)
    rw [h.moduleTerm_biUnion_eq_sub hl ht]
    have h4 : (0 : ℝ) ≤ (#T - t) * (#T * t * (l + 1) - n) / (n ^ 2 * (t * (l + 1))) := by
      positivity
    linarith

/-- With strict inequalities for `n`, only the groups of `t` modules joined by `t - 1` links attain
the bound of `moduleTerm_le_groups`. -/
theorem moduleTerm_lt_groups (h₁ : t * (t - 1) * (l + 1) < n) (h₂ : n < t * (t + 1) * (l + 1))
    {T : Finset (ZMod n)} (hT0 : T.Nonempty) (hT' : ¬ (#T = t ∧ ringLinks T + 1 = t)) :
    moduleTerm G (T.biUnion (block c)) < #T * ((1 - t / n - 1 / (t * (l + 1))) / n) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  have hT0' : (0 : ℝ) < #T := by exact_mod_cast card_pos.2 hT0
  by_cases hT : T = univ
  · rw [hT, h.moduleTerm_biUnion_univ hl, ← hT]
    exact mul_pos hT0' (div_pos (h.modularity_groups_pos hl0 ht htn) hn')
  · have hr := ringLinks_lt hT0 hT
    have h2 : (ringLinks T : ℝ) + 1 ≤ #T := by exact_mod_cast hr
    rw [h.moduleTerm_biUnion_eq_sub hl ht]
    have hd : (0 : ℝ) < n ^ 2 * (t * (l + 1)) := by positivity
    have hd' : (0 : ℝ) < n * (l + 1) := by positivity
    rcases lt_trichotomy #T t with h7 | h7 | h7
    · have h8 : #T * t * (l + 1) < n := by
        refine lt_of_le_of_lt ?_ h₁
        rw [mul_comm t]
        gcongr
        omega
      have h8' : (#T * t * (l + 1) : ℝ) < n := by exact_mod_cast h8
      have h7' : (#T : ℝ) < t := by exact_mod_cast h7
      have := div_pos (mul_pos_of_neg_of_neg (sub_neg.2 h7') (sub_neg.2 h8')) hd
      have := div_nonneg (by linarith : (0 : ℝ) ≤ #T - 1 - ringLinks T) hd'.le
      linarith
    · have h9 : (ringLinks T : ℝ) + 1 < #T := by
        have : ringLinks T + 1 ≠ #T := fun e => hT' ⟨h7, by omega⟩
        exact_mod_cast lt_of_le_of_ne hr this
      have := div_pos (by linarith : (0 : ℝ) < #T - 1 - ringLinks T) hd'
      rw [h7, sub_self, zero_mul, zero_div] at *
      linarith
    · have h8 : n < #T * t * (l + 1) := by
        refine h₂.trans_le ?_
        rw [mul_comm t]
        gcongr
        omega
      have h8' : (n : ℝ) < #T * t * (l + 1) := by exact_mod_cast h8
      have h7' : (t : ℝ) < #T := by exact_mod_cast h7
      have := div_pos (mul_pos (sub_pos.2 h7') (sub_pos.2 h8')) hd
      have := div_nonneg (by linarith : (0 : ℝ) ≤ #T - 1 - ringLinks T) hd'.le
      linarith

variable {P : Finpartition (univ : Finset V)} (hP : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s)
include hP

/-- A partition whose modules are unions of modules of the ring has a modularity of at most
`1 - t/n - 1/(t (l + 1))`, for every `t ≥ 1` with `t (t - 1) (l + 1) ≤ n ≤ t (t + 1) (l + 1)`. -/
theorem modularity_le_groups (h₁ : t * (t - 1) * (l + 1) ≤ n) (h₂ : n ≤ t * (t + 1) * (l + 1)) :
    modularity G P ≤ 1 - t / n - 1 / (t * (l + 1)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hterm : ∀ s ∈ P.parts, moduleTerm G s ≤
      #(labelsIn c s) * ((1 - t / n - 1 / (t * (l + 1))) / n) := fun s hs => by
    have := h.moduleTerm_le_groups hl hl0 ht htn h₁ h₂ (labelsIn_nonempty hP hs)
    rwa [← eq_biUnion_labelsIn hP hs] at this
  refine (sum_le_sum hterm).trans_eq ?_
  rw [← sum_mul, ← Nat.cast_sum, sum_card_labelsIn h.surjective hP, ZMod.card]
  field_simp

/-- With strict inequalities for `n`, the partitions that attain the bound of
`modularity_le_groups` are those whose modules are groups of `t` modules of the ring joined by
`t - 1` links. -/
theorem card_labelsIn_eq (h₁ : t * (t - 1) * (l + 1) < n) (h₂ : n < t * (t + 1) * (l + 1))
    (hQ : modularity G P = 1 - t / n - 1 / (t * (l + 1))) :
    ∀ s ∈ P.parts, #(labelsIn c s) = t ∧ ringLinks (labelsIn c s) + 1 = t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  by_contra! H
  obtain ⟨s, hs, hs'⟩ := H
  have hterm : ∀ s ∈ P.parts, moduleTerm G s ≤
      #(labelsIn c s) * ((1 - t / n - 1 / (t * (l + 1))) / n) := fun s hs => by
    have := h.moduleTerm_le_groups hl hl0 ht htn h₁.le h₂.le (labelsIn_nonempty hP hs)
    rwa [← eq_biUnion_labelsIn hP hs] at this
  have hlt : moduleTerm G s < #(labelsIn c s) * ((1 - t / n - 1 / (t * (l + 1))) / n) := by
    have := h.moduleTerm_lt_groups hl hl0 ht htn h₁ h₂ (labelsIn_nonempty hP hs)
      fun e => hs' e.1 e.2
    rwa [← eq_biUnion_labelsIn hP hs] at this
  refine (hQ.symm.trans_lt (sum_lt_sum hterm ⟨s, hs, hlt⟩)).ne ?_
  rw [← sum_mul, ← Nat.cast_sum, sum_card_labelsIn h.surjective hP, ZMod.card]
  field_simp

end IsRing

end Fortunato2007
