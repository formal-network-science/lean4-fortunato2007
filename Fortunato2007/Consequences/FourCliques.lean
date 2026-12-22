module

public import Fortunato2007.Consequences.RingOfCliques
public import Fortunato2007.ResolutionLimit.Merge
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Matrix.Notation

/-! # Two large cliques and two small ones

The network of Fig. 3B: four cliques, two with `m` nodes and two with `p < m` nodes. The partition
of maximal modularity merges the two small cliques when `m` is large enough with respect to `p`,
that is, when `(p (p - 1) + 2)² ≤ 2 L`; this is the case for `m = 20` and `p = 5`. -/

@[expose] public section

open Finset

namespace Fortunato2007

namespace IsFourCliques

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {m p : ℕ} {c : V → Fin 4}
  {P B : Finpartition (univ : Finset V)}

/-- The number of links between two of the cliques, or twice that inside one of them. -/
theorem linksBetween_eq (h : IsFourCliques G m p c) (i j : Fin 4) :
    linksBetween G (block c i) (block c j) =
      !![m * (m - 1), 1, 0, 0; 1, m * (m - 1), 1, 1; 0, 1, p * (p - 1), 1; 0, 1, 1, p * (p - 1)]
        i j := by
  have hd : ∀ i, linksBetween G (block c i) (block c i) =
      (if i ≤ 1 then m else p) * ((if i ≤ 1 then m else p) - 1) := fun i => by
    have := linksBetween_clique (h.clique i).isClique (A := block c i) subset_rfl
    rwa [(h.clique i).card_eq] at this
  have h0 : linksBetween G (block c 0) (block c 0) = m * (m - 1) := hd 0
  have h1 : linksBetween G (block c 1) (block c 1) = m * (m - 1) := hd 1
  have h2 : linksBetween G (block c 2) (block c 2) = p * (p - 1) := hd 2
  have h3 : linksBetween G (block c 3) (block c 3) = p * (p - 1) := hd 3
  fin_cases i <;> fin_cases j <;>
    first
    | simpa using h0
    | simpa using h1
    | simpa using h2
    | simpa using h3
    | simpa using h.link01
    | simpa using h.link12
    | simpa using h.link13
    | simpa using h.link23
    | simpa using h.noLink02
    | simpa using h.noLink03
    | simpa using (linksBetween_comm G _ _).trans h.link01
    | simpa using (linksBetween_comm G _ _).trans h.link12
    | simpa using (linksBetween_comm G _ _).trans h.link13
    | simpa using (linksBetween_comm G _ _).trans h.link23
    | simpa using (linksBetween_comm G _ _).trans h.noLink02
    | simpa using (linksBetween_comm G _ _).trans h.noLink03

theorem totalDegree_eq (h : IsFourCliques G m p c) (i : Fin 4) : totalDegree G (block c i) =
    ![m * (m - 1) + 1, m * (m - 1) + 3, p * (p - 1) + 2, p * (p - 1) + 2] i := by
  rw [totalDegree_block, Fin.sum_univ_four]
  simp only [h.linksBetween_eq]
  fin_cases i <;> simp <;> ring

/-- `L = m (m - 1) + p (p - 1) + 4` (`sec5:fourCliques`). -/
theorem linkCount_eq (h : IsFourCliques G m p c) :
    linkCount G = m * (m - 1) + p * (p - 1) + 4 := by
  have h1 := sum_totalDegree G (labelPartition c)
  rw [sum_labelPartition c _ (totalDegree_empty G), Fin.sum_univ_four] at h1
  simp only [h.totalDegree_eq] at h1
  simp at h1
  omega

/-- Merging the two small cliques does not lower the modularity exactly when
`(p (p - 1) + 2)² ≤ 2 L`: when `m` is large enough with respect to `p` (`sec5:fourCliques`). -/
theorem merge_iff (h : IsFourCliques G m p c)
    (hB : IsMerge P B (block c 2) (block c 3)) : modularity G P ≤ modularity G B ↔
      (p * (p - 1) + 2) ^ 2 ≤ 2 * (m * (m - 1) + p * (p - 1) + 4) := by
  have hL : (0 : ℝ) < linkCount G := by
    rw [h.linkCount_eq]
    positivity
  rw [← sub_nonneg, hB.modularity_sub, h.link23, h.totalDegree_eq, h.totalDegree_eq, sub_nonneg,
    div_le_div_iff₀ (by positivity) hL, ← h.linkCount_eq]
  simp only [Matrix.cons_val]
  have h1 : (((p * (p - 1) + 2 : ℕ) : ℝ) * ((p * (p - 1) + 2 : ℕ) : ℝ) * linkCount G ≤
      ((1 : ℕ) : ℝ) * (2 * linkCount G ^ 2)) ↔
        (((p * (p - 1) + 2 : ℕ) : ℝ) * ((p * (p - 1) + 2 : ℕ) : ℝ)) * linkCount G ≤
          (2 * linkCount G) * linkCount G := by
    rw [Nat.cast_one]
    constructor <;> intro H <;> linarith
  rw [h1, mul_le_mul_iff_left₀ hL, sq]
  norm_cast

omit [DecidableEq V] in
theorem surjective (h : IsFourCliques G m p c) (hm : 0 < m) (hp : 0 < p) :
    Function.Surjective c := fun i => by
  have h1 : 0 < #(block c i) := by
    rw [(h.clique i).card_eq]
    split_ifs <;> assumption
  obtain ⟨v, hv⟩ := card_pos.1 h1
  exact ⟨v, by simpa using hv⟩

section Optimal

/-- The size of the large cliques when the merger of the small ones is favourable. -/
theorem ten_le (hp : 4 ≤ p) (hmp : (p * (p - 1) + 2) ^ 2 ≤ 2 * (m * (m - 1) + p * (p - 1) + 4)) :
    10 ≤ m := by
  by_contra! hm
  have h1 : m * (m - 1) ≤ 9 * 8 := Nat.mul_le_mul (by omega) (by omega)
  have h2 : 4 * 3 ≤ p * (p - 1) := Nat.mul_le_mul hp (by omega)
  generalize p * (p - 1) = u at *
  nlinarith

/-- A partition of maximal modularity does not split the cliques. -/
theorem exists_superset (h : IsFourCliques G m p c) (hp : 4 ≤ p)
    (hmp : (p * (p - 1) + 2) ^ 2 ≤ 2 * (m * (m - 1) + p * (p - 1) + 4)) (hP : IsOptimal G P)
    (i : Fin 4) : ∃ s ∈ P.parts, block c i ⊆ s := by
  have hm := ten_le hp hmp
  have hLm : (m * (m - 1) + 4 : ℝ) ≤ linkCount G := by
    rw [h.linkCount_eq]
    push_cast [Nat.cast_sub (by omega : 1 ≤ m)]
    have : (0 : ℝ) ≤ p * (p - 1 : ℕ) := by positivity
    linarith
  have hLp : ((p : ℝ) * (p - 1) + 2) ^ 2 ≤ 2 * linkCount G := by
    rw [h.linkCount_eq]
    have : (((p * (p - 1) + 2) ^ 2 : ℕ) : ℝ) ≤ (2 * (m * (m - 1) + p * (p - 1) + 4) : ℕ) := by
      exact_mod_cast hmp
    push_cast [Nat.cast_sub (by omega : 1 ≤ p)] at this ⊢
    exact this
  have hext : ∀ i, externalLinks G (block c i) = ![1, 3, 2, 2] i := fun i => by
    have h1 := totalDegree_eq_add G (block c i)
    rw [two_mul_internalLinks, h.linksBetween_eq, h.totalDegree_eq] at h1
    fin_cases i <;> simp at h1 ⊢ <;> omega
  have hlarge : ∀ e : ℕ, e ≤ 3 → 2 * ((m : ℝ) - 1) ^ 2 * (m - 1 + e) + (e : ℝ) ^ 2 <
      4 * linkCount G * (m - 1 - e) := by
    intro e he
    have he' : (e : ℝ) ≤ 3 := by exact_mod_cast he
    have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast at hLm ⊢
    have h1 : (0 : ℝ) ≤ 303 + 238 * j + 40 * j ^ 2 + 2 * j ^ 3 := by positivity
    have h2 : 4 * ((10 + j) * (10 + j - 1) + 4 : ℝ) * (10 + j - 4) ≤
        4 * linkCount G * (10 + j - 1 - e) := by
      apply mul_le_mul (by linarith) (by linarith) (by linarith) (by positivity)
    have h3 : 2 * ((10 : ℝ) + j - 1) ^ 2 * (10 + j - 1 + e) ≤
        2 * (10 + j - 1) ^ 2 * (10 + j + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h4 : (e : ℝ) ^ 2 ≤ 9 := by nlinarith
    nlinarith
  have hsmall : 2 * ((p : ℝ) - 1) ^ 2 * (p - 1 + (2 : ℕ)) + ((2 : ℕ) : ℝ) ^ 2 <
      4 * linkCount G * (p - 1 - (2 : ℕ)) := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast at hLp ⊢
    have h2 : 2 * ((4 + j) * (4 + j - 1) + 2 : ℝ) ^ 2 * (4 + j - 1 - 2) ≤
        4 * linkCount G * (4 + j - 1 - 2) := by
      refine mul_le_mul_of_nonneg_right (by linarith) (by linarith)
    refine lt_of_lt_of_le ?_ h2
    have h3 : (0 : ℝ) ≤ j ^ 5 + j ^ 4 + j ^ 3 + j ^ 2 + j := by positivity
    have h4 : 2 * ((4 + j) * (4 + j - 1) + 2 : ℝ) ^ 2 * (4 + j - 1 - 2) -
        (2 * (4 + j - 1) ^ 2 * (4 + j - 1 + 2) + 2 ^ 2) =
          298 + 706 * j + 524 * j ^ 2 + 180 * j ^ 3 + 30 * j ^ 4 + 2 * j ^ 5 := by ring
    have h5 : (0 : ℝ) < 298 + 706 * j + 524 * j ^ 2 + 180 * j ^ 3 + 30 * j ^ 4 + 2 * j ^ 5 := by
      positivity
    linarith
  have hcl := h.clique i
  have he := hext i
  fin_cases i
  · exact exists_superset_of_isOptimal G hcl (by simp; omega) he (hlarge 1 (by norm_num)) hP
  · exact exists_superset_of_isOptimal G hcl (by simp; omega) he (hlarge 3 (by norm_num)) hP
  · exact exists_superset_of_isOptimal G hcl (by simp; omega) he hsmall hP
  · exact exists_superset_of_isOptimal G hcl (by simp; omega) he hsmall hP

/-- The partition of the network of Fig. 3B where the two small cliques are merged has maximal
modularity when `p ≥ 4` and `(p (p - 1) + 2)² ≤ 2 L`: when `m` is large enough with respect to `p`
(`sec5:fourCliques`). -/
theorem isOptimal_merged (h : IsFourCliques G m p c) (hp : 4 ≤ p)
    (hmp : (p * (p - 1) + 2) ^ 2 ≤ 2 * (m * (m - 1) + p * (p - 1) + 4)) :
    IsOptimal G (labelPartition fun v => if c v = 3 then 2 else c v) := by
  have hm := ten_le hp hmp
  have hsurj := h.surjective (by omega) (by omega)
  -- twice the numbers of links and the degrees, as real numbers
  set x : ℝ := ((m * (m - 1) : ℕ) : ℝ) with hx
  set y : ℝ := ((p * (p - 1) : ℕ) : ℝ) with hy
  have hx90 : (90 : ℝ) ≤ x := by
    rw [hx]
    exact_mod_cast (Nat.mul_le_mul hm (by omega : 9 ≤ m - 1) : 10 * 9 ≤ m * (m - 1))
  have hy12 : (12 : ℝ) ≤ y := by
    rw [hy]
    exact_mod_cast (Nat.mul_le_mul hp (by omega : 3 ≤ p - 1) : 4 * 3 ≤ p * (p - 1))
  have hxy : (y + 2) ^ 2 ≤ 2 * (x + y + 4) := by
    rw [hx, hy]
    exact_mod_cast hmp
  have hL : (linkCount G : ℝ) = x + y + 4 := by
    rw [h.linkCount_eq]
    push_cast [hx, hy]
    ring
  have hL0 : (0 : ℝ) < x + y + 4 := by linarith
  have hterm : ∀ s, moduleTerm G s = (2 * (x + y + 4) * (2 * internalLinks G s) -
      (totalDegree G s : ℝ) ^ 2) / (4 * (x + y + 4) ^ 2) := fun s => by
    rw [moduleTerm, hL]
    field_simp
    ring
  have hdeg : ∀ T : Finset (Fin 4), (totalDegree G (T.biUnion (block c)) : ℝ) =
      ∑ i ∈ T, ![x + 1, x + 3, y + 2, y + 2] i := fun T => by
    rw [totalDegree_biUnion_block, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [h.totalDegree_eq]
    fin_cases i <;> simp [hx, hy]
  have hint : ∀ T : Finset (Fin 4), (2 * internalLinks G (T.biUnion (block c)) : ℝ) =
      ∑ i ∈ T, ∑ j ∈ T, !![x, 1, 0, 0; 1, x, 1, 1; 0, 1, y, 1; 0, 1, 1, y] i j := fun T => by
    have h1 := two_mul_internalLinks_biUnion_block G (c := c) T
    have h2 : (2 * internalLinks G (T.biUnion (block c)) : ℝ) =
        ((∑ i ∈ T, ∑ j ∈ T, linksBetween G (block c i) (block c j) : ℕ) : ℝ) := by
      rw [← h1]
      push_cast
      rfl
    rw [h2, Nat.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Nat.cast_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [h.linksBetween_eq]
    fin_cases i <;> fin_cases j <;> simp [hx, hy]
  have hite : ∀ (T : Finset (Fin 4)) (f : Fin 4 → ℝ), ∑ i ∈ T, f i =
      (if 0 ∈ T then f 0 else 0) + (if 1 ∈ T then f 1 else 0) + (if 2 ∈ T then f 2 else 0) +
        if 3 ∈ T then f 3 else 0 := fun T f => by
    rw [← Fin.sum_univ_four fun i => if i ∈ T then f i else 0, ← sum_filter, filter_univ_mem]
  -- the weights of the cliques: each of the small ones has half the term of the merged module
  set w : Fin 4 → ℝ := fun i => ![2 * (x + y + 4) * x - (x + 1) ^ 2,
    2 * (x + y + 4) * x - (x + 3) ^ 2, (2 * (x + y + 4) * (2 * y + 2) - (2 * y + 4) ^ 2) / 2,
    (2 * (x + y + 4) * (2 * y + 2) - (2 * y + 4) ^ 2) / 2] i / (4 * (x + y + 4) ^ 2) with hw
  have hvalue : modularity G (labelPartition fun v => if c v = 3 then 2 else c v) = ∑ i, w i := by
    have hb : ∀ T : Finset (Fin 4), ∀ i, (∀ j, (if j = 3 then 2 else j) = i ↔ j ∈ T) →
        block (fun v => if c v = 3 then 2 else c v) i = T.biUnion (block c) := fun T i hT => by
      ext v
      simp [hT]
    rw [modularity_labelPartition, Fin.sum_univ_four, Fin.sum_univ_four,
      hb {0} 0 (by decide), hb {1} 1 (by decide), hb {2, 3} 2 (by decide), hb ∅ 3 (by decide)]
    simp only [hterm, hdeg, hint, hite, hw]
    simp
    ring
  intro P'
  obtain ⟨P, hP⟩ := exists_isOptimal G
  refine (hP P').trans ?_
  rw [hvalue]
  refine modularity_le_of_weights G hsurj (h.exists_superset hp hmp hP) w fun T _ => ?_
  have hd : (0 : ℝ) < 4 * (x + y + 4) ^ 2 := by positivity
  have hxy0 : (0 : ℝ) ≤ (x - 90) * (y - 12) := mul_nonneg (by linarith) (by linarith)
  rw [hterm, hdeg, hint, hw, ← sum_div, div_le_div_iff_of_pos_right hd]
  simp only [hite]
  by_cases h0 : (0 : Fin 4) ∈ T <;> by_cases h1 : (1 : Fin 4) ∈ T <;>
    by_cases h2 : (2 : Fin 4) ∈ T <;> by_cases h3 : (3 : Fin 4) ∈ T <;>
    simp [h0, h1, h2, h3] <;> nlinarith

/-- For `m = 20` and `p = 5`, the partition of maximal modularity merges the two small cliques
(`sec5:fourCliquesExample`). -/
theorem isOptimal_example (h : IsFourCliques G 20 5 c) :
    IsOptimal G (labelPartition fun v => if c v = 3 then 2 else c v) :=
  h.isOptimal_merged (by norm_num) (by norm_num)

end Optimal

end IsFourCliques

end Fortunato2007
