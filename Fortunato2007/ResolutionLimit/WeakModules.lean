module

public import Fortunato2007.Explicit
public import Fortunato2007.MostModular.Nodes
public import Fortunato2007.ResolutionLimit.Merge
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt

/-! # Modules that are merged whatever their external links are

The paper says that any two interconnected modules are merged when each has at most
`l_R^min = √(L/2)` internal links, the threshold of Eq. (17), which holds for modules with single
links. For modules with any numbers of external links that Eq. (5) allows, this fails:
`twoTriangles` is a network with two modules smaller than `l_R^min`, joined by a link, that are
better kept apart. What holds is that merging two modules, joined by at least one link and each with
at most twice as many external links as internal ones, does not lower the modularity when
`l₁ l₂ ≤ L/8`: for modules of the same size, when `l ≤ √(L/8) = l_R^min / 2`. In the same way, a
connected module `S` with at most `√(L/2)` internal links is at least as good as any partition of it
into such modules. The external links of a module here include those that join it to the other
module. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V}

/-- Merging two interconnected modules with `l_i^out ≤ 2 l_i` does not lower the modularity when
`l₁ l₂ ≤ L/8` (`sec5:interconnected`). Departure from the paper: the paper extends Eq. (17), which is
about modules with single links, to all interconnected modules, where its threshold is wrong
(`twoTriangles_modularity`); the proof bounds their total degrees by `4 l_i` instead. -/
theorem modularity_le_of_weak (h : IsMerge A B M₁ M₂) (hint : 0 < linksBetween G M₁ M₂)
    (h₁ : externalLinks G M₁ ≤ 2 * internalLinks G M₁)
    (h₂ : externalLinks G M₂ ≤ 2 * internalLinks G M₂)
    (hl : (internalLinks G M₁ * internalLinks G M₂ : ℝ) ≤ linkCount G / 8) :
    modularity G A ≤ modularity G B := by
  have hi : (1 : ℝ) ≤ linksBetween G M₁ M₂ := by exact_mod_cast hint
  have hL : (0 : ℝ) < linkCount G := by
    have h1 := linksBetween_mono G (subset_univ M₁) (subset_univ M₂)
    have h2 := two_mul_linkCount G
    exact_mod_cast (by omega : 0 < linkCount G)
  have hd₁ : (totalDegree G M₁ : ℝ) ≤ 4 * internalLinks G M₁ := by
    rw [totalDegree_eq_add]
    exact_mod_cast (by omega : 2 * internalLinks G M₁ + externalLinks G M₁ ≤ 4 * internalLinks G M₁)
  have hd₂ : (totalDegree G M₂ : ℝ) ≤ 4 * internalLinks G M₂ := by
    rw [totalDegree_eq_add]
    exact_mod_cast (by omega : 2 * internalLinks G M₂ + externalLinks G M₂ ≤ 4 * internalLinks G M₂)
  have hd : (totalDegree G M₁ * totalDegree G M₂ : ℝ) ≤ 2 * linkCount G := by
    refine (mul_le_mul hd₁ hd₂ (Nat.cast_nonneg _) (by positivity)).trans ?_
    linarith
  rw [← sub_nonneg, h.modularity_sub, sub_nonneg, div_le_div_iff₀ (by positivity) hL]
  nlinarith [mul_le_mul_of_nonneg_right hd hL.le, mul_le_mul_of_nonneg_right hi (sq_nonneg
    (linkCount G : ℝ))]

/-- Merging two interconnected modules with `l_i^out ≤ 2 l_i` and at most `√(L/8)` internal links
each does not lower the modularity (`sec5:interconnected`). The paper has the threshold `l_R^min =
√(L/2)` of Eq. (17), for which this is false (`twoTriangles_modularity`). -/
theorem modularity_le_of_le_sqrt (h : IsMerge A B M₁ M₂) (hint : 0 < linksBetween G M₁ M₂)
    (h₁ : externalLinks G M₁ ≤ 2 * internalLinks G M₁)
    (h₂ : externalLinks G M₂ ≤ 2 * internalLinks G M₂)
    (hl₁ : (internalLinks G M₁ : ℝ) ≤ √(linkCount G / 8))
    (hl₂ : (internalLinks G M₂ : ℝ) ≤ √(linkCount G / 8)) :
    modularity G A ≤ modularity G B := by
  refine modularity_le_of_weak h hint h₁ h₂ ?_
  refine (mul_le_mul hl₁ hl₂ (Nat.cast_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  exact Real.mul_self_sqrt (by positivity)

/-- The threshold `L/8` is exact for two modules joined by a single link with exactly twice as many
external links as internal ones. -/
theorem modularity_le_iff_of_weak (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
    (h₁ : externalLinks G M₁ = 2 * internalLinks G M₁)
    (h₂ : externalLinks G M₂ = 2 * internalLinks G M₂) : modularity G A ≤ modularity G B ↔
      (internalLinks G M₁ * internalLinks G M₂ : ℝ) ≤ linkCount G / 8 := by
  refine ⟨fun hQ => ?_, modularity_le_of_weak h (by omega) h₁.le h₂.le⟩
  have hL : (0 : ℝ) < linkCount G := by
    have h1 := linksBetween_mono G (subset_univ M₁) (subset_univ M₂)
    have h2 := two_mul_linkCount G
    exact_mod_cast (by omega : 0 < linkCount G)
  rw [← sub_nonneg, h.modularity_sub, sub_nonneg, totalDegree_eq_add, totalDegree_eq_add, h₁, h₂,
    hint, div_le_div_iff₀ (by positivity) hL] at hQ
  push_cast at hQ
  have h3 : (linkCount G : ℝ) * (8 * (internalLinks G M₁ * internalLinks G M₂)) ≤
      linkCount G * linkCount G := by linarith
  have := le_of_mul_le_mul_left h3 hL
  linarith

section TwoTriangles

/-- Two triangles joined by a link, each of them also joined by one link to each of four complete
graphs with four nodes. -/
def twoTriangles : SimpleGraph ((Fin 2 × Fin 3) ⊕ (Fin 4 × Fin 4)) where
  Adj
    | .inl u, .inl v => u.1 = v.1 ∧ u.2 ≠ v.2 ∨ u.1 ≠ v.1 ∧ u.2 = 0 ∧ v.2 = 0
    | .inr u, .inr v => u.1 = v.1 ∧ u.2 ≠ v.2
    | .inl u, .inr v => u.2 = 0 ∧ v.2 = 0
    | .inr u, .inl v => u.2 = 0 ∧ v.2 = 0
  symm := ⟨by
    rintro (u | u) (v | v) <;> simp only <;> intro h
    · exact h.imp (fun h => ⟨h.1.symm, h.2.symm⟩) fun h => ⟨h.1.symm, h.2.2, h.2.1⟩
    · exact h.symm
    · exact h.symm
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by rintro (u | u) <;> simp⟩

instance : DecidableRel twoTriangles.Adj
  | .inl u, .inl v =>
    inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2 ∨ u.1 ≠ v.1 ∧ u.2 = 0 ∧ v.2 = 0))
  | .inr u, .inr v => inferInstanceAs (Decidable (u.1 = v.1 ∧ u.2 ≠ v.2))
  | .inl u, .inr v => inferInstanceAs (Decidable (u.2 = 0 ∧ v.2 = 0))
  | .inr u, .inl v => inferInstanceAs (Decidable (u.2 = 0 ∧ v.2 = 0))

/-- The triangle `i` of `twoTriangles`. -/
def triangle (i : Fin 2) : Finset ((Fin 2 × Fin 3) ⊕ (Fin 4 × Fin 4)) :=
  univ.image fun x => .inl (i, x)

theorem twoTriangles_counts : linkCount twoTriangles = 39 ∧
    (∀ i, internalLinks twoTriangles (triangle i) = 3 ∧
      externalLinks twoTriangles (triangle i) = 5) ∧
        linksBetween twoTriangles (triangle 0) (triangle 1) = 1 := by
  have h1 : #(twoTriangles.interedges univ univ) = 78 := by decide +kernel
  have h2 : ∀ i, #(twoTriangles.interedges (triangle i) (triangle i)) = 6 := by decide +kernel
  have h3 : ∀ i, #(twoTriangles.interedges (triangle i) (triangle i)ᶜ) = 5 := by decide +kernel
  have h4 : #(twoTriangles.interedges (triangle 0) (triangle 1)) = 1 := by decide +kernel
  refine ⟨?_, fun i => ⟨?_, ?_⟩, ?_⟩
  · have := two_mul_linkCount twoTriangles
    rw [linksBetween_eq_card, h1] at this
    omega
  · have := two_mul_internalLinks twoTriangles (triangle i)
    rw [linksBetween_eq_card, h2] at this
    omega
  · rw [externalLinks, linksBetween_eq_card, h3]
  · rw [linksBetween_eq_card, h4]

/-- Two interconnected modules can be better kept apart although each has fewer than
`l_R^min = √(L/2)` internal links, even no more than `√(L/2) - 1`, and although together they have
fewer than `√(2L)`: the two triangles of `twoTriangles`, which satisfy Eq. (5)
(`sec5:interconnected`, `eq19`). -/
theorem twoTriangles_modularity
    {A B : Finpartition (univ : Finset ((Fin 2 × Fin 3) ⊕ (Fin 4 × Fin 4)))}
    (h : IsMerge A B (triangle 0) (triangle 1)) :
    (∀ i, (internalLinks twoTriangles (triangle i) : ℝ) < linkCount twoTriangles / 4 ∧
      externalLinks twoTriangles (triangle i) < 2 * internalLinks twoTriangles (triangle i) ∧
        (internalLinks twoTriangles (triangle i) : ℝ) ≤ √(linkCount twoTriangles / 2) - 1) ∧
      (internalLinks twoTriangles (triangle 0 ∪ triangle 1) : ℝ) < √(2 * linkCount twoTriangles) ∧
        modularity twoTriangles B < modularity twoTriangles A := by
  obtain ⟨hL, hl, hint⟩ := twoTriangles_counts
  refine ⟨fun i => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [(hl i).1, hL]
    norm_num
  · rw [(hl i).1, (hl i).2]
    norm_num
  · rw [(hl i).1, hL, le_sub_iff_add_le, Real.le_sqrt' (by norm_num)]
    norm_num
  · rw [internalLinks_union _ h.disjoint, (hl 0).1, (hl 1).1, hint, hL, Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [← sub_neg, h.modularity_sub, totalDegree_eq_add, totalDegree_eq_add, (hl 0).1, (hl 1).1,
      (hl 0).2, (hl 1).2, hint, hL]
    norm_num

end TwoTriangles

section ManyModules

omit [Fintype V] [DecidableEq V] in
/-- The links of an induced subnetwork are those of the network. -/
theorem linksBetween_induce (S : Finset V) (s t : Finset (S : Set V)) :
    linksBetween (G.induce (S : Set V)) s t =
      linksBetween G (s.map (Function.Embedding.subtype _)) (t.map (Function.Embedding.subtype _))
        := by
  classical
  simp only [linksBetween_eq_sum, sum_map]
  rfl

/-- If a connected module `S` is divided into `k` pieces, at least `k - 1` of its internal links
join different pieces. -/
theorem sum_internalLinks_add_card_le {S : Finset V} (hS : (G.induce (S : Set V)).Connected)
    (F : Finpartition S) :
    ∑ M ∈ F.parts, internalLinks G M + #F.parts ≤ internalLinks G S + 1 := by
  classical
  let f : ↥(S : Set V) → F.parts := fun v => ⟨F.part v, F.part_mem.2 v.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨M, hM⟩
    obtain ⟨v, hv⟩ := F.nonempty_of_mem_parts hM
    exact ⟨⟨v, F.le hM hv⟩, Subtype.ext (F.part_eq_of_mem hM hv)⟩
  have h1 := card_parts_le_interLinks_add_one (P := labelPartition f) hS
  have h2 := sum_internalLinks_add_interLinks (G.induce (S : Set V)) (labelPartition f)
  rw [card_parts_labelPartition f hf, Fintype.card_coe] at h1
  rw [sum_labelPartition f _ (internalLinks_empty _), ← internalLinks_eq_linkCount_induce] at h2
  have h3 : ∀ M : F.parts, internalLinks (G.induce (S : Set V)) (block f M) =
      internalLinks G M := fun M => by
    have h4 := two_mul_internalLinks (G.induce (S : Set V)) (block f M)
    have h5 := two_mul_internalLinks G (M : Finset V)
    have h6 : (block f M).map (Function.Embedding.subtype _) = (M : Finset V) := by
      ext v
      simp only [mem_map, mem_block, Function.Embedding.subtype_apply, f]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [← hw]
        exact F.mem_part w.2
      · intro hv
        exact ⟨⟨v, F.le M.2 hv⟩, Subtype.ext (F.part_eq_of_mem M.2 hv), rfl⟩
    rw [linksBetween_induce, h6] at h4
    omega
  simp only [h3] at h2
  rw [sum_coe_sort F.parts (internalLinks G)] at h2
  omega

/-- A connected module `S` with at most `√(L/2)` internal links is at least as good as any partition
of it into modules `M` with `l_M^out ≤ 2 l_M` (`sec5:arbitraryPartition`): if `A` is obtained from
`B` by splitting `S` in this way, then `Q_A ≤ Q_B`. The paper has the bound `√(2L)` of Eq. (21), for
which this is false (`twoTriangles_modularity`). -/
theorem modularity_le_of_split {S : Finset V} (hSB : S ∈ B.parts) (F : Finpartition S)
    (hA : A.parts = B.parts.erase S ∪ F.parts) (hS : (G.induce (S : Set V)).Connected)
    (hweak : ∀ M ∈ F.parts, externalLinks G M ≤ 2 * internalLinks G M)
    (hl : (internalLinks G S : ℝ) ≤ √(linkCount G / 2)) :
    modularity G A ≤ modularity G B := by
  classical
  have hdisj : Disjoint (B.parts.erase S) F.parts := by
    rw [disjoint_left]
    intro M hM hMF
    obtain ⟨v, hv⟩ := F.nonempty_of_mem_parts hMF
    exact (mem_erase.1 hM).1
      (B.disjoint.elim_finset (mem_of_mem_erase hM) hSB v hv (F.le hMF hv))
  rw [modularity, modularity, hA, sum_union hdisj, ← add_sum_erase _ _ hSB, add_comm]
  gcongr
  have hbi : F.parts.biUnion (fun s => s) = S := F.biUnion_parts
  have hd : ∑ M ∈ F.parts, (totalDegree G M : ℝ) = totalDegree G S := by
    have : totalDegree G S = ∑ M ∈ F.parts, totalDegree G M := by
      simp only [totalDegree_eq]
      rw [← linksBetween_sum_left G F.parts (fun s => s) F.disjoint, hbi]
    rw [this, Nat.cast_sum]
  have hk : (∑ M ∈ F.parts, (internalLinks G M : ℝ)) + #F.parts ≤ internalLinks G S + 1 := by
    exact_mod_cast sum_internalLinks_add_card_le hS F
  have hk1 : (#F.parts : ℝ) = 1 ∨ (2 : ℝ) ≤ #F.parts := by
    obtain ⟨v⟩ := hS.nonempty
    have : 0 < #F.parts := card_pos.2 ⟨_, F.part_mem.2 v.2⟩
    rcases (by omega : #F.parts = 1 ∨ 2 ≤ #F.parts) with h | h
    · exact Or.inl (by exact_mod_cast h)
    · exact Or.inr (by exact_mod_cast h)
  rcases (linkCount G).eq_zero_or_pos with h0 | h0
  · simp [moduleTerm, h0]
  have hL : (0 : ℝ) < linkCount G := by exact_mod_cast h0
  have hle : ∀ M ∈ F.parts, (totalDegree G M : ℝ) ≤ 4 * internalLinks G M := fun M hM => by
    rw [totalDegree_eq_add]
    have := hweak M hM
    exact_mod_cast (by omega : 2 * internalLinks G M + externalLinks G M ≤ 4 * internalLinks G M)
  have hS2 : 2 * (internalLinks G S : ℝ) ^ 2 ≤ linkCount G := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) hl 2
    rw [Real.sq_sqrt (by positivity)] at this
    linarith
  set T : ℝ := ∑ M ∈ F.parts, (internalLinks G M : ℝ) with hT
  have hT0 : 0 ≤ T := sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hC : T ^ 2 ≤ #F.parts * ∑ M ∈ F.parts, (internalLinks G M : ℝ) ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  -- the products of the degrees of different pieces
  have hprod : (totalDegree G S : ℝ) ^ 2 - ∑ M ∈ F.parts, (totalDegree G M : ℝ) ^ 2 ≤
      16 * (T ^ 2 - ∑ M ∈ F.parts, (internalLinks G M : ℝ) ^ 2) := by
    have e1 : (totalDegree G S : ℝ) ^ 2 - ∑ M ∈ F.parts, (totalDegree G M : ℝ) ^ 2 =
        ∑ M ∈ F.parts, (totalDegree G M : ℝ) * ∑ M' ∈ F.parts.erase M, (totalDegree G M' : ℝ) := by
      rw [sq, ← hd, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun M hM => ?_
      rw [← add_sum_erase _ _ hM]
      ring
    have e2 : T ^ 2 - ∑ M ∈ F.parts, (internalLinks G M : ℝ) ^ 2 =
        ∑ M ∈ F.parts, (internalLinks G M : ℝ) *
          ∑ M' ∈ F.parts.erase M, (internalLinks G M' : ℝ) := by
      rw [sq, hT, sum_mul, ← sum_sub_distrib]
      refine sum_congr rfl fun M hM => ?_
      rw [← add_sum_erase _ _ hM]
      ring
    rw [e1, e2, mul_sum]
    refine sum_le_sum fun M hM => ?_
    have h1 : ∑ M' ∈ F.parts.erase M, (totalDegree G M' : ℝ) ≤
        4 * ∑ M' ∈ F.parts.erase M, (internalLinks G M' : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum fun M' hM' => hle M' (mem_of_mem_erase hM')
    refine (mul_le_mul (hle M hM) h1 (sum_nonneg fun _ _ => Nat.cast_nonneg _)
      (by positivity)).trans_eq (by ring)
  have hsum : ∑ M ∈ F.parts, moduleTerm G M = T / linkCount G -
      (∑ M ∈ F.parts, (totalDegree G M : ℝ) ^ 2) / (4 * linkCount G ^ 2) := by
    simp only [moduleTerm, div_pow, sum_sub_distrib, ← sum_div, hT]
    ring
  rw [hsum, moduleTerm, ← sub_nonneg]
  have hgoal : (totalDegree G S : ℝ) ^ 2 - ∑ M ∈ F.parts, (totalDegree G M : ℝ) ^ 2 ≤
      4 * linkCount G * (internalLinks G S - T) := by
    refine hprod.trans ?_
    generalize ∑ M ∈ F.parts, (internalLinks G M : ℝ) ^ 2 = Z at *
    generalize (#F.parts : ℝ) = k at *
    generalize (internalLinks G S : ℝ) = l at *
    generalize (linkCount G : ℝ) = L at *
    have h1 : k - 1 ≤ l - T := by linarith
    have h0 : 0 ≤ k - 1 := by rcases hk1 with h | h <;> linarith
    have h2 : 2 * T ^ 2 ≤ L := by nlinarith
    have h3 : k * (T ^ 2 - Z) ≤ (k - 1) * T ^ 2 := by linarith
    have h4 : 2 * ((k - 1) * T ^ 2) ≤ (k - 1) * L := by
      have := mul_le_mul_of_nonneg_left h2 h0
      linarith
    have h5 : 0 ≤ L * (l - T) := mul_nonneg hL.le (by linarith)
    rcases hk1 with hk1 | hk1
    · subst hk1
      linarith
    · -- `16 k (T² - Z) ≤ 8 (k - 1) L ≤ 4 k L (l - T)`
      have h6 : (k - 1) * L ≤ L * (l - T) := by
        have := mul_le_mul_of_nonneg_left h1 hL.le
        linarith
      have h7 : 2 * (L * (l - T)) ≤ k * (L * (l - T)) := mul_le_mul_of_nonneg_right hk1 h5
      have h8 : k * (16 * (T ^ 2 - Z)) ≤ k * (4 * L * (l - T)) := by linarith
      exact le_of_mul_le_mul_left h8 (by linarith)
  have : (internalLinks G S : ℝ) / linkCount G - (totalDegree G S / (2 * linkCount G)) ^ 2 -
      (T / linkCount G - (∑ M ∈ F.parts, (totalDegree G M : ℝ) ^ 2) / (4 * linkCount G ^ 2)) =
      (4 * linkCount G * (internalLinks G S - T) - ((totalDegree G S : ℝ) ^ 2 -
        ∑ M ∈ F.parts, (totalDegree G M : ℝ) ^ 2)) / (4 * linkCount G ^ 2) := by
    field_simp
    ring
  rw [this]
  exact div_nonneg (by linarith) (by positivity)

end ManyModules

end Fortunato2007
