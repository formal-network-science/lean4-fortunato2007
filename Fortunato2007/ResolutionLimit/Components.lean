module

public import Fortunato2007.ResolutionLimit.Merge
public import Mathlib.Analysis.Real.Sqrt

/-! # The resolution limit for a connected component

Eq. (21) of the paper, `l_S < √(2L)`, holds as printed for a module `S` without external links: a
connected component with fewer than `√(2L)` links is inside one module of every partition of maximal
modularity, whatever its structure, and the bound cannot be raised. McDiarmid and Skerman,
*Modularity of Erdős–Rényi random graphs*, Random Structures & Algorithms 57 (2020), 211–243,
Section 1.4, state the result of the paper in this form. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : Finpartition (univ : Finset V)}

omit [Fintype V] [DecidableEq V] in
/-- There are no links between a part of a connected component and nodes outside the component. -/
theorem linksBetween_eq_zero_of_component {S A B : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) (hA : A ⊆ S) (hB : Disjoint B S) :
    linksBetween G A B = 0 := by
  rw [linksBetween_eq_sum]
  exact sum_eq_zero fun u hu => sum_eq_zero fun v hv =>
    ite_eq_right (hS u (hA hu) v (disjoint_left.1 hB hv))

/-- In a partition of maximal modularity, the nodes of a module `s` that are outside a set `S`
without external links have no links, if `s` contains a node of `S` with a link. -/
theorem IsOptimal.totalDegree_sdiff_eq_zero (hP : IsOptimal G P) {S s : Finset V}
    (hS : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v) (hs : s ∈ P.parts) (hd : 0 < totalDegree G (s ∩ S)) :
    totalDegree G (s \ (s ∩ S)) = 0 := by
  by_contra h
  have hd' : (0 : ℝ) < totalDegree G (s ∩ S) := by exact_mod_cast hd
  have h' : (0 : ℝ) < totalDegree G (s \ (s ∩ S)) := by exact_mod_cast Nat.pos_of_ne_zero h
  have hL : (0 : ℝ) < linkCount G := by
    have := totalDegree_le G (s ∩ S)
    exact_mod_cast (by omega : 0 < linkCount G)
  have h1 := hP.moduleTerm_le G hs (inter_subset_left : s ∩ S ⊆ s)
  have h2 := moduleTerm_union G (disjoint_sdiff : Disjoint (s ∩ S) (s \ (s ∩ S)))
  have h3 : Disjoint (s \ (s ∩ S)) S := by
    rw [disjoint_left]
    intro v hv hvS
    rw [mem_sdiff, mem_inter] at hv
    exact hv.2 ⟨hv.1, hvS⟩
  rw [union_sdiff_of_subset inter_subset_left,
    linksBetween_eq_zero_of_component hS inter_subset_right h3, Nat.cast_zero, zero_div,
    zero_sub] at h2
  have : (0 : ℝ) < totalDegree G (s ∩ S) * totalDegree G (s \ (s ∩ S)) / (2 * linkCount G ^ 2) := by
    positivity
  linarith

/-- **Eq. (21)** (`sec5:component`) for a connected component `S`: if `l_S < √(2L)`, then `S` is
inside one module of every partition of maximal modularity, so that modularity optimization does not
resolve any structure inside it. -/
theorem IsOptimal.exists_superset_of_component (hP : IsOptimal G P) {S : Finset V}
    (hS : (G.induce (S : Set V)).Connected) (hout : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hl : (internalLinks G S : ℝ) < √(2 * linkCount G)) : ∃ s ∈ P.parts, S ⊆ s := by
  classical
  obtain ⟨⟨v₀, hv₀⟩⟩ := hS.nonempty
  refine ⟨P.part v₀, P.part_mem.2 (mem_univ _), fun w hw => ?_⟩
  by_contra hwv
  -- two linked nodes `u` and `v` of `S` are in two modules `s` and `t`
  obtain ⟨p⟩ := hS.preconnected ⟨v₀, hv₀⟩ ⟨w, hw⟩
  obtain ⟨d, -, hd₁, hd₂⟩ := p.exists_boundary_dart {x | (x : V) ∈ P.part v₀}
    (P.mem_part (mem_univ v₀)) hwv
  obtain ⟨⟨⟨u, hu⟩, ⟨v, hv⟩⟩, huv⟩ := d
  replace huv : G.Adj u v := huv
  replace hd₁ : u ∈ P.part v₀ := hd₁
  replace hd₂ : v ∉ P.part v₀ := hd₂
  set s := P.part v₀ with hs_def
  set t := P.part v with ht_def
  have hs : s ∈ P.parts := P.part_mem.2 (mem_univ _)
  have ht : t ∈ P.parts := P.part_mem.2 (mem_univ _)
  have hvt : v ∈ t := P.mem_part (mem_univ v)
  have hst : s ≠ t := fun h => hd₂ (h ▸ hvt)
  have hdisj : Disjoint s t := P.disjoint hs ht hst
  have hpos : ∀ {x y : V} {r : Finset V}, G.Adj x y → x ∈ r → x ∈ S →
      0 < totalDegree G (r ∩ S) := by
    intro x y r hxy hxr hxS
    refine lt_of_lt_of_le ?_ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_inter.2 ⟨hxr, hxS⟩))
    exact (G.degree_pos_iff_exists_adj x).2 ⟨y, hxy⟩
  have hds := hP.totalDegree_sdiff_eq_zero hout hs (hpos huv hd₁ hu)
  have hdt := hP.totalDegree_sdiff_eq_zero hout ht (hpos huv.symm hvt hv)
  -- the total degrees of `s` and `t` are those of their parts in `S`
  have hs' : totalDegree G s = totalDegree G (s ∩ S) := by
    conv_lhs => rw [← union_sdiff_of_subset (inter_subset_left : s ∩ S ⊆ s)]
    rw [totalDegree_union G disjoint_sdiff, hds, add_zero]
  have ht' : totalDegree G t = totalDegree G (t ∩ S) := by
    conv_lhs => rw [← union_sdiff_of_subset (inter_subset_left : t ∩ S ⊆ t)]
    rw [totalDegree_union G disjoint_sdiff, hdt, add_zero]
  have hsum : totalDegree G s + totalDegree G t ≤ 2 * internalLinks G S := by
    have h1 : externalLinks G S = 0 :=
      linksBetween_eq_zero_of_component hout subset_rfl disjoint_compl_left
    have h2 := totalDegree_eq_add G S
    rw [hs', ht', ← totalDegree_union G (hdisj.mono inter_subset_left inter_subset_left)]
    have := totalDegree_mono G (union_subset inter_subset_right inter_subset_right :
      s ∩ S ∪ t ∩ S ⊆ S)
    omega
  have hlink : 1 ≤ linksBetween G s t := by
    rw [linksBetween, Nat.one_le_iff_ne_zero, card_ne_zero]
    exact ⟨(u, v), (SimpleGraph.mem_interedges_iff G).2 ⟨hd₁, hvt, huv⟩⟩
  have hL : (0 : ℝ) < linkCount G := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos (by linarith)] at hl
    exact absurd hl (Nat.cast_nonneg _).not_gt
  -- merging `s` and `t` raises the modularity, since `d_s d_t ≤ l_S² < 2L`
  have h1 := hP.moduleTerm_union_le G hs ht hst
  have h2 := moduleTerm_union G hdisj
  have h3 : (totalDegree G s * totalDegree G t : ℝ) < 2 * linkCount G := by
    have h4 : (totalDegree G s + totalDegree G t : ℝ) ≤ 2 * internalLinks G S := by
      exact_mod_cast hsum
    have h5 := (Real.lt_sqrt (Nat.cast_nonneg _)).1 hl
    nlinarith [sq_nonneg (totalDegree G s - totalDegree G t : ℝ),
      (Nat.cast_nonneg (totalDegree G s) : (0 : ℝ) ≤ _),
      (Nat.cast_nonneg (totalDegree G t) : (0 : ℝ) ≤ _)]
  have h6 : (1 : ℝ) ≤ linksBetween G s t := by exact_mod_cast hlink
  have h7 : (totalDegree G s * totalDegree G t : ℝ) / (2 * linkCount G ^ 2) <
      linksBetween G s t / linkCount G := by
    rw [div_lt_div_iff₀ (by positivity) hL]
    nlinarith [mul_lt_mul_of_pos_right h3 hL, mul_le_mul_of_nonneg_right h6 (sq_nonneg _ :
      (0 : ℝ) ≤ (linkCount G : ℝ) ^ 2)]
  linarith

/-- The bound `√(2L)` of Eq. (21) is exact (`sec5:component`): if two modules with the same number
of internal links are joined by one link and have no link to the rest of the network, the merger
does not lower the modularity exactly when the merged module has `l_S ≤ √(2L)` internal links. -/
theorem modularity_le_iff_of_component {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V}
    (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
    (hout₁ : linksBetween G M₁ (M₁ ∪ M₂)ᶜ = 0) (hout₂ : linksBetween G M₂ (M₁ ∪ M₂)ᶜ = 0)
    (hl : internalLinks G M₁ = internalLinks G M₂) :
    modularity G A ≤ modularity G B ↔
      (internalLinks G (M₁ ∪ M₂) : ℝ) ≤ √(2 * linkCount G) := by
  have hL : (0 : ℝ) < linkCount G := by
    have h1 := internalLinks_union G h.disjoint
    have h2 := internalLinks_le_linkCount G (M₁ ∪ M₂)
    exact_mod_cast (by omega : 0 < linkCount G)
  have hd₁ := totalDegree_eq_int_add_out (G := G) h.disjoint
  have hd₂ := totalDegree_eq_int_add_out (G := G) h.disjoint.symm
  rw [linksBetween_comm G M₂ M₁, union_comm M₂] at hd₂
  have hS := internalLinks_union G h.disjoint
  have h1 : totalDegree G M₁ = internalLinks G (M₁ ∪ M₂) := by omega
  have h2 : totalDegree G M₂ = internalLinks G (M₁ ∪ M₂) := by omega
  rw [← sub_nonneg, h.modularity_sub, h1, h2, hint, sub_nonneg, Nat.cast_one,
    div_le_div_iff₀ (by positivity) hL, Real.le_sqrt (Nat.cast_nonneg _) (by positivity)]
  constructor
  · intro H
    have : (internalLinks G (M₁ ∪ M₂) * internalLinks G (M₁ ∪ M₂) : ℝ) ≤ 2 * linkCount G := by
      refine le_of_mul_le_mul_right (H.trans_eq ?_) hL
      ring
    rwa [sq]
  · intro H
    rw [sq] at H
    refine (mul_le_mul_of_nonneg_right H hL.le).trans_eq ?_
    ring

end Fortunato2007
