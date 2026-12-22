module

public import Fortunato2007.Basic.Combinatorics.SimpleGraph.Quotient
public import Fortunato2007.Counts
public import Mathlib.Algebra.BigOperators.Field

/-! # The links between the modules and the modularity

The modularity of a partition into `m` modules is
`Q = 1 - l_inter / L - ∑_s (d_s / 2L)²`, where `l_inter` is the number of intercommunity links, and
`∑_s (d_s / 2L)² = 1/m + ∑_s (d_s / 2L - 1/m)²`: it is largest when there are as few intercommunity
links as possible and the total degrees of the modules are equal. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (P : Finpartition (univ : Finset V))

open scoped Classical in
/-- The number of intercommunity links of a partition: the links that are inside no module. -/
noncomputable def interLinks : ℕ := #{e ∈ G.edgeFinset | ∀ s ∈ P.parts, ¬ ∀ v ∈ e, v ∈ s}

theorem sum_internalLinks_add_interLinks :
    ∑ s ∈ P.parts, internalLinks G s + interLinks G P = linkCount G := by
  classical
  have h : ∑ s ∈ P.parts, internalLinks G s =
      #{e ∈ G.edgeFinset | ∃ s ∈ P.parts, ∀ v ∈ e, v ∈ s} := by
    simp only [internalLinks]
    rw [← card_biUnion]
    · congr 1
      ext e
      simp only [mem_biUnion, mem_filter]
      tauto
    · intro s hs t ht hst
      rw [Function.onFun, disjoint_left]
      intro e he he'
      induction e using Sym2.ind with
      | h a b =>
        simp only [mem_filter, Sym2.mem_iff, forall_eq_or_imp, forall_eq] at he he'
        exact disjoint_left.1 (P.disjoint hs ht hst) he.2.1 he'.2.1
  rw [h, interLinks, linkCount, ← card_filter_add_card_filter_not (s := G.edgeFinset)
    (fun e => ∃ s ∈ P.parts, ∀ v ∈ e, v ∈ s)]
  congr 2
  ext e
  simp

/-- Each intercommunity link is external to the two modules of its ends. -/
theorem two_mul_interLinks : 2 * interLinks G P = ∑ s ∈ P.parts, externalLinks G s := by
  have h1 := sum_internalLinks_add_interLinks G P
  have h2 := two_mul_linkCount_eq G P
  omega

variable {G P}

/-- `∑_s d_s / 2L = 1`. -/
theorem sum_totalDegree_div (hL : 0 < linkCount G) :
    ∑ s ∈ P.parts, (totalDegree G s : ℝ) / (2 * linkCount G) = 1 := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  rw [← sum_div, ← Nat.cast_sum, sum_totalDegree]
  push_cast
  exact div_self (by positivity)

/-- `Q = 1 - l_inter / L - ∑_s (d_s / 2L)²`. -/
theorem modularity_eq (hL : 0 < linkCount G) :
    modularity G P = 1 - interLinks G P / linkCount G -
      ∑ s ∈ P.parts, ((totalDegree G s : ℝ) / (2 * linkCount G)) ^ 2 := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  have h : (∑ s ∈ P.parts, (internalLinks G s : ℝ)) + interLinks G P = linkCount G := by
    exact_mod_cast sum_internalLinks_add_interLinks G P
  simp only [modularity, moduleTerm, sum_sub_distrib]
  rw [← sum_div, eq_sub_of_add_eq h, sub_div, div_self hL'.ne']

theorem card_parts_pos_of_linkCount_pos (hL : 0 < linkCount G) : 0 < #P.parts := by
  rw [card_pos, ← ne_empty_iff_nonempty]
  intro h
  have := sum_totalDegree_div (P := P) hL
  simp [h] at this

/-- `Q = 1 - l_inter / L - 1/m - ∑_s (d_s / 2L - 1/m)²` for a partition into `m` modules. -/
theorem modularity_eq_sub_sum_sq (hL : 0 < linkCount G) :
    modularity G P = 1 - interLinks G P / linkCount G - 1 / #P.parts -
      ∑ s ∈ P.parts, ((totalDegree G s : ℝ) / (2 * linkCount G) - 1 / #P.parts) ^ 2 := by
  have hm : (0 : ℝ) < #P.parts := by exact_mod_cast card_parts_pos_of_linkCount_pos hL
  have h1 := sum_totalDegree_div (P := P) hL
  have h2 : (∑ s ∈ P.parts, ((totalDegree G s : ℝ) / (2 * linkCount G) - 1 / #P.parts) ^ 2 : ℝ) =
      ∑ s ∈ P.parts, ((totalDegree G s : ℝ) / (2 * linkCount G)) ^ 2 - 1 / #P.parts := by
    simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, h1, sum_const,
      nsmul_eq_mul]
    field_simp
    ring
  rw [modularity_eq hL, h2]
  ring

/-- For a partition into `m` modules, the modularity is at most `1 - l_inter / L - 1/m`. -/
theorem modularity_le (hL : 0 < linkCount G) :
    modularity G P ≤ 1 - interLinks G P / linkCount G - 1 / #P.parts := by
  rw [modularity_eq_sub_sum_sq hL]
  linarith [sum_nonneg fun s (_ : s ∈ P.parts) =>
    sq_nonneg ((totalDegree G s : ℝ) / (2 * linkCount G) - 1 / #P.parts)]

/-- The bound `1 - l_inter / L - 1/m` is attained exactly when the modules have the same total
degree. -/
theorem modularity_eq_iff (hL : 0 < linkCount G) :
    modularity G P = 1 - interLinks G P / linkCount G - 1 / #P.parts ↔
      ∀ s ∈ P.parts, (totalDegree G s : ℝ) = 2 * linkCount G / #P.parts := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  have hm : (0 : ℝ) < #P.parts := by exact_mod_cast card_parts_pos_of_linkCount_pos hL
  rw [modularity_eq_sub_sum_sq hL, sub_eq_self,
    sum_eq_zero_iff_of_nonneg fun s _ => sq_nonneg _]
  refine forall₂_congr fun s _ => ?_
  rw [sq_eq_zero_iff, sub_eq_zero, div_eq_div_iff (by positivity) hm.ne', eq_div_iff hm.ne',
    one_mul]

/-- A connected network partitioned into `m` modules has at least `m - 1` intercommunity links
(`sec3:interLinks`). -/
theorem card_parts_le_interLinks_add_one (hG : G.Connected) : #P.parts ≤ interLinks G P + 1 := by
  classical
  let f : V → P.parts := fun v => ⟨P.part v, P.part_mem.2 (mem_univ v)⟩
  have hf : Function.Surjective f := by
    rintro ⟨s, hs⟩
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    exact ⟨v, Subtype.ext (P.part_eq_of_mem hs hv)⟩
  have h := hG.card_le_card_filter_edgeFinset_add_one hf
  rw [Fintype.card_coe] at h
  refine h.trans (Nat.add_le_add_right (card_le_card fun e he => ?_) 1)
  induction e using Sym2.ind with
  | h a b =>
    simp only [mem_filter, Sym2.map_mk, Sym2.mk_isDiag_iff, f, Subtype.mk.injEq, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq, not_and] at he ⊢
    exact ⟨he.1, fun s hs ha hb =>
      he.2 ((P.part_eq_of_mem hs ha).trans (P.part_eq_of_mem hs hb).symm)⟩

end Fortunato2007
