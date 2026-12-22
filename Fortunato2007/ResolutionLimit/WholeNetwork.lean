module

public import Fortunato2007.Labellings
public import Fortunato2007.Modularity
public import Fortunato2007.ResolutionLimit.Thresholds
public import Mathlib.Data.Fintype.Prod

/-! # Two modules as large as the whole network

The extreme case at the end of the discussion of Eq. (21): a network split in two modules with `L/4`
internal links each and `L/2` links between them has the same modularity, `0`, when the two modules
are merged into the whole network, which has `l_S = L` internal links. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V}

/-- If a network is split in two modules with `L/4` internal links each and `L/2` links between
them, merging the two modules, which gives the whole network, is just as good (`sec5:wholeNetwork`).
-/
theorem modularity_eq_of_halves (h : IsMerge A B M₁ M₂) (hV : M₁ ∪ M₂ = univ)
    (h₁ : 4 * internalLinks G M₁ = linkCount G) (h₂ : 4 * internalLinks G M₂ = linkCount G)
    (hint : 2 * linksBetween G M₁ M₂ = linkCount G) :
    modularity G A = modularity G B ∧ internalLinks G (M₁ ∪ M₂) = linkCount G := by
  refine ⟨?_, by rw [hV, internalLinks_univ]⟩
  rcases (linkCount G).eq_zero_or_pos with h0 | h0
  · rw [modularity_of_linkCount_eq_zero h0, modularity_of_linkCount_eq_zero h0]
  · have h₁' : (internalLinks G M₁ : ℝ) = linkCount G / 4 := by
      rw [eq_div_iff (by norm_num), mul_comm]
      exact_mod_cast h₁
    have hl₁ : 0 < internalLinks G M₁ := by omega
    -- `l_int = L/2 = 2 l₁ = 2 l₂`, and no other node is left: `a₁ = a₂ = 2`, `b₁ = b₂ = 0`
    have hr : LinkRatios G M₁ M₂ 2 2 0 0 := by
      constructor
      · exact_mod_cast (by omega : linksBetween G M₁ M₂ = 2 * internalLinks G M₁)
      · exact_mod_cast (by omega : linksBetween G M₁ M₂ = 2 * internalLinks G M₂)
      · rw [hV, compl_univ, linksBetween_empty_right, Nat.cast_zero, zero_mul]
      · rw [hV, compl_univ, linksBetween_empty_right, Nat.cast_zero, zero_mul]
    exact le_antisymm ((equation16_le_iff h hr hl₁).2 h₁'.le)
      (not_lt.1 fun H => ((equation16_iff h hr hl₁).1 H).ne h₁')

/-- Merging a pair of modules can give a structure with `2 l_R^min = √(2L)` internal links or more
(`sec5:largest`): the merger of the two halves of a network does not lower the modularity and gives
the whole network, with `L ≥ √(2L)` links. -/
theorem sqrt_le_of_halves (h : IsMerge A B M₁ M₂) (hV : M₁ ∪ M₂ = univ)
    (h₁ : 4 * internalLinks G M₁ = linkCount G) (h₂ : 4 * internalLinks G M₂ = linkCount G)
    (hint : 2 * linksBetween G M₁ M₂ = linkCount G) (hL : 0 < linkCount G) :
    modularity G A ≤ modularity G B ∧
      √(2 * linkCount G) ≤ (internalLinks G (M₁ ∪ M₂) : ℝ) := by
  obtain ⟨hQ, hS⟩ := modularity_eq_of_halves h hV h₁ h₂ hint
  refine ⟨hQ.le, ?_⟩
  have h2 : (2 : ℝ) ≤ linkCount G := by exact_mod_cast (by omega : 2 ≤ linkCount G)
  rw [hS, Real.sqrt_le_left (by linarith)]
  nlinarith

/-- Two copies of `k` nodes, where each node is linked to all the nodes of both copies except itself
and its counterpart. -/
def twoFuzzy (k : ℕ) : SimpleGraph (Bool × Fin k) where
  Adj u v := u.2 ≠ v.2
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h rfl⟩

/-- The split of `twoFuzzy k` in its two copies is an example of the extreme case: `L/4` links
inside each module and `L/2` between them (`sec5:wholeNetwork`). -/
theorem twoFuzzy_counts (k : ℕ) (b : Bool) : linkCount (twoFuzzy k) = 2 * (k * (k - 1)) ∧
    4 * internalLinks (twoFuzzy k) (block Prod.fst b) = linkCount (twoFuzzy k) ∧
      2 * linksBetween (twoFuzzy k) (block Prod.fst b) (block Prod.fst !b) =
        linkCount (twoFuzzy k) := by
  classical
  have hsum : ∀ (b : Bool) (f : Bool × Fin k → ℕ), ∑ u ∈ block Prod.fst b, f u = ∑ x, f (b, x) := by
    intro b f
    rw [block, sum_filter, Fintype.sum_prod_type, sum_eq_single b]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  have hlinks : ∀ b b' : Bool, linksBetween (twoFuzzy k) (block Prod.fst b) (block Prod.fst b') =
      k * (k - 1) := by
    intro b b'
    have : ∀ x : Fin k, (∑ y : Fin k, if (twoFuzzy k).Adj (b, x) (b', y) then 1 else 0) = k - 1 :=
      fun x => by
        rw [← card_filter]
        have : ({y | (twoFuzzy k).Adj (b, x) (b', y)} : Finset (Fin k)) = univ.erase x := by
          ext y
          rw [mem_filter, mem_erase, and_comm]
          exact and_congr_left fun _ => ne_comm
        rw [this, card_erase_of_mem (mem_univ x), card_univ, Fintype.card_fin]
    rw [linksBetween_eq_sum]
    simp only [hsum, this, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hin : ∀ b : Bool, 2 * internalLinks (twoFuzzy k) (block Prod.fst b) = k * (k - 1) := by
    intro b
    rw [two_mul_internalLinks, hlinks]
  have hL : linkCount (twoFuzzy k) = 2 * (k * (k - 1)) := by
    have h1 := sum_totalDegree (twoFuzzy k) (labelPartition Prod.fst)
    rw [sum_labelPartition _ _ (totalDegree_empty _)] at h1
    simp only [totalDegree_block, hlinks, sum_const, card_univ, Fintype.card_bool,
      smul_eq_mul] at h1
    omega
  refine ⟨hL, ?_, ?_⟩
  · have := hin b
    omega
  · rw [hlinks, hL]

end Fortunato2007
