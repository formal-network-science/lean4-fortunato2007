module

public import Fortunato2007.Partitions
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! # Cliques in a partition of maximal modularity

A complete graph with few links to the rest of the network is never split by a partition of maximal
modularity: `exists_superset_of_isOptimal`. This is what makes it possible to determine the
partition of maximal modularity of a network made of cliques. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

section Counts

variable {G} {K : Finset V} {k : ℕ}

omit [Fintype V] in
/-- The links between a set of nodes of a clique and the clique, counted from the set. -/
theorem linksBetween_clique (hK : G.IsClique K) {A : Finset V} (hA : A ⊆ K) :
    linksBetween G A K = #A * (#K - 1) := by
  classical
  rw [linksBetween_eq_sum, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun u hu => ?_
  rw [← card_erase_of_mem (hA hu), card_eq_sum_ones, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext v
  simp only [mem_filter, mem_erase]
  exact ⟨fun h => ⟨h.2.ne', h.1⟩, fun h => ⟨h.2, hK (hA hu) h.2 h.1.symm⟩⟩

theorem two_mul_internalLinks_clique (hK : G.IsClique K) :
    2 * internalLinks G K = #K * (#K - 1) := by
  rw [two_mul_internalLinks, linksBetween_clique hK subset_rfl]

/-- The number of links of a complete graph with `m` nodes, `l = m (m - 1) / 2`. -/
theorem internalLinks_isNClique (hK : G.IsNClique k K) :
    (internalLinks G K : ℝ) = k * (k - 1) / 2 := by
  have h := two_mul_internalLinks_clique hK.isClique
  rw [hK.card_eq] at h
  rcases k with _ | k
  · simp at h
    simp [h]
  · rw [Nat.add_sub_cancel] at h
    have : (2 * internalLinks G K : ℝ) = (k + 1) * k := by exact_mod_cast h
    push_cast
    linarith

end Counts

/-- A partition of maximal modularity does not split a complete graph `K` with `k` nodes and `e`
external links when `2 (k - 1)² (k - 1 + e) + e² < 4 L (k - 1 - e)`: one of its modules contains
`K`. Otherwise, making `K` a module of its own would raise the modularity. -/
theorem exists_superset_of_isOptimal {K : Finset V} {k e : ℕ} (hK : G.IsNClique k K) (hk : 1 ≤ k)
    (he : externalLinks G K = e)
    (h : 2 * ((k : ℝ) - 1) ^ 2 * (k - 1 + e) + (e : ℝ) ^ 2 < 4 * linkCount G * (k - 1 - e))
    {P : Finpartition (univ : Finset V)} (hP : IsOptimal G P) : ∃ s ∈ P.parts, K ⊆ s := by
  by_contra! hsplit
  have hk1 : (0 : ℝ) ≤ k - 1 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have he0 : (0 : ℝ) ≤ e := e.cast_nonneg
  have hL : (0 : ℝ) < linkCount G := by
    by_contra! h0
    have : (linkCount G : ℝ) = 0 := le_antisymm h0 (Nat.cast_nonneg _)
    rw [this, mul_zero, zero_mul] at h
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (add_nonneg hk1 he0), sq_nonneg (e : ℝ)]
  -- `x s` nodes of `K` are in the module `s`, and `y s` external links of `K` start there
  set x : Finset V → ℝ := fun s => #(s ∩ K) with hx
  set y : Finset V → ℝ := fun s => linksBetween G (s ∩ K) Kᶜ with hy
  have hdisj : (P.parts : Set (Finset V)).PairwiseDisjoint fun s => s ∩ K := fun s hs t ht hst =>
    (P.disjoint hs ht hst).mono inter_subset_left inter_subset_left
  have hunion : P.parts.biUnion (fun s => s ∩ K) = K := by
    rw [← biUnion_inter, Finpartition.biUnion_id, univ_inter]
  have sum_x : ∑ s ∈ P.parts, x s = k := by
    have h1 := card_biUnion fun s hs t ht hst => hdisj hs ht hst
    rw [hunion, hK.card_eq] at h1
    rw [h1, Nat.cast_sum]
  have sum_y : ∑ s ∈ P.parts, y s = e := by
    rw [← he, externalLinks, ← hunion, linksBetween_sum_left G _ _ hdisj, hunion]
    push_cast
    rfl
  -- the numbers of links and the degrees of the pieces of `K`
  have hl : ∀ s, (internalLinks G (s ∩ K) : ℝ) = x s * (x s - 1) / 2 := fun s =>
    internalLinks_isNClique ⟨hK.isClique.subset (by exact_mod_cast inter_subset_right), rfl⟩
  have hd : ∀ s, (totalDegree G (s ∩ K) : ℝ) = (k - 1) * x s + y s := fun s => by
    rw [totalDegree_eq, ← union_compl K, linksBetween_union_right G _ disjoint_compl_right,
      linksBetween_clique hK.isClique inter_subset_right, hK.card_eq]
    push_cast [Nat.cast_sub hk]
    ring
  have hlK := internalLinks_isNClique hK
  have hdK : (totalDegree G K : ℝ) = (k - 1) * k + e := by
    have := hd K
    simp only [hx, hy, inter_self, hK.card_eq] at this
    rw [this, ← he, externalLinks]
  -- the effect on each module of taking `K` out
  have hs : ∀ s, moduleTerm G s ≤ moduleTerm G (s \ K) + moduleTerm G (s ∩ K) + y s / linkCount G
      := fun s => by
    have h1 := moduleTerm_union G (disjoint_sdiff_inter s K)
    rw [sdiff_union_inter] at h1
    have h2 : (linksBetween G (s \ K) (s ∩ K) : ℝ) ≤ y s := by
      have : linksBetween G (s ∩ K) (s \ K) ≤ linksBetween G (s ∩ K) Kᶜ :=
        linksBetween_mono G subset_rfl fun v hv => mem_compl.2 (mem_sdiff.1 hv).2
      rw [linksBetween_comm]
      simp only [hy]
      exact_mod_cast this
    have h3 := div_le_div_of_nonneg_right h2 hL.le
    have h4 : (0 : ℝ) ≤ totalDegree G (s \ K) * totalDegree G (s ∩ K) / (2 * linkCount G ^ 2) := by
      positivity
    linarith
  have key := hP (extract P K)
  rw [modularity_extract] at key
  have hsum := sum_le_sum fun s (_ : s ∈ P.parts) => hs s
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_y] at hsum
  have hK' : moduleTerm G K ≤ ∑ s ∈ P.parts, moduleTerm G (s ∩ K) + e / linkCount G := by
    have : modularity G P = ∑ s ∈ P.parts, moduleTerm G s := rfl
    linarith
  -- the sum over the pieces of `K`
  have hpieces : ∑ s ∈ P.parts, moduleTerm G (s ∩ K) =
      (∑ s ∈ P.parts, x s ^ 2 - k) / 2 / linkCount G -
        (∑ s ∈ P.parts, ((k - 1) * x s + y s) ^ 2) / (2 * linkCount G) ^ 2 := by
    simp only [moduleTerm, hl, hd, div_pow, sum_sub_distrib, ← sum_div]
    congr 3
    rw [← sum_x, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [hpieces, moduleTerm, hlK, hdK] at hK'
  -- at least two modules meet `K`
  have hx0 : ∀ s, 0 ≤ x s := fun s => Nat.cast_nonneg _
  have hx1 : ∀ s ∈ P.parts, x s ≠ 0 → k - 1 ≤ x s * (k - x s) := fun s hs hs0 => by
    have h1 : (1 : ℝ) ≤ x s := by
      have : #(s ∩ K) ≠ 0 := by simpa [hx] using hs0
      simp only [hx]
      exact_mod_cast Nat.one_le_iff_ne_zero.2 this
    have h2 : x s ≤ k - 1 := by
      have : #(s ∩ K) < k := by
        rw [← hK.card_eq]
        refine card_lt_card (inter_subset_right.ssubset_of_ne fun h => hsplit s hs ?_)
        exact inter_eq_right.1 h
      have : (#(s ∩ K) : ℝ) + 1 ≤ k := by exact_mod_cast this
      simp only [hx]
      linarith
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
  have hX : 2 * ((k : ℝ) - 1) ≤ k ^ 2 - ∑ s ∈ P.parts, x s ^ 2 := by
    have hKne : K.Nonempty := card_pos.1 (by rw [hK.card_eq]; omega)
    obtain ⟨v, hv⟩ := hKne
    have hvs := P.part_mem.2 (mem_univ v)
    obtain ⟨w, hw, hwv⟩ := not_subset.1 (hsplit _ hvs)
    have hws := P.part_mem.2 (mem_univ w)
    have hne : P.part v ≠ P.part w := fun h => hwv (h ▸ P.mem_part (mem_univ w))
    have hpos : ∀ u ∈ K, x (P.part u) ≠ 0 := fun u hu => by
      simp only [hx, ne_eq, Nat.cast_eq_zero, card_eq_zero]
      exact ne_empty_iff_nonempty.2 ⟨u, mem_inter.2 ⟨P.mem_part (mem_univ u), hu⟩⟩
    have h1 : ∑ s ∈ {P.part v, P.part w}, x s * (k - x s) ≤ ∑ s ∈ P.parts, x s * (k - x s) := by
      refine sum_le_sum_of_subset_of_nonneg ?_ fun s hs _ => ?_
      · intro s hs
        rcases mem_insert.1 hs with rfl | hs
        · exact hvs
        · exact mem_singleton.1 hs ▸ hws
      · by_cases h0 : x s = 0
        · simp [h0]
        · exact hk1.trans (hx1 s hs h0)
    rw [sum_pair hne] at h1
    have h2 := hx1 _ hvs (hpos v hv)
    have h3 := hx1 _ hws (hpos w hw)
    have h4 : ∑ s ∈ P.parts, x s * (k - x s) = k ^ 2 - ∑ s ∈ P.parts, x s ^ 2 := by
      rw [sq (k : ℝ)]
      nth_rw 2 [← sum_x]
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ => by ring
    linarith
  -- the external links start from pieces that are not empty
  have hxy : (e : ℝ) ≤ ∑ s ∈ P.parts, x s * y s := by
    rw [← sum_y]
    refine sum_le_sum fun s _ => ?_
    by_cases h0 : #(s ∩ K) = 0
    · simp [hx, hy, card_eq_zero.1 h0]
    · have h1 : (1 : ℝ) ≤ x s := by
        simp only [hx]
        exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      have h2 : (0 : ℝ) ≤ y s := Nat.cast_nonneg _
      nlinarith
  have hyy : 0 ≤ ∑ s ∈ P.parts, y s ^ 2 := sum_nonneg fun s _ => sq_nonneg _
  have hsq : ∑ s ∈ P.parts, ((k - 1) * x s + y s) ^ 2 = (k - 1) ^ 2 * ∑ s ∈ P.parts, x s ^ 2 +
      2 * (k - 1) * ∑ s ∈ P.parts, x s * y s + ∑ s ∈ P.parts, y s ^ 2 := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun s _ => by ring
  rw [hsq] at hK'
  generalize ∑ s ∈ P.parts, x s ^ 2 = X at *
  generalize ∑ s ∈ P.parts, x s * y s = Y at *
  generalize ∑ s ∈ P.parts, y s ^ 2 = Z at *
  generalize (linkCount G : ℝ) = L at *
  -- compare after multiplication by `4 L²`
  have hK2 : 2 * L * (k * (k - 1)) - ((k - 1) * k + e) ^ 2 ≤
      2 * L * (X - k) - ((k - 1) ^ 2 * X + 2 * (k - 1) * Y + Z) + 4 * L * e := by
    have h4 : 0 < 4 * L ^ 2 := by positivity
    have e1 : (k * (k - 1) / 2 / L - (((k - 1) * k + e) / (2 * L)) ^ 2) * (4 * L ^ 2) =
        2 * L * (k * (k - 1)) - ((k - 1) * k + e) ^ 2 := by
      field_simp
      ring
    have e2 : ((X - k) / 2 / L - ((k - 1) ^ 2 * X + 2 * (k - 1) * Y + Z) / (2 * L) ^ 2 + e / L) *
        (4 * L ^ 2) =
        2 * L * (X - k) - ((k - 1) ^ 2 * X + 2 * (k - 1) * Y + Z) + 4 * L * e := by
      field_simp
      ring
    rw [← e1, ← e2]
    exact mul_le_mul_of_nonneg_right hK' h4.le
  have hYe : 0 ≤ (k - 1) * (Y - e) := mul_nonneg hk1 (by linarith)
  have hke : (0 : ℝ) < k - 1 - e := by
    by_contra! h0
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) - 1)) (add_nonneg hk1 he0), sq_nonneg (e : ℝ)]
  have hLk : ((k : ℝ) - 1) ^ 2 < 2 * L := by
    by_contra! h0
    nlinarith [mul_nonneg (sq_nonneg ((k : ℝ) - 1)) he0, sq_nonneg (e : ℝ)]
  have hfin := mul_nonneg (sub_nonneg.2 hLk.le) (sub_nonneg.2 hX)
  nlinarith

end Fortunato2007
