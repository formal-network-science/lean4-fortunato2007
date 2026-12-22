module

public import Fortunato2007.Counts
public import Mathlib.Algebra.BigOperators.Field
public import Fortunato2007.External.NewmanGirvan2004.Modularity
public import Fortunato2007.External.RadicchiEtAl2004.WeakCommunity

/-! # Modularity and the notion of community

The section "Modularity and the Notion of Community" of the paper: Eqs. (1) to (5) and the claims of
its text. The null model of the second term of Eq. (1) is in `Fortunato2007.NullModel`, and the
proof that `1` is the upper limit of the modularity in `Fortunato2007.MostModular.Connected`. -/

@[expose] public section

open Finset External.RadicchiEtAl2004

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

section NewmanGirvan

open External.NewmanGirvan2004

variable {ι : Type*} [DecidableEq ι] (c : V → ι)

omit [DecidableEq V] in
theorem edgeFraction_eq (i j : ι) :
    edgeFraction G c i j = linksBetween G (block c i) (block c j) / (2 * linkCount G) := by
  simp only [edgeFraction, Matrix.of_apply, linksBetween, linkCount, block]

theorem edgeFraction_self (i : ι) :
    edgeFraction G c i i = internalLinks G (block c i) / linkCount G := by
  rw [edgeFraction_eq, ← two_mul_internalLinks]
  push_cast
  exact mul_div_mul_left _ _ two_ne_zero

theorem endFraction_eq [Fintype ι] (i : ι) :
    endFraction G c i = totalDegree G (block c i) / (2 * linkCount G) := by
  have : (univ : Finset ι).biUnion (block c) = univ := by
    ext v
    simp
  rw [endFraction, totalDegree_eq, ← this,
    linksBetween_sum_right G _ _ (pairwiseDisjoint_block c _)]
  simp only [edgeFraction_eq, ← sum_div, Nat.cast_sum]

/-- **Eq. (1)** (`eq:mod`): the modularity of a partition, `Q = ∑_s [l_s / L - (d_s / 2L)²]`, is the
modularity of Newman and Girvan (2004), `∑_i (e_ii - a_i²)`. -/
theorem equation1 [Fintype ι] :
    modularity G (labelPartition c) = External.NewmanGirvan2004.modularity G c := by
  rw [modularity_labelPartition, External.NewmanGirvan2004.modularity]
  exact sum_congr rfl fun i _ => by rw [moduleTerm, edgeFraction_self, endFraction_eq]

end NewmanGirvan

/-- **Eq. (2)** (`eq2`): the subgraph `s` is a module, in a modularity-based framework, when its
term in the modularity is positive: `l_s / L - (d_s / 2L)² > 0`. -/
def IsModule (s : Finset V) : Prop :=
  0 < (internalLinks G s : ℝ) / linkCount G - (totalDegree G s / (2 * linkCount G)) ^ 2

variable {G} in
theorem isModule_iff {s : Finset V} : IsModule G s ↔ 0 < moduleTerm G s := Iff.rfl

/-- The number of nodes does not affect the modularity (`sec3:nodesFree`): two networks with the
same number of links, with partitions whose modules correspond one to one with the same numbers of
internal links and the same total degrees, have the same modularity. -/
theorem modularity_congr {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    (P : Finpartition (univ : Finset V)) (R : Finpartition (univ : Finset W))
    (hL : linkCount G = linkCount H) (f : P.parts ≃ R.parts)
    (hl : ∀ s, internalLinks G s.1 = internalLinks H (f s).1)
    (hd : ∀ s, totalDegree G s.1 = totalDegree H (f s).1) :
    modularity G P = modularity H R := by
  rw [modularity, modularity, ← sum_coe_sort P.parts, ← sum_coe_sort R.parts]
  refine Fintype.sum_equiv f _ _ fun s => ?_
  rw [moduleTerm, moduleTerm, hL, hl, hd]

variable {G} {s : Finset V} {a : ℝ}

/-- With `l_s^out = a l_s`, the total degree is `d_s = 2 l_s + l_s^out = (a + 2) l_s`
(`sec2:degree`). -/
theorem totalDegree_eq_mul (ha : (externalLinks G s : ℝ) = a * internalLinks G s) :
    (totalDegree G s : ℝ) = (a + 2) * internalLinks G s := by
  rw [totalDegree_eq_add]
  push_cast
  rw [ha]
  ring

theorem linkCount_pos_of_internalLinks_pos (hs : 0 < internalLinks G s) : 0 < linkCount G :=
  hs.trans_le (internalLinks_le_linkCount G s)

/-- **Eq. (3)** (`eq2bis`): with `l_s^out = a l_s`, the condition of Eq. (2) is
`l_s / L - [(a + 2) l_s / 2L]² > 0`. -/
theorem equation3 (ha : (externalLinks G s : ℝ) = a * internalLinks G s) :
    IsModule G s ↔ 0 < (internalLinks G s : ℝ) / linkCount G -
      ((a + 2) * internalLinks G s / (2 * linkCount G)) ^ 2 := by
  rw [IsModule, totalDegree_eq_mul ha]

/-- **Eq. (4)** (`eq2ter`): a subgraph with at least one internal link and `l_s^out = a l_s` is a
module if and only if `l_s < 4L / (a + 2)²`. -/
theorem equation4 (hs : 0 < internalLinks G s)
    (ha : (externalLinks G s : ℝ) = a * internalLinks G s) (ha0 : 0 ≤ a) :
    IsModule G s ↔ (internalLinks G s : ℝ) < 4 * linkCount G / (a + 2) ^ 2 := by
  have hL : (0 : ℝ) < linkCount G := by exact_mod_cast linkCount_pos_of_internalLinks_pos hs
  have hl : (0 : ℝ) < internalLinks G s := by exact_mod_cast hs
  have ha2 : 0 < a + 2 := by linarith
  rw [equation3 ha, lt_div_iff₀ (by positivity)]
  have key : (internalLinks G s : ℝ) / linkCount G -
      ((a + 2) * internalLinks G s / (2 * linkCount G)) ^ 2 =
      internalLinks G s / (4 * linkCount G ^ 2) *
        (4 * linkCount G - internalLinks G s * (a + 2) ^ 2) := by
    field_simp
    ring
  rw [key, mul_pos_iff_of_pos_left (by positivity), sub_pos]

/-- `l_s^out = 0` means that the subgraph is a disconnected part of the network: no node of it is
linked to another node of the network (`sec2:disconnected`). -/
theorem externalLinks_eq_zero_iff :
    externalLinks G s = 0 ↔ ∀ u ∈ s, ∀ v ∉ s, ¬ G.Adj u v := by
  classical
  rw [externalLinks, linksBetween, card_eq_zero, eq_empty_iff_forall_notMem]
  simp only [SimpleGraph.mem_interedges_iff, Prod.forall, mem_compl]
  exact ⟨fun h u hu v hv huv => h u v ⟨hu, hv, huv⟩, fun h u v ⟨hu, hv, huv⟩ => h u hu v hv huv⟩

/-- A subgraph has fewer internal links than the network has links if and only if some link has an
end outside it. -/
theorem internalLinks_lt_linkCount_iff :
    internalLinks G s < linkCount G ↔ ∃ u v, G.Adj u v ∧ u ∉ s := by
  classical
  constructor
  · intro h
    by_contra! hall
    refine h.ne ?_
    rw [internalLinks, linkCount, filter_true_of_mem]
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      simp [hall x y he, hall y x he.symm]
  · rintro ⟨u, v, huv, hu⟩
    refine card_lt_card (filter_ssubset.2 ⟨s(u, v), by simpa using huv, ?_⟩)
    simp [hu]

/-- For `a = 0` (`sec2:disconnected`): a disconnected part of the network with at least one link is
a module if and only if `l_s < L`, that is, if and only if some link of the network lies outside it.
The paper says that `l_s < L` "is always true"; it fails when the subgraph holds every link, as the
network itself does. -/
theorem isModule_iff_of_externalLinks_eq_zero (hs : 0 < internalLinks G s)
    (h0 : externalLinks G s = 0) :
    (IsModule G s ↔ internalLinks G s < linkCount G) ∧
      (IsModule G s ↔ ∃ u v, G.Adj u v ∧ u ∉ s) := by
  have h : IsModule G s ↔ internalLinks G s < linkCount G := by
    rw [equation4 (a := 0) hs (by simp [h0]) le_rfl]
    have : (4 * linkCount G / (0 + 2) ^ 2 : ℝ) = linkCount G := by ring
    rw [this, Nat.cast_lt]
  exact ⟨h, h.trans internalLinks_lt_linkCount_iff⟩

/-- For `a > 0`, Eq. (4) sets an upper limit, smaller than `L`, to the number of internal links that
`s` can have as a module (`sec2:upperLimit`). -/
theorem IsModule.lt_upperLimit (h : IsModule G s) (hs : 0 < internalLinks G s)
    (ha : (externalLinks G s : ℝ) = a * internalLinks G s) (ha0 : 0 < a) :
    (internalLinks G s : ℝ) < 4 * linkCount G / (a + 2) ^ 2 ∧
      4 * linkCount G / (a + 2) ^ 2 < (linkCount G : ℝ) := by
  have hL : (0 : ℝ) < linkCount G := by exact_mod_cast linkCount_pos_of_internalLinks_pos hs
  refine ⟨(equation4 hs ha ha0.le).1 h, ?_⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [mul_pos hL ha0, mul_pos hL (mul_pos ha0 ha0)]

/-- For `0 ≤ a < 2` the right-hand side of Eq. (4) is in the interval `[L/4, L]`
(`sec2:interval`). -/
theorem upperLimit_mem_Icc {L : ℝ} (hL : 0 ≤ L) (ha0 : 0 ≤ a) (ha2 : a < 2) :
    4 * L / (a + 2) ^ 2 ∈ Set.Icc (L / 4) L := by
  constructor
  · rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [mul_nonneg hL (sub_nonneg.2 ha2.le), mul_nonneg hL ha0,
      mul_nonneg (mul_nonneg hL ha0) (sub_nonneg.2 ha2.le)]
  · rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_nonneg hL ha0, mul_nonneg hL (mul_nonneg ha0 ha0)]

theorem sum_innerDegree : ∑ i ∈ s, innerDegree G s i = 2 * internalLinks G s := by
  classical
  rw [two_mul_internalLinks, linksBetween_eq_sum]
  exact sum_congr rfl fun i _ => by rw [innerDegree, card_filter]

theorem sum_outerDegree : ∑ i ∈ s, outerDegree G s i = externalLinks G s := by
  classical
  rw [externalLinks, linksBetween_eq_sum]
  exact sum_congr rfl fun i _ => by rw [outerDegree, card_filter]

/-- The weak definition of Radicchi et al. (`sec2:weak`): the internal degree `2 l_s` of the
subgraph is larger than its external degree `l_s^out`. -/
theorem isWeakCommunity_iff :
    IsWeakCommunity G s ↔ externalLinks G s < 2 * internalLinks G s := by
  rw [IsWeakCommunity, sum_innerDegree, sum_outerDegree]

/-- For `a < 2`, a subgraph with at least one internal link has `2 l_s > l_s^out`, and is a
community in the weak sense of Radicchi et al. (`sec2:weak`); and conversely. -/
theorem isWeakCommunity_iff_lt_two (hs : 0 < internalLinks G s)
    (ha : (externalLinks G s : ℝ) = a * internalLinks G s) : IsWeakCommunity G s ↔ a < 2 := by
  have hl : (0 : ℝ) < internalLinks G s := by exact_mod_cast hs
  rw [isWeakCommunity_iff, ← Nat.cast_lt (α := ℝ), ha]
  push_cast
  exact mul_lt_mul_iff_left₀ hl

/-- **Eq. (5)** (`eq2quater`): a subgraph with at least one internal link, with `l_s < L/4` and
`a < 2`, is a community both within the modularity framework and in the weak sense of
Radicchi et al. -/
theorem equation5 (hs : 0 < internalLinks G s)
    (ha : (externalLinks G s : ℝ) = a * internalLinks G s) (ha2 : a < 2)
    (hl : (internalLinks G s : ℝ) < linkCount G / 4) : IsModule G s ∧ IsWeakCommunity G s := by
  have hl0 : (0 : ℝ) < internalLinks G s := by exact_mod_cast hs
  have ha0 : 0 ≤ a := by
    by_contra! h
    have : (0 : ℝ) ≤ externalLinks G s := Nat.cast_nonneg _
    nlinarith
  exact ⟨(equation4 hs ha ha0).2 (hl.trans_le (upperLimit_mem_Icc (Nat.cast_nonneg _) ha0 ha2).1),
    (isWeakCommunity_iff_lt_two hs ha).2 ha2⟩

/-- A partition of a network into actual modules has a positive modularity (`sec2:positive`). -/
theorem modularity_pos [Nonempty V] (P : Finpartition (univ : Finset V))
    (h : ∀ s ∈ P.parts, IsModule G s) : 0 < modularity G P := by
  obtain ⟨t, ht, -⟩ := P.exists_mem (mem_univ (Classical.arbitrary V))
  exact sum_pos h ⟨t, ht⟩

theorem internalLinks_singleton (v : V) : internalLinks G {v} = 0 := by
  have := two_mul_internalLinks G {v}
  rw [linksBetween_eq_sum, sum_singleton, sum_singleton, ite_eq_right (G.loopless.irrefl v)] at this
  omega

/-- A network with at least one link has a partition of negative modularity, the one in which every
node is a module of its own (`sec2:negative`). -/
theorem modularity_bot_neg (hL : 0 < linkCount G) :
    modularity G (⊥ : Finpartition (univ : Finset V)) < 0 := by
  have hterm : ∀ t ∈ (⊥ : Finpartition (univ : Finset V)).parts,
      moduleTerm G t = -(totalDegree G t / (2 * linkCount G) : ℝ) ^ 2 := by
    intro t ht
    obtain ⟨v, -, rfl⟩ := Finpartition.mem_bot_iff.1 ht
    simp [moduleTerm, internalLinks_singleton]
  rw [modularity, sum_congr rfl hterm, sum_neg_distrib, neg_lt_zero]
  refine (sum_nonneg fun t _ => sq_nonneg _).lt_of_ne fun h0 => ?_
  have h := (sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 h0.symm
  have hsum := sum_totalDegree G (⊥ : Finpartition (univ : Finset V))
  rw [sum_eq_zero fun t ht => ?_] at hsum
  · omega
  · have h2 := h t ht
    have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
    rw [sq_eq_zero_iff, div_eq_zero_iff] at h2
    rcases h2 with h2 | h2
    · exact_mod_cast h2
    · linarith

/-- The network itself, considered as a partition with a single module, has modularity zero: `l_1 =
L` and `d_1 = 2L` (`sec2:single`). -/
theorem modularity_single (P : Finpartition (univ : Finset V)) (hP : P.parts = {univ}) :
    modularity G P = 0 := by
  rw [modularity, hP, sum_singleton, moduleTerm, internalLinks_univ, totalDegree_univ]
  rcases Nat.eq_zero_or_pos (linkCount G) with h | h
  · simp [h]
  · have hL : (0 : ℝ) < linkCount G := by exact_mod_cast h
    push_cast
    rw [div_self hL.ne', div_self (by positivity)]
    norm_num

end Fortunato2007
