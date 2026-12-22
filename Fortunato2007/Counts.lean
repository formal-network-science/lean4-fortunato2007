module

public import Fortunato2007.Defs
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! # Counting links

The counts of links that the definitions use, as sums over ordered pairs of nodes:
`linksBetween G s t` is additive in `s` and in `t`, and `2 l_s`, `d_s` and `2 L` are its values at
`(s, s)`, `(s, univ)` and `(univ, univ)`. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

omit [Fintype V] [DecidableEq V] in
open scoped Classical in
theorem linksBetween_eq_sum (s t : Finset V) :
    linksBetween G s t = ∑ u ∈ s, ∑ v ∈ t, if G.Adj u v then 1 else 0 := by
  rw [linksBetween, SimpleGraph.interedges_def, card_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
theorem linksBetween_comm (s t : Finset V) : linksBetween G s t = linksBetween G t s := by
  rw [linksBetween_eq_sum, linksBetween_eq_sum, sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun u _ => by rw [G.adj_comm]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem linksBetween_empty_left (t : Finset V) : linksBetween G ∅ t = 0 := by
  simp [linksBetween_eq_sum]

omit [Fintype V] [DecidableEq V] in
@[simp] theorem linksBetween_empty_right (s : Finset V) : linksBetween G s ∅ = 0 := by
  simp [linksBetween_eq_sum]

omit [Fintype V] in
theorem linksBetween_union_left {s s' : Finset V} (h : Disjoint s s') (t : Finset V) :
    linksBetween G (s ∪ s') t = linksBetween G s t + linksBetween G s' t := by
  simp only [linksBetween_eq_sum, sum_union h]

omit [Fintype V] in
theorem linksBetween_union_right (s : Finset V) {t t' : Finset V} (h : Disjoint t t') :
    linksBetween G s (t ∪ t') = linksBetween G s t + linksBetween G s t' := by
  rw [linksBetween_comm, linksBetween_union_left G h, linksBetween_comm G t, linksBetween_comm G t']

omit [Fintype V] [DecidableEq V] in
theorem linksBetween_mono {s s' t t' : Finset V} (hs : s ⊆ s') (ht : t ⊆ t') :
    linksBetween G s t ≤ linksBetween G s' t' := by
  classical
  exact card_le_card (SimpleGraph.interedges_mono _ hs ht)

omit [Fintype V] in
theorem linksBetween_sum_left {ι : Type*} (S : Finset ι) (f : ι → Finset V)
    (h : (S : Set ι).PairwiseDisjoint f) (t : Finset V) :
    linksBetween G (S.biUnion f) t = ∑ i ∈ S, linksBetween G (f i) t := by
  simp only [linksBetween_eq_sum, sum_biUnion h]

omit [Fintype V] in
theorem linksBetween_sum_right {ι : Type*} (S : Finset ι) (f : ι → Finset V)
    (h : (S : Set ι).PairwiseDisjoint f) (s : Finset V) :
    linksBetween G s (S.biUnion f) = ∑ i ∈ S, linksBetween G s (f i) := by
  rw [linksBetween_comm, linksBetween_sum_left G S f h]
  simp only [linksBetween_comm G s]

/-- The links inside `s`, each counted from both of its ends. -/
theorem two_mul_internalLinks (s : Finset V) : 2 * internalLinks G s = linksBetween G s s := by
  classical
  have hmaps : ∀ p ∈ G.interedges s s, s(p.1, p.2) ∈ ({e ∈ G.edgeFinset | ∀ v ∈ e, v ∈ s}) := by
    intro p hp
    rw [SimpleGraph.mem_interedges_iff] at hp
    simp [hp.1, hp.2.1, hp.2.2]
  rw [linksBetween, internalLinks, card_eq_sum_card_fiberwise hmaps, mul_comm, ← smul_eq_mul,
    ← sum_const]
  refine sum_congr rfl fun e he => ?_
  induction e using Sym2.ind with
  | h a b =>
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq] at he
    obtain ⟨hab, ha, hb⟩ := he
    have : ({p ∈ G.interedges s s | s(p.1, p.2) = s(a, b)} : Finset (V × V)) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, SimpleGraph.mem_interedges_iff, Sym2.eq_iff, mem_insert,
        mem_singleton, Prod.mk.injEq]
      constructor
      · exact fun h => h.2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨ha, hb, hab⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨hb, ha, hab.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [this, card_pair]
    simp [hab.ne]

omit [DecidableEq V] in
theorem totalDegree_eq (s : Finset V) : totalDegree G s = linksBetween G s univ := by
  classical
  rw [totalDegree, linksBetween_eq_sum]
  refine sum_congr rfl fun v _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    card_filter]

theorem internalLinks_univ : internalLinks G univ = linkCount G := by
  classical
  simp [internalLinks, linkCount]

theorem two_mul_linkCount : 2 * linkCount G = linksBetween G univ univ := by
  rw [← internalLinks_univ, two_mul_internalLinks]

theorem totalDegree_univ : totalDegree G univ = 2 * linkCount G := by
  rw [totalDegree_eq, two_mul_linkCount]

@[simp] theorem internalLinks_empty : internalLinks G ∅ = 0 := by
  have := two_mul_internalLinks G ∅
  simpa using this

omit [DecidableEq V] in
@[simp] theorem totalDegree_empty : totalDegree G ∅ = 0 := by simp [totalDegree]

/-- `d_s = 2 l_s + l_s^out`. -/
theorem totalDegree_eq_add (s : Finset V) :
    totalDegree G s = 2 * internalLinks G s + externalLinks G s := by
  rw [totalDegree_eq, two_mul_internalLinks, externalLinks,
    ← linksBetween_union_right G s disjoint_compl_right, union_compl]

theorem totalDegree_union {s t : Finset V} (h : Disjoint s t) :
    totalDegree G (s ∪ t) = totalDegree G s + totalDegree G t := by
  simp only [totalDegree_eq, linksBetween_union_left G h]

theorem internalLinks_union {s t : Finset V} (h : Disjoint s t) :
    internalLinks G (s ∪ t) = internalLinks G s + internalLinks G t + linksBetween G s t := by
  have := two_mul_internalLinks G (s ∪ t)
  rw [linksBetween_union_left G h, linksBetween_union_right G _ h, linksBetween_union_right G _ h,
    ← two_mul_internalLinks, ← two_mul_internalLinks, linksBetween_comm G t s] at this
  omega

omit [DecidableEq V] in
theorem totalDegree_mono {s t : Finset V} (h : s ⊆ t) : totalDegree G s ≤ totalDegree G t := by
  simp only [totalDegree_eq]
  exact linksBetween_mono G h subset_rfl

theorem internalLinks_le_linkCount (s : Finset V) : internalLinks G s ≤ linkCount G := by
  have h1 := two_mul_internalLinks G s
  have h2 := two_mul_linkCount G
  have := linksBetween_mono G (subset_univ s) (subset_univ s)
  omega

theorem totalDegree_le (s : Finset V) : totalDegree G s ≤ 2 * linkCount G := by
  rw [← totalDegree_univ]
  exact totalDegree_mono G (subset_univ s)

theorem two_mul_internalLinks_le_totalDegree (s : Finset V) :
    2 * internalLinks G s ≤ totalDegree G s := by
  rw [totalDegree_eq_add]
  omega

@[simp] theorem moduleTerm_empty : moduleTerm G ∅ = 0 := by simp [moduleTerm]

section Partition

variable (P : Finpartition (univ : Finset V))

theorem Finpartition.biUnion_id : P.parts.biUnion (fun s => s) = univ := P.biUnion_parts

/-- The degrees of the modules of a partition add up to `2 L`. -/
theorem sum_totalDegree : ∑ s ∈ P.parts, totalDegree G s = 2 * linkCount G := by
  simp only [totalDegree_eq]
  rw [← linksBetween_sum_left G P.parts (fun s => s) P.disjoint, Finpartition.biUnion_id,
    two_mul_linkCount]

/-- Each link that is inside no module is external to the two modules of its ends:
`2 L = 2 ∑_s l_s + ∑_s l_s^out`. -/
theorem two_mul_linkCount_eq : 2 * linkCount G =
    2 * ∑ s ∈ P.parts, internalLinks G s + ∑ s ∈ P.parts, externalLinks G s := by
  rw [← sum_totalDegree G P, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun s _ => totalDegree_eq_add G s

theorem sum_internalLinks_le : ∑ s ∈ P.parts, internalLinks G s ≤ linkCount G := by
  have := two_mul_linkCount_eq G P
  omega

end Partition

section Label

variable {ι : Type*} [DecidableEq ι] (c : V → ι)

omit [DecidableEq V] in
@[simp] theorem mem_block {i : ι} {v : V} : v ∈ block c i ↔ c v = i := by simp [block]

omit [DecidableEq V] in
theorem block_disjoint {i j : ι} (h : i ≠ j) : Disjoint (block c i) (block c j) := by
  rw [disjoint_left]
  intro v hi hj
  exact h (((mem_block c).1 hi).symm.trans ((mem_block c).1 hj))

omit [DecidableEq V] in
theorem pairwiseDisjoint_block (S : Set ι) : S.PairwiseDisjoint (block c) :=
  fun _ _ _ _ h => block_disjoint c h

/-- The modules of a labelling are its nonempty blocks. -/
theorem parts_labelPartition : (labelPartition c).parts = univ.image fun v => block c (c v) := by
  classical
  ext s
  simp only [labelPartition, Finpartition.ofSetoid, Finpartition.ofSetSetoid, mem_image, mem_univ,
    true_and]
  refine exists_congr fun v => Eq.congr_left ?_
  ext w
  simp [Setoid.ker_def, eq_comm]

theorem sum_labelPartition [Fintype ι] {M : Type*} [AddCommMonoid M] (f : Finset V → M)
    (hf : f ∅ = 0) : ∑ s ∈ (labelPartition c).parts, f s = ∑ i, f (block c i) := by
  classical
  rw [parts_labelPartition, show (fun v => block c (c v)) = block c ∘ c from rfl, ← image_image,
    sum_image]
  · refine sum_subset (subset_univ _) fun i _ hi => ?_
    have : block c i = ∅ := by
      ext v
      simp only [mem_block, notMem_empty, iff_false]
      rintro rfl
      exact hi (mem_image_of_mem _ (mem_univ _))
    rw [this, hf]
  · intro i hi j _ hij
    obtain ⟨v, -, rfl⟩ := mem_image.1 hi
    have hv : v ∈ block c (c v) := by simp
    rw [show block c (c v) = block c j from hij] at hv
    simpa using hv

theorem modularity_labelPartition [Fintype ι] :
    modularity G (labelPartition c) = ∑ i, moduleTerm G (block c i) :=
  sum_labelPartition c _ (moduleTerm_empty G)

/-- Every partition is that of the labelling of each node by its module. -/
theorem labelPartition_part (P : Finpartition (univ : Finset V)) : labelPartition P.part = P := by
  ext s
  rw [parts_labelPartition, mem_image]
  have key : ∀ v, block P.part (P.part v) = P.part v := fun v => by
    ext w
    rw [mem_block, P.mem_part_iff_part_eq_part (mem_univ w) (mem_univ v)]
  simp only [key, mem_univ, true_and]
  constructor
  · rintro ⟨v, rfl⟩
    exact P.part_mem.2 (mem_univ v)
  · intro hs
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hs
    exact ⟨v, P.part_eq_of_mem hs hv⟩

end Label

/-- The modularity of a network without links is `0`. -/
theorem modularity_of_linkCount_eq_zero {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {P : Finpartition (univ : Finset V)} (hL : linkCount G = 0) : modularity G P = 0 := by
  simp [modularity, moduleTerm, hL]

end Fortunato2007
