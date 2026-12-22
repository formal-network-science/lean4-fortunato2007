module

public import Fortunato2007.Counts

/-! # Partitions given by labels

The counts of links of the modules of a labelling, and the partitions whose modules are unions of
those of a labelling. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  (G : SimpleGraph V) (c : V → ι)

theorem biUnion_block : (univ : Finset ι).biUnion (block c) = univ := by
  ext v
  simp

/-- The total degree of a module of a labelling, from the numbers of links between the modules. -/
theorem totalDegree_block (i : ι) :
    totalDegree G (block c i) = ∑ j, linksBetween G (block c i) (block c j) := by
  rw [totalDegree_eq, ← biUnion_block c, linksBetween_sum_right G _ _ (pairwiseDisjoint_block c _)]

theorem externalLinks_block (i : ι) :
    externalLinks G (block c i) = ∑ j ∈ univ.erase i, linksBetween G (block c i) (block c j) := by
  have h1 := totalDegree_eq_add G (block c i)
  rw [totalDegree_block, two_mul_internalLinks, ← add_sum_erase _ _ (mem_univ i)] at h1
  omega

theorem card_parts_labelPartition (hc : Function.Surjective c) :
    #(labelPartition c).parts = Fintype.card ι := by
  have h : (labelPartition c).parts = univ.image (block c) := by
    rw [parts_labelPartition, show (fun v => block c (c v)) = block c ∘ c from rfl, ← image_image,
      image_univ_of_surjective hc]
  rw [h, card_image_of_injective _ fun i j hij => ?_, card_univ]
  obtain ⟨v, rfl⟩ := hc i
  have hv : v ∈ block c (c v) := by simp
  rw [hij] at hv
  simpa using hv

variable {P : Finpartition (univ : Finset V)} {c}

omit [Fintype ι] in
/-- If every module of a labelling lies in one module of `P`, then two nodes with the same label are
in the same module of `P`. -/
theorem part_eq_of_blocks (h : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) {u v : V} (huv : c u = c v) :
    P.part u = P.part v := by
  obtain ⟨s, hs, hsub⟩ := h (c v)
  rw [P.part_eq_of_mem hs (hsub (by simpa using huv)), P.part_eq_of_mem hs (hsub (by simp))]

theorem card_parts_le_of_blocks (h : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) :
    #P.parts ≤ Fintype.card ι := by
  classical
  choose s hs hsub using h
  rw [← card_univ]
  refine card_le_card_of_surjOn s fun t ht => ?_
  obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts ht
  exact ⟨c v, mem_coe.2 (mem_univ _), P.disjoint.elim_finset (hs _) ht v (hsub _ (by simp)) hv⟩

theorem block_part {P : Finpartition (univ : Finset V)} (v : V) : block P.part (P.part v) =
    P.part v := by
  ext w
  rw [mem_block]
  exact ⟨fun h => h ▸ P.mem_part (mem_univ w),
    fun h => P.part_eq_of_mem (P.part_mem.2 (mem_univ v)) h⟩

omit [Fintype ι] in
theorem labelPartition_part_eq (c : V → ι) (v : V) :
    (labelPartition c).part v = block c (c v) := by
  refine (labelPartition c).part_eq_of_mem ?_ (by simp)
  rw [parts_labelPartition]
  exact mem_image_of_mem _ (mem_univ v)

/-- The labels of the modules of a labelling that are contained in a set of nodes. -/
def labelsIn (c : V → ι) (s : Finset V) : Finset ι := {i | block c i ⊆ s}

/-- A module of a partition whose modules are unions of modules of a labelling is the union of those
that it contains. -/
theorem eq_biUnion_labelsIn (hP : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) {s : Finset V}
    (hs : s ∈ P.parts) : s = (labelsIn c s).biUnion (block c) := by
  ext v
  simp only [mem_biUnion, labelsIn, mem_filter, mem_univ, true_and]
  constructor
  · intro hvs
    obtain ⟨r, hr, hsub⟩ := hP (c v)
    have : r = s := P.disjoint.elim_finset hr hs v (hsub (by simp)) hvs
    exact ⟨c v, this ▸ hsub, by simp⟩
  · rintro ⟨i, hi, hv⟩
    exact hi hv

theorem labelsIn_nonempty (hP : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) {s : Finset V}
    (hs : s ∈ P.parts) : (labelsIn c s).Nonempty := by
  by_contra! H
  have := eq_biUnion_labelsIn hP hs
  rw [H, biUnion_empty] at this
  exact P.ne_bot hs this

/-- The labels are divided among the modules of the partition. -/
theorem sum_labelsIn {M : Type*} [AddCommMonoid M] (hc : Function.Surjective c)
    (hP : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) (w : ι → M) :
    ∑ s ∈ P.parts, ∑ i ∈ labelsIn c s, w i = ∑ i, w i := by
  choose g hg hgsub using hP
  rw [← sum_fiberwise_of_maps_to (g := g) (t := P.parts) fun i _ => hg i]
  refine sum_congr rfl fun s hs => sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [labelsIn, mem_filter, mem_univ, true_and]
  constructor
  · intro hi
    obtain ⟨v, rfl⟩ := hc i
    exact P.disjoint.elim_finset (hg _) hs v (hgsub _ (by simp)) (hi (by simp))
  · rintro rfl
    exact hgsub i

theorem sum_card_labelsIn (hc : Function.Surjective c)
    (hP : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) :
    ∑ s ∈ P.parts, #(labelsIn c s) = Fintype.card ι := by
  simp only [card_eq_sum_ones, sum_labelsIn hc hP, Fintype.card]

omit [Fintype ι] in
/-- The degree of a union of modules of a labelling. -/
theorem totalDegree_biUnion_block (T : Finset ι) :
    totalDegree G (T.biUnion (block c)) = ∑ i ∈ T, totalDegree G (block c i) := by
  simp only [totalDegree_eq]
  rw [linksBetween_sum_left G _ _ (pairwiseDisjoint_block c _)]

omit [Fintype ι] in
/-- The number of links inside a union of modules of a labelling. -/
theorem two_mul_internalLinks_biUnion_block (T : Finset ι) :
    2 * internalLinks G (T.biUnion (block c)) =
      ∑ i ∈ T, ∑ j ∈ T, linksBetween G (block c i) (block c j) := by
  rw [two_mul_internalLinks, linksBetween_sum_left G _ _ (pairwiseDisjoint_block c _)]
  exact sum_congr rfl fun i _ => linksBetween_sum_right G _ _ (pairwiseDisjoint_block c _) _

/-- If weights of the labels bound the term of every union of modules of the labelling, then their
sum bounds the modularity of every partition whose modules are such unions. -/
theorem modularity_le_of_weights (hc : Function.Surjective c)
    (hP : ∀ i, ∃ s ∈ P.parts, block c i ⊆ s) (w : ι → ℝ)
    (hw : ∀ T : Finset ι, T.Nonempty → moduleTerm G (T.biUnion (block c)) ≤ ∑ i ∈ T, w i) :
    modularity G P ≤ ∑ i, w i := by
  rw [← sum_labelsIn hc hP w, modularity]
  refine sum_le_sum fun s hs => ?_
  have := hw _ (labelsIn_nonempty hP hs)
  rwa [← eq_biUnion_labelsIn hP hs] at this

end Fortunato2007
