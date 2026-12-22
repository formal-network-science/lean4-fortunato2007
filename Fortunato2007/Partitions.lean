module

public import Fortunato2007.Counts

/-! # Changing a partition

The partition obtained from another one by making a set of nodes a module of its own: with it one
compares a partition with those where two modules are merged or a module is split. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
  (P : Finpartition (univ : Finset V)) (K : Finset V)

/-- The partition obtained from `P` by making `K` a module: its modules are `K` and the nonempty
sets `s \ K`, for the modules `s` of `P`. -/
noncomputable def extract : Finpartition (univ : Finset V) :=
  labelPartition fun v => if v ∈ K then none else some (P.part v)

theorem sum_extract {M : Type*} [AddCommMonoid M] (f : Finset V → M) (hf : f ∅ = 0) :
    ∑ s ∈ (extract P K).parts, f s = f K + ∑ s ∈ P.parts, f (s \ K) := by
  rw [extract, sum_labelPartition _ f hf, Fintype.sum_option]
  congr 1
  · congr 1
    ext v
    simp
  · rw [← sum_subset (subset_univ P.parts)]
    · refine sum_congr rfl fun s hs => congrArg f ?_
      ext v
      by_cases hv : v ∈ K
      · simp [hv]
      · simp only [mem_block, hv, ite_false, Option.some.injEq, mem_sdiff, not_false_eq_true,
          and_true]
        exact ⟨fun h => h ▸ P.mem_part (mem_univ v), fun h => P.part_eq_of_mem hs h⟩
    · intro s _ hs
      convert hf
      ext v
      by_cases hv : v ∈ K
      · simp [hv]
      · simp only [mem_block, hv, ite_false, Option.some.injEq, notMem_empty, iff_false]
        rintro rfl
        exact hs (P.part_mem.2 (mem_univ v))

/-- The modularity of the partition where `K` is a module of its own. -/
theorem modularity_extract : modularity G (extract P K) =
    moduleTerm G K + ∑ s ∈ P.parts, moduleTerm G (s \ K) :=
  sum_extract P K _ (moduleTerm_empty G)

variable {P}

/-- Moving a part `A` of a module `t` of a partition to another module `s`. -/
theorem modularity_extract_move {s t A : Finset V} (hs : s ∈ P.parts) (ht : t ∈ P.parts)
    (hst : s ≠ t) (hA : A ⊆ t) : modularity G (extract P (s ∪ A)) = modularity G P +
      (moduleTerm G (s ∪ A) + moduleTerm G (t \ A) - (moduleTerm G s + moduleTerm G t)) := by
  have hsA : s \ (s ∪ A) = ∅ := sdiff_eq_empty_iff_subset.2 subset_union_left
  have htA : t \ (s ∪ A) = t \ A := by
    ext v
    have : v ∈ t → v ∉ s := fun h => disjoint_left.1 (P.disjoint ht hs hst.symm) h
    simp only [mem_sdiff, mem_union]
    tauto
  have ht' : t ∈ P.parts.erase s := mem_erase.2 ⟨hst.symm, ht⟩
  have h1 : ∑ r ∈ P.parts, moduleTerm G (r \ (s ∪ A)) =
      moduleTerm G (t \ A) + ∑ r ∈ (P.parts.erase s).erase t, moduleTerm G r := by
    rw [← add_sum_erase _ _ hs, ← add_sum_erase _ _ ht', hsA, htA, moduleTerm_empty, zero_add]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    simp only [mem_erase] at hr
    rw [sdiff_eq_self_of_disjoint]
    exact disjoint_union_right.2 ⟨P.disjoint hr.2.2 hs hr.2.1,
      (P.disjoint hr.2.2 ht hr.1).mono_right hA⟩
  have h2 : modularity G P = moduleTerm G s + (moduleTerm G t +
      ∑ r ∈ (P.parts.erase s).erase t, moduleTerm G r) := by
    rw [add_sum_erase _ _ ht', add_sum_erase _ _ hs, modularity]
  rw [modularity_extract, h1, h2]
  ring

/-- Merging two modules of a partition. -/
theorem modularity_extract_union {s t : Finset V} (hs : s ∈ P.parts) (ht : t ∈ P.parts)
    (hst : s ≠ t) : modularity G (extract P (s ∪ t)) =
      modularity G P + (moduleTerm G (s ∪ t) - (moduleTerm G s + moduleTerm G t)) := by
  rw [modularity_extract_move G hs ht hst subset_rfl, sdiff_self, bot_eq_empty, moduleTerm_empty,
    add_zero]

/-- Splitting a module `s` of a partition into `A` and `s \ A`. -/
theorem modularity_extract_subset {s A : Finset V} (hs : s ∈ P.parts) (hA : A ⊆ s) :
    modularity G (extract P A) =
      modularity G P + (moduleTerm G A + moduleTerm G (s \ A) - moduleTerm G s) := by
  have h1 : ∑ r ∈ P.parts, moduleTerm G (r \ A) =
      moduleTerm G (s \ A) + ∑ r ∈ P.parts.erase s, moduleTerm G r := by
    rw [← add_sum_erase _ _ hs]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    rw [mem_erase] at hr
    rw [sdiff_eq_self_of_disjoint]
    exact (P.disjoint hr.2 hs hr.1).mono_right hA
  rw [modularity_extract, h1, modularity, ← add_sum_erase _ _ hs]
  ring

/-- In a partition of maximal modularity, merging two modules does not raise the modularity. -/
theorem IsOptimal.moduleTerm_union_le (hP : IsOptimal G P) {s t : Finset V} (hs : s ∈ P.parts)
    (ht : t ∈ P.parts) (hst : s ≠ t) :
    moduleTerm G (s ∪ t) ≤ moduleTerm G s + moduleTerm G t := by
  have := hP (extract P (s ∪ t))
  rw [modularity_extract_union G hs ht hst] at this
  linarith

/-- In a partition of maximal modularity, moving nodes from a module to another one does not raise
the modularity. -/
theorem IsOptimal.moduleTerm_move_le (hP : IsOptimal G P) {s t A : Finset V} (hs : s ∈ P.parts)
    (ht : t ∈ P.parts) (hst : s ≠ t) (hA : A ⊆ t) :
    moduleTerm G (s ∪ A) + moduleTerm G (t \ A) ≤ moduleTerm G s + moduleTerm G t := by
  have := hP (extract P (s ∪ A))
  rw [modularity_extract_move G hs ht hst hA] at this
  linarith

/-- In a partition of maximal modularity, splitting a module does not raise the modularity. -/
theorem IsOptimal.moduleTerm_le (hP : IsOptimal G P) {s A : Finset V} (hs : s ∈ P.parts)
    (hA : A ⊆ s) : moduleTerm G A + moduleTerm G (s \ A) ≤ moduleTerm G s := by
  have := hP (extract P A)
  rw [modularity_extract_subset G hs hA] at this
  linarith

/-- The effect of a merger on the modularity: `ΔQ = l_int / L - d_s d_t / (2 L²)`, where `l_int` is
the number of links between the two modules. -/
theorem moduleTerm_union {s t : Finset V} (hst : Disjoint s t) :
    moduleTerm G (s ∪ t) - (moduleTerm G s + moduleTerm G t) =
      linksBetween G s t / linkCount G -
        totalDegree G s * totalDegree G t / (2 * linkCount G ^ 2) := by
  rw [moduleTerm, moduleTerm, moduleTerm, internalLinks_union G hst, totalDegree_union G hst]
  push_cast
  rcases (linkCount G).eq_zero_or_pos with h | h
  · simp [h]
  · have : (0 : ℝ) < linkCount G := by exact_mod_cast h
    field_simp
    ring

/-- A partition of maximal modularity exists. -/
theorem exists_isOptimal : ∃ P : Finpartition (univ : Finset V), IsOptimal G P := by
  obtain ⟨P, -, hP⟩ := exists_max_image (univ : Finset (Finpartition (univ : Finset V)))
    (modularity G) ⟨⊥, mem_univ _⟩
  exact ⟨P, fun P' => hP P' (mem_univ _)⟩

end Fortunato2007
