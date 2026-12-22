module

public import Fortunato2007.Counts
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Fintype.BigOperators
public import NetworkScience.ForMathlib.Combinatorics.Pairing

/-! # The expected fraction of links in a module

The second term of each summand of Eq. (1), `(d_s / 2L)²`, is described in the paper as the expected
fraction of links in the module `s` if links were located at random, under the only constraint that
the degree sequence coincides with that of the network. A link has two ends, so a network with `L`
links has `2L` ends of links, `d_s` of which are in the module `s`.

* If the two ends of each link are drawn independently among the `2L` ends, the expected fraction
  of links with both ends in `s` is `(d_s / 2L)²`. Each node then has its degree as expected degree:
  in the words of the paper's Conclusions, the random graph has "the same expected degree sequence".
* If the `2L` ends are paired uniformly at random, each node keeps its degree, and the expected
  fraction is `d_s (d_s - 1) / (2L (2L - 1))`. It is smaller than `(d_s / 2L)²` by at most
  `1 / (4 (2L - 1))`. -/

@[expose] public section

open Finset Equiv.Perm

namespace Fortunato2007

section Ends

variable {D : Type*} [Fintype D] [DecidableEq D] (S : Finset D)

/-- The average over all the choices of the two ends of `L` links, each end among those of `D`, of
the fraction of links with both ends in `S`. -/
noncomputable def meanFractionIndependent (L : ℕ) : ℝ :=
  (∑ ω : Fin L → D × D, (#{e | (ω e).1 ∈ S ∧ (ω e).2 ∈ S} : ℝ) / L) /
    Fintype.card (Fin L → D × D)

/-- The average over all the pairings of the ends of links in `D` of the fraction of links with both
ends in `S`: a pairing `σ` has `#D / 2` links, and each link with both ends in `S` is counted twice
in the number of ends in `S` whose partner is in `S`. -/
noncomputable def meanFractionPairing : ℝ :=
  open scoped Classical in
  (∑ σ : Equiv.Perm D with IsPairing σ, (#{x ∈ S | σ x ∈ S} : ℝ) / Fintype.card D) /
    #{σ : Equiv.Perm D | IsPairing σ}

theorem card_filter_apply_mem {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a : α) (A : Finset β) :
    #{ω : α → β | ω a ∈ A} * Fintype.card β = #A * Fintype.card (α → β) := by
  have h1 : ({ω : α → β | ω a ∈ A} : Finset (α → β)) =
      Fintype.piFinset (Function.update (fun _ => univ) a A) := by
    ext ω
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · intro h b
      by_cases hb : b = a
      · subst hb
        simpa using h
      · simp [hb]
    · intro h
      simpa using h a
  have h2 : Fintype.card (α → β) = Fintype.card β ^ #((univ : Finset α).erase a) *
      Fintype.card β := by
    rw [Fintype.card_fun, ← pow_succ, card_erase_add_one (mem_univ a), card_univ]
  rw [h1, Fintype.card_piFinset, ← mul_prod_erase _ _ (mem_univ a), h2]
  have h3 : ∏ b ∈ univ.erase a, #(Function.update (fun _ => (univ : Finset β)) a A b) =
      Fintype.card β ^ #((univ : Finset α).erase a) := by
    rw [← prod_const]
    refine prod_congr rfl fun b hb => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hb), card_univ]
  rw [h3, Function.update_self]
  ring

/-- If the ends of the links are drawn independently, the expected fraction of links in the module
is `(d_s / 2L)²`. -/
theorem meanFractionIndependent_eq {L : ℕ} (hL : 0 < L) (hD : Fintype.card D = 2 * L) :
    meanFractionIndependent S L = ((#S : ℝ) / (2 * L)) ^ 2 := by
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hD' : (Fintype.card D : ℝ) = 2 * L := by exact_mod_cast hD
  have hne : Nonempty D := Fintype.card_pos_iff.1 (by omega)
  have hΩ : (0 : ℝ) < Fintype.card (Fin L → D × D) := by exact_mod_cast Fintype.card_pos
  have h1 : ∀ e : Fin L, (#{ω : Fin L → D × D | ω e ∈ S ×ˢ S} : ℝ) =
      (#S / (2 * L)) ^ 2 * Fintype.card (Fin L → D × D) := fun e => by
    have h2 := card_filter_apply_mem e (S ×ˢ S)
    rw [card_product, Fintype.card_prod] at h2
    have h3 : (#{ω : Fin L → D × D | ω e ∈ S ×ˢ S} : ℝ) * (Fintype.card D * Fintype.card D) =
        #S * #S * Fintype.card (Fin L → D × D) := by exact_mod_cast h2
    rw [hD'] at h3
    field_simp
    linarith
  have h2 : ∑ ω : Fin L → D × D, (#{e | (ω e).1 ∈ S ∧ (ω e).2 ∈ S} : ℝ) =
      ∑ e : Fin L, (#{ω : Fin L → D × D | ω e ∈ S ×ˢ S} : ℝ) := by
    have : ∑ ω : Fin L → D × D, #{e | (ω e).1 ∈ S ∧ (ω e).2 ∈ S} =
        ∑ e : Fin L, #{ω : Fin L → D × D | ω e ∈ S ×ˢ S} := by
      simp only [card_filter, mem_product]
      exact sum_comm
    exact_mod_cast this
  rw [meanFractionIndependent, ← sum_div, h2]
  simp only [h1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

section Pairing

open scoped Classical in
/-- All the partners of an end of a link are equally likely in a uniform pairing. -/
theorem card_pairing_apply_eq {x y z : D} (hy : x ≠ y) (hz : x ≠ z) :
    #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} = #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = z} := by
  have key : ∀ {y z : D}, x ≠ y → x ≠ z → ∀ σ : Equiv.Perm D, IsPairing σ ∧ σ x = y →
      IsPairing (Equiv.swap y z * σ * Equiv.swap y z) ∧
        (Equiv.swap y z * σ * Equiv.swap y z) x = z := by
    rintro y z hy hz σ ⟨⟨h1, h2⟩, h3⟩
    refine ⟨⟨?_, fun s hs => ?_⟩, ?_⟩
    · calc Equiv.swap y z * σ * Equiv.swap y z * (Equiv.swap y z * σ * Equiv.swap y z)
          = Equiv.swap y z * σ * (Equiv.swap y z * Equiv.swap y z) * σ * Equiv.swap y z := by
            simp only [mul_assoc]
        _ = 1 := by
            rw [Equiv.swap_mul_self, mul_one, mul_assoc (Equiv.swap y z), h1, mul_one,
              Equiv.swap_mul_self]
    · simp only [Equiv.Perm.mul_apply] at hs
      refine h2 (Equiv.swap y z s) ?_
      rw [← Equiv.swap_apply_self y z (σ (Equiv.swap y z s)), hs]
    · simp [Equiv.swap_apply_of_ne_of_ne hy hz, h3]
  refine card_bij' (fun σ _ => Equiv.swap y z * σ * Equiv.swap y z)
    (fun σ _ => Equiv.swap y z * σ * Equiv.swap y z) ?_ ?_ ?_ ?_
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    exact key hy hz σ hσ
  · intro σ hσ
    simp only [mem_filter, mem_univ, true_and] at hσ ⊢
    rw [Equiv.swap_comm]
    exact key hz hy σ hσ
  all_goals
    intro σ _
    simp [mul_assoc, ← mul_assoc (Equiv.swap y z) (Equiv.swap y z)]

open scoped Classical in
theorem card_pairing_apply_mul {x y : D} (hxy : x ≠ y) :
    #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} * (Fintype.card D - 1) =
      #{σ : Equiv.Perm D | IsPairing σ} := by
  have h1 : #{σ : Equiv.Perm D | IsPairing σ} =
      ∑ z ∈ univ.erase x, #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = z} := by
    rw [card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm D => σ x) (t := univ.erase x)]
    · simp only [filter_filter]
    · intro σ hσ
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
      exact mem_coe.2 (mem_erase.2 ⟨hσ.2 x, mem_univ _⟩)
  rw [h1, sum_congr rfl fun z hz => card_pairing_apply_eq (ne_of_mem_erase hz).symm hxy, sum_const,
    card_erase_of_mem (mem_univ x), card_univ, smul_eq_mul, mul_comm]

/-- If the ends of the links are paired uniformly at random, so that every node keeps its degree,
the expected fraction of links in the module is `d_s (d_s - 1) / (2L (2L - 1))`. -/
theorem meanFractionPairing_eq {L : ℕ} (hL : 0 < L) (hD : Fintype.card D = 2 * L) :
    meanFractionPairing S = (#S : ℝ) * (#S - 1) / (2 * L * (2 * L - 1)) := by
  classical
  have hL' : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hD' : (Fintype.card D : ℝ) = 2 * L := by exact_mod_cast hD
  have hN : (0 : ℝ) < #{σ : Equiv.Perm D | IsPairing σ} := by
    have h1 := card_isPairing (S := D) ⟨L, by omega⟩
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h1
    have h2 : 0 < #{σ : Equiv.Perm D | IsPairing σ} := by
      convert Nat.doubleFactorial_pos (Fintype.card D - 1)
    exact_mod_cast h2
  have h1 : ∀ x y : D, (#{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} : ℝ) =
      if x = y then 0 else #{σ : Equiv.Perm D | IsPairing σ} / (2 * L - 1 : ℝ) := by
    intro x y
    split_ifs with h
    · subst h
      have : #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = x} = 0 := by
        rw [card_eq_zero, filter_eq_empty_iff]
        exact fun σ _ hσ => hσ.1.2 x hσ.2
      exact_mod_cast this
    · have h2 := card_pairing_apply_mul h
      have h3 : (#{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} : ℝ) * (2 * L - 1) =
          #{σ : Equiv.Perm D | IsPairing σ} := by
        rw [← h2, hD, Nat.cast_mul, Nat.cast_sub (by omega)]
        push_cast
        rfl
      rw [eq_div_iff (by linarith), h3]
  have h2 : ∑ σ : Equiv.Perm D with IsPairing σ, (#{x ∈ S | σ x ∈ S} : ℝ) =
      ∑ x ∈ S, ∑ y ∈ S, (#{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} : ℝ) := by
    have h3 : ∀ x, ∑ y ∈ S, #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} =
        ∑ σ : Equiv.Perm D with IsPairing σ, if σ x ∈ S then 1 else 0 := fun x => by
      rw [← card_filter, filter_filter,
        card_eq_sum_card_fiberwise (f := fun σ : Equiv.Perm D => σ x) (t := S)]
      · refine sum_congr rfl fun y hy => ?_
        rw [filter_filter]
        congr 1
        ext σ
        simp only [mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨⟨h.1, h.2 ▸ hy⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      · intro σ hσ
        simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hσ
        exact hσ.2
    have h4 : ∑ σ : Equiv.Perm D with IsPairing σ, #{x ∈ S | σ x ∈ S} =
        ∑ x ∈ S, ∑ y ∈ S, #{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} := by
      rw [sum_congr rfl fun x _ => h3 x]
      simp only [card_filter]
      exact sum_comm
    exact_mod_cast h4
  have h5 : ∑ x ∈ S, ∑ y ∈ S, (#{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} : ℝ) =
      #S * (#S - 1) * (#{σ : Equiv.Perm D | IsPairing σ} / (2 * L - 1 : ℝ)) := by
    have h6 : ∀ x ∈ S, ∑ y ∈ S, (#{σ : Equiv.Perm D | IsPairing σ ∧ σ x = y} : ℝ) =
        (#S - 1) * (#{σ : Equiv.Perm D | IsPairing σ} / (2 * L - 1 : ℝ)) := fun x hx => by
      simp only [h1]
      rw [← add_sum_erase _ _ hx, ite_eq_left rfl, zero_add,
        sum_congr rfl fun y hy => ite_eq_right (ne_of_mem_erase hy).symm, sum_const,
        card_erase_of_mem hx, nsmul_eq_mul, Nat.cast_sub (card_pos.2 ⟨x, hx⟩), Nat.cast_one]
    rw [sum_congr rfl h6, sum_const, nsmul_eq_mul, mul_assoc]
  rw [meanFractionPairing]
  have h7 : ∑ σ : Equiv.Perm D with IsPairing σ, (#{x ∈ S | σ x ∈ S} : ℝ) / Fintype.card D =
      #S * (#S - 1) * (#{σ : Equiv.Perm D | IsPairing σ} / (2 * L - 1 : ℝ)) / (2 * L) := by
    rw [← sum_div, h2, h5, hD']
  have h8 : (0 : ℝ) < 2 * L - 1 := by linarith
  convert congrArg (· / (#{σ : Equiv.Perm D | IsPairing σ} : ℝ)) h7 using 1
  field_simp

end Pairing

end Ends

section Network

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (s : Finset V)

open scoped Classical in
/-- The ends of links that are in the module `s`. An end of a link is a dart of the network: a link
with a choice of one of its two nodes. -/
noncomputable def moduleEnds : Finset G.Dart := {e | e.fst ∈ s}

omit [DecidableEq V] in
open scoped Classical in
theorem card_dart : Fintype.card G.Dart = 2 * linkCount G := G.dart_card_eq_twice_card_edges

/-- `d_s` of the `2L` ends of links are in the module `s`. -/
theorem card_moduleEnds : #(moduleEnds G s) = totalDegree G s := by
  classical
  rw [moduleEnds, totalDegree]
  refine (card_eq_sum_card_fiberwise (f := fun e : G.Dart => e.fst) (t := s)
    fun e he => (mem_filter.1 (mem_coe.1 he)).2).trans ?_
  refine sum_congr rfl fun v hv => ?_
  rw [← G.dart_fst_fiber_card_eq_degree v, filter_filter]
  congr 1
  ext e
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ hv, h⟩⟩

/-- The second term of Eq. (1) is the expected fraction of links in the module `s` when the ends of
the `L` links are drawn at random, independently, among the `2L` ends of links of the network
(`sec2:nullModel`). -/
theorem expectedFraction_independent (hL : 0 < linkCount G) :
    open scoped Classical in
    meanFractionIndependent (moduleEnds G s) (linkCount G) =
      ((totalDegree G s : ℝ) / (2 * linkCount G)) ^ 2 := by
  classical
  convert meanFractionIndependent_eq (moduleEnds G s) hL ?_ using 1
  · rw [card_moduleEnds]
  · convert card_dart G

/-- When the ends of links are paired uniformly at random, so that the degree sequence is that of
the network, the expected fraction of links in the module `s` is `d_s (d_s - 1) / (2L (2L - 1))`
(`sec2:nullModel`). -/
theorem expectedFraction_pairing (hL : 0 < linkCount G) :
    open scoped Classical in
    meanFractionPairing (moduleEnds G s) =
      (totalDegree G s : ℝ) * (totalDegree G s - 1) /
        (2 * linkCount G * (2 * linkCount G - 1)) := by
  classical
  convert meanFractionPairing_eq (moduleEnds G s) hL ?_ using 1
  · rw [card_moduleEnds]
  · convert card_dart G

/-- The two expected fractions differ by at most `1 / (4 (2L - 1))`, and the one of Eq. (1) is the
larger one (`sec2:nullModel`). -/
theorem expectedFraction_sub (hL : 0 < linkCount G) :
    ((totalDegree G s : ℝ) / (2 * linkCount G)) ^ 2 -
        totalDegree G s * (totalDegree G s - 1) / (2 * linkCount G * (2 * linkCount G - 1)) ∈
      Set.Icc (0 : ℝ) (1 / (4 * (2 * linkCount G - 1))) := by
  have hL1 : (1 : ℝ) ≤ linkCount G := by exact_mod_cast hL
  have hd : (totalDegree G s : ℝ) ≤ 2 * linkCount G := by exact_mod_cast totalDegree_le G s
  have hd0 : (0 : ℝ) ≤ totalDegree G s := Nat.cast_nonneg _
  generalize (linkCount G : ℝ) = L at *
  generalize (totalDegree G s : ℝ) = d at *
  have h1 : (0 : ℝ) < 2 * L - 1 := by linarith
  have h2 : (d / (2 * L)) ^ 2 - d * (d - 1) / (2 * L * (2 * L - 1)) =
      d * (2 * L - d) / (4 * L ^ 2 * (2 * L - 1)) := by
    field_simp
    ring
  have h3 : 1 / (4 * (2 * L - 1)) = L ^ 2 / (4 * L ^ 2 * (2 * L - 1)) := by
    field_simp
  rw [h2, Set.mem_Icc, h3]
  constructor
  · exact div_nonneg (mul_nonneg hd0 (by linarith)) (by positivity)
  · gcongr
    nlinarith [sq_nonneg (L - d)]

end Network

end Fortunato2007
