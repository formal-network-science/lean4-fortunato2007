module

public import Fortunato2007.Consequences.FourCliques
public import Mathlib.Data.Fintype.Sigma

/-! # An instance of the network of four cliques

For all numbers `m`, `p ≥ 1` of nodes there is a network such as the one of Fig. 3B: each clique has
one node that carries its links to the other cliques. -/

@[expose] public section

open Finset

namespace Fortunato2007

/-- The number of nodes of each of the four cliques of Fig. 3B. -/
abbrev cliqueSize (m p : ℕ) (i : Fin 4) : ℕ := if i ≤ 1 then m else p

/-- The network of Fig. 3B, with the links between cliques at the node `0` of each clique. -/
def fourCliques (m p : ℕ) : SimpleGraph (Σ i : Fin 4, Fin (cliqueSize m p i)) where
  Adj u v := (u.1 = v.1 ∧ (u.2 : ℕ) ≠ v.2) ∨ (u.1 ≠ v.1 ∧ (u.2 : ℕ) = 0 ∧ (v.2 : ℕ) = 0 ∧
    (u.1 = 1 ∨ v.1 = 1 ∨ 2 ≤ u.1 ∧ 2 ≤ v.1))
  symm := ⟨fun u v h => by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl ⟨h1.symm, h2.symm⟩
    · refine Or.inr ⟨h1.symm, h3, h2, ?_⟩
      rcases h4 with h4 | h4 | h4
      · exact Or.inr (Or.inl h4)
      · exact Or.inl h4
      · exact Or.inr (Or.inr h4.symm)⟩
  loopless := ⟨fun u h => by
    rcases h with ⟨-, h⟩ | ⟨h, -⟩
    · exact h rfl
    · exact h rfl⟩

variable {m p : ℕ}

theorem linksBetween_fourCliques (hm : 0 < m) (hp : 0 < p) {i j : Fin 4} (hij : i ≠ j) :
    linksBetween (fourCliques m p) (block Sigma.fst i) (block Sigma.fst j) =
      if i = 1 ∨ j = 1 ∨ 2 ≤ i ∧ 2 ≤ j then 1 else 0 := by
  classical
  have hpos : ∀ i, 0 < cliqueSize m p i := fun i => by
    unfold cliqueSize
    split_ifs <;> assumption
  have hz : ∀ (i : Fin 4) (u : Σ i : Fin 4, Fin (cliqueSize m p i)), u ∈ block Sigma.fst i →
      u ≠ ⟨i, ⟨0, hpos i⟩⟩ → (u.2 : ℕ) ≠ 0 := by
    rintro i ⟨i', x⟩ hu hne hx
    rw [mem_block] at hu
    subst hu
    exact hne (congrArg _ (Fin.ext hx))
  have hadj : ∀ u ∈ block Sigma.fst i, ∀ v ∈ block Sigma.fst j, (fourCliques m p).Adj u v ↔
      (u.2 : ℕ) = 0 ∧ (v.2 : ℕ) = 0 ∧ (i = 1 ∨ j = 1 ∨ 2 ≤ i ∧ 2 ≤ j) := by
    intro u hu v hv
    rw [mem_block] at hu hv
    subst hu hv
    simp [fourCliques, hij]
  rw [linksBetween_eq_sum, sum_eq_single_of_mem ⟨i, ⟨0, hpos i⟩⟩ (by simp),
    sum_eq_single_of_mem ⟨j, ⟨0, hpos j⟩⟩ (by simp)]
  · simp [hadj ⟨i, ⟨0, hpos i⟩⟩ (by simp) ⟨j, ⟨0, hpos j⟩⟩ (by simp)]
  · intro v hv hne
    simp [hadj ⟨i, ⟨0, hpos i⟩⟩ (by simp) v hv, hz j v hv hne]
  · intro u hu hne
    refine sum_eq_zero fun v hv => ?_
    simp [hadj u hu v hv, hz i u hu hne]

/-- Networks such as the one of Fig. 3B exist for all sizes of the cliques. -/
theorem isFourCliques_fourCliques (hm : 0 < m) (hp : 0 < p) :
    IsFourCliques (fourCliques m p) m p Sigma.fst where
  clique i := by
    constructor
    · rintro ⟨i', x⟩ hx ⟨j', y⟩ hy hxy
      simp only [mem_coe, mem_block] at hx hy
      subst hx hy
      exact Or.inl ⟨rfl, fun h => hxy (congrArg _ (Fin.ext h))⟩
    · have : block Sigma.fst i = (univ : Finset (Fin (cliqueSize m p i))).map
          (Function.Embedding.sigmaMk (β := fun i => Fin (cliqueSize m p i)) i) := by
        ext ⟨j, x⟩
        simp only [mem_block, mem_map, mem_univ, true_and, Function.Embedding.sigmaMk_apply]
        constructor
        · rintro rfl
          exact ⟨x, rfl⟩
        · rintro ⟨y, hy⟩
          exact (congrArg Sigma.fst hy).symm
      rw [this, card_map, card_univ, Fintype.card_fin]
  link01 := by rw [linksBetween_fourCliques hm hp (by decide)]; decide
  link12 := by rw [linksBetween_fourCliques hm hp (by decide)]; decide
  link13 := by rw [linksBetween_fourCliques hm hp (by decide)]; decide
  link23 := by rw [linksBetween_fourCliques hm hp (by decide)]; decide
  noLink02 := by rw [linksBetween_fourCliques hm hp (by decide)]; decide
  noLink03 := by rw [linksBetween_fourCliques hm hp (by decide)]; decide

end Fortunato2007
