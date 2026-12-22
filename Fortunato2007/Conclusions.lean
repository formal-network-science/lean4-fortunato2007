module

public import Fortunato2007.Consequences.Merging
public import Fortunato2007.MostModular.Lattice

/-! # Conclusions

The claims of the paper's last section, "Conclusions", and the claim of its second section that the
maximal modularity differs from one network to another. -/

@[expose] public section

open Finset External.RadicchiEtAl2004

namespace Fortunato2007

/-- The maximal modularity differs from one network to another, and depends on the number of links
(`sec2:differs`): it is larger for the one-dimensional lattice with `k'²` links than for the one
with `k²`, for `2 ≤ k < k'`. -/
theorem modularity_lattice_lt {k k' : ℕ} [NeZero (k ^ 2)] [NeZero (k' ^ 2)] (hk : 2 ≤ k)
    (hkk : k < k') {P : Finpartition (univ : Finset (ZMod (k ^ 2)))}
    {P' : Finpartition (univ : Finset (ZMod (k' ^ 2)))} (hP : IsOptimal (lattice (k ^ 2)) P)
    (hP' : IsOptimal (lattice (k' ^ 2)) P') :
    modularity (lattice (k ^ 2)) P < modularity (lattice (k' ^ 2)) P' := by
  have key : ∀ {j : ℕ} [NeZero (j ^ 2)], 2 ≤ j →
      ∀ {R : Finpartition (univ : Finset (ZMod (j ^ 2)))}, IsOptimal (lattice (j ^ 2)) R →
        modularity (lattice (j ^ 2)) R = 1 - 2 / (j : ℝ) := by
    intro j _ hj R hR
    obtain ⟨h₁, h₂⟩ := isOptimal_lattice hj rfl
    rw [le_antisymm (h₁ R) (hR _), h₂, linkCount_lattice (by nlinarith), Nat.cast_pow,
      Real.sqrt_sq (Nat.cast_nonneg j)]
  rw [key hk hP, key (hk.trans hkk.le) hP']
  have h0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h1 : (k : ℝ) < k' := by exact_mod_cast hkk
  have := div_lt_div_of_pos_left (two_pos : (0 : ℝ) < 2) h0 h1
  linarith

/-- The definition of community implied by modularity is not consistent with its optimization
(`sec6:inconsistent`): in a ring of `n > m (m - 1) + 2` cliques with `m ≥ 3` nodes, every clique is
a module in the sense of Eq. (2), and a community in the weak sense, but the partition into the
cliques does not have maximal modularity. -/
theorem IsRingOfCliques.not_isOptimal {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {n m : ℕ} {c : V → ZMod n} (h : IsRingOfCliques G m c) (hm : 3 ≤ m)
    (hn : m * (m - 1) + 2 < n) :
    (∀ s ∈ (labelPartition c).parts, IsModule G s ∧ IsWeakCommunity G s) ∧
      ¬ IsOptimal G (labelPartition c) := by
  have h6 : 3 * 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
  constructor
  · intro s hs
    rw [parts_labelPartition, mem_image] at hs
    obtain ⟨v, -, rfl⟩ := hs
    obtain ⟨-, h₂, h₃⟩ := h.isModule_block hm (by omega) (c v)
    exact ⟨h₃, isWeakCommunity_iff.2 h₂⟩
  · have hmem : ∀ i, block c i ∈ (labelPartition c).parts := fun i => by
      obtain ⟨v, rfl⟩ := h.surjective i
      rw [parts_labelPartition]
      exact mem_image_of_mem _ (mem_univ v)
    obtain ⟨B, hB⟩ := exists_isMerge (hmem 0) (hmem (0 + 1)) fun e => by
      obtain ⟨v, hv⟩ := h.surjective 0
      have : v ∈ block c (0 + 1) := e ▸ (mem_block c).2 hv
      rw [mem_block, hv, zero_add] at this
      exact h.one_ne_zero this.symm
    refine not_isOptimal_of_lt ((h.merge_iff hB).2 ?_)
    have := (Nat.cast_lt (α := ℝ)).2 hn
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sub (by omega)] at this
    exact_mod_cast this

/-- In the network that maximizes the modularity for a given number `m` of modules, the term of each
module is `(L/m - 1)/L - 1/m²`, and it is smaller for a larger number of modules, `m ≥ 2`
(`sec6:terms`): the value of each term is traded against the number of terms. -/
theorem term_lt {m m' L : ℝ} (hL : 0 < L) (hm : 2 ≤ m) (h : m < m') :
    (L / m' - 1) / L - 1 / m' ^ 2 < (L / m - 1) / L - 1 / m ^ 2 := by
  have h0 : 0 < m := by linarith
  have h1 : 0 < m' := h0.trans h
  have key : (L / m - 1) / L - 1 / m ^ 2 - ((L / m' - 1) / L - 1 / m' ^ 2) =
      (m' - m) * (m * m' - m - m') / (m ^ 2 * m' ^ 2) := by
    field_simp
    ring
  rw [← sub_pos, key]
  have h2 : 0 < m * m' - m - m' := by nlinarith
  have h3 : 0 < m' - m := sub_pos.2 h
  positivity

end Fortunato2007
