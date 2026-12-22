module

public import Fortunato2007.Consequences.RingOfCliques
public import Fortunato2007.MostModular.Nodes
public import Fortunato2007.ResolutionLimit.WeakModules

/-! # A pair of cliques by itself

Two complete graphs with `m ≥ 3` nodes joined by a single link have only one partition of maximal
modularity, the one into the two cliques. A module of the ring of cliques that is a pair of
consecutive cliques is such a network: optimizing the modularity of the subnetwork that the module
induces reveals the two cliques. -/

@[expose] public section

open Finset

namespace Fortunato2007

/-- For two complete graphs with `m ≥ 3` nodes joined by a single link, the only partition of
maximal modularity is the one into the two complete graphs. -/
theorem eq_labelPartition_of_twoCliques {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    {m : ℕ} {c : W → Bool} (hm : 3 ≤ m) (hc : ∀ b, H.IsNClique m (block c b))
    (hlink : linksBetween H (block c false) (block c true) = 1)
    {P : Finpartition (univ : Finset W)} (hP : IsOptimal H P) : P = labelPartition c := by
  have hm' : (3 : ℝ) ≤ m := by exact_mod_cast hm
  have hl : ∀ b, (internalLinks H (block c b) : ℝ) = m * (m - 1) / 2 := fun b =>
    internalLinks_isNClique (hc b)
  have hext : ∀ b, externalLinks H (block c b) = 1 := by
    intro b
    rw [externalLinks_block]
    cases b
    · rw [show (univ.erase false : Finset Bool) = {true} by decide, sum_singleton, hlink]
    · rw [show (univ.erase true : Finset Bool) = {false} by decide, sum_singleton,
        linksBetween_comm, hlink]
  have hsurj : Function.Surjective c := fun b => by
    obtain ⟨v, hv⟩ := card_pos.1 (by rw [(hc b).card_eq]; omega : 0 < #(block c b))
    exact ⟨v, by simpa using hv⟩
  have hL : (linkCount H : ℝ) = m * (m - 1) + 1 := by
    have h1 := two_mul_linkCount_eq H (labelPartition c)
    rw [sum_labelPartition c _ (internalLinks_empty H),
      sum_labelPartition c _ (by simp [externalLinks]), Fintype.sum_bool, Fintype.sum_bool, hext,
      hext] at h1
    have h2 : (2 * linkCount H : ℝ) = 2 * (internalLinks H (block c true) +
        internalLinks H (block c false)) + (1 + 1) := by exact_mod_cast h1
    rw [hl, hl] at h2
    linarith
  have hsub : ∀ b, ∃ s ∈ P.parts, block c b ⊆ s := fun b => by
    refine exists_superset_of_isOptimal H (hc b) (by omega) (hext b) ?_ hP
    rw [hL]
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    push_cast
    have h1 : (0 : ℝ) < 112 + 220 * j + 186 * j ^ 2 + 84 * j ^ 3 + 20 * j ^ 4 + 2 * j ^ 5 := by
      positivity
    linarith
  have hval : 0 < modularity H (labelPartition c) := by
    rw [modularity_labelPartition, Fintype.sum_bool]
    simp only [moduleTerm, totalDegree_eq_add, hext]
    push_cast
    rw [hl, hl, hL]
    have h3 : (6 : ℝ) ≤ m * (m - 1) := by nlinarith
    generalize (m * (m - 1) : ℝ) = x at *
    have h4 : x / 2 / (x + 1) - ((2 * (x / 2) + 1) / (2 * (x + 1))) ^ 2 =
        (x - 1) / (4 * (x + 1)) := by
      field_simp
      ring
    rw [h4]
    have : 0 < (x - 1) / (4 * (x + 1)) := div_pos (by linarith) (by linarith)
    linarith
  by_cases hsame : ∀ u v, P.part u = P.part v
  · -- `P` would be the partition with a single module, of modularity `0`
    exfalso
    obtain ⟨v, -⟩ := hsurj true
    have h1 : P.parts = {univ} := by
      have h2 : ∀ s ∈ P.parts, s = univ := fun s hs => by
        refine eq_univ_iff_forall.2 fun u => ?_
        obtain ⟨w, hw⟩ := P.nonempty_of_mem_parts hs
        rw [← P.part_eq_of_mem hs hw, ← hsame u w]
        exact P.mem_part (mem_univ u)
      have h3 := P.part_mem.2 (mem_univ v)
      ext s
      rw [mem_singleton]
      refine ⟨h2 s, fun h => ?_⟩
      have e : s = P.part v := h.trans (h2 _ h3).symm
      rw [e]
      exact h3
    have h4 : modularity H P = 0 := by
      have hL0 : (linkCount H : ℝ) ≠ 0 := by
        rw [hL]
        nlinarith
      rw [modularity, h1, sum_singleton, moduleTerm, internalLinks_univ, totalDegree_univ]
      push_cast
      rw [div_self hL0, div_self (mul_ne_zero two_ne_zero hL0)]
      norm_num
    have := hP (labelPartition c)
    linarith
  · push Not at hsame
    obtain ⟨u, v, huv⟩ := hsame
    rw [← labelPartition_part P]
    refine labelPartition_congr fun a b => ⟨fun hab => ?_, part_eq_of_blocks hsub⟩
    by_contra hne
    have hall : ∀ x y, P.part x = P.part y := by
      have h1 : ∀ x, P.part x = P.part a := fun x => by
        by_cases hx : c x = c a
        · exact part_eq_of_blocks hsub hx
        · rw [hab]
          refine part_eq_of_blocks hsub ?_
          revert hx hne
          generalize c x = p
          generalize c a = q
          generalize c b = r
          revert p q r
          decide
      exact fun x y => (h1 x).trans (h1 y).symm
    exact huv (hall u v)

/-- The subnetwork induced by a pair `S` of consecutive cliques of the ring, with `m ≥ 3` nodes
each, a module found by optimizing modularity, has a single partition of maximal modularity, the one
into the two cliques (`sec5:firstGeneration`). -/
theorem IsRingOfCliques.eq_labelPartition_of_pair {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {n m : ℕ} {c : V → ZMod n} (h : IsRingOfCliques G m c) (hm : 3 ≤ m)
    {i : ZMod n} {S : Finset V} (hS : S = block c i ∪ block c (i + 1))
    {P : Finpartition (univ : Finset ↥(S : Set V))}
    (hP : IsOptimal (G.induce (S : Set V)) P) :
    P = labelPartition fun v : ↥(S : Set V) => decide (c v = i) := by
  classical
  have hii : i + 1 ≠ i := by simpa using h.one_ne_zero
  have hmem : ∀ v, v ∈ S ↔ c v = i ∨ c v = i + 1 := fun v => by
    rw [hS, mem_union, mem_block, mem_block]
  have hmap : ∀ b : Bool, (block (fun v : ↥(S : Set V) => decide (c v = i)) b).map
      (Function.Embedding.subtype _) = block c (if b then i else i + 1) := by
    intro b
    ext v
    simp only [mem_map, mem_block, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwS := (hmem w).1 w.2
      cases b
      · exact hwS.resolve_left (by simpa using hw)
      · simpa using hw
    · intro hv
      cases b
      · have hv' : c v = i + 1 := by simpa using hv
        exact ⟨⟨v, (hmem v).2 (Or.inr hv')⟩, by simp [hv', h.one_ne_zero], rfl⟩
      · have hv' : c v = i := by simpa using hv
        exact ⟨⟨v, (hmem v).2 (Or.inl hv')⟩, by simp [hv'], rfl⟩
  refine eq_labelPartition_of_twoCliques hm (fun b => ⟨?_, ?_⟩) ?_ hP
  · intro u hu v hv huv
    have hcl := (h.clique (if b then i else i + 1)).isClique
    rw [← hmap b] at hcl
    exact hcl (mem_coe.2 (mem_map_of_mem _ (mem_coe.1 hu)))
      (mem_coe.2 (mem_map_of_mem _ (mem_coe.1 hv))) fun e => huv (Subtype.ext e)
  · rw [← card_map (Function.Embedding.subtype _), hmap b, (h.clique _).card_eq]
  · rw [linksBetween_induce, hmap, hmap, linksBetween_comm]
    simpa using h.link i

end Fortunato2007
