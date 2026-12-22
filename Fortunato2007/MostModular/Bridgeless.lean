module

public import Fortunato2007.MostModular.Connected
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity

/-! # Connected networks without bridges

In a connected network where no link is a bridge, every module other than the whole network has at
least two external links, so a partition into `m ≥ 2` modules has at least `m` links between them.
For these networks, when `L ≥ 4`, `Q_M(L) = 1 - 2/√L` is a bound for the modularity of every
partition. This is the second part of Proposition 10 of McDiarmid and Skerman, *Modularity of
regular and treelike graphs*, Journal of Complex Networks 6 (2018), 596–619, with the same proof. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : Finpartition (univ : Finset V)}

/-- In a network that stays connected when any link is removed, every set of nodes other than the
empty set and the whole network has at least two external links. -/
theorem two_le_externalLinks (hG : G.IsEdgeConnected 2) {s : Finset V} (h0 : s.Nonempty)
    (h1 : s ≠ univ) : 2 ≤ externalLinks G s := by
  classical
  by_contra! hlt
  obtain ⟨u, hu⟩ := h0
  obtain ⟨v, hv⟩ : ∃ v, v ∉ s := by
    by_contra! H
    exact h1 (eq_univ_iff_forall.2 H)
  set F : Finset (Sym2 V) := (G.interedges s sᶜ).image fun p => s(p.1, p.2) with hF
  have hcard : #F ≤ externalLinks G s := by
    refine card_image_le.trans_eq ?_
    rw [externalLinks, linksBetween]
  have hreach := hG u v (s := (F : Set (Sym2 V))) (by
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast hcard.trans_lt hlt)
  obtain ⟨p⟩ := hreach
  obtain ⟨d, -, hd1, hd2⟩ := p.exists_boundary_dart (s : Set V) hu hv
  have hd := d.adj
  rw [SimpleGraph.deleteEdges_adj] at hd
  refine hd.2 (mem_coe.2 (mem_image.2 ⟨(d.fst, d.snd), ?_, rfl⟩))
  rw [SimpleGraph.mem_interedges_iff]
  exact ⟨hd1, mem_compl.2 hd2, hd.1⟩

/-- If every module other than the whole network has at least two external links, the modularity of
every partition is at most `Q_M(L) = 1 - 2/√L`, for `L ≥ 4` (`sec3:bridgeless`). -/
theorem modularity_le_of_two_le_externalLinks (hL : 4 ≤ linkCount G)
    (hG : ∀ s : Finset V, s.Nonempty → s ≠ univ → 2 ≤ externalLinks G s) :
    modularity G P ≤ 1 - 2 / √(linkCount G) := by
  have hL0 : 0 < linkCount G := by omega
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL0
  have hL4 : (4 : ℝ) ≤ linkCount G := by exact_mod_cast hL
  have hm := card_parts_pos_of_linkCount_pos (P := P) hL0
  have h1 := modularity_le (P := P) hL0
  rcases (by omega : #P.parts = 1 ∨ 2 ≤ #P.parts) with h | h
  · have h2 : (2 : ℝ) ≤ √(linkCount G) := by
      rw [show (2 : ℝ) = √(2 ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 : 2 / √(linkCount G : ℝ) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact h2
    have h4 : (0 : ℝ) ≤ interLinks G P / linkCount G := by positivity
    rw [h] at h1
    norm_num at h1
    linarith
  · have h2 : #P.parts ≤ interLinks G P := by
      have h3 := two_mul_interLinks G P
      have h4 : #P.parts * 2 ≤ ∑ s ∈ P.parts, externalLinks G s := by
        rw [← smul_eq_mul]
        refine card_nsmul_le_sum _ _ _ fun s hs => hG s (P.nonempty_of_mem_parts hs) ?_
        rintro rfl
        obtain ⟨t, ht, hts⟩ := exists_mem_ne (by omega : 1 < #P.parts) univ
        obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts ht
        exact hts (P.disjoint.elim_finset ht hs v hv (mem_univ v))
      omega
    have h5 : (#P.parts : ℝ) / linkCount G ≤ interLinks G P / linkCount G := by gcongr
    have h6 := (maxModularity_le (by exact_mod_cast hm : (0 : ℝ) < #P.parts) hL').1
    rw [equation11, maxModularity] at h6
    linarith

/-- For a connected network without bridges and with `L ≥ 4` links, `Q_M(L) = 1 - 2/√L` bounds the
modularity of every partition (`sec3:bridgeless`). -/
theorem modularity_le_of_bridgeless (hL : 4 ≤ linkCount G) (hG : G.IsEdgeConnected 2) :
    modularity G P ≤ 1 - 2 / √(linkCount G) :=
  modularity_le_of_two_le_externalLinks hL fun _ h0 h1 => two_le_externalLinks hG h0 h1

end Fortunato2007
