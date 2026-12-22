module

public import Fortunato2007.Conclusions
public import Fortunato2007.Consequences.FourCliquesNetwork
public import Fortunato2007.ResolutionLimit.Components
public import Fortunato2007.ResolutionLimit.WeakModules

/-! # Fortunato, Barthélemy 2007: the proofs of the statements of record

Restates each theorem of `Fortunato2007.Challenge` word for word, in the namespace
`Fortunato2007Challenge`, and proves it from the library. -/

@[expose] public section

namespace Fortunato2007Challenge

open Finset Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

/-- **Eq. (4)**: a subgraph with at least one internal link and `l_s^out = a l_s` external links has
a positive term in the modularity, Eq. (2), if and only if `l_s < 4L / (a + 2)²`. -/
theorem equation4 {s : Finset V} {a : ℝ} (hs : 0 < internalLinks G s)
    (ha : (externalLinks G s : ℝ) = a * internalLinks G s) (ha0 : 0 ≤ a) :
    0 < moduleTerm G s ↔ (internalLinks G s : ℝ) < 4 * linkCount G / (a + 2) ^ 2 := by
  exact Fortunato2007.equation4 hs ha ha0

/-- The modularity of a partition of a network is smaller than `1`. -/
theorem modularity_lt_one (P : Finpartition (univ : Finset V)) : modularity G P < 1 := by
  exact Fortunato2007.modularity_lt_one

/-- `1` is the least upper bound of the modularity, already for connected networks. -/
theorem exists_modularity_gt {x : ℝ} (hx : x < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), G.Connected ∧ x < modularity G P := by
  exact Fortunato2007.exists_modularity_gt hx

/-- **Eq. (6)**: for `m` disjoint cliques with `k ≥ 2` nodes each, the partition into the cliques
has maximal modularity, and its modularity is `1 - 1/m`. -/
theorem equation6 {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {c : V → ι} {k : ℕ}
    (hk : 2 ≤ k) (hc : ∀ i, G.IsNClique k (block c i)) (h0 : ∀ u v, G.Adj u v → c u = c v) :
    IsOptimal G (labelPartition c) ∧
      modularity G (labelPartition c) = 1 - 1 / Fintype.card ι := by
  exact Fortunato2007.equation6_cliques hk hc h0

/-- **Eq. (9)**: the modularity of a ring-like configuration of `n` modules with `L` links is at
most `Q_M(n, L) = 1 - n/L - 1/n`, with equality if and only if every module has `L/n - 1` links. -/
theorem equation9 {n : ℕ} {c : V → ZMod n} (h : IsRing G c) :
    modularity G (labelPartition c) ≤ 1 - n / linkCount G - 1 / n ∧
      (modularity G (labelPartition c) = 1 - n / linkCount G - 1 / n ↔
        ∀ i, (internalLinks G (block c i) : ℝ) = linkCount G / n - 1) := by
  have := h.neZero
  exact Fortunato2007.equation9 h

/-- **Eq. (11)**: over the real numbers `m > 0`, the maximum of `Q_M(m, L) = 1 - m/L - 1/m` is
`Q_M(L) = 1 - 2/√L`, attained at `m = √L` only. -/
theorem equation11 {m L : ℝ} (hm : 0 < m) (hL : 0 < L) :
    1 - m / L - 1 / m ≤ 1 - 2 / √L ∧ (1 - m / L - 1 / m = 1 - 2 / √L ↔ m = √L) := by
  rw [← Fortunato2007.equation11]
  exact Fortunato2007.maxModularity_le hm hL

/-- For every `k ≥ 3` there is a connected network with `L = k²` links and a partition of it into
`√L` modules, with `√L - 1` internal links each, that has the modularity `Q_M(L) = 1 - 2/√L`. -/
theorem exists_modularity_eq {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), G.Connected ∧ linkCount G = k ^ 2 ∧ #P.parts = k ∧
        (∀ s ∈ P.parts, internalLinks G s = k - 1) ∧
          modularity G P = 1 - 2 / √(linkCount G) := by
  exact Fortunato2007.exists_modularity_eq hk

/-- The modularity of a partition of a connected network is at most `(1 - 1/√L)²`, which exceeds
`Q_M(L)` by `1/L`. -/
theorem modularity_le_of_connected (hG : G.Connected) (hL : 0 < linkCount G)
    (P : Finpartition (univ : Finset V)) :
    modularity G P ≤ (1 - 1 / √(linkCount G)) ^ 2 := by
  exact Fortunato2007.modularity_le_sq_of_connected hG hL

/-- The modularity of a partition of a connected network without bridges is at most
`Q_M(L) = 1 - 2/√L`, for `L ≥ 4`. -/
theorem modularity_le_of_bridgeless (hL : 4 ≤ linkCount G) (hG : G.IsEdgeConnected 2)
    (P : Finpartition (univ : Finset V)) : modularity G P ≤ 1 - 2 / √(linkCount G) := by
  exact Fortunato2007.modularity_le_of_bridgeless hL hG

section Merging

variable {A B : Finpartition (univ : Finset V)} {M₁ M₂ : Finset V}

/-- **Eq. (14)**: `Q_B - Q_A = [2 L a₁ l₁ - (a₁ + b₁ + 2)(a₂ + b₂ + 2) l₁ l₂] / (2 L²)`, where the
partition `B` merges the modules `M₁` and `M₂` of the partition `A`. -/
theorem equation14 {a₁ a₂ b₁ b₂ : ℝ} (h : IsMerge A B M₁ M₂)
    (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) :
    modularity G B - modularity G A =
      (2 * linkCount G * a₁ * internalLinks G M₁ -
        (a₁ + b₁ + 2) * (a₂ + b₂ + 2) * internalLinks G M₁ * internalLinks G M₂) /
          (2 * linkCount G ^ 2) := by
  exact Fortunato2007.equation14 h hr

/-- **Eq. (15)**: for `l₁ > 0`, the partition where `M₁` and `M₂` are separate has the larger
modularity if and only if `l₂ > 2 L a₁ / [(a₁ + b₁ + 2)(a₂ + b₂ + 2)]`. -/
theorem equation15 {a₁ a₂ b₁ b₂ : ℝ} (h : IsMerge A B M₁ M₂)
    (hr : LinkRatios G M₁ M₂ a₁ a₂ b₁ b₂) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁)
    (hb₂ : 0 ≤ b₂) (hl₁ : 0 < internalLinks G M₁) :
    modularity G B < modularity G A ↔
      2 * linkCount G * a₁ / ((a₁ + b₁ + 2) * (a₂ + b₂ + 2)) < (internalLinks G M₂ : ℝ) := by
  exact Fortunato2007.equation15 h hr ha₁ ha₂ hb₁ hb₂ hl₁

/-- **Eq. (16)**: if merging two modules with `l` internal links each raises the modularity, then
`l < l_R^max = L/4`. -/
theorem equation16 (h : IsMerge A B M₁ M₂) (hl : internalLinks G M₁ = internalLinks G M₂)
    (hQ : modularity G A < modularity G B) : (internalLinks G M₁ : ℝ) < linkCount G / 4 := by
  exact Fortunato2007.equation16 h hl hQ

/-- The value `L/4` of Eq. (16) cannot be lowered: for `a₁ = a₂ = 2`, `b₁ = b₂ = 0` and `l > 0`, the
merger raises the modularity if and only if `l < L/4`. -/
theorem equation16_iff (h : IsMerge A B M₁ M₂) (hr : LinkRatios G M₁ M₂ 2 2 0 0)
    (hl₁ : 0 < internalLinks G M₁) :
    modularity G A < modularity G B ↔ (internalLinks G M₁ : ℝ) < linkCount G / 4 := by
  exact Fortunato2007.equation16_iff h hr hl₁

/-- **Eq. (17)**: for two modules with `l` internal links each, joined by one link and each with one
link to the rest of the network, the merger does not lower the modularity if and only if
`l ≤ √(L/2) - 1`. The paper prints `l < √(L/2)`. -/
theorem equation17 (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
    (hout₁ : linksBetween G M₁ (M₁ ∪ M₂)ᶜ = 1) (hout₂ : linksBetween G M₂ (M₁ ∪ M₂)ᶜ = 1)
    (hl : internalLinks G M₁ = internalLinks G M₂) :
    modularity G A ≤ modularity G B ↔
      (internalLinks G M₁ : ℝ) ≤ √(linkCount G / 2) - 1 := by
  exact Fortunato2007.equation17 h hint hout₁ hout₂ hl

/-- **Eq. (21)**: in the case of Eq. (17), with the number `l_S = 2 l + 1` of internal links of the
merged module, the condition is `l_S ≤ √(2L) - 1`. The paper gives `l_S < √(2L)`, as a condition
under which a module `S` may be a combination of smaller ones. -/
theorem equation21 (h : IsMerge A B M₁ M₂) (hint : linksBetween G M₁ M₂ = 1)
    (hout₁ : linksBetween G M₁ (M₁ ∪ M₂)ᶜ = 1) (hout₂ : linksBetween G M₂ (M₁ ∪ M₂)ᶜ = 1)
    (hl : internalLinks G M₁ = internalLinks G M₂) :
    modularity G A ≤ modularity G B ↔
      (internalLinks G (M₁ ∪ M₂) : ℝ) ≤ √(2 * linkCount G) - 1 := by
  exact Fortunato2007.equation21_iff h hint hout₁ hout₂ hl

/-- Merging two interconnected modules `M` with `l_M^out ≤ 2 l_M` and at most `√(L/8)` internal
links each does not lower the modularity. Here `l_M^out` counts all the links from `M` to other
nodes, those between the two modules included. The paper has `√(L/2)` in place of `√(L/8)`. -/
theorem modularity_le_of_le_sqrt (h : IsMerge A B M₁ M₂) (hint : 0 < linksBetween G M₁ M₂)
    (h₁ : externalLinks G M₁ ≤ 2 * internalLinks G M₁)
    (h₂ : externalLinks G M₂ ≤ 2 * internalLinks G M₂)
    (hl₁ : (internalLinks G M₁ : ℝ) ≤ √(linkCount G / 8))
    (hl₂ : (internalLinks G M₂ : ℝ) ≤ √(linkCount G / 8)) :
    modularity G A ≤ modularity G B := by
  exact Fortunato2007.modularity_le_of_le_sqrt h hint h₁ h₂ hl₁ hl₂

/-- **Eq. (21)** for a connected component `S`, a set of nodes that induces a connected subnetwork
and has no external links: if `l_S < √(2L)`, then every partition of maximal modularity has `S`
inside one module, whatever the structure of `S`. -/
theorem equation21_component {P : Finpartition (univ : Finset V)} (hP : IsOptimal G P)
    {S : Finset V} (hS : (G.induce (S : Set V)).Connected) (hout : ∀ u ∈ S, ∀ v ∉ S, ¬ G.Adj u v)
    (hl : (internalLinks G S : ℝ) < √(2 * linkCount G)) : ∃ s ∈ P.parts, S ⊆ s := by
  exact hP.exists_superset_of_component hS hout hl

end Merging

section RingOfCliques

variable {n m : ℕ} {c : V → ZMod n}

/-- A connected ring of `n` cliques with `m` nodes exists for all `n ≥ 3` and `m ≥ 1`. -/
theorem exists_isRingOfCliques (hn : 3 ≤ n) (hm : 1 ≤ m) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (c : V → ZMod n),
      IsRingOfCliques G m c ∧ G.Connected := by
  have : NeZero n := ⟨by omega⟩
  exact ⟨_, inferInstance, inferInstance, _, _, isRingOfCliques_ringOf hn ⟨0, hm⟩⟩

/-- **Eq. (18)**: `Q_single = 1 - 2 / (m (m - 1) + 2) - 1/n`, the modularity of the partition into
the cliques. -/
theorem equation18 (h : IsRingOfCliques G m c) :
    modularity G (labelPartition c) = 1 - 2 / (m * (m - 1) + 2) - 1 / n := by
  exact h.equation18

/-- **Eq. (19)**: for an even number `n` of cliques,
`Q_pairs = 1 - 1 / (m (m - 1) + 2) - 2/n`, the modularity of the partition into pairs of consecutive
cliques, the cliques `0` and `1`, `2` and `3`, and so on. -/
theorem equation19 (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (labelPartition fun v => (c v).val / 2) =
      1 - 1 / (m * (m - 1) + 2) - 2 / n := by
  exact h.equation19 hn

/-- **Eq. (20)**: `Q_single > Q_pairs` if and only if `m (m - 1) + 2 > n`. -/
theorem equation20 (h : IsRingOfCliques G m c) (hn : Even n) :
    modularity G (labelPartition fun v => (c v).val / 2) < modularity G (labelPartition c) ↔
      (n : ℝ) < m * (m - 1) + 2 := by
  exact h.equation20 hn

/-- Every clique of a ring of more than `m (m - 1) + 2` cliques, `m ≥ 3`, satisfies Eqs. (2) and
(5): it is a module. But the partition into the cliques does not have maximal modularity. -/
theorem not_isOptimal (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : m * (m - 1) + 2 < n) :
    (∀ i, 0 < moduleTerm G (block c i) ∧ (internalLinks G (block c i) : ℝ) < linkCount G / 4 ∧
      externalLinks G (block c i) < 2 * internalLinks G (block c i)) ∧
        ¬ IsOptimal G (labelPartition c) := by
  have h6 : 3 * 2 ≤ m * (m - 1) := Nat.mul_le_mul hm (by omega)
  refine ⟨fun i => ?_, (h.not_isOptimal hm hn).2⟩
  obtain ⟨h₁, h₂, h₃⟩ := h.isModule_block hm (by omega) i
  exact ⟨h₃, h₁, h₂⟩

/-- For an even number `n` of cliques with `m (m - 1) + 2 < n < 3 (m (m - 1) + 2)` and `m ≥ 3`, the
partition into pairs of consecutive cliques has maximal modularity, and the modules of every
partition of maximal modularity are pairs of consecutive cliques. For `m = 5` this holds for `n =
30`, the example of the paper. -/
theorem isOptimal_pairs (h : IsRingOfCliques G m c) (hm : 3 ≤ m) (hn : Even n)
    (h₁ : m * (m - 1) + 2 < n) (h₂ : n < 3 * (m * (m - 1) + 2)) :
    IsOptimal G (labelPartition fun v => (c v).val / 2) ∧
      ∀ P, IsOptimal G P → ∀ s ∈ P.parts, ∃ i, s = block c i ∪ block c (i + 1) := by
  exact ⟨h.isOptimal_pairs hm hn h₁.le h₂.le, fun _ => h.eq_pair_of_isOptimal hm hn h₁ h₂⟩

/-- For `m = 5` and `n = 30`, `Q_single = 0.876` and `Q_pairs = 0.888` up to rounding. -/
theorem example_values {c : V → ZMod 30} (h : IsRingOfCliques G 5 c) :
    |modularity G (labelPartition c) - 0.876| < 0.0005 ∧
      |modularity G (labelPartition fun v => (c v).val / 2) - 0.888| < 0.0005 := by
  exact h.example_values

end RingOfCliques

section FourCliques

variable {m p : ℕ}

/-- The network of Fig. 3B exists for all sizes `m`, `p ≥ 1` of its cliques. -/
theorem exists_isFourCliques (hm : 1 ≤ m) (hp : 1 ≤ p) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (c : V → Fin 4),
      IsFourCliques G m p c := by
  exact ⟨_, inferInstance, inferInstance, _, _, isFourCliques_fourCliques hm hp⟩

/-- In the network of Fig. 3B with `p ≥ 3`, when `m` is large enough with respect to `p`,
`(p (p - 1) + 2)² ≤ 2 L`, as for the paper's `m = 20` and `p = 5`, the partition that merges the two
small cliques has maximal modularity. -/
theorem isOptimal_merged {c : V → Fin 4} (h : IsFourCliques G m p c) (hp : 3 ≤ p)
    (hmp : (p * (p - 1) + 2) ^ 2 ≤ 2 * (m * (m - 1) + p * (p - 1) + 4)) :
    IsOptimal G (labelPartition fun v => if c v = 3 then 2 else c v) := by
  exact h.isOptimal_merged hp hmp

end FourCliques

end Fortunato2007Challenge
