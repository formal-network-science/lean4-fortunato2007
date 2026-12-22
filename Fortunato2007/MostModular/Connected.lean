module

public import Fortunato2007.Explicit
public import Fortunato2007.MostModular.Bounds
public import Fortunato2007.MostModular.Disconnected
public import Fortunato2007.MostModular.OptimalNumber
public import Fortunato2007.MostModular.RingNetwork
public import Mathlib.Combinatorics.SimpleGraph.Star

/-! # The largest modularity of a connected network

A connected network with `L` links partitioned into `m` modules has a modularity of at most
`1 - (m - 1)/L - 1/m`, which is at most `(1 - 1/√L)² = 1 - 2/√L + 1/L`. The ring-like
configurations of Eq. (9), whose `m` modules are joined by `m` links instead of `m - 1`, attain
`1 - 2/√L` when `L = k²` with `k ≥ 3`. The value `1` is the least upper bound of the modularities of
connected networks, and no network attains it.

The bound `(1 - 1/√L)²` is in Proposition 10 of McDiarmid and Skerman, *Modularity of regular and
treelike graphs*, Journal of Complex Networks 6 (2018), 596–619, with the same proof. Trajanovski,
Wang and Van Mieghem, *Maximum modular graphs*, European Physical Journal B 85 (2012), 244, give the
exact maximum over the connected networks with given numbers of links and of modules. -/

@[expose] public section

open Finset

namespace Fortunato2007

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  {P : Finpartition (univ : Finset V)}

/-- The modularity of a partition of a connected network into `m` modules is at most
`1 - (m - 1)/L - 1/m` (`sec3:connected`). -/
theorem modularity_le_of_connected (hG : G.Connected) (hL : 0 < linkCount G) :
    modularity G P ≤ 1 - (#P.parts - 1) / linkCount G - 1 / #P.parts := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  have h1 := modularity_le (P := P) hL
  have h2 : (#P.parts : ℝ) - 1 ≤ interLinks G P := by
    have : (#P.parts : ℝ) ≤ interLinks G P + 1 := by
      exact_mod_cast card_parts_le_interLinks_add_one (P := P) hG
    linarith
  have h3 := div_le_div_of_nonneg_right h2 hL'.le
  linarith

/-- The modularity of a partition of a connected network with `L` links is at most
`(1 - 1/√L)² = 1 - 2/√L + 1/L` (`sec3:connectedMax`). -/
theorem modularity_le_sq_of_connected (hG : G.Connected) (hL : 0 < linkCount G) :
    modularity G P ≤ (1 - 1 / √(linkCount G)) ^ 2 := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  have hm : (0 : ℝ) < #P.parts := by exact_mod_cast card_parts_pos_of_linkCount_pos hL
  have hs : 0 < √(linkCount G : ℝ) := Real.sqrt_pos.2 hL'
  have h1 := modularity_le_of_connected (P := P) hG hL
  have h2 := (maxModularity_le hm hL').1
  rw [equation11, maxModularity] at h2
  have h3 : (1 - 1 / √(linkCount G : ℝ)) ^ 2 = 1 - 2 / √(linkCount G) + 1 / linkCount G := by
    rw [sub_sq, div_pow, Real.sq_sqrt hL'.le]
    ring
  rw [h3]
  have h4 : ((#P.parts : ℝ) - 1) / linkCount G = #P.parts / linkCount G - 1 / linkCount G :=
    sub_div _ _ _
  linarith

/-- "We could build many more than `√L` modules, but the corresponding network would be less
modular": for a connected network this holds when the number `m` of modules satisfies `(m - √L)² >
m` (`sec3:manyModules`). Then the modularity is lower than the value `1 - 2/√L` of Eq. (11). -/
theorem modularity_lt_of_many (hG : G.Connected) (hL : 0 < linkCount G)
    (h : (#P.parts : ℝ) < (#P.parts - √(linkCount G)) ^ 2) :
    modularity G P < 1 - 2 / √(linkCount G) := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  have hm : (0 : ℝ) < #P.parts := by exact_mod_cast card_parts_pos_of_linkCount_pos hL
  have hs : 0 < √(linkCount G : ℝ) := Real.sqrt_pos.2 hL'
  have hs2 : (linkCount G : ℝ) = √(linkCount G) ^ 2 := (Real.sq_sqrt hL'.le).symm
  refine (modularity_le_of_connected (P := P) hG hL).trans_lt ?_
  generalize √(linkCount G : ℝ) = s at *
  generalize (#P.parts : ℝ) = m at *
  rw [hs2, ← sub_pos]
  have h1 : 1 - 2 / s - (1 - (m - 1) / s ^ 2 - 1 / m) = ((m - s) ^ 2 - m) / (m * s ^ 2) := by
    field_simp
    ring
  rw [h1]
  exact div_pos (by linarith) (by positivity)

/-- A partition of any network with at least one link has a modularity of at most `1 - 1/L`, the
value attained by `L` disjoint links (`sec3:anyNetwork`). -/
theorem modularity_le_one_sub_inv (hL : 0 < linkCount G) :
    modularity G P ≤ 1 - 1 / linkCount G := by
  have hL' : (0 : ℝ) < linkCount G := by exact_mod_cast hL
  rw [modularity_eq hL]
  rcases (interLinks G P).eq_zero_or_pos with h0 | h0
  · have h1 : ∀ s ∈ P.parts, externalLinks G s = 0 := by
      have := two_mul_interLinks G P
      rw [h0, mul_zero, eq_comm, sum_eq_zero_iff] at this
      exact this
    have h2 : (∑ s ∈ P.parts, (internalLinks G s : ℝ)) = linkCount G := by
      have := sum_internalLinks_add_interLinks G P
      rw [h0, add_zero] at this
      exact_mod_cast this
    have h3 : (1 : ℝ) / linkCount G ≤
        ∑ s ∈ P.parts, ((totalDegree G s : ℝ) / (2 * linkCount G)) ^ 2 := by
      have : (1 : ℝ) / linkCount G = ∑ s ∈ P.parts, (internalLinks G s : ℝ) / linkCount G ^ 2 := by
        rw [← sum_div, h2]
        field_simp
      rw [this]
      refine sum_le_sum fun s hs => ?_
      have h4 : (internalLinks G s : ℝ) ≤ internalLinks G s ^ 2 := by
        exact_mod_cast Nat.le_self_pow two_ne_zero _
      rw [totalDegree_eq_add, h1 s hs, add_zero]
      push_cast
      rw [mul_div_mul_left _ _ two_ne_zero, div_pow]
      gcongr
    rw [h0]
    push_cast
    rw [zero_div]
    linarith
  · have h1 : (1 : ℝ) ≤ interLinks G P := by exact_mod_cast h0
    have h2 := div_le_div_of_nonneg_right h1 hL'.le
    have h3 : (0 : ℝ) ≤ ∑ s ∈ P.parts, ((totalDegree G s : ℝ) / (2 * linkCount G)) ^ 2 :=
      sum_nonneg fun _ _ => sq_nonneg _
    linarith

/-- The upper limit for the value of modularity is `1`: no partition of a network attains it
(`sec2:upperLimitOne`). Departure from the paper: the paper takes `1` from the limit of Eq. (11),
which does not bound the modularity of every network; the bound `1 - 1/L` does. -/
theorem modularity_lt_one : modularity G P < 1 := by
  rcases (linkCount G).eq_zero_or_pos with h | h
  · rw [modularity_of_linkCount_eq_zero h]
    exact one_pos
  · have := modularity_le_one_sub_inv (P := P) h
    have h' : (0 : ℝ) < 1 / linkCount G := by
      have : (0 : ℝ) < linkCount G := by exact_mod_cast h
      positivity
    linarith

/-- For every square `L = k²` with `k ≥ 3` there is a connected network with `L` links and a
partition of it into `√L` modules, with `√L - 1` links each, whose modularity is
`Q_M(L) = 1 - 2/√L` (`sec3:exists`). -/
theorem exists_modularity_eq {k : ℕ} (hk : 3 ≤ k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), G.Connected ∧ linkCount G = k ^ 2 ∧ #P.parts = k ∧
        (∀ s ∈ P.parts, internalLinks G s = k - 1) ∧
          modularity G P = 1 - 2 / √(linkCount G) := by
  classical
  have : NeZero k := ⟨by omega⟩
  have hstar : linkCount (SimpleGraph.starGraph (0 : Fin k)) = k - 1 := by
    have := (SimpleGraph.isTree_starGraph (0 : Fin k)).card_edgeFinset
    rw [Fintype.card_fin] at this
    rw [linkCount]
    convert Nat.eq_sub_of_add_eq this
  have hring : IsRing (ringOf (SimpleGraph.starGraph (0 : Fin k)) 0 k) Prod.fst := isRing_ringOf hk
  have hcount := linkCount_ringOf (H := SimpleGraph.starGraph (0 : Fin k)) (r := 0) hk
  rw [hstar, Nat.sub_add_cancel (by omega), ← sq] at hcount
  refine ⟨ZMod k × Fin k, inferInstance, inferInstance, ringOf (SimpleGraph.starGraph 0) 0 k,
    labelPartition Prod.fst, connected_ringOf hk (SimpleGraph.connected_starGraph 0), hcount,
    hring.card_parts, fun s hs => ?_, ?_⟩
  · rw [parts_labelPartition] at hs
    obtain ⟨v, -, rfl⟩ := mem_image.1 hs
    rw [internalLinks_ringOf, hstar]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h1 : √((k ^ 2 : ℕ) : ℝ) = k := by
      push_cast
      exact Real.sqrt_sq hk0.le
    rw [modularity_ringOf hk, hcount, ← equation11, h1]

/-- The modularities of the partitions of connected networks come as close to `1` as one likes: `1`
is their least upper bound (`sec2:upperLimitOne`). -/
theorem exists_modularity_gt {x : ℝ} (hx : x < 1) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V)
      (P : Finpartition (univ : Finset V)), G.Connected ∧ x < modularity G P := by
  obtain ⟨L₀, hL₀⟩ := Filter.eventually_atTop.1 (tendsto_equation11.eventually_const_lt hx)
  obtain ⟨k, hk⟩ := exists_nat_ge (max 3 L₀)
  have hk3 : 3 ≤ k := by exact_mod_cast (le_max_left _ _).trans hk
  obtain ⟨V, _, _, G, P, hG, hL, -, -, hP⟩ := exists_modularity_eq hk3
  refine ⟨V, _, _, G, P, hG, ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hLk : (k : ℝ) ≤ linkCount G := by
    rw [hL, Nat.cast_pow]
    nlinarith
  rw [hP, ← equation11]
  exact hL₀ _ (((le_max_right _ _).trans hk).trans hLk)

instance : DecidableRel (SimpleGraph.pathGraph 5).Adj := fun _ _ =>
  decidable_of_iff _ SimpleGraph.pathGraph_adj.symm

/-- The value `1 - 2/√L` is not an upper bound for the modularity of connected networks: a path with
five nodes has `L = 4` links, for which `1 - 2/√L = 0`, and it has a partition into two modules with
modularity `7/32` (`sec3:path`). -/
theorem path_modularity : linkCount (SimpleGraph.pathGraph 5) = 4 ∧
    modularity (SimpleGraph.pathGraph 5) (labelPartition fun v => if v < 2 then (0 : Fin 2) else 1)
      = 7 / 32 := by
  have h8 : #((SimpleGraph.pathGraph 5).interedges univ univ) = 2 * 4 := by decide +kernel
  constructor
  · have := two_mul_linkCount (SimpleGraph.pathGraph 5)
    rw [linksBetween_eq_card, h8] at this
    omega
  · rw [modularity_of_counts _ _ ![1, 2] ![3, 5] 4 h8 (by decide +kernel) (by decide +kernel),
      Fin.sum_univ_two]
    norm_num

end Fortunato2007
