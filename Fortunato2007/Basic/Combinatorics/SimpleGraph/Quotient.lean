module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Finite

/-! # The edges between the classes of a connected graph

If the vertices of a connected graph are divided into classes by a surjective map `f : V → W`, the
graph has at least `|W| - 1` edges between different classes: the quotient graph on `W` is
connected, and each of its edges comes from an edge of the graph. -/

@[expose] public section

open Finset

namespace SimpleGraph

variable {V W : Type*}

/-- The quotient of a graph by a map of its vertices: two different classes are adjacent when an
edge joins them. -/
def quotientBy (G : SimpleGraph V) (f : V → W) : SimpleGraph W where
  Adj a b := a ≠ b ∧ ∃ u v, G.Adj u v ∧ f u = a ∧ f v = b
  symm := ⟨fun _ _ ⟨hab, u, v, huv, hu, hv⟩ => ⟨hab.symm, v, u, huv.symm, hv, hu⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

theorem Walk.reachable_quotientBy {G : SimpleGraph V} (f : V → W) {u v : V} (p : G.Walk u v) :
    (G.quotientBy f).Reachable (f u) (f v) := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons u v w h p ih =>
    by_cases huv : f u = f v
    · rwa [huv]
    · exact (Adj.reachable (G := G.quotientBy f) ⟨huv, u, v, h, rfl, rfl⟩).trans ih

theorem Connected.quotientBy {G : SimpleGraph V} (hG : G.Connected) {f : V → W}
    (hf : Function.Surjective f) : (G.quotientBy f).Connected := by
  have := hG.nonempty.map f
  refine ⟨fun a b => ?_⟩
  obtain ⟨u, rfl⟩ := hf a
  obtain ⟨v, rfl⟩ := hf b
  exact (hG.preconnected u v).elim fun p => p.reachable_quotientBy f

/-- A connected graph has at least `|W| - 1` edges whose ends are in different classes of a
surjective map `f : V → W`. -/
theorem Connected.card_le_card_filter_edgeFinset_add_one [Fintype V] [Fintype W] [DecidableEq W]
    {G : SimpleGraph V} [Fintype G.edgeSet] (hG : G.Connected) {f : V → W}
    (hf : Function.Surjective f) :
    Fintype.card W ≤ #{e ∈ G.edgeFinset | ¬ (e.map f).IsDiag} + 1 := by
  classical
  have h := (hG.quotientBy hf).card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card] at h
  refine h.trans (Nat.add_le_add_right ?_ 1)
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card]
  refine (card_le_card (t := ({e ∈ G.edgeFinset | ¬ (e.map f).IsDiag}).image (Sym2.map f)) ?_).trans
    card_image_le
  intro e he
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeFinset, mem_edgeSet] at he
    obtain ⟨hab, u, v, huv, rfl, rfl⟩ := he
    exact mem_image.2 ⟨s(u, v), by simpa using ⟨huv, hab⟩, rfl⟩

end SimpleGraph
