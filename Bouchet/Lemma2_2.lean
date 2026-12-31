/-
Copyright (c) 2026 Kathryn Nurse. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kathryn Nurse, with assistance from ChatGPT 6.3 Astra Medium
-/

import Bouchet.Basic
import Mathlib.Data.Fintype.BigOperators

/-!
# Uncontraction and flow-admissibility

This file formalizes Lemma 2.2 of my paper *Bouchet's conjecture
for cyclically 5-edge-connected, cubic signed graphs*.

Given a flow-admissible signed graph `G` and two distinct half-edges
incident with `v`, let `G'` be the result of uncontraction and `f`
the new positive edge. Then at least one of `G'` and `G' - f` is
flow-admissible.

## A note on the degree restriction

In my paper, I assumed that `v` had degree at least four. I included
this restriction because I was proving what I needed at the time
and didn't give it much further thought. ChatGPT was quick to
point out that the assumption was never used in the proof, so
I've omitted it here.

## Proof strategy

Retain the original orientation and flow values after splitting.
If the boundary at the new vertex is zero, the split graph is
flow-admissible. Otherwise, assign the boundary value to the new
positive edge to restore flow conservation.

## References

* Kathryn Nurse, *Bouchet's conjecture for cyclically 5-edge-connected,
  cubic signed graphs*, https://arxiv.org/abs/2601.05692.
-/

namespace SignedGraph

variable {V E : Type} [Fintype E] [DecidableEq V] [DecidableEq E]
variable {G : SignedGraph V E} {v : V}

/-- Keep the direction of each half-edge when splitting the vertex. -/
def Split.transport (s : G.Split v) (o : G.Orientation) :
    (G.splitVertex v s).Orientation where
  firstOut := o.firstOut

/-- Splitting preserves the boundary away from v and divides it
between v and the new vertex. -/
lemma Split.boundary_split (s : G.Split v) (o : G.Orientation)
    (φ : E → ℤ) (x : V) :
    (s.transport o).boundary φ (some x) +
      (if v = x then (s.transport o).boundary φ none else 0) =
    o.boundary φ x := by
  by_cases hx : v = x
  · rw [ite_eq_left hx]
    unfold Orientation.boundary
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    rw [add_add_add_comm]
    apply congrArg₂ (· + ·)
    · by_cases hm : s.h = HalfEdge.firstHalf e ∨ s.h' = HalfEdge.firstHalf e
      · have he : G.firstEnd e = x := by
          change (HalfEdge.firstHalf e).end G = x
          rcases hm with h | h
          · rw [← h]
            exact s.at_h.trans hx
          · rw [← h]
            exact s.at_h'.trans hx
        simp [splitVertex, hm, he]
        rfl
      · simp [splitVertex, hm]
        rfl
    · by_cases hm : s.h = HalfEdge.secondHalf e ∨ s.h' = HalfEdge.secondHalf e
      · have he : G.secondEnd e = x := by
          change (HalfEdge.secondHalf e).end G = x
          rcases hm with h | h
          · rw [← h]
            exact s.at_h.trans hx
          · rw [← h]
            exact s.at_h'.trans hx
        simp [splitVertex, hm, he]
        rfl
      · simp [splitVertex, hm]
        rfl
  · rw [ite_eq_right hx, add_zero]
    unfold Orientation.boundary
    apply Finset.sum_congr rfl
    intro e _
    apply congrArg₂ (· + ·)
    · by_cases hm : s.h = HalfEdge.firstHalf e ∨ s.h' = HalfEdge.firstHalf e
      · have he : G.firstEnd e = v := by
          change (HalfEdge.firstHalf e).end G = v
          rcases hm with h | h
          · rw [← h]
            exact s.at_h
          · rw [← h]
            exact s.at_h'
        simp [splitVertex, hm, he, hx]
      · simp [splitVertex, hm]
        rfl
    · by_cases hm : s.h = HalfEdge.secondHalf e ∨ s.h' = HalfEdge.secondHalf e
      · have he : G.secondEnd e = v := by
          change (HalfEdge.secondHalf e).end G = v
          rcases hm with h | h
          · rw [← h]
            exact s.at_h
          · rw [← h]
            exact s.at_h'
        simp [splitVertex, hm, he, hx]
      · simp [splitVertex, hm]
        rfl

namespace Split

/-- Direct the new positive edge from the old vertex to the new one. -/
def extendOrientation (s : G.Split v) (o : G.Orientation) :
    (G.uncontract v s).Orientation where
  firstOut
    | none => true
    | some e => o.firstOut e

/-- Extend the old edge values by assigning the new edge the value `a`. -/
def extendValues (φ : E → ℤ) (a : ℤ) : Option E → ℤ
  | none => a
  | some e => φ e

/-- The new edge contributes +a at v and -a at the new vertex. -/
lemma boundary_extend (s : G.Split v) (o : G.Orientation)
    (φ : E → ℤ) (a : ℤ) (x : Option V) :
    (s.extendOrientation o).boundary (extendValues φ a) x =
      ((if some v = x then a else 0) + (if none = x then -a else 0)) +
      (s.transport o).boundary φ x := by
  unfold Orientation.boundary
  rw [Fintype.sum_option]
  rfl

end Split

/-- Let G be a flow-admissible signed graph, and s be two half-edges incident to v
then either uncontracting or splitting at v,s gives a flow-admissible graph. -/
theorem uncontract_or_split_maintains_flowAdmissibility
    (hG : G.FlowAdmissible) (s : G.Split v) :
    (G.uncontract v s).FlowAdmissible ∨ (G.splitVertex v s).FlowAdmissible := by
  unfold SignedGraph.FlowAdmissible at hG
  obtain ⟨o, hExistsNZFlo⟩ := hG
  obtain ⟨φ, hφNZFloUnder_o⟩ := hExistsNZFlo
  unfold SignedGraph.Orientation.IsNowhereZeroFlow at hφNZFloUnder_o
  obtain ⟨hFlow, hNonzero⟩ := hφNZFloUnder_o
  let a := (s.transport o).boundary φ none
  have balance (x : V) :
      (s.transport o).boundary φ (some x) + (if v = x then a else 0) = 0 :=
    (s.boundary_split o φ x).trans (hFlow x)
  by_cases ha : a = 0
  · right
    refine ⟨s.transport o, φ, ?_, hNonzero⟩
    intro x
    cases x with
    | none => exact ha
    | some x => simpa [ha] using balance x
  · left
    refine ⟨s.extendOrientation o, Split.extendValues φ a, ?_, ?_⟩
    · intro x
      rw [s.boundary_extend]
      cases x with
      | none => simp [a]
      | some x => simpa [add_comm] using balance x
    · intro e
      cases e with
      | none => exact ha
      | some e => exact hNonzero e

end SignedGraph
