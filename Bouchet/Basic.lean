/-
Copyright (c) 2026 Kathryn Nurse. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kathryn Nurse, with assistance from ChatGPT 6.3 Astra Medium
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Option

/-!
# Signed graphs and integer flows

This file develops the basic definitions of signed graphs, orientations,
integer flows, vertex splitting and uncontraction. Parallel edges and
loops are permitted.

These definitions support the formalization of Lemma 2.2 of
*Bouchet's conjecture for cyclically 5-edge-connected, cubic signed graphs*
by Kathryn Nurse.

## Signed graphs

* `SignedGraph` — a graph equipped with a signature.
* `SignedGraph.IsLoop` — whether the endpoints of an edge coincide.
* `SignedGraph.positive` — whether an edge is positive.

## Orientations

* `SignedGraph.Orientation` — an orientation of a signed graph.
* `SignedGraph.Orientation.secondOut` — the direction at the second end
  of an edge, determined by its signature and the direction at its first end.

## Integer flows

* `SignedGraph.Orientation.boundary` — the boundary of an integer-valued
  function on the edges of an oriented signed graph.
* `SignedGraph.Orientation.IsFlow` — the condition that the boundary
  vanishes at every vertex.
* `SignedGraph.Orientation.IsNowhereZeroFlow` — an integer flow that
  is nonzero on every edge.
* `SignedGraph.FlowAdmissible` — the existence of an orientation
  admitting a nowhere-zero integer flow.

## Half-edges, vertex splitting and uncontraction

* `HalfEdge` — one of the two halves of an edge.
* `HalfEdge.edge` — the edge containing a given half-edge.
* `HalfEdge.end` — the vertex incident with a given half-edge.
* `SignedGraph.Split` — a choice of two distinct half-edges incident
  with a common vertex.
* `SignedGraph.splitVertex` — the graph obtained by moving the two
  selected half-edges to a new vertex, preserving the signature.
* `SignedGraph.uncontract` — the graph obtained by joining the two
  vertices resulting from a split with a new positive edge.

## Implementation notes

An orientation is determined by a single Boolean value per edge.
The direction at the second end is determined by the direction at
the first end and the signature.

Vertex splitting uses `Option V` as the extended vertex type,
where `none` represents the new vertex and `some v` represents
an original vertex.

Uncontraction uses `Option E` as the extended edge type,
where `none` represents the new positive edge and `some e`
represents an original edge.

## References

* Kathryn Nurse, *Bouchet's conjecture for cyclically 5-edge-connected,
  cubic signed graphs*, https://arxiv.org/abs/2601.05692.
-/

/-- A signed graph with vertex set V and edge set E. -/
structure SignedGraph (V E : Type) where
  firstEnd : E → V -- function giving the first end of each edge
  secondEnd : E → V -- function giving the second end of each edge
  negative : E → Bool -- function defining negative edges (true when negative)

variable {V E : Type}

/-- An orientation is determined by the direction at the first end of each edge. -/
structure SignedGraph.Orientation (G : SignedGraph V E) where
  firstOut : E → Bool -- true when the edge points away from its first endpoint

/-- The direction at the second end is determined by the direction
of the first and the signature. -/
def SignedGraph.Orientation.secondOut {G : SignedGraph V E} (o : G.Orientation) (e : E) : Bool :=
  G.negative e == o.firstOut e -- second points same direction as first iff e is negative

/-- A loop-edge has both endpoints the same. -/
def SignedGraph.IsLoop (G : SignedGraph V E) (e : E) : Prop :=
  G.firstEnd e = G.secondEnd e -- true iff e is a loop

/-- An edge is positive if it is not negative. -/
def SignedGraph.positive (G : SignedGraph V E) (e : E) : Bool :=
  !(G.negative e) -- true iff e is positive

/-- The boundary at vertex v is the sum of f on incident edges pointing out minus
the sum on incident edges pointing in. -/
def SignedGraph.Orientation.boundary [Fintype E] [DecidableEq V]
    {G : SignedGraph V E} (o : G.Orientation) (f : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, -- sum over all edges
    ((if G.firstEnd e = v -- if the first end of e is v
    then (if o.firstOut e then f e else -f e)
    else 0) +
    (if G.secondEnd e = v -- if the second end of e is v
    then (if o.secondOut e then f e else -f e)
    else 0))

/-- An integer flow has zero boundary at every vertex. -/
def SignedGraph.Orientation.IsFlow [Fintype E] [DecidableEq V]
    {G : SignedGraph V E} (o : G.Orientation) (f : E → ℤ) : Prop :=
  ∀ v : V, o.boundary f v = 0

/-- A nowhere-zero integer flow is a flow that is nonzero on every edge. -/
def SignedGraph.Orientation.IsNowhereZeroFlow [Fintype E] [DecidableEq V]
    {G : SignedGraph V E} (o : G.Orientation) (f : E → ℤ) : Prop :=
  o.IsFlow f ∧ ∀ e : E, f e ≠ 0

/-- A signed graph is flow-admissible if it admits a nowhere-zero integer flow. -/
def SignedGraph.FlowAdmissible [Fintype E] [DecidableEq V]
    (G : SignedGraph V E) : Prop :=
  ∃ o : G.Orientation, ∃ f : E → ℤ, o.IsNowhereZeroFlow f

/-- Every edge has two distinct half-edges. -/
inductive HalfEdge (E : Type) where
  | firstHalf (e : E)
  | secondHalf (e : E)
  deriving DecidableEq

/-- The edge containing a given half-edge. -/
def HalfEdge.edge : HalfEdge E → E
  | HalfEdge.firstHalf e => e
  | HalfEdge.secondHalf e => e

/-- The vertex incident with a half-edge in G. -/
def HalfEdge.end (h : HalfEdge E) (G : SignedGraph V E) : V :=
  match h with
  | HalfEdge.firstHalf e => G.firstEnd e
  | HalfEdge.secondHalf e => G.secondEnd e

/-- Two distinct half-edges incident with `v`, chosen for uncontraction. -/
structure SignedGraph.Split (G : SignedGraph V E) (v : V) where
  h : HalfEdge E
  h' : HalfEdge E
  distinct : h ≠ h'
  at_h : h.end G = v
  at_h' : h'.end G = v

/-- Move the two chosen half-edges to a new vertex, keeping all edge signs. -/
def SignedGraph.splitVertex [DecidableEq E] (G : SignedGraph V E) (v : V)
    (s : G.Split v) : SignedGraph (Option V) E where
  firstEnd e :=
    -- if the first half of e is chosen half-edge then make incident to v' (none)
    if s.h = HalfEdge.firstHalf e ∨ s.h' = HalfEdge.firstHalf e then none
    else some (G.firstEnd e) -- otherwise keep incidence
  secondEnd e :=
    -- if the second half of e is chosen half-edge then make incident to v' (none)
    if s.h = HalfEdge.secondHalf e ∨ s.h' = HalfEdge.secondHalf e then none
    else some (G.secondEnd e) -- otherwise keep incidence
  negative := G.negative

/-- Uncontract at `v` by joining it to the new vertex with a positive edge. -/
def SignedGraph.uncontract [DecidableEq E] (G : SignedGraph V E) (v : V)
    (s : G.Split v) : SignedGraph (Option V) (Option E) :=
  let H := G.splitVertex v s
  { firstEnd := fun
      | none => some v
      | some e => H.firstEnd e
    secondEnd := fun
      | none => none
      | some e => H.secondEnd e
    negative := fun
      | none => false
      | some e => H.negative e }
