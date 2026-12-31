# Nowhere-Zero Flows in Signed Graphs

A Lean 4 formalization of a result from my research on Bouchet's
6-flow conjecture, using Mathlib.

**Author:** Kathryn Nurse, PhD

**Status:** Lemma 2.2 formally verified.

## Background

Bouchet's 6-flow conjecture asserts that every flow-admissible
signed graph admits a nowhere-zero 6-flow.

This project formalizes a structural result concerning the
preservation of flow-admissibility under vertex splitting and
uncontraction.

The result appears as Lemma 2.2 in my paper:

Kathryn Nurse, *Bouchet's conjecture for cyclically 5-edge-connected,
cubic signed graphs* (2026).

[Read the paper on arXiv](https://arxiv.org/abs/2601.05692)

## Main result

Let $G$ be a flow-admissible signed graph and let $v$ be a vertex
of $G$. Choose two distinct half-edges incident with $v$ and move
them to a new vertex $v'$. Add a positive edge $f$ joining $v$
and $v'$, obtaining a signed graph $G'$.

Then at least one of $G'$ and $G'-f$ is flow-admissible.

The original statement assumes that $v$ has degree at least four.
The formalization establishes that this hypothesis is unnecessary.

## Proof overview

Fix a nowhere-zero integer flow on $G$ and retain the orientation
and flow values of the original edges after splitting.

Let $a$ be the boundary at the new vertex $v'$.

- If $a=0$, the inherited flow is a nowhere-zero flow on $G'-f$.
- If $a\neq 0$, orient the new edge from $v$ to $v'$ and assign
  it the value $a$, restoring flow conservation at both vertices.

## Project structure

### [Basic.lean](Bouchet/Basic.lean)

- Signed graphs allowing parallel edges and loops
- Orientations and edge signatures
- Integer flows and nowhere-zero flows
- Flow-admissibility
- Half-edges, vertex splitting and uncontraction

### [Lemma2_2.lean](Bouchet/Lemma2_2.lean)

- Transport of orientations under vertex splitting
- Preservation of boundary contributions
- Extension of orientations and integer-valued functions
- Formal proof of the main result

## Formal verification

The main theorem is:

```lean
theorem uncontract_or_split_maintains_flowAdmissibility
    (hG : G.FlowAdmissible) (s : G.Split v) :
    (G.uncontract v s).FlowAdmissible ∨
    (G.splitVertex v s).FlowAdmissible
```

The proof contains no `sorry` declarations and depends only on
the following standard Lean axioms:

- `propext`
- `Classical.choice`
- `Quot.sound`

## Building the project

The project uses Lean 4 and Mathlib, with versions specified in
`lean-toolchain` and `lakefile.toml`.

With Lean and Lake installed, run:

```bash
lake exe cache get
lake build
```

## AI assistance

I developed this formalization with assistance from ChatGPT while
learning Lean 4. The underlying mathematical result and proof are
from my own research. ChatGPT assisted with the design of the Lean
definitions, proof development and debugging.

The completed formal proof has been checked by the Lean kernel.