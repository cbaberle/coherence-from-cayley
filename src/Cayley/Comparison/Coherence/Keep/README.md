# Comparison/Coherence/Keep

The relation of (C) keeps the labels of a cone.

The data through a face θ keep labels: a cone related to c by them has at a
face σ the label that c has at θ ⊙ σ.  `Step01` proves this for the strict
restriction of table cones and reduces the general statement to the labels of
the cones themselves.  `Step03` is the main step, and `Step02` and `Step04`
identify the labels that the different parts of the assembly read.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The strict restriction of a table cone along a face ψ has at σ the label that the table cone has at ψ ⊙ σ. |
| [`Step02`](Step02.agda) | The label of a cone at a face, as the splitting of the Cayley side reads it, is the top data of the cone at the arrow for that face. |
| [`Step03`](Step03.agda) | The data through a face θ keep labels: a cone related to c by them has at σ the label that c has at θ ⊙ σ. |
| [`Step04`](Step04.agda) | The labels that the tower of the assembly reads are those that the splitting at a single level reads. |
