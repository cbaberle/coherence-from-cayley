# Correctness/Induction

The interface that the induction carries, its base case, its step, and the assembly.

`Interface` lists what the induction carries from one level to the next: correctness itself, an explicit equivalence between relational data and homomorphisms, the canonical cells of the strict targets, and the data for the evaluation lemma. `BaseCase` provides this at level 0 and `NextLevel` at level k + 1. The main step is `CoreLemma`, which identifies homomorphisms between cells with relational cells at every level; the parametricity axiom enters there, through `CylinderLemma`. `Assembly` runs the induction. Start with `Interface`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`DependentHoms`](DependentHoms.agda) | Dependent homs can be transferred along a change of the family of structures, and the decomposition of homs of two-layer structures is natural in it. |
| [`Interface`](Interface.agda) | What the induction for the correctness theorem carries from each level to the next, at a fixed type of objects. |
| [`BaseCase`](BaseCase.agda) | The base case of the induction: at level 0, structures are composition laws, homomorphisms are functoriality witnesses, and top cells are associators. |
| [`CylinderLemma`](CylinderLemma.agda) | Every section of a cell type over all collages is the normal form of exactly one datum on the codomain and the fibres of the map. |
| [`Assembly`](Assembly.agda) | Correctness at every level follows from the inductive step by outer induction, and the canonical oracle at each level is the explicit one. |
| [`CoreLemma`](CoreLemma.agda) | The core lemma at every level: homomorphisms between fillers of the next cell, over an explicit homomorphism of the structures below, are the relational cells. |
| [`NextLevel`](NextLevel.agda) | The inductive step: the parts of the interface at level k + 1, from the interface at level k for every type of objects. |
| [`ClauseCompatibility`](ClauseCompatibility.agda) | The hom data that a structure provides for its Cayley map and the data that the evaluation lemma produces for it agree, at every level. |
