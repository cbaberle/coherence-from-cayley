# LowLevels/Level2

Correctness at level 2.

A structure of level 2 is a composition law with an associator and a filler of Mac Lane's pentagon. A top cell at level 2 is a homomorphism between two associators, over an explicit homomorphism of composition laws (`Base`). The core lemma identifies such homomorphisms with fillers of a hexagon, and at the Cayley map the hexagon, evaluated at one more arrow, is the pentagon. `Oracle` shows that the canonical associator is unique. Start with `Correctness`, for the statement, and then read `Base` and `CoreLemma`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Oracle`](Oracle.agda) | There is only one oracle at level 1: every associator of function composition that is polymorphic in all of the types involved is trivial. |
| [`Base`](Base.agda) | Homomorphisms of composition laws along a map of graphs are its functoriality witnesses, by an equivalence whose forward map is explicit. |
| [`Explicit`](Explicit.agda) | A top cell at level 2 is a dependent hom of associators, from the associator of the structure to the trivial one of the strict target. |
| [`AssociatorTransport`](AssociatorTransport.agda) | Transporting an associator along the path of graphs that univalence gives for an equivalence is conjugation by the equivalence. |
| [`GlueAssociators`](GlueAssociators.agda) | Associators of a composition law in normal form at the collage are the sections of a glue type of paths. |
| [`CoreLemma`](CoreLemma.agda) | The core lemma at level 2: along any map of graphs, homomorphisms between associators are fillers of the hexagon. |
| [`Correctness`](Correctness.agda) | Correctness at level 2: a structure of level 2 on a graph is a composition law with an associator and a filler of Mac Lane's pentagon. |
