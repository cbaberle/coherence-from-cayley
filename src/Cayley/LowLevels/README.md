# LowLevels

Correctness at level 1, a check of the general homomorphism principle against it, and why oracles are polymorphic in the type of objects.

At levels 1, 2, and 3 the structures of the recursion are identified explicitly, without the syntax used for the general theorem. `Level1` treats level 1, where a structure is a composition law with an associator, and the subfolders treat levels 2 and 3 and the associahedra themselves. `FixedObjectsObstruction` and `PolymorphicLoops` explain why the canonical structures have to be polymorphic in the type of objects, and `GlueCompositionLaws` checks the general structure-homomorphism principle against the direct proof in `Level1`. Start with `Level1`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Level1`](Level1.agda) | Correctness at level 1: a structure of level 1 on a graph is a composition law with an associator. |
| [`FixedObjectsObstruction`](FixedObjectsObstruction.agda) | If oracles were not polymorphic in the type of objects, the uniqueness of the first canonical oracle would force every global 2-loop of the type of objects to be trivial. |
| [`GlueCompositionLaws`](GlueCompositionLaws.agda) | The structure-homomorphism principle for composition laws also follows from the general principle for glue types. |
| [`PolymorphicLoops`](PolymorphicLoops.agda) | Under the parametricity axiom, a 2-loop at every point of every type, chosen polymorphically, is trivial. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Level2`](Level2/README.md) | Correctness at level 2. |
| [`Level3`](Level3/README.md) | Correctness at level 3: its core lemma, its two clauses, and the evaluation of J₄ to Mac Lane's K₅. |
| [`Cells`](Cells/README.md) | K₄, K₅, and K₆ computed by hand from the Cayley translation, and their facets. |
