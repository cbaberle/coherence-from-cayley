# Recursion

The recursion step, oracles, and the canonical tower; Ax∞ as a theorem, and what becomes of it under weak excluded middle; the cutoffs; the Prop-null types.

The Cayley recursion defines structures of level n + 1 from those of level n: the new datum is a top cell that extends the homomorphism data the structure already provides for its Cayley map. `Step` has one step, `Oracles` and `CanonicalTower` supply the canonical structures on the strict targets, and `Structures` packages the result, with ∞-semicategories and ∞-functors, for the rest of the development. `TowerUniqueness` proves that the canonical structures are unique at every level (the statement Ax∞ of the paper), by counting dimensions, from the theorem in `UniformUniverse` that composition is the only polymorphic composition of functions. The other modules are consequences and limits of these results: the levels at which the tower stops, what happens under weak excluded middle, and the types for which the parametricity axiom holds without being assumed. Start with `Step` and `Structures`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Step`](Step.agda) | One step of the Cayley recursion: a structure of the next level is a structure of this level together with a top cell for its Yoneda map. |
| [`UniformUniverse`](UniformUniverse.agda) | Under the parametricity axiom, composition is the only polymorphic m-fold composition of functions between small types, for every natural number m at once. |
| [`Oracles`](Oracles.agda) | Oracles and partial canonical towers, polymorphic in the type of objects. |
| [`TowerUniqueness`](TowerUniqueness.agda) | There is exactly one canonical tower of every length: the statement Ax∞ is a theorem of homotopy type theory with the parametricity axiom. |
| [`TowerUniquenessClassical`](TowerUniquenessClassical.agda) | Under weak excluded middle, the first instance of Ax∞ implies a classical principle, and under excluded middle, Ax∞ holds. |
| [`CanonicalTower`](CanonicalTower.agda) | The canonical tower: a canonical structure of every level n on every graph of functions between families of types. |
| [`PropNullTypes`](PropNullTypes.agda) | The Prop-null types form a universe that satisfies the parametricity axiom in plain homotopy type theory, and the axiom holds for all small types exactly when every small type is Prop-null. |
| [`Structures`](Structures.agda) | Semicategory structures of level n, ∞-semicategory structures, and ∞-functor data, for graphs with a fixed type of objects. |
| [`Cutoffs`](Cutoffs.agda) | Bounds on the hom-types, or on the length of composable words, make the tower of structures stop at a finite level. |
| [`CutoffsWords`](CutoffsWords.agda) | On a graph with no composable words longer than L + 2, an ∞-semicategory structure is the same as a structure of level L. |
