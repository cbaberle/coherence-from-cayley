# Comparison/Cube/GivenTriangles

The triangles that naturality supplies, in the form the chains expect.

Naturality supplies its triangles of arrows and cells in its own form, and
the simplicial model reads them in a canonical one.  This folder compares the
two at the twelve triangles of the three chains.  `CanonicalPoints` reduces
the comparison to one equation for each composable pair, `ClosureCondition`
and `ClosureConditionFaces` prove it, and the steps carry the data from one
form to the other.  Start with `CanonicalPoints` and `Step01`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`CanonicalPoints`](CanonicalPoints.agda) | A given relation on triangles of arrows agrees with the canonical one once a single equation holds for each composable pair, if it has unique quotients. |
| [`CanonicalPointsReductions`](CanonicalPointsReductions.agda) | Two computations with paths that evaluate the comparison of CanonicalPoints, for the two forms that a given triangle relation takes in the cube. |
| [`ClosureCondition`](ClosureCondition.agda) | The equation that CanonicalPoints asks for holds at a triangle of a graph chain as soon as it holds when all composites agree strictly. |
| [`ClosureConditionFaces`](ClosureConditionFaces.agda) | At ten of the twelve triangles of the cube's chains, the given relation on triangles of arrows satisfies the closure condition, so it agrees with the canonical one. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | To carry triangles of cells from one choice of naturality data to another, it is enough to compare the data pointwise at the three edges and at the triangle relation. |
| [`Step02`](Step02.agda) | At each edge of the three chains, the naturality data supplied by the earlier folders agree pointwise with the graph data that the simplicial model uses. |
| [`Step03`](Step03.agda) | The given triangles at (c, T, T′) and (U, T, T′) are carried to the canonical ones of the model. |
| [`Step04`](Step04.agda) | The given triangle relation at (U, U′, T′), a face of chain 3, agrees with the model's, along paths between their data at the three edges. |
| [`Step05`](Step05.agda) | When triangles of cells move along paths of naturality data, as in Step01, so do the triangles of values over them, and moving there and back is the identity. |
| [`Step06`](Step06.agda) | At the faces of the three chains through L, except (L, U, U′), the given triangle relation agrees with the model's, along paths at the three edges. |
| [`Step07`](Step07.agda) | Carrying a triangle of cells to the canonical form and back is the identity, if this holds for each of the two moves that make up the passage. |
| [`Step08`](Step08.agda) | Carrying the triangle (L, T, T′) to the model's canonical form and back is the identity, in chains 1 and 2. |
| [`Step09`](Step09.agda) | The triangle relation at (L, U, U′) that hypothesis (R2) supplies agrees with the model's, along paths at the three edges. |
