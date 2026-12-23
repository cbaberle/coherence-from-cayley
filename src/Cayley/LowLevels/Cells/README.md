# LowLevels/Cells

K₄, K₅, and K₆ computed by hand from the Cayley translation, and their facets.

The coherence cells of the paper are iterated Cayley translations of associativity. Here K₄, K₅, and K₆ are computed in this way, clause by clause, as ordinary types and without the syntax of `Correctness`. `K5Comparison` shows that the K₅ obtained is Mac Lane's, so that correctness at levels 2 and 3 holds with these cells (`Correctness`). `Facets` and `FacetsK6` match the faces with the facets of the associahedra. Start with `K4K5K6`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Facets`](Facets.agda) | Every facet of the associahedron K_{n+1} arises exactly once, either as the new top face or from a facet of K_n. |
| [`Squares`](Squares.agda) | The operations on squares that the Cayley translation needs: pasting, and the naturality of a family of maps along a path. |
| [`K4K5K6`](K4K5K6.agda) | The cells K₄, K₅, and K₆, computed as iterated Cayley translations, clause by clause. |
| [`FacetsK6`](FacetsK6.agda) | The faces of K₅ and K₆ that combine several facets split into pastings of single facets, so that the fourteen facets of K₆ each appear once. |
| [`Bracketings`](Bracketings.agda) | Every bracketing of a composable word of arrows has a path to its right normal form, defined by recursion on the bracketing. |
| [`K5FromK4`](K5FromK4.agda) | Mac Lane's K₅ is the Cayley translation of the pentagon, face by face. |
| [`K5Comparison`](K5Comparison.agda) | The K₅ computed from the Cayley translation is equivalent to Mac Lane's K₅, the one with which correctness at level 3 is stated. |
| [`Correctness`](Correctness.agda) | Correctness at levels 2 and 3 holds with the cells K₄ and K₅ computed from the Cayley translation. |
