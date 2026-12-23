# Comparison/Naturality

The interpretation of the language is natural in the type of objects.

The outer language can be read in any graph with a composition.  Given a map
between two graphs, or only a relation between their arrows that is closed
under composition, `Relation` proves that every type, term, and conversion
of the language respects it.  So a cell in one graph can be compared with
the same cell in another; every restriction of a cone to a smaller cone, to
a face, or to a top simplex is such a comparison.  At the bodies of the
cells the relation is the graph of an equivalence (`IdentityTowers`).  The
subfolders apply this to the hypotheses of the comparison of SST≤ N with
Dep≤ N: that the part of a cone away from the top object is the smaller cone
(R1), and that the part at the top object is a product (R2).  Start with
`Relation`, then `Elements` and `RestParts`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Relation`](Relation.agda) | Every type, term, and conversion of the outer language preserves a relation between two graphs that lies over a map of objects and is closed under composition. |
| [`IdentityTowers`](IdentityTowers.agda) | If the relation of arrows is the graph of an equivalence on every hom-type, then so is the naturality relation at every identity tower. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Triangles`](Triangles/README.md) | Naturality along a composite of two maps is the composite of the naturalities. |
| [`Elements`](Elements/README.md) | Pointwise cells are cells of the interpretation over the category of elements. |
| [`RestParts`](RestParts/README.md) | Hypothesis (R1): the part of a cone that does not involve the top object is the smaller cone. |
| [`Squares`](Squares/README.md) | Squares of naturality relations, and dividing one relation by another. |
| [`TopParts`](TopParts/README.md) | Hypothesis (R2): the part at the top object is a product over the top simplices. |
| [`SecondPeel`](SecondPeel/README.md) | (R1) for the second peel, and the split hypotheses with everything but the cube filled in. |
