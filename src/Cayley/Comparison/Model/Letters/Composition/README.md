# Comparison/Model/Letters/Composition

Composition of arrows in the model.

Composition of arrows in the model, at vertices, edges, and triangles.  Each
dimension composes the labels by the operation already at hand (composition in
a graph, in the naturality relation, and in the ternary relation), and must
then show that the boundary of a composite is the composite of the boundaries.
At triangles this is a separate statement, the transfer, proved in `Step03`.
All steps are carried out over arbitrary object and arrow types, because over
the actual ones the checker would unfold them; `Main` instantiates the result.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Composition of arrows in the simplicial model, at vertices, edges, and triangles. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Section`](Section.agda) | Composition of arrows at vertices and edges, for the arrow type of Letters.Base: that of the graphs, and that of the naturality relation. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The composite of a generic pair of arrows at vertices and edges, over any object and arrow types given up to dimension 1. |
| [`Step02`](Step02.agda) | The composite of a generic pair of arrows at triangles, from a composition of triangle labels and an equality of boundaries (the transfer). |
| [`Step03`](Step03.agda) | The transfer at triangles: the boundary of the composite of a generic pair is the composite of the two boundaries. |
| [`Step04`](Step04.agda) | Moving the edges of a triangle to the triangle's own vertices commutes with composition in the naturality relation. |
| [`Step05`](Step05.agda) | Composition of arrows at triangles, from the composition of the ternary relation. |
