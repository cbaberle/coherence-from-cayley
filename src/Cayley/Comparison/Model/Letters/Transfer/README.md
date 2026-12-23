# Comparison/Model/Letters/Transfer

Composition over a chain of three maps, above level 3.

Over a chain of three maps, arrows also have a label at the tetrahedron
itself, a face of dimension 3.  This folder composes such arrows.  `Step01`
reduces the composition to three inputs: how boundaries compose, that the
canonical arrows respect this, and that the boundary of a composite is the
composite of the boundaries (the transfer).  `Step04` supplies the first input
and `Main` the third; the second is proved for the cube's chains in
`Cube/ChainModels`.  Much of the length comes from moving one statement
between two spellings that the checker cannot compare directly.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | At a 3-face, the boundary of a composite is the composite of the boundaries, in the spelling that the composition above level 3 asks for. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Composition of arrows at faces of dimension 3, given a composition of boundaries that is compatible with the canonical arrows. |
| [`Step02`](Step02.agda) | Composition of arrows over a chain of three maps, at every level of the arrow type. |
| [`Step03`](Step03.agda) | Composition of arrows over a chain of three maps, from its three inputs at the single face of dimension 3. |
| [`Step04`](Step04.agda) | How the boundaries of two composable arrows compose at a 3-face: at the vertices, then at the edges, then at the triangles. |
| [`Step05`](Step05.agda) | The composition of boundaries at a 3-face, for the arrow type over a chain and its compositions at vertices, edges, and triangles. |
| [`Step06`](Step06.agda) | Composition of arrows over a chain of three maps, in the form in which the cube's chain models use it. |
| [`Step07`](Step07.agda) | An equality of two boundaries at a 3-face, assembled from equalities at its four vertices, six edges, and four triangles. |
| [`Step08`](Step08.agda) | At a 3-face, the edges of a boundary that is substituted into once or twice, as points of the total space of edge labels. |
| [`Step09`](Step09.agda) | At a 3-face, the triangles of a boundary that is substituted into once or twice, and those of a composite, as points of the total space of triangle labels. |
| [`Step10`](Step10.agda) | Outer equality between elements of a type in the second outer universe, and transport along it. |
| [`Step11`](Step11.agda) | The identity face of a simplex, and the two unit laws of composition with it. |
| [`Step12`](Step12.agda) | The transfer's statement over free data and paths, so that its spelling at level 4 is reached by conversion. |
| [`Step13`](Step13.agda) | The transfer at a 3-face, vertices and edges: there the boundary of the composite is the composite of the boundaries. |
| [`Step14`](Step14.agda) | The transfer at a 3-face: the boundary of the composite of a generic pair is the composite of the boundaries, triangles included. |
