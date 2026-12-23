# Comparison/Cube/Agreement

The agreement of two naturality relations at one cell.

At one cell we need a naturality relation along the map T → T′ that fits the
triangles with the small cone c and with the label cone U.  Each triangle
determines the relation on part of the words, by division, and the two
parts overlap at the words that start in the lower data L.  `Agreement` shows
that they agree there, given two transfers of triangles; start there.
`Division` is the division that this needs, and `Main` checks the facts about
the actual graphs.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The small cone c, the label cone U, and the lower data L embed in the model T at a face; c and U cover its objects, and meet in L. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Division`](Division.agda) | A naturality relation can be divided by another along an embedding of graphs with decidable image, even if letters lead out of the image. |
| [`WordTriangles`](WordTriangles.agda) | Two naturality relations that complete the same two sides of a triangle of cells agree at every word that starts in the image of the first map. |
| [`Agreement`](Agreement.agda) | At one cell there is a naturality relation along T → T′ that fits the triangles from c and from U at once, given two transfers of triangles. |
| [`AgreementDivided`](AgreementDivided.agda) | The agreement at one cell, with the division of the triangle (c, T, T′) carried out instead of assumed. |
| [`DivisionInstance`](DivisionInstance.agda) | The small cone embeds in the model at a face, with decidable image and bijective letters, as the division of the triangle (c, T, T′) needs. |
