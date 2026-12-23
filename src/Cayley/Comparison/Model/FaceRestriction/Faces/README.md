# Comparison/Model/FaceRestriction/Faces

The same at each of the four closed faces: 012, 013, 023, and 123.

The restriction theorem at the four triangles of a tetrahedron, over any chain
of three maps.  For each triangle, `Table…` shows that the restricted types of
objects and arrows are those of the triangle's own model, `Maps…` shows the same
for the composition, and `Kit…` collects the triangle's model with the first
two comparisons.  `Main…` concludes that the points of any context at that
triangle are its points in the triangle's own model.  The triangle {1,2,3}
is the model case: its table is `FaceRestriction/Step13` and `Step14`, and the
other three follow its pattern.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Table012`](Table012.agda) | At the triangle {0,1,2} of a chain of three maps, the restricted object and arrow types are those of the triangle's own model. |
| [`Table013`](Table013.agda) | At the triangle {0,1,3} of a chain of three maps, the restricted object and arrow types are those of the triangle's own model. |
| [`Table023`](Table023.agda) | At the triangle {0,2,3} of a chain of three maps, the restricted object and arrow types are those of the triangle's own model. |
| [`Maps012`](Maps012.agda) | At the triangle {0,1,2} of a chain of three maps, the restricted composition of arrows is that of the triangle's own model. |
| [`Maps013`](Maps013.agda) | At the triangle {0,1,3} of a chain of three maps, the restricted composition of arrows is that of the triangle's own model. |
| [`Maps023`](Maps023.agda) | At the triangle {0,2,3} of a chain of three maps, the restricted composition of arrows is that of the triangle's own model. |
| [`Maps123`](Maps123.agda) | At the triangle {1,2,3} of a chain of three maps, the restricted composition of arrows is that of the triangle's own model. |
| [`Kit012`](Kit012.agda) | The triangle {0,1,2} in a chain of three maps, with its own model, and the comparison of the points of a context, given that of the compositions. |
| [`Kit013`](Kit013.agda) | The triangle {0,1,3} in a chain of three maps, with its own model, and the comparison of the points of a context, given that of the compositions. |
| [`Kit023`](Kit023.agda) | The triangle {0,2,3} in a chain of three maps, with its own model, and the comparison of the points of a context, given that of the compositions. |
| [`Kit123`](Kit123.agda) | The triangle {1,2,3} in a chain of three maps, with its own model, and the comparison of the points of a context, given that of the compositions. |
| [`Main012`](Main012.agda) | At the triangle {0,1,2} of a chain of three maps, the points of every context are its points in the triangle's own model. |
| [`Main013`](Main013.agda) | At the triangle {0,1,3} of a chain of three maps, the points of every context are its points in the triangle's own model. |
| [`Main023`](Main023.agda) | At the triangle {0,2,3} of a chain of three maps, the points of every context are its points in the triangle's own model. |
| [`Main123`](Main123.agda) | At the triangle {1,2,3} of a chain of three maps, the points of every context are its points in the triangle's own model. |
