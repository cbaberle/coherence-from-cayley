# Comparison/Cube/Readings

Passing between points of the simplicial model and naturality data, in both directions.

In the simplicial model a triangle is the ternary naturality relation, up to
equality of types.  This folder uses that equality in both directions, at
the faces of a chain of graphs.  In one direction, naturality data over a
face build a closure (a point of a context) of the chain's model there
(`Step01`, `Step04`, `Step13`); this gives the readings of the base triangles
of chains 1 and 2 (`Step14`, `Step15`).  In the other direction, the top cell
of a closure is read back as a naturality cell, at a boundary computed from
the rest of the closure (`Step02`, `Step18`).  `Step08` has the legs, which
move the tower's third triangle (L, T, T′) onto the chains' own data.  Start
with `Step01`.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Naturality data over a triangle of graphs give a closure of the simplicial model at that triangle, built one context extension at a time. |
| [`Step02`](Step02.agda) | The top cell of a closure, over an extended context, is a cell of the ternary naturality relation, over data that do not mention that cell. |
| [`Step03`](Step03.agda) | At the face {1,2,3} of a chain of graphs, closures pass between the face's own model and the model in which triangles are naturality data. |
| [`Step04`](Step04.agda) | For every context of the language, naturality data over a triangle give a closure of the simplicial model, by recursion on the context. |
| [`Step05`](Step05.agda) | At the face {0,2,3} of any graph chain, naturality data over the face give a closure of the chain's own model there. |
| [`Step06`](Step06.agda) | Chain 1's model, (L, c, T, T′), in the form in which the readings at a general graph chain take their data. |
| [`Step07`](Step07.agda) | At chain 1's face {0,2,3}, the chain's composition, truncated to level 3, is the chain's own level-3 composition. |
| [`Step08`](Step08.agda) | The triangle (L, T, T′) of the tower's state can be moved onto the data of chains 1 and 2 at their face {0,2,3}, and back, for contexts and types. |
| [`Step09`](Step09.agda) | A built closure, restricted to an edge of its triangle, does not mention its top cell, nor, at the two edges through vertex 0, the value at the third edge. |
| [`Step10`](Step10.agda) | Passing from the model of naturality data to the face's own model commutes with restriction to a smaller face. |
| [`Step11`](Step11.agda) | At the face {1,2,3} of any graph chain, naturality data give a closure of the face's own model, for every context of the language. |
| [`Step12`](Step12.agda) | At chain 1, a closure in the general spelling of the chain's model is a closure in the tower's spelling. |
| [`Step13`](Step13.agda) | At the face {1,2,3} of any graph chain, naturality data over the face give a closure of the chain's own model there. |
| [`Step14`](Step14.agda) | Chain 1's base triangle (c, T, T′) is read as a closure of the chain's own model at its face {1,2,3}, at every level. |
| [`Step15`](Step15.agda) | Chain 2's base triangle (U, T, T′) is read as a closure of the chain's own model at its face {1,2,3}, at every level. |
| [`Step16`](Step16.agda) | The top cell of a closure, read as a naturality cell at a boundary that is computed from the rest of the closure. |
| [`Step17`](Step17.agda) | Passing from the face's own model to the model of naturality data commutes with forgetting the top level. |
| [`Step18`](Step18.agda) | At the face {0,2,3} of any graph chain, the top cell of a closure is read as a naturality cell, at a boundary that does not mention that cell. |
| [`Step19`](Step19.agda) | The third face {0,2,3} of a tetrahedron, and closures moved along the identification of a 3-face with the identity. |
