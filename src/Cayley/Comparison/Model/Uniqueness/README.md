# Comparison/Model/Uniqueness

A cell in the model is determined by its restriction to a smaller face.

A value over a face of the simplex may be determined by its value at the
first vertex (FC), or by its restriction to the face without that vertex
(UC); `Statement` defines both.  `Main` proves UC for every cell, at a face
where objects and arrows satisfy FC and where restriction is an embedding on
arrows.  The proof goes along the shape of a cell: Π-types (`Step03` to
`Step05`), whose domain needs FC, and at the bottom an identity type
(`Step01`, `Step11`).  The remaining steps transfer the properties along
substitution and conversion.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | A cell over a face of the simplex is determined by its restriction to the face without the first vertex, under hypotheses on objects and arrows there. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`FundamentalTheorem`](FundamentalTheorem.agda) | The fundamental theorem of identity types: a family with a given point and a contractible total space is equivalent to the paths from its base point. |
| [`Statement`](Statement.agda) | Two uniqueness properties: a value over a face is determined by its first vertex (FC), or by its restriction to the face without that vertex (UC). |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The total space of a based path type over a face of the simplex is contractible, and a fibrewise map between two such families over an embedding is an equivalence. |
| [`Step02`](Step02.agda) | Substitution into a type preserves UC, the property that a value over a face is determined by its restriction to the face without the first vertex. |
| [`Step03`](Step03.agda) | Squares of types in which the maps between fibres are equivalences, and a criterion for extending such a square by one more layer. |
| [`Step04`](Step04.agda) | At the faces through the first vertex, a function is a family, indexed by the argument's value there, of values of the codomain. |
| [`Step05`](Step05.agda) | If A is determined by the first vertex of a face, and B by the face without it, then the Π-type Π A B is determined by the face without it. |
| [`Step06`](Step06.agda) | Substitution into a type preserves FC, the property that a value over a face is determined by its value at the first vertex, stated level by level. |
| [`Step07`](Step07.agda) | Over a face where values are determined by the first vertex, restriction to the face without it is an embedding, if it is one over the edge {0,1}. |
| [`Step08`](Step08.agda) | If values are determined by the first vertex of a face at each dimension separately, then so are whole values over the face. |
| [`Step09`](Step09.agda) | If values over a face are determined by the face without its first vertex, then restriction to that face is an embedding. |
| [`Step10`](Step10.agda) | Conversion of types preserves UC, the property that a value over a face is determined by its restriction to the face without the first vertex. |
| [`Step11`](Step11.agda) | Identity types over A are determined by the face without its first vertex, if restriction to that face is an embedding on A. |
