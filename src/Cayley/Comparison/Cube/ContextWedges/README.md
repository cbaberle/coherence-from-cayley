# Comparison/Cube/ContextWedges

The given faces of chains 1 and 2 over a context and how their edges agree, with the general lemmas that chain 3 also uses.

A wedge consists of the two given faces through the apex of a chain,
together with their shared edge.  Each face is read into the chain's model
separately, so one has to show that two readings agree at the edge that
their faces share.  This holds because every comparison involved only
coerces the labels of an edge, and two coercions of one value are equal
(`Step01` to `Step11` for chain 3's pattern of faces, `Step25` to `Step29`
for that of chains 1 and 2).  `Step17` and `Step18` show how a contractible
type of wedges determines the third face, compatibly with the levels, and
`Step19` and `Step30` supply the wedges.  `Step36` proves that the wedges of
chains 1 and 2 are contractible at every level.  Start with `Step17`, then
`Step10`.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Restricting the model to a face moves each label of an edge by a coercion, also when the context is extended by one type. |
| [`Step02`](Step02.agda) | A built edge closure has as labels coercions of the naturality values at that edge and its vertices. |
| [`Step03`](Step03.agda) | The comparison between a chain's model and its face, kept opaque under one name, moves the labels of an edge by coercions at every face. |
| [`Step04`](Step04.agda) | Passing from the model of naturality data to a face's own model moves the labels of an edge by coercions. |
| [`Step05`](Step05.agda) | At the face {0,1,2} of any graph chain, naturality data over the face give a closure of the chain's own model there. |
| [`Step06`](Step06.agda) | At the face {0,1,2} of any graph chain, the labels of a built closure at the edges {0,2} and {1,2} are coercions of the naturality values. |
| [`Step07`](Step07.agda) | At the face {0,2,3} of any graph chain, the labels of a built closure at the edges {0,2} and {2,3} are coercions of the naturality values. |
| [`Step08`](Step08.agda) | At the face {1,2,3} of any graph chain, the labels of a built closure at the edges {1,2} and {2,3} are coercions of the naturality values. |
| [`Step09`](Step09.agda) | Two edge closures over an extended context are equal if their bases are, and if their labels are coercions of the same three values. |
| [`Step10`](Step10.agda) | For chain 3's face pattern, two faces that agree at their shared edge over a context agree there over an extended context. |
| [`Step11`](Step11.agda) | For chain 3's face pattern, two faces built from related naturality data agree at their shared edge, at every level. |
| [`Step12`](Step12.agda) | The reading of a given triangle at a face, which first moves it and then builds a closure, commutes with projecting to the level below. |
| [`Step13`](Step13.agda) | Chain 3's three given faces meet in three edges and the vertex 2: the restrictions to these, and the outer equalities between different ways to restrict. |
| [`Step14`](Step14.agda) | At the faces {1,2,3}, {0,2,3}, and {0,1,2}, the closure built over an extended context projects to the closure built over the context. |
| [`Step15`](Step15.agda) | At the face {0,1,3} of any graph chain, naturality data give a closure of the chain's own model, and such closures are read back. |
| [`Step16`](Step16.agda) | At the face {0,1,3} of any graph chain, the labels of a built closure at the edge {0,3} are coercions of the naturality values. |
| [`Step17`](Step17.agda) | Over a base, a contractible type of wedges determines the third face with a path between horns; one level up, both project to the level below. |
| [`Step18`](Step18.agda) | In a tower of wedges, the third face's horn path at one level, projected along a wedge step, is the horn path of the level below. |
| [`Step19`](Step19.agda) | Chain 3's wedges, third faces, and horns, at any context of the model: the restriction maps between them, their squares, and their coherences. |
| [`Step20`](Step20.agda) | At the face {0,1,3}, the closure built over an extended context projects to the closure built over the context. |
| [`Step21`](Step21.agda) | The given apex triangles of chains 1 and 2 are read as closures of the chains' own models at the faces {0,1,2} and {0,1,3}, at every level. |
| [`Step22`](Step22.agda) | The base triangles of chains 1 and 2 are read as closures of the chains' models at every level, and the readings step from level to level. |
| [`Step23`](Step23.agda) | The path between two naturality packages depends only on the pointwise values of its data, not on how those data are defined. |
| [`Step24`](Step24.agda) | At the edge {1,3} of chains 1 and 2, the two faces that share it move the given relation along the same path. |
| [`Step25`](Step25.agda) | At the face {0,1,3} of any graph chain, the labels of a built closure at the edges {0,1} and {1,3} are coercions of the naturality values. |
| [`Step26`](Step26.agda) | At the face {0,1,2} of any graph chain, the labels of a built closure at the edge {0,1} are coercions of the naturality values. |
| [`Step27`](Step27.agda) | At the face {1,2,3} of any graph chain, the labels of a built closure at the edge {1,3} are coercions of the naturality values. |
| [`Step28`](Step28.agda) | For the face pattern of chains 1 and 2, two faces that agree at the edge {0,1} or {1,3} over a context agree there over an extended context. |
| [`Step29`](Step29.agda) | For the face pattern of chains 1 and 2, two faces built from related naturality data agree at the edges {0,1} and {1,3}, at every level. |
| [`Step30`](Step30.agda) | The wedges, third faces, and horns of chains 1 and 2, at any context of the model: the restriction maps, their squares, and their coherences. |
| [`Step31`](Step31.agda) | Two faces that agree at the edge {0,1} of the standard 3-face, in one spelling of the context, agree there at any 3-face, in another spelling. |
| [`Step32`](Step32.agda) | Agreements at the edges {1,2} and {1,3} carry over to any 3-face, and a wedge whose agreements come from outer paths is coherent at the vertex 1. |
| [`Step33`](Step33.agda) | One context extension up, the wedges, horns, and tetrahedra of chains 1 and 2 project to those of the level below. |
| [`Step34`](Step34.agda) | At any chain model, the wedges of chains 1 and 2 over a base are contractible at every level. |
| [`Step35`](Step35.agda) | In chains 1 and 2, a cell over the edge {0,1} is determined by its value at the vertex 1, at every level. |
| [`Step36`](Step36.agda) | The wedges of chains 1 and 2 are contractible at every level, for the cube's own chain models. |
