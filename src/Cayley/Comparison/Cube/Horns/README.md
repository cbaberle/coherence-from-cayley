# Comparison/Cube/Horns

Horns extended by one edge, and how they are read; shared by the chains.

A horn is what a wedge leaves once its top cells are forgotten; here it is
extended by the edge {2,3}, so that it holds all the lower data of a third
face.  Read back, a path of extended horns is the middle piece of κ, between
a canonical end E and a given end Ξ.  The folder proves that the horn of the
given faces reads back as the given lower data (`Step05`, `Step08`, and
`Step10` for the three edges; `Step16` and `Step17` for the whole horn), and
that the reading, the horns, and their paths project from each level to the
one below (`Step18` to `Step26`).  From these projections come κ′ and the
condition N3 (`Step14`, `Step27`).  Everything holds for a general chain, and
`Chain1` and `Chain2` apply it.  Start with `Step11` and `Step13`.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | At the edge {0,2}, the values read back over an extended context lie over those below, and their new components are coercions of the closure's labels. |
| [`Step02`](Step02.agda) | Read from a chain's model back to a face, the new labels of an edge move by coercions. |
| [`Step03`](Step03.agda) | At the edge {0,2} of any graph chain, the values read back one level up project to those of the level below. |
| [`Step04`](Step04.agda) | At the edge {0,2} of any graph chain, the new components of the values read back one level up are coercions of the closure's labels. |
| [`Step05`](Step05.agda) | At the edge {0,2} of any graph chain, reading back a built closure returns, up to coercions, the naturality data that it was built from, at every level. |
| [`Step06`](Step06.agda) | At the edges {2,3} and {0,3}, the values read back over an extended context have new components that are coercions of the closure's labels. |
| [`Step07`](Step07.agda) | At the edge {2,3} of any graph chain, the values read back one level up lie over those below, with coercions of labels as new components. |
| [`Step08`](Step08.agda) | At the edge {2,3} of any graph chain, reading back a built closure returns, up to coercions, the naturality data that it was built from, at every level. |
| [`Step09`](Step09.agda) | At the edge {0,3} of any graph chain, the values read back one level up lie over those below, with coercions of labels as new components. |
| [`Step10`](Step10.agda) | At the edge {0,3} of any graph chain, reading back a built closure returns, up to coercions, the naturality data that it was built from, at every level. |
| [`Step11`](Step11.agda) | Horns extended by the edge {2,3}, for chains 1 and 2: third faces and wedges have them, and those of a tetrahedron agree. |
| [`Step12`](Step12.agda) | The vertex values at which the three edge readings of a triangle are glued are the readings of the closure's own vertices. |
| [`Step13`](Step13.agda) | The reading of an extended horn as lower data; at the horn of a closure it is the canonical side of that closure. |
| [`Step14`](Step14.agda) | For arbitrary data, κ′ and the condition N3 follow once the three pieces of κ, one level up, project to those of the level below. |
| [`Step15`](Step15.agda) | Lower data glued from three edges are the given lower data as soon as the edges' values are, if the vertex paths come from outer paths. |
| [`Step16`](Step16.agda) | At any graph chain, lower data glued from the readings of three built faces are the naturality data from which the faces were built. |
| [`Step17`](Step17.agda) | At any graph chain, an extended horn whose edges come from built faces reads back as the naturality data of those faces. |
| [`Step18`](Step18.agda) | The path from a given wedge's extended horn, read back, to its lower data passes to the level below, along any step of the wedge. |
| [`Step19`](Step19.agda) | The given end Ξ passes to the level below at a state, given its step at the projected triangles and the state's own step, for arbitrary data. |
| [`Step20`](Step20.agda) | A criterion, for arbitrary data, for the canonical end of κ at one level to project to the canonical end of the level below. |
| [`Step21`](Step21.agda) | One context extension up, the extended horns of the third faces, wedges, and tetrahedra of chains 1 and 2 project to those below. |
| [`Step22`](Step22.agda) | At any chain model, the path from the canonical extended horn to the given one projects to the path of the level below. |
| [`Step23`](Step23.agda) | A reading that is glued from three edges along vertex paths commutes with projecting to the level below, for arbitrary data. |
| [`Step24`](Step24.agda) | For the lower data of a triangle of graphs, the glued reading over an extended context projects to the glued reading over the context. |
| [`Step25`](Step25.agda) | At any graph chain, the vertex and edge values of an extended horn, read back one level up, project to those below, and so do the glued data. |
| [`Step26`](Step26.agda) | At any graph chain, the reading of extended horns commutes with projecting to the level below. |
| [`Step27`](Step27.agda) | At any graph chain, the condition N3 holds in the form that the coherence step takes, as soon as it holds for κ split into lower data and cells. |
| [`Step28`](Step28.agda) | The three given triangles of a state step from level to level as one path, and what is computed from them follows along that path. |
| [`Step29`](Step29.agda) | The two proofs that chain 1's base reading commutes with projecting to the level below are equal. |
| [`Step30`](Step30.agda) | For arbitrary data, the given end Ξ is natural in the state's value, along the path from the next state's value to the step's. |
