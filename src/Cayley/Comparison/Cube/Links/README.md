# Comparison/Cube/Links

From the given faces to the coherence condition.

The coherence condition compares lower data that are read back from closures,
whereas the given wedges live in the simplicial model.  This folder connects
the two.  Reading a closure back depends only on its boundary (`Step01`,
`Step02`), and is glued from the readings of its three edges (`Step03`,
`Step04`), so that a path of lower data can be made edge by edge.  `Step05` to
`Step08` supply what the horns of the given wedges need, above all that the
relevant paths come from outer equalities, and so are unique.  Start with
`Step03`.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The lower data that a closure gives, when it is read back, depend only on its vertex and edge labels, not on its top cell. |
| [`Step02`](Step02.agda) | At the third face of any graph chain, the lower data read back from a closure depend on the closure only through its boundary. |
| [`Step03`](Step03.agda) | Reading a closure back commutes with restriction to an edge: its lower data are the readings of its three edges, glued at the vertices. |
| [`Step04`](Step04.agda) | At the third face of any graph chain, the canonical side of a closure is glued from the readings of its three edges. |
| [`Step05`](Step05.agda) | The operations that build given wedges preserve paths that come from outer ones, together with their witnesses, and such paths are unique. |
| [`Step06`](Step06.agda) | At each of the four faces, the closure built over an extended context projects to the one below by a path that comes from an outer path. |
| [`Step07`](Step07.agda) | At the edges {0,2} and {0,3} of chains 1 and 2, the third face and the apex faces move the given relations along the same paths. |
| [`Step08`](Step08.agda) | An equivalence is injective. |
