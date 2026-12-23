# Comparison/Cube/SharedFace

The two tetrahedra agree on the face they share.

The tetrahedra of chains 1 and 2 share the triangle (L, T, T′), and each gives
a transfer of triangles into it.  The two transfers agree at the relation that
the induction builds, whatever they are.  `Step01` is the argument in abstract
form and the place to start, `Step03` applies it to the triangles of cells,
and `Main` states the result at every level, state, and face.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | At every level, state, and face, the two transfers of triangles agree on the face (L, T, T′) that chains 1 and 2 share. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Two transfers into a shared triangle agree at the relation that the agreement builds, whatever the transfers are; in abstract form. |
| [`Step02`](Step02.agda) | The agreement of two relations at a word rooted in L comes with an agreement of their triangles, as one path in a contractible type. |
| [`Step03`](Step03.agda) | Two transfers into the triangle (L, T, T′) agree at the relation that the agreement at a cell builds, whatever the transfers are. |
| [`Step04`](Step04.agda) | Two transfers into the triangle (L, T, T′) agree at the relation that the step of Tower.State builds, on the cube's own graphs. |
