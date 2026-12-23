# Comparison/Cube/GivenWedges

The two given apex faces of chain 1, and their level steps.

Chain 1 = (L, c, T, T′) has two given faces through its apex L: (L, c, T)
and (L, c, T′).  They come from two different squares of naturality
relations, so they do not share their edge (L, c) on the nose, and each has
its own step from one level of the tower to the next.  This folder moves
both faces onto one common edge, a normal form, and shows that they still
step from level to level over one step of that edge.  Together they form
chain 1's given wedge, which `Step16` states at the tower's own points.
`Step01` to `Step03` are the general lemmas; `Step04` to `Step09` treat the
face (L, c, T′), `Step10` to `Step12` the face (L, c, T), and `Step13` to
`Step16` put the two together.  Start with `Step02`, for what a wedge is,
and then read `Step13`.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Moving a triangle along a path of contexts, its lower edges carried along, commutes with projecting it from one level of the tower to the level below. |
| [`Step02`](Step02.agda) | If two given faces step from level to level, over one step of their shared edge, then so does the wedge that they form. |
| [`Step03`](Step03.agda) | A face's level step can be moved onto the normal form of its shared edge, so that two faces that step over different edges step over a common one. |
| [`Step04`](Step04.agda) | Moving a triangle of naturality relations along paths of its first and third edges, and then back, is the identity. |
| [`Step05`](Step05.agda) | Chain 1's given face (L, c, T′), moved to the cube's point of the small cone, steps from each level of the tower to the one below. |
| [`Step06`](Step06.agda) | The normal form of the (L, c) edge of the face (L, c, T′), its level step there, and the statement that the two level steps agree. |
| [`Step07`](Step07.agda) | For the face (L, c, T′), the level step of the (L, c) edge agrees with the level step of its normal form. |
| [`Step08`](Step08.agda) | Moving a triangle of naturality relations along a homotopy of its second map commutes with projecting its context to the level below. |
| [`Step09`](Step09.agda) | Chain 1's given triangle (L, c, T′), with its edge from c to T′ moved onto the composite through T, steps from each level to the one below. |
| [`Step10`](Step10.agda) | Chain 1's given triangle (L, c, T), moved to the cube's point of the small cone, projects to the moved triangle of the level below, for arbitrary data. |
| [`Step11`](Step11.agda) | Chain 1's given face (L, c, T), at the tower's points and in the tower's own names, steps from each level to the one below. |
| [`Step12`](Step12.agda) | For the face (L, c, T), the level step of the (L, c) edge agrees with the level step of its normal form. |
| [`Step13`](Step13.agda) | Chain 1's two given apex faces, moved onto one common (L, c) edge at the cube's own points, with their level steps. |
| [`Step14`](Step14.agda) | The two squares' normal-form steps of the common (L, c) edge are equal, so that chain 1's two given faces step over the same edge step. |
| [`Step15`](Step15.agda) | Chain 1's given face (L, c, T′) steps over the same (L, c) edge step as the face (L, c, T), so the two faces step together as a wedge. |
| [`Step16`](Step16.agda) | Chain 1's given wedge at the tower's own points, with its L-vertex: at every level, the two given apex faces over one (L, c) edge, and the given cell wedge over them. |
