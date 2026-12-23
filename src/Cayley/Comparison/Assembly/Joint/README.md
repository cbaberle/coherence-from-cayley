# Comparison/Assembly/Joint

Degree 2, where the explicit low degrees meet the general step.

The general step applies from degree 3 on, while degrees 0 and 1 are given by explicit data (`Assembly/Degrees01`). Degree 2 joins the two: its simplices come from the Cayley side, and the cones below them are explicit. `Main` packages this as one step of the induction, and `Tower` continues it to all degrees. `FreeFace` proves the free-face hypothesis (H1) in this degree, and Steps 3, 5 to 7, 9, and 10 prove (C). Steps 1, 2, 4, and 8 put (C) in a stricter form: when restriction commutes with the comparison by outer equalities, all further coherences hold automatically, and this carries over from one dimension to the next. `Comparison/Coherence` uses that form in every degree.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The joint: in dimension 2 the explicit data of degrees at most 1 meet the Cayley side, in the form of one step of the induction, given (R1), (R2), (H1), and (C). |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Square`](Square.agda) | The pointwise associator square at a thin cone amounts to a path from one functoriality path to a fixed path built from the other three. |
| [`FaceModel`](FaceModel.agda) | The model at a triangle face θ of a cone, for lower data in degrees at most 1: the data through θ, and the statement of (H1) at the joint. |
| [`Peeling`](Peeling.agda) | SST≤ 2, in the Cayley side's form, is the explicit data of degrees at most 1 with a type of triangles and a map from it to the explicit cones. |
| [`FreeFace`](FreeFace.agda) | (H1) at the joint: the cone of a triangle's label, together with the data through that triangle, ranges over a contractible type. |
| [`LowerCone`](LowerCone.agda) | A cone over the vertices and edges of a simplex, in the Cayley side's form, is the explicit cone of Assembly.Degrees01. |
| [`Split`](Split.agda) | At the joint, a cone over the faces of dimension at most 2 is an explicit cone over the vertices and edges with, for each triangle, a label and the data through it. |
| [`Tower`](Tower.agda) | The tower of all degrees: explicit steps in dimensions 0 and 1, the joint in dimension 2, and above it one step for each level of the Cayley side. |
| [`LayeredRelation`](LayeredRelation.agda) | At the joint, the data through a triangle form a relation with a single layer over the cones of [2]; and the statement of (C) there. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The lookup lemmas of the comparison are images of outer equalities, so any two such paths with the same ends agree. |
| [`Step02`](Step02.agda) | If the comparison of cones commutes with restriction by an outer equality, then so does the comparison one dimension up, by an outer equality again. |
| [`Step03`](Step03.agda) | The explicit comparison in dimension 1, at one edge of a cone, depends only on the restricted vertex labels, the restricted boundary, and a path. |
| [`Step04`](Step04.agda) | On cones of vertices and edges, written as tables, the comparison commutes with restriction by an outer equality. |
| [`Step05`](Step05.agda) | (C) at the joint, given two facts about restriction to a triangle: it commutes with the comparison (ZC), and with forming the explicit cone (SG). |
| [`Step06`](Step06.agda) | Lemmas for restricting the comparison on cones of vertices and edges to a triangle: lookups, transport, and the paths between the vertex labels. |
| [`Step07`](Step07.agda) | Restricting a labelling of vertices to an edge of a triangle in one step or in two gives the same comparison: the square of paths commutes. |
| [`Step08`](Step08.agda) | On cones of vertices and edges, the comparison of the induction agrees with the one on tables, which commutes with restriction strictly. |
| [`Step09`](Step09.agda) | The explicit cone of a family of labels, restricted to a triangle, is the explicit cone of the restricted labels. |
| [`Step10`](Step10.agda) | On cones of vertices and edges, the comparison commutes with restriction to a triangle. |
