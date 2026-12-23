# Comparison/Cube/Chain3

Chain 3, which supplies the face (L, U, T′) that chain 2 needs, and the step of that face.

Chain 3 is the chain of graphs L → U → U′ → T′: lower data, label cone, big
lower data, and big cone.  Its third face is the triangle (L, U, T′) that
chain 2 needs; the folder constructs it from the given triangles (L, U, U′),
(U, U′, T′), and (L, U′, T′), and shows that it steps from level to level as
the state does.  There are five strands.  (1) The edge (L, U′): two of the
given triangles have it in different spellings, joined by a path β, and
`Step01` to `Step21` show that β is compatible with the step between levels.
(2) The given triangles themselves, over shared edges: `Step42` to `Step48`,
and `GivenTriangles`.  (3) The wedge that they form in the simplicial model,
and the third face over it: `Step22` to `Step24`, `Step35`, `Step39`,
`Step40`, and `WedgeTower`.  (4) The move to chain 2's spelling: the third
face is read back and found to have the given vertices and edges, in `Step25`
to `Step34`, `Step36` to `Step38`, and `Step41`; `Step49`, `ThirdFace`, and
`Step50` pass it to chain 2, which gives chain 2's κ.  (5) The level step:
`Step51` to `Step60` derive the step of the third face from any step of the
given triangles that moves the edges as the state does, and `Step61` to
`Step74` construct such a step, which `Main` puts into the required form.
Start with `ThirdFace` and `Main`, then `Step41` and `Step58`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | At every state, chain 3's given triangles step over the state's own edge steps, which supplies the last two inputs of the comparison. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`WedgeTower`](WedgeTower.agda) | Chain 3's given wedge at every level, its step from each level to the one below, and the third face (L, U, T′) over it. |
| [`GivenTriangles`](GivenTriangles.agda) | Chain 3's three given triangles (L, U, U′), (U, U′, T′), and (L, U′, T′), sharing their edges, at every point of the cube. |
| [`ThirdFace`](ThirdFace.agda) | The triangle (L, U, T′) over the state's own vertices and edges, at every state: what chain 3 supplies to chain 2. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The naturality relation along L → U′ that Naturality/TopParts provides and the one that comes from the big cone agree: the bridge β. |
| [`Step02`](Step02.agda) | The level step of the bridge β in its simplest case, where all its paths are trivial, for any two levels of families with contractible fibres. |
| [`Step03`](Step03.agda) | The level step of the bridge β for arbitrary points and paths, by path induction down to the case of Chain3.Step02. |
| [`Step04`](Step04.agda) | The data of β's level step at arbitrary points, joined by paths to the points of the cube: their types, and how to move them along those paths. |
| [`Step05`](Step05.agda) | The two parts of the towers' step for the edge (L, U′), under names, and how to move paths from β's spelling of the step to theirs. |
| [`Step06`](Step06.agda) | Paths that begin at the start of β's level step, moved from β's spelling of that point to the towers' spelling. |
| [`Step07`](Step07.agda) | Paths that begin at the end of β's level step, moved from β's spelling of that point to the towers' spelling. |
| [`Step08`](Step08.agda) | The level step of the bridge β at arbitrary points, stated with the step lemmas of the towers. |
| [`Step09`](Step09.agda) | The point of the cube at which the bridge β is taken, spelled as the towers spell it. |
| [`Step10`](Step10.agda) | Applying an equivalence to the path that its injectivity provides gives back the path one started from. |
| [`Step11`](Step11.agda) | The compatibility of η with the maps between two levels, computed after applying the equivalence of the lower level. |
| [`Step12`](Step12.agda) | The base 3-cell of β's level step, for any two equivalences joined by a square. |
| [`Step13`](Step13.agda) | The base 3-cell of β's level step with its eight paths as free variables, and the values of these paths that Chain3.Step12 needs. |
| [`Step14`](Step14.agda) | The base 3-cell of β's level step, instantiated at the towers of the cube between the levels i and i + 1. |
| [`Step15`](Step15.agda) | The half of the base 3-cell's data that belongs to one level, instantiated at the peel of the big cone at a variable level. |
| [`Step16`](Step16.agda) | At the cube's point, the points in the two spellings of β's level step agree. |
| [`Step17`](Step17.agda) | At the cube's point, the paths in the two spellings of β's level step agree. |
| [`Step18`](Step18.agda) | At the cube's point, the coherences in the two spellings of β's level step agree. |
| [`Step19`](Step19.agda) | The level step of the bridge β at the cube's point, by substitution into the general statement of Chain3.Step08. |
| [`Step20`](Step20.agda) | The statement of β's level step: one level up, the bridge projects to the bridge, along the steps of the two relations that it joins. |
| [`Step21`](Step21.agda) | The level step of the bridge β, at every level and every point of the cube. |
| [`Step22`](Step22.agda) | Chain 3's three given triangles, read as faces of the simplicial model, and the level step of the base face's reading. |
| [`Step23`](Step23.agda) | Chain 3's given triangles, read in the simplicial model, form a wedge: they agree along the edges (U, U′), (U′, T′), (L, U′) and at the vertex U′. |
| [`Step24`](Step24.agda) | The level steps of chain 3's three face readings, without the legs, each under one name. |
| [`Step25`](Step25.agda) | The triangle (L, U, T′) moved from chain 3's spelling of its edge (U, T′) to chain 2's, with its level step. |
| [`Step26`](Step26.agda) | Chain 3's third face (L, U, T′) taken back from the simplicial model to the model of its own face {0,1,3}, at every level. |
| [`Step27`](Step27.agda) | Reading the vertices, edges, and triangle off a face of the simplicial model commutes with projecting to the level below, here at the face {0,1,3}. |
| [`Step28`](Step28.agda) | The vertices, edges, and triangle of chain 3's third face (L, U, T′), read back from the simplicial model, at every level. |
| [`Step29`](Step29.agda) | Chain 3's third face, read back, as a triangle (L, U, T′) in chain 2's spelling, at every level, with its level step. |
| [`Step30`](Step30.agda) | The lower data of a face {0,1,3}, read back from the simplicial model, are glued from the readings of its three edges, for any graph chain. |
| [`Step31`](Step31.agda) | One level of the readings of the edges {0,1}, {0,3}, and {1,3}, over abstract data: they project to the readings below, and their new parts are the edges' labels. |
| [`Step32`](Step32.agda) | At the face {0,1,3} of a graph chain, the new part of each edge's reading, one level up, is the model's own label of the edge. |
| [`Step33`](Step33.agda) | At the edge {0,3} of the face {0,2,3}, the labels of the simplicial model are the values that naturality gives, up to coercion. |
| [`Step34`](Step34.agda) | Each edge of the third face {0,1,3}, taken from a given triangle and read back, is the edge that the given triangle started from, at every level. |
| [`Step35`](Step35.agda) | Projecting to the level below commutes with forming a wedge, its horn, and its tetrahedron, for chain 3's pattern of faces. |
| [`Step36`](Step36.agda) | The horns of a third face {0,1,3} and of a wedge, extended by the edge {1,3}, and the path between them. |
| [`Step37`](Step37.agda) | Reading an extended horn of the face {0,1,3} back as lower data; the lower data of a face are the reading of its horn. |
| [`Step38`](Step38.agda) | The horn formed by the edges {0,1}, {0,3}, and {1,3} of three given triangles, read back, is the given lower data of the face {0,1,3}. |
| [`Step39`](Step39.agda) | In chain 3's model, a point over the edge (L, U′) is determined by its restriction to the vertex U′. |
| [`Step40`](Step40.agda) | In chain 3's model, points over the whole tetrahedron and over the faces (L, U, U′) and (L, U′, T′) are determined by their restrictions away from L. |
| [`Step41`](Step41.agda) | Chain 3's third face, read back, is a triangle (L, U, T′) over the given vertices and edges, at every level. |
| [`Step42`](Step42.agda) | The level step of the bridge β in the form in which the triangle (L, U′, T′) uses it. |
| [`Step43`](Step43.agda) | Assorted lemmas on triangles over varying edges: how they are transported, how canonical composites step, and paths of three triangles that share edges. |
| [`Step44`](Step44.agda) | Chain 3's given triangle (U, U′, T′) at every level, and its step from level to level over any steps of its edges (U, U′) and (U′, T′). |
| [`Step45`](Step45.agda) | Chain 3's given triangle (L, U′, T′) at every level, with its edge (L, U′) moved along the bridge β, and its level step. |
| [`Step46`](Step46.agda) | Moving a triangle along a path of the vertex U′, at one level and at two consecutive levels. |
| [`Step47`](Step47.agda) | Chain 3's given triangle (L, U, U′) at every level, obtained in three moves from the triangle of Naturality/TopParts. |
| [`Step48`](Step48.agda) | Moving a triangle along a path of its middle edge alone is moving it along paths of all three edges, the outer two trivial. |
| [`Step49`](Step49.agda) | The vertices and edges of (L, U, T′) in chain 3's given triangles at a state are the state's own. |
| [`Step50`](Step50.agda) | Chain 2's κ: the canonical third face of chain 2 has the given lower data, at every state and face. |
| [`Step51`](Step51.agda) | The extended horns of a third face {0,1,3} and of a wedge, and the path between them, project to those at the level below. |
| [`Step52`](Step52.agda) | The level step of the third face's lower data, as algebra of paths: it follows from the level steps of the three pieces E₃, κC, and Ξ. |
| [`Step53`](Step53.agda) | Reading an extended horn of the face {0,1,3} back as lower data commutes with the projection to the level below, for any graph chain. |
| [`Step54`](Step54.agda) | Reading an extended horn back as lower data, in chain 3's model, commutes with the projection to the level below. |
| [`Step55`](Step55.agda) | The path from the lower data of chain 3's third face to the reading of its horn (E₃) projects to the same path at the level below. |
| [`Step56`](Step56.agda) | The statement of the level step of chain 3's Ξ, for any legs, and its pieces at trivial legs, where they all come from outer equalities. |
| [`Step57`](Step57.agda) | Chain 3's Ξ at one level projects to Ξ at the level below, for any step of the given wedge. |
| [`Step58`](Step58.agda) | The triangle (L, U, T′) that chain 3 supplies steps from each level to the one below, over any step of chain 3's given triangles. |
| [`Step59`](Step59.agda) | At every state the face (L, U, T′) steps over the state's edge steps, given that chain 3's triangle does (HT₂). |
| [`Step60`](Step60.agda) | At every state, a step of chain 3's given triangles that moves their edges as the state does gives the step of the face (L, U, T′). |
| [`Step61`](Step61.agda) | Path-induction lemmas on the steps of a triangle whose data are known under two sets of names, or whose edges step along other paths. |
| [`Step62`](Step62.agda) | The triangle (L, U, U′) that Naturality/TopParts provides steps from level to level over the steps of its three edges. |
| [`Step63`](Step63.agda) | Two step lemmas for the same relocation, that of a point over U′ to its canonical partner, agree at the cube's point. |
| [`Step64`](Step64.agda) | Two ways of moving a relation along L → U′ to the canonical partner of U′ agree, together with their projections and their steps. |
| [`Step65`](Step65.agda) | The triangle (L, U, U′) moved along with its vertices U′ and U, and the level step of the moved triangle. |
| [`Step66`](Step66.agda) | For the edge (L, U′), the step that the bridge β uses is the general step of a relocated relation, at the relation from Naturality/TopParts. |
| [`Step67`](Step67.agda) | Chain 3's triangle D = (L, U, U′) in three stages, each with its level step: as Naturality/TopParts gives it, then with U′ moved, then with U. |
| [`Step68`](Step68.agda) | Two sets of names for the triangle (L, U, U′), its vertices and edges, and the steps of its edges, and the paths between them. |
| [`Step69`](Step69.agda) | In chain 3's triangle (L, U, U′), the step of the edge (U, U′) is the one that the coherence state uses. |
| [`Step70`](Step70.agda) | In chain 3's triangle (L, U, U′), the step of (L, U) is the coherence state's, and the step of (L, U′) is the one that (L, U′, T′) is over. |
| [`Step71`](Step71.agda) | Path-induction lemmas that carry the step of the six vertices and edges of (L, U, T′) from one spelling of them to another. |
| [`Step72`](Step72.agda) | Chain 3's given triangle (L, U, U′) steps from level to level over the steps of its edges that the state and the other two triangles use. |
| [`Step73`](Step73.agda) | Chain 3's three given triangles step together from level to level, over the state's own edge steps. |
| [`Step74`](Step74.agda) | Chain 3's given triangles, in their step, move the vertices and edges of (L, U, T′) along the state's own path. |
