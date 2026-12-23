# Comparison/FreeFace

Hypothesis (H1): each cell through a face contains the matching cell of the smaller cone exactly once, as a free face.

Hypothesis (H1) is what lets a face of a cone be contracted: given the lower cells, a cell through the face and the cell of the face's own cone inside it are determined together. The property itself is proved in `Support`. This folder shows that it applies at the cones of the comparison, for labels and paths first (`PathsLayer`) and then for the cells, level by level (`Cells`). For this the equivalence of (R1) must respect the object at which words start (`RootSplit`). `Statement` isolates what has to be shown at one level; `Generic` and `Word` prove it above level 0, and `LevelZero` at level 0. Start with `Main` and `Statement`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | (H1), at every level: each cell through a face contains the matching cell of the smaller cone exactly once, as a free face. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Statement`](Statement.agda) | The statement of (H1) at the model of a face, for any labels: the cells one level up are products of lifts over the cells that start at the face. |
| [`RootSplit`](RootSplit.agda) | The condition on (R1) that (H1) needs: the equivalence between the rest part of a face's model and the cone of its label respects where words start. |
| [`LevelStep`](LevelStep.agda) | At one level, the cells through a face are products of lifts over the cells of the label's cone, if they are so at the model of the face. |
| [`Slots`](Slots.agda) | Each layer of cells in the relation at a face is, once its definitions are unfolded, a case of FreeFace.LevelStep. |
| [`PathsLayer`](PathsLayer.agda) | (H1) at the paths, at every level: given the labels, the paths of a face's label cone and the squares through the face form a based path space. |
| [`OverParts`](OverParts.agda) | (H1) at one level of the Cayley side follows from its two parts: the paths, proved in FreeFace.PathsLayer, and the cells, assumed here. |
| [`Cells`](Cells.agda) | (H1) at all cells of a cone, layer by layer, from the case of a single level above level 0, and from the separate case of level 0. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Generic`](Generic/README.md) | (H1) at the cells, for any level: reading a cell at a canonical word. |
| [`Word`](Word/README.md) | (H1) at a single word, at the levels above 0. |
| [`LevelZero`](LevelZero/README.md) | (H1) at level 0. |
