# Comparison/Naturality/SecondPeel

(R1) for the second peel, and the split hypotheses with everything but the cube filled in.

The words that start at the top object are split once more, by their second
object.  This folder shows that the words whose second object is not a face
of top dimension form the small cone, both in the model at a face
(`LabelConeGlue`, `LabelConeTower`) and in the big cone (`BigConeGlue`,
`BigConeTower`).  In each case there is a square of inclusions of graphs in
which three sides are known, and division gives the fourth.  `Main` collects
all hypotheses of the split of a cone; only the cube is left as a parameter.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | All hypotheses of the split of a cone are proved, except that the parts at the top faces match (the cube). |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`PathLemmas`](PathLemmas.agda) | Path lemmas for reading the cells of a point that is built by the inverse of a peel. |
| [`BigTower`](BigTower.agda) | The relation between a cone and its smaller cone, moved so that it relates the canonical points at both ends. |
| [`Relocation`](Relocation.agda) | The relation between the model at a face and the cone of the face's label, moved to the canonical point at its small end. |
| [`CanonicalEnds`](CanonicalEnds.agda) | The relation between the big model and its restriction, with canonical points at both ends, at a given point of the big model. |
| [`BigConeGlue`](BigConeGlue.agda) | The invariant that relates the cells of the small cone to those of the big cone, and its step from one level to the next. |
| [`BigConeTower`](BigConeTower.agda) | At every level, the words of the big cone that start at the top object and whose second object is not a face of top dimension form the small cone. |
| [`LabelConeGlue`](LabelConeGlue.agda) | The invariant that relates the cells of the small cone to those of the model at a face, and its step from one level to the next. |
| [`LabelConeTower`](LabelConeTower.agda) | At every level, the words of the model at a face that start at the top object and whose second object is not the face form the small cone. |
| [`SplitHypotheses`](SplitHypotheses.agda) | The hypotheses of the split of a cone, assembled from the equivalences at the first peel, with the second peel and the cube as parameters. |
| [`SplitHypothesesInstance`](SplitHypothesesInstance.agda) | (R1) for the second peel of the models at all faces, as the hypothesis WG of SecondPeel.SplitHypotheses. |
