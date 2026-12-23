# Comparison/Assembly

The induction on N over an interface: peeling off the top simplices, and splitting a cone face by face.

This folder proves the comparison by induction on the degree, given four kinds of hypotheses. (R1) says that the part of a cone that does not involve the top object is the smaller cone, (R2) that the part at the top object is a product over the top simplices, (H1) that each cell through a face has a free face, and (C) that the comparison commutes with restriction.

Each step has three parts: split off the top simplices (the first peel, in the `Peeling` modules), split a cone by its faces of the top dimension (the second peel, in `ConePeeling` and `ConeSplit`), and contract each such face with the data through it (`LayeredRelation` and `FaceStep`). Start with `Interface`, which carries out the induction for any data of this shape. The other modules, up to `ConeStep` and `ConeStepFields`, build such data from the Cayley side.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Peeling`](Peeling.agda) | Given (R1) and (R2) at each level, a telescope of cells splits into the cells of the lower data and, for each top simplex, the cells of its cone. |
| [`PeelingLastLevel`](PeelingLastLevel.agda) | The first peel in the form that the cones need, where the big data have one more level of cells than the lower data. |
| [`PeelingPerIndex`](PeelingPerIndex.agda) | The evaluation step of the general peel, for a family of models that each have their own base point, as the models at the faces of a cone do. |
| [`PeelingTails`](PeelingTails.agda) | A telescope peeled against a smaller one that is one level shorter, with its last two levels treated separately, as the cells of a cone require. |
| [`FaceStep`](FaceStep.agda) | A face of a cone contracts to the dependent family at its restricted boundary, if the data through it form a layered relation with free faces. |
| [`ConeGraphs`](ConeGraphs.agda) | The graphs over which cones live: the truncated semi-simplex graph, with a top object whose letters are the faces of a chosen simplex [n]. |
| [`FaceGraphs`](FaceGraphs.agda) | The graph of a cone restricted to one of its top faces θ: the only letter from the top object to the second object is θ itself. |
| [`LevelZeroSplit`](LevelZeroSplit.agda) | The level-0 data of degree M + 1 split at the top object: the lower data, a type of new simplices, and for each of them its labels and paths. |
| [`Interface`](Interface.agda) | SST≤ N ≃ Dep≤ N by induction on the degree, over an interface that describes the Cayley side one dimension at a time. |
| [`Degrees01`](Degrees01.agda) | The interface of the induction holds in dimensions 0 and 1, for explicit data of vertices and edges, with every hypothesis proved. |
| [`Layers`](Layers.agda) | Telescopes nested to the left, as a peel produces them, rewritten as telescopes of layers nested to the right, together with relations over them. |
| [`SupportForms`](SupportForms.agda) | The two forms in which (H1) is stated, based path spaces and products of lifts, and the free faces that each of them gives. |
| [`PeelingLevel`](PeelingLevel.agda) | At one level, the cells split into the words that start at the top object and the others, and the former are a product over the top simplices. |
| [`SlotForms`](SlotForms.agda) | The form that (H1) takes at each level of cells: over the data of one identity type at level 0, and over the canonical substitution above it. |
| [`PeelingInstance`](PeelingInstance.agda) | The general peel applied to the pointwise cells of SST≤ N, with one model for the big data, one for the lower data, and one for each top simplex. |
| [`Labels`](Labels.agda) | The labels and paths of a cone split by the dimension of the faces: those of the smaller cone and, at each new face, a label with its paths. |
| [`SecondObject`](SecondObject.agda) | At every level, the words that start at the top object split by their second object: those through a chosen object, and the others. |
| [`Cones`](Cones.agda) | The cone over the faces of [n] of dimension at most M, for data of degrees ≤ M on the Cayley side: labels, paths, and pointwise cells. |
| [`FaceModels`](FaceModels.agda) | The model at a face θ of a cone, in which the top object and θ both carry the unit type, so that the model consists of labels and paths. |
| [`ConePeeling`](ConePeeling.agda) | The second peel: the cells of a cone are the cells of the smaller cone and, for each new face, the cells that pass through that face. |
| [`PeelingHypotheses`](PeelingHypotheses.agda) | The hypotheses (R1) and (R2) that splitting off the top simplices consumes, as types, at the Cayley side's own models. |
| [`ConeSplit`](ConeSplit.agda) | A cone over the faces of dimension ≤ M + 1 is a cone over those of dimension ≤ M with, for each new face, a label and the data through the face, given (R1) and (R2). |
| [`FaceRelation`](FaceRelation.agda) | The data through a face form a layered relation over the cells of the cone of that face's label, for every choice of labels and paths. |
| [`PeelingStep`](PeelingStep.agda) | The first peel: data of degree M + 1 on the Cayley side are data of degree M, a type of new simplices, and a map from it to the cones. |
| [`TowerHypotheses`](TowerHypotheses.agda) | The hypotheses of the first peel, level by level, and the passage between the two copies of the outer natural numbers. |
| [`LayeredRelation`](LayeredRelation.agda) | The layered relation at a face, extended to the last level of cells, has a free face in every layer of cells, given (H1). |
| [`PeelingStepInstance`](PeelingStepInstance.agda) | The first peel, packaged as the step in the data that Assembly.Interface expects. |
| [`ConeStepBase`](ConeStepBase.agda) | The setting for one step of the induction: the cones at each level, their (R1), and the data through a face. |
| [`ConeStep`](ConeStep.agda) | Above degree 2, the split of the cones and the layered relations at the faces form a step of the induction, in the form that Assembly.Interface asks for. |
| [`LayeredCones`](LayeredCones.agda) | The cone of a top simplex is a telescope of layers: its labels, its paths, and then its cells, level by level. |
| [`LayeredRelationWhole`](LayeredRelationWhole.agda) | The layered relation at a face over the whole cone of its label, with labels and paths as its first two layers, and its free faces. |
| [`LayeredRelationInstance`](LayeredRelationInstance.agda) | At the cone of an actual simplex x, the data through a face θ in the split of a cone are the layered relation of Assembly.LayeredRelationWhole. |
| [`ConeStepFields`](ConeStepFields.agda) | From (R1), (R2), (H1), and (C): the layered relation at a face, its free faces, and its centre, which complete a step of the induction. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Joint`](Joint/README.md) | Degree 2, where the explicit low degrees meet the general step. |
| [`Tower`](Tower/README.md) | The comparison in every degree, over the four kinds of hypotheses still to be proved at that point. |
