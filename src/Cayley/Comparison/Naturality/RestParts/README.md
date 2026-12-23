# Comparison/Naturality/RestParts

Hypothesis (R1): the part of a cone that does not involve the top object is the smaller cone.

A level of a cone splits into the part at the words of arrows that start at
the top object and the rest.  This folder proves hypothesis (R1): the rest
is the same level of the smaller cone.  The equivalence restricts a cell,
read in the category of elements, to the smaller graph (`Words`), and
`Tower` goes up the levels, carrying along that the cells below are related
by naturality.  `Main` states the result for the cones over simplices.  The
modules whose names begin with `Face` do the same for the models at a face,
where the smaller graph is a restriction of the bigger one only up to an
equivalence.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | (R1) in the form that the assembly asks for: at every level, the rest parts of the big model and of the cone over any top simplex are the smaller ones. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`FiniteProducts`](FiniteProducts.agda) | A Π over Fin (suc n) whose component at fzero is contractible is the Π over the remaining objects. |
| [`LastLevel`](LastLevel.agda) | At the last level the rest part is contractible: no word of that length starts below the top object. |
| [`Words`](Words.agda) | A Π over the words of a graph is the Π over the words of a smaller graph, if its components at the omitted objects are contractible. |
| [`FaceWords`](FaceWords.agda) | A Π over the words of a graph restricts to a smaller graph, also when the small objects match the big ones only up to an equivalence of fibres. |
| [`PointwiseCells`](PointwiseCells.agda) | The Cayley side's pointwise cells are the cells read in the category of elements, and the five-sided relation is the graph of this correspondence. |
| [`Spelling`](Spelling.agda) | The formula for the cell over the category of elements that is related to a pointwise cell, in the spelling that later modules use. |
| [`FaceTower`](FaceTower.agda) | (R1) at every level, for a small model that is only equivalent to the restriction of the big one, and split by the root of the word. |
| [`Tower`](Tower.agda) | (R1) at every level: the part of a cell at words that do not start at the top object is the cell of the smaller model. |
| [`ConeRest`](ConeRest.agda) | At its last level, the part of the big cone that avoids the faces of top dimension M + 1 is contractible, because no word of arrows is long enough. |
| [`FaceInstance`](FaceInstance.agda) | In the model at a face θ, the words that do not start at the top object form the cone of the label at θ. |
| [`FaceMain`](FaceMain.agda) | (R1) for the models at all faces of all cones, in the form that the assembly asks for, together with its splitting by the root of the word. |
