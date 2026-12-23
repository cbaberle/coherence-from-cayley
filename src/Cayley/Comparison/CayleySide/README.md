# Comparison/CayleySide

SST≤ N in every degree, rewritten as pointwise data.

In degree N = k + 2, a point of `SST≤ N` is a family of types of simplices with face maps, functoriality witnesses, and ∞-functor data into a family graph. By the first metatheorem these data are the relational reading of the tower of cells. This folder rewrites them as cells read at simplices: first the target letters contract onto the images of the source letters, and then each relational cell is replaced by its values at points, which are paths between faces of simplices, paths between such paths, and so on. Start with `TruncatedTypes` for the definition, then `Main` for the result.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | In every degree N = k + 2, SST≤ N is equivalent to explicit data: types of simplices, face maps, functoriality witnesses, and cells read at simplices. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`RestrictionLemmas`](RestrictionLemmas.agda) | Generic lemmas: restricting hom data along a family of equivalences of structures is an equivalence, and products over based path spaces contract. |
| [`TruncatedData`](TruncatedData.agda) | The level-0 data of a truncated semi-simplicial type, written out, and their decomposition by top degree: lower data, a type, and a map to cones. |
| [`TruncatedTypes`](TruncatedTypes.agda) | SST≤ N, the Cayley definition of semi-simplicial types on the degrees 0 to N, and its explicit form for N ≤ 2. |
| [`LetterContraction`](LetterContraction.agda) | In the relational reading along a map of graphs F, every target letter contracts onto the image of its source letter, which leaves products over the source words only. |
| [`PointwiseGeneric`](PointwiseGeneric.agda) | The relational reading of an identity tower, along a map into a family graph, is equivalent to its reading at points: paths between labels, and paths over these. |
| [`PointwiseCells`](PointwiseCells.agda) | At every level, a relational cell along a map into a family graph is equivalent to a cell read at points, over cones of labels and paths. |
| [`SetValuedCoordinates`](SetValuedCoordinates.agda) | On a set-valued graph, the coordinates of a structure over a given composition form a proposition, at every level. |
| [`PointwiseSquare`](PointwiseSquare.agda) | The pointwise cell in degree 3, written out: a square over the source associator, at each composable triple and cone over it. |
