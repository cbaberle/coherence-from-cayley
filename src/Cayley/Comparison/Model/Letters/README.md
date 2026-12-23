# Comparison/Model/Letters

The type of arrows in the model, over a chain of graphs.

The simplicial model has a type O of objects, the nerve of a chain of maps,
and a type H of arrows over pairs of objects.  This folder builds H.  At a
vertex its labels are the arrows of a graph, called letters; at an edge they
are given by the naturality relation, at a triangle by the ternary relation,
and above dimension 2 by data chosen so that an arrow is determined by its
first letter.  `Base` defines the labels; start there.  `Graphs` applies the
construction to chains of graphs, `Composition` composes arrows, and
`Transfer` extends the composition to faces of dimension 3.  The lists in the
headers call H the letter tower.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Base`](Base.agda) | The type of arrows H in the simplicial model, over the object type: its labels at vertices, edges, triangles, and faces of higher dimension. |
| [`Edges`](Edges.agda) | If the arrow relation of an edge is functional, then an arrow over that edge, with its boundary, is determined by its letter at the first vertex. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Uniqueness`](Uniqueness/README.md) | Uniqueness for the types of objects and arrows: the value at the first vertex determines the rest. |
| [`Strict`](Strict/README.md) | Arrows over a strictly commuting chain of maps. |
| [`Graphs`](Graphs/README.md) | Arrows over a chain of graphs with composition. |
| [`Composition`](Composition/README.md) | Composition of arrows in the model. |
| [`TriangleComposition`](TriangleComposition/README.md) | The composition hypotheses of `Model/Triangle`, checked for the actual composition. |
| [`Transfer`](Transfer/README.md) | Composition over a chain of three maps, above level 3. |
