# Comparison/Cube/Setup

The six graphs of the cube, the maps between them, and the three chains they form.

The six graphs of the cube, the maps between them with their naturality data,
and the three chains they form.  `Vertices` describes the graphs and is the
place to start; `Chains` gives the chains, along which all maps compose on the
nose.  To arrange this, the naturality data at two edges are moved along
homotopies (`PackageHomotopy`, `TriangleHomotopy`).  `Triangles` supplies the
triangles that the earlier folders did not.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`TriangleEdges`](TriangleEdges.agda) | Names for the three edges {0,1}, {0,2}, and {1,2} of a triangle, as outer thinnings. |
| [`PackageHomotopy`](PackageHomotopy.agda) | Naturality data along a map of graphs move along a homotopy of the map, and so do the cells that they relate. |
| [`GraphPackages`](GraphPackages.agda) | Naturality data along a fixed map of graphs ("packages"): when two of them agree pointwise, and how related cells move along a path of packages. |
| [`TriangleHomotopy`](TriangleHomotopy.agda) | The ternary naturality data of a composite of two maps move along a homotopy of the second map, and so do the triangles of cells that they relate. |
| [`ChainsGeneric`](ChainsGeneric.agda) | For a chain of three maps of graphs whose letter maps out of the first vertex are embeddings, uniqueness of completion applies at every face through that vertex. |
| [`FaceEvaluation`](FaceEvaluation.agda) | The model at a face θ maps to the big cone by sending its second object to the label of θ, and this map carries naturality data. |
| [`Vertices`](Vertices.agda) | The six graphs of the cube and the maps between them, with naturality data for each map, arranged so that the maps compose on the nose. |
| [`Chains`](Chains.agda) | The maps between the six graphs form three chains from the lower data L to the big cone T′, along which objects and letters compose on the nose. |
| [`Triangles`](Triangles.agda) | The ternary naturality data at the triangles of the cube with an edge into the big cone, with unique composites and quotients for each. |
