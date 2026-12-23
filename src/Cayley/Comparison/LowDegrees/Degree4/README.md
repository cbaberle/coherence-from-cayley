# Comparison/LowDegrees/Degree4

The comparison for N = 4: the boundary of a 4-simplex, and the levelwise 2-types.

In degree 4 a new kind of data appears: a cube at each of the 120 maximal flags of a 4-simplex. On the Cayley side the cube comes from the multiplihedron J₄, whose cell collapses to a cube over a strict target (`StrictCube` and `StrictCubeAnySource`). On the dependent side the same cube compares two square witnesses (`CubeLemma`). The two sides are then matched flag by flag, and each of the five tetrahedra is contracted together with the cubes through it (`Tetrahedron`). Start with `Main`. `SemiSimplicial2Types` is a separate result, for simplices that form 2-types.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | SST≤ 4 ≃ Dep≤4: the Cayley definition of semi-simplicial types agrees with the dependent tower in degrees at most 4. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`PointwiseTransport`](PointwiseTransport.agda) | Functoriality paths and squares, given at points, can be transported along paths in the source; all these operations are defined by path induction. |
| [`Regroupings`](Regroupings.agda) | Rearrangements of the data at the faces of a 4-simplex, and the contraction of an edge with paths from its given endpoints. |
| [`CubeLemma`](CubeLemma.agda) | A path between two labelled cones on a triangle of maps amounts to three paths between vertices, three squares, and one cube. |
| [`FlagCube`](FlagCube.agda) | The cube at a flag of degree 4, as a type (CubeT) built from five given squares and one naturality square. |
| [`FaceContraction`](FaceContraction.agda) | Generic lemmas for contracting a face of a cone against its own boundary: what remains is an element of the dependent family at the labels. |
| [`FlagCubes`](FlagCubes.agda) | The cube at each of the 120 maximal flags of a 4-simplex, for a cone over its boundary in level-1 data of degrees ≤ 3. |
| [`SkeletonCones`](SkeletonCones.agda) | A cone over the faces of a simplex of degree ≤ M + 1 is a cone over those of degree ≤ M with, at each face of degree M + 1, a simplex and a path to its boundary. |
| [`StrictCube`](StrictCube.agda) | When the source and the target are strictly associative, the relational cell J₄, evaluated at points, is a cube: five hexagons and a naturality square. |
| [`ThinningPentagonator`](ThinningPentagonator.agda) | Composition of thinnings has a pentagonator that computes to refl at closed flags. |
| [`Enumerations`](Enumerations.agda) | Products over the faces, the faces of faces, and the flags of a 4-simplex are finite products, for any family of types. |
| [`StrictCubeAnySource`](StrictCubeAnySource.agda) | For a strict target and any source, the relational cell J₄ is the cube of the data transported along the source's associator and pentagonator. |
| [`TransportedCones`](TransportedCones.agda) | Cones over the boundary of a 4-simplex with a cube at every flag, for the data transported along the associativity paths of thinnings. |
| [`TruncatedData2`](TruncatedData2.agda) | Truncated data in degree 4, with a cube for every composable quadruple, and their decomposition by top degree. |
| [`DependentSide`](DependentSide.agda) | The dependent tower in degree 4: definitions of Dep≤4 and of the boundary labellings of a 4-simplex. |
| [`PlainCube`](PlainCube.agda) | The cube that J₄ becomes over a strict target can be stated with data at points only, with no paths between functions. |
| [`TransportedConesAgree`](TransportedConesAgree.agda) | At closed flags the transports compute away, so the cones with transported cubes are equivalent to the cones with plain cubes. |
| [`TransportedConesClosed`](TransportedConesClosed.agda) | A check at one closed flag: the transports in the cube of Degree4.TransportedCones compute away, which leaves the cube of the plain data. |
| [`ConesByDegree`](ConesByDegree.agda) | A cone over the boundary of a 4-simplex splits by degree: its tetrahedra, over its triangles, over its edges, over its vertices. |
| [`Tetrahedron`](Tetrahedron.agda) | At a tetrahedron face of a cone, the paths, squares, and cubes from the labels of its boundary to a simplex form a contractible type. |
| [`LowFaces`](LowFaces.agda) | The cones over the vertices, edges, and triangles of a 4-simplex are equivalent to their labellings in the dependent tower. |
| [`TetrahedronABCD`](TetrahedronABCD.agda) | At the tetrahedron abcd of [4], the data of a cone, with the 24 cubes through that face, are the path data that Degree4.Tetrahedron contracts. |
| [`TetrahedronABCE`](TetrahedronABCE.agda) | At the tetrahedron abce of [4], the data of a cone, with the 24 cubes through that face, are the path data that Degree4.Tetrahedron contracts. |
| [`TetrahedronABDE`](TetrahedronABDE.agda) | At the tetrahedron abde of [4], the data of a cone, with the 24 cubes through that face, are the path data that Degree4.Tetrahedron contracts. |
| [`TetrahedronACDE`](TetrahedronACDE.agda) | At the tetrahedron acde of [4], the data of a cone, with the 24 cubes through that face, are the path data that Degree4.Tetrahedron contracts. |
| [`TetrahedronBCDE`](TetrahedronBCDE.agda) | At the tetrahedron bcde of [4], the data of a cone, with the 24 cubes through that face, are the path data that Degree4.Tetrahedron contracts. |
| [`Cones`](Cones.agda) | The cones over the boundary of a 4-simplex, with their 120 cubes, are equivalent to the boundary labellings of the dependent tower. |
| [`CayleySide`](CayleySide.agda) | SST≤ 4 is equivalent to level-1 data over thinnings with a cube at every point of every composable quadruple. |
| [`SemiSimplicial2Types`](SemiSimplicial2Types.agda) | Semi-simplicial types whose types of simplices are 2-types are level-1 data with a cube at every point of every flag, in all degrees at once. |
| [`CayleySideClosed`](CayleySideClosed.agda) | A check at one closed flag: the associator and pentagonator of thinnings compute to refl, and the cube of Degree4.CayleySide is the plain one. |
| [`TopDegree`](TopDegree.agda) | SST≤ 4 splits at the top degree: level-1 data in degrees ≤ 3, a type of 4-simplices, and for each a cone with transported cubes. |
| [`CayleyAssembly`](CayleyAssembly.agda) | SST≤ 4 is equivalent to level-1 data in degrees ≤ 3 with a type of 4-simplices, each with a cone over ∂Δ⁴ and its 120 cubes. |
