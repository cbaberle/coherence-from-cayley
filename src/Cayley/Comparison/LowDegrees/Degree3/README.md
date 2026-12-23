# Comparison/LowDegrees/Degree3

The comparison for N = 3: the boundary of a tetrahedron.

A cone over the boundary of a tetrahedron consists of 14 labels, 36 paths, and 24 squares. The edges contract with their paths to the vertices, and then each triangle contracts with its paths and squares, which leaves a boundary of the dependent tower. Start with `Main`; the contraction of a triangle is in `FaceLemmas`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | SST≤ 3 ≃ Dep≤3: the Cayley definition of semi-simplicial types agrees with the dependent tower in degrees at most 3. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`CayleySide`](CayleySide.agda) | SST≤ 3 is equivalent to explicit level-1 data: face maps, an equation for each composable pair, and a square for each composable triple. |
| [`DependentSide`](DependentSide.agda) | The dependent tower in degree 3: definitions of Dep≤3 and of the boundary labellings of a tetrahedron. |
| [`FaceLemmas`](FaceLemmas.agda) | A triangle face of a cone, given its edges, is a triangle of the dependent tower: the paths and squares that relate the two boundaries contract. |
| [`Cones`](Cones.agda) | A cone over the boundary of a tetrahedron, enumerated: 14 labels, 36 incidence paths, and 24 squares. |
| [`ConesContracted`](ConesContracted.agda) | The cones over the boundary of a tetrahedron are equivalent to the boundary labellings of the dependent tower: six edges and four triangles over four vertices. |
