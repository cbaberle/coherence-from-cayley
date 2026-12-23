# Comparison/LowDegrees

The comparison by hand for N ≤ 4. `Main` shows that the every-degree tower agrees with the explicit ones.

Here the comparison is carried out explicitly for N ≤ 4, independently of the general proof. In each degree the Cayley side is written out as face maps, equations, squares, and cubes; the dependent side is built degree by degree; and the two meet in the boundary of a simplex, whose faces are contracted one dimension at a time. The general proof follows the same steps, so this is a good place to see them in small cases. `Degree2` is the shortest example, and `Main` states the four equivalences in the form of the general theorem.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | In degrees at most 4, the tower Dep≤ N of every degree is the explicit one, so SST≤ N ≃ Dep≤ N holds there in the form of the general theorem. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`TruncatedData1`](TruncatedData1.agda) | Truncated semi-simplicial data with a square for every composable triple, and their decomposition by top degree. |
| [`Degree2`](Degree2.agda) | In degrees at most 1 and 2, the Cayley definition agrees with the dependent tower: a graph, and a graph with a family of types over its triangles. |
| [`ThinningGraph`](ThinningGraph.agda) | Truncated semi-simplicial types may be computed over the graph of thinnings, where composites of closed face inclusions compute. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Degree3`](Degree3/README.md) | The comparison for N = 3: the boundary of a tetrahedron. |
| [`Degree4`](Degree4/README.md) | The comparison for N = 4: the boundary of a 4-simplex, and the levelwise 2-types. |
