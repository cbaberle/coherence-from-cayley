# Comparison/Cube

The last hypothesis, the cube. `Main` reduces the comparison to one step, which `Chain3` supplies.

The cube is the last hypothesis of the comparison.  After the top object and
the second object have been peeled off a big cone, the part of its cells that
involves both must be a product over the faces θ, whose factor at θ is the
same part for a smaller graph.  Six graphs take part (`Setup/Vertices`), in
three chains of maps from the lower data L to the big cone T′
(`Setup/Chains`), and each chain spans a tetrahedron.  Naturality supplies
some faces of the tetrahedra, uniqueness of completion in the simplicial model
the others, and the proof shows that they agree at every level.  `Main`
states the comparison over one last input, which `Chain3` supplies: start
there, then read `Setup` and `LastLevel/Main`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The comparison SST≤ N ≃ Dep≤ N holds for every N, given one last input: a step from each level to the next for the triangles that naturality supplies on chain 3. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Setup`](Setup/README.md) | The six graphs of the cube, the maps between them, and the three chains they form. |
| [`Agreement`](Agreement/README.md) | The agreement of two naturality relations at one cell. |
| [`ChainModels`](ChainModels/README.md) | The simplicial model at the three chains. |
| [`GivenTriangles`](GivenTriangles/README.md) | The triangles that naturality supplies, in the form the chains expect. |
| [`Tower`](Tower/README.md) | The top part of the cube, level by level. |
| [`TowerState`](TowerState/README.md) | What the induction carries from one level to the next, at the cube's own graphs. |
| [`SharedFace`](SharedFace/README.md) | The two tetrahedra agree on the face they share. |
| [`GivenWedges`](GivenWedges/README.md) | The two given apex faces of chain 1, and their level steps. |
| [`Readings`](Readings/README.md) | Passing between points of the simplicial model and naturality data, in both directions. |
| [`ContextWedges`](ContextWedges/README.md) | The given faces of chains 1 and 2 over a context and how their edges agree, with the general lemmas that chain 3 also uses. |
| [`CoherenceState`](CoherenceState/README.md) | The coherence condition on states, and its step. |
| [`LastLevel`](LastLevel/README.md) | The last level of the cube. `Main` gives the comparison over six remaining inputs. |
| [`Links`](Links/README.md) | From the given faces to the coherence condition. |
| [`Horns`](Horns/README.md) | Horns extended by one edge, and how they are read; shared by the chains. |
| [`Chain1`](Chain1/README.md) | Chain 1's three inputs. |
| [`Chain2`](Chain2/README.md) | Chain 2's three inputs, for any choice of the face (L, U, T′). |
| [`Chain3`](Chain3/README.md) | Chain 3, which supplies the face (L, U, T′) that chain 2 needs, and the step of that face. |
| [`Assembly`](Assembly/README.md) | The six inputs, discharged in turn. |
