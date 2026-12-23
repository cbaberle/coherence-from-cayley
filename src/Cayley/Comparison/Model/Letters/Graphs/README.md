# Comparison/Model/Letters/Graphs

Arrows over a chain of graphs with composition.

The arrow type over a chain of graphs with composition, along maps that
preserve composition up to given paths.  The relation on each edge is the
graph of its map, and the ternary relation on a triangle holds at one
canonical point over each letter.  The hard point is that these points must be
closed under composition: `Step02` proves this for one triangle, by treating
composable pairs with their composites as arrows of a second graph, and
`Step03` for a whole chain.  `Main` collects the result, together with the
hypotheses of uniqueness, in the form that the cube uses.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Over a chain of graphs, the simplicial model satisfies the hypotheses of uniqueness at each face whose first edge acts on arrows as an embedding. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Chains`](Chains.agda) | The arrow type over a chain of graphs and composition-preserving maps, with the graph of each map as the relation on edges. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The graph of a map of arrows as a relation on an edge, and the ternary relation that holds at one chosen point; both are functional. |
| [`Step02`](Step02.agda) | For three composition-preserving maps of graphs that form a triangle, the canonical points of the ternary relation are closed under composition. |
| [`Step03`](Step03.agda) | Over a chain of composition-preserving maps of graphs, the canonical points at every triangle are closed under composition, as Graphs.Chains asks. |
| [`Step04`](Step04.agda) | The hypotheses of uniqueness at a face need the maps of arrows to be embeddings only at that face's first edge. |
