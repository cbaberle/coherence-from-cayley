# Comparison/Model/Nerve

The nerve of a chain of maps, as a type in the model.

The objects of a chain of graphs form a type in the simplicial model, the
nerve of the chain of maps between them: at an edge a path between an image
and an object, and at a triangle a triangle of such paths (`Base`,
`Chains`).  `Uniqueness` proves that a point of the nerve over a face is
determined by its first vertex.  `Coercions` and `FaceLemmas` hold lemmas on
edges and triangles that are also used for the type of arrows
(`Model/Letters`).

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Coercions`](Coercions.agda) | Paths and arrows moved along outer equalities of their endpoints, for comparing the edges of a triangle with the triangle's own vertices. |
| [`Base`](Base.agda) | The nerve of a commuting diagram of maps between types, as a closed type of the simplicial model. |
| [`FaceLemmas`](FaceLemmas.agda) | A triangle of related values is determined by its first vertex, if the other two vertices with their edges, and the filler, are unique. |
| [`Uniqueness`](Uniqueness.agda) | A point of the nerve over a face of the simplex is determined by its first vertex. |
| [`Chains`](Chains.agda) | A chain of maps X₀ → X₁ → … → X_d gives a strict diagram over the vertices of the simplex, and so a nerve. |
