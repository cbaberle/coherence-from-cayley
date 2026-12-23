# Comparison/DependentSide

Thinnings, and the dependent tower Dep≤ N in every degree.

This folder defines the dependent tower `Dep≤ N`: a type of vertices, a family of edges over pairs of vertices, a family of triangles over their boundaries, and so on up to degree N. The faces of a simplex are presented as thinnings, whose composites compute, and restriction to a face is functorial by a strict equality, so that no coherence data are needed. `Layers` is the general argument by which a face of a cone is later contracted. Start with `Tower`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Tower`](Tower.agda) | The dependent tower Dep≤ N, for every outer N: in each degree n ≤ N, a family of types over the labelled boundaries of an n-simplex. |
| [`Layers`](Layers.agda) | If a layered relation has a free face in every layer, then its total space is contractible. |
| [`Thinnings`](Thinnings.agda) | The strictly increasing maps between finite ordinals, presented as an inductive type of thinnings whose composition computes. |
| [`ThinningProducts`](ThinningProducts.agda) | At outer degrees, a product over the inner thinnings is equivalent to the iterated product over the outer thinnings. |
