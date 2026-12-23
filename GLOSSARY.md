# Glossary

Words and short names that the module headers and folder guides use in a fixed
sense.

**The language and its meaning**

| Term | Meaning |
|---|---|
| the outer language, 𝓛 | the small dependent type theory in which the cells are written (`Correctness/Syntax`) |
| reading | an interpretation of the language: in a graph (I₁, I₂, I₃), in the relational model (ᴿ), or the strict lifts (Ω) |
| cell, level, tower of cells | the coherence cells K₃, K₄, …; level k adds one; `Aₖ`, `Γₖ` are the k-th cell type and the context of the cells before it |
| word, letter, root | a string of composable arrows, one arrow of it, and the object it starts from |
| the Cayley translation 𝒞, the relational model | as in the paper, the section on the Cayley translation |
| identity tower | an iterated identity type over an arrow type; every cell body is one |
| naturality relation (NatI, `N`, ᴺ) | relates the readings of the language in two graphs along a map between them |
| ternary relation (NatTri, `Tri`) | the same for a composite of two maps: it compares the three binary relations of a triangle of graphs |

**The comparison of SST≤ N with Dep≤ N**

| Term | Meaning |
|---|---|
| the Cayley side | SST≤ N, as defined by the recursion; also "pointwise data" once rewritten in `CayleySide` |
| the dependent side | the usual tower Dep≤ N of families over boundaries |
| cone | a compatible family of simplices for the faces of a simplex, up to some dimension |
| label | the simplex that a cone assigns to a face |
| to peel, the first and the second peel | to split off the part of a telescope that involves the top object, or then the second object |
| top part, rest part | the two halves of a peel |
| (R1) | the rest part is the smaller cone |
| (R2) | the top part is a product over the top simplices or faces |
| (H1), free face | each cell through a face contains the matching cell of the smaller cone exactly once, as a free face |
| (C) | the comparison commutes with restriction to a face |
| the cube | the last hypothesis, that the top parts match in the last peel |
| the joint | degree 2, where the explicit low degrees meet the general step (`Assembly/Joint`) |
| category of elements, ∫F | the graph over which pointwise cells are ordinary cells |

**The simplicial model** (`Comparison/Model`)

| Term | Meaning |
|---|---|
| the simplicial model | the model of the language in Reedy diagrams over the faces of a simplex Δ^d |
| closure, boundary | a point of a context at a face, and its restriction to the proper faces |
| label (in the model) | the data a type or term has at one face; ∂ is the boundary |
| uniqueness of completion (UC, FC) | a point is determined, up to contractible choice, by its restriction to a smaller face |
| chain, graph chain | a sequence of d composable maps of graphs, and the model over it |
| the arrow type, H; the object type, O | the types of arrows and of objects in the model |
| FL₁, FL₂ | at an edge, the model is the naturality relation; at a triangle, the ternary relation |
| F′, localisation, face restriction | restricting the model to a face gives the model of that face |
| transfer | carrying a composition from one spelling of a chain to another |

**The cube** (`Comparison/Cube`)

| Term | Meaning |
|---|---|
| the six graphs | L lower data, U label cone, c small cone, U′ big lower data, T the model at a face θ (⊤⊤-model), T′ big cone |
| chain 1, 2, 3 | (L, c, T, T′), (L, U, T, T′), (L, U, U′, T′) |
| apex, apex faces, base face | the vertex L; the faces through L; the face opposite to it |
| wedge | the given faces through the apex (two of them, with their shared edge) |
| horn | what a wedge leaves after forgetting its top cells; an extended horn also has the edge {2,3} |
| given | supplied by the naturality relations, as opposed to "canonical": obtained by uniqueness of completion |
| state | what the induction on levels carries; the coherence state adds the condition Coh |
| κ | for a chain: the canonical third face has the given lower data |
| κ′ | the same one level up, for the cells |
| N3 | κ and κ′ are compatible with the step to the next level |
| Ξ | reading back the given wedge's horn returns the given lower data |
| reading back | recovering naturality data from a point of the simplicial model |
| level step | the passage of a statement from level i to level i + 1 |
