# Comparison/Model

A model of the language in diagrams over the faces of a simplex: contexts, types, terms, Π, identity types, and J.

A chain of d maps of graphs relates d + 1 readings of the language, and we
need all of these relations at once, together with their compatibilities.
They form one model, the simplicial model: a type assigns to every face of
the simplex Δ^d a type of labels, which depends on the labels at the smaller
faces.  Vertices are the readings in the graphs, edges the naturality
relations, and triangles the ternary relation; everything is uniform in d.
`Contexts` and `Terms` set up the model, `Pi`, `BasedPaths`, and `J` give
its type formers, and `Clauses` and `ClausesObjects` collect the clauses at
the types that the language gives them.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`JUpToEquality`](JUpToEquality.agda) | J along a type that is an identity type only up to an outer equality, and the reflexive tuple of based paths. |
| [`OuterPairs`](OuterPairs.agda) | Outer equalities of pairs and of tabulated tuples. |
| [`OuterTransport`](OuterTransport.agda) | Transport along outer equalities of indices, which the simplicial model uses to compare data at faces that are equal but not judgmentally so. |
| [`JOnTuples`](JOnTuples.agda) | J over a tuple of independent based paths, and lemmas for paths and reflexivity along outer equalities. |
| [`OuterSigma`](OuterSigma.agda) | Σ-types in the outer theory, from which towers are built, and transport of pairs and tuples along outer equalities of their indices. |
| [`Contexts`](Contexts.agda) | Contexts and types of the simplicial model: towers of label types over the faces of a simplex Δ^d, built up by the dimension of the faces. |
| [`Terms`](Terms.agda) | The empty context, context extension, and terms in the simplicial model. |
| [`Pi`](Pi.agda) | Π-types in the simplicial model, and the application of a function's boundary to the boundary of its argument. |
| [`Reindexing`](Reindexing.agda) | Maps of contexts in the simplicial model, and substitution into types along them. |
| [`ObjectBinders`](ObjectBinders.agda) | Extension of a context by an object, and Π-types over objects, in the simplicial model. |
| [`SectionMaps`](SectionMaps.agda) | Extension of a substitution by a term, and products of contexts, in the simplicial model. |
| [`MapComposition`](MapComposition.agda) | Substitutions in the simplicial model: the identity, composition, and lifting under a binder. |
| [`IdentityLayers`](IdentityLayers.agda) | Based path types in the simplicial model at vertices, edges, and triangles, where they have the form that the naturality relations give them. |
| [`BasedPaths`](BasedPaths.agda) | Based path types in the simplicial model, with their reflexive points and the J rule at every face of the simplex. |
| [`IdentityTypes`](IdentityTypes.agda) | Identity types in the simplicial model: Id A s t is the based path type at s, substituted along the term t. |
| [`JPieces`](JPieces.agda) | Lemmas for the J rule of the simplicial model: applied to data that are coercions of the reflexive data, J returns a coercion of the base case. |
| [`Lambda`](Lambda.agda) | λ-abstraction in the simplicial model, and its inverse, the application of a function to a variable. |
| [`JTriangles`](JTriangles.agda) | The J rule of the simplicial model at triangles, in the form of the ternary naturality relation, with its base case and β-law. |
| [`Reflexivity`](Reflexivity.agda) | Reflexivity in the simplicial model: the term refl, and the substitution that a J motive is restricted along. |
| [`Substitution`](Substitution.agda) | Substitution into terms, weakening, and variables in the simplicial model. |
| [`J`](J.agda) | The J rule in the simplicial model, as an operation on terms, together with its β-law. |
| [`ObjectPairing`](ObjectPairing.agda) | Extension of a substitution by an object, and its lifting under an object binder, in the simplicial model. |
| [`Clauses`](Clauses.agda) | The simplicial model's clauses for contexts, types, weakening, variables, substitution, reflexivity, and J, at the types the language gives them. |
| [`ClausesObjects`](ClausesObjects.agda) | The simplicial model's clauses for objects, arrow types, λ-abstraction, and the identity, composition, and lifting of substitutions. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Conversions`](Conversions/README.md) | The model respects every conversion of the language. |
| [`Interpretation`](Interpretation/README.md) | The interpretation of the language in the model. |
| [`Uniqueness`](Uniqueness/README.md) | A cell in the model is determined by its restriction to a smaller face. |
| [`Nerve`](Nerve/README.md) | The nerve of a chain of maps, as a type in the model. |
| [`Letters`](Letters/README.md) | The type of arrows in the model, over a chain of graphs. |
| [`Triangle`](Triangle/README.md) | At a triangle, the model is the ternary naturality relation. |
| [`FaceRestriction`](FaceRestriction/README.md) | Restricting the model to a face of a tetrahedron gives the model of that face. |
