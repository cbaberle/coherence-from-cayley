# Collage

The collage of a map, the hom operator, glue types, and the structure-homomorphism principles.

A homomorphism between two structures along a map f is defined as a section of the structure over the collage of f, a family over the propositions that interpolates between the domain and the codomain. The structure-homomorphism principles say that, under the parametricity axiom, this gives the expected notion: a path for the identity family, and a homotopy for binary operations and for functions. `Glue` has the general principle, for structures that are glue types, and `GlueEnds` applies it to the hom operator. Start with `Base` and `Hom`, and then read `HomomorphismPrinciple`, which is the simplest case. `HomSigma` splits homomorphisms of structures with two layers, as the recursion needs.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Base`](Base.agda) | The collage of a map f : X → Y is a family of types over the propositions that interpolates between X, at the true proposition, and Y, at the false one. |
| [`Hom`](Hom.agda) | The hom operator: a homomorphism between two structures along a map of graphs is a section of the structure family over the collage of the map, with the two structures as its ends. |
| [`ConeContraction`](ConeContraction.agda) | Under the parametricity axiom, a map from partial elements into a small type is determined by its value at the empty partial element. |
| [`HomSigma`](HomSigma.agda) | A hom of structures with two layers is a hom of the first layers together with a dependent hom of the second layers over it. |
| [`HomomorphismPrinciple`](HomomorphismPrinciple.agda) | Under the parametricity axiom, a homomorphism along f : X → Y for the identity family, from a point a to a point b, is a path f a ≡ b. |
| [`Glue`](Glue.agda) | Under the parametricity axiom, sections of a glue type over all propositions have a normal form: a function on the codomain, and data on the fibres. |
| [`HomSigmaNatural`](HomSigmaNatural.agda) | The decomposition of a hom of two-layer structures is natural in the family of second layers. |
| [`HomomorphismPrincipleBinary`](HomomorphismPrincipleBinary.agda) | Under the parametricity axiom, a homomorphism between two binary operations is a proof that the maps on the carriers carry one operation to the other. |
| [`HomomorphismPrincipleFunctions`](HomomorphismPrincipleFunctions.agda) | Under the parametricity axiom, a homomorphism between two functions is a homotopy that makes the square with the maps on the carriers commute. |
| [`GlueEnds`](GlueEnds.agda) | If a structure family is, at each collage, equivalent to the sections of a glue type, then its homs are given by the relational condition between the two ends of a section. |
