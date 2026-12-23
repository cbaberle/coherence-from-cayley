# LowLevels/Level3

Correctness at level 3: its core lemma, its two clauses, and the evaluation of J₄ to Mac Lane's K₅.

A structure of level 3 is a composition law with an associator, a filler of the pentagon, and a filler of Mac Lane's associahedron K₅. The proof follows that of level 2, one dimension up: the core lemma identifies homomorphisms between pentagonators with fillers of the multiplihedron J₄, and at the Cayley map J₄ evaluates to K₅. Two points are new at this level. The data of a structure are read in two ways, which have to agree (`BaseFibration` and `ClauseCompatibility`), and the ends of a homomorphism are analysed with a structure identity principle (`IdentityPrinciple1` and `IdentityPrinciple2`). Start with `Correctness`, and then read `Multiplihedron` and `MacLaneK5` for the two polyhedra.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`GluePaths`](GluePaths.agda) | Composites and images of paths in a glue type are computed on the codomain and fibre parts separately. |
| [`CollageAssociators`](CollageAssociators.agda) | An opaque copy of the associators at the collage, so that later comparisons never unfold them. |
| [`IdentityPrinciple1`](IdentityPrinciple1.agda) | The structure identity principle for composition laws and associators: transport along an equivalence of graphs lands on a given structure exactly when the equivalence is a homomorphism to it. |
| [`Base0`](Base0.agda) | The explicit base at level 1: functoriality witnesses are the same as homomorphisms of composition laws, by an equivalence whose ends are explicit. |
| [`Multiplihedron`](Multiplihedron.agda) | The multiplihedron J₄: the condition that a map between compositions with associators and pentagonators respects the pentagonators. |
| [`Pentagonators`](Pentagonators.agda) | Pentagonators at the collage, over a composition law and an associator in normal form, are the sections of a glue type of paths. |
| [`Base1`](Base1.agda) | Functoriality witnesses with hexagon fillers are the same as homomorphisms of compositions with associators, by an explicit equivalence. |
| [`FibrePoints`](FibrePoints.agda) | A 2-path between paths in the fibres of a map, with prescribed domain component, is a 3-cell between their 2-cells, compatibly with composition and whiskering. |
| [`MacLaneK5`](MacLaneK5.agda) | Mac Lane's associahedron K₅ as a type: the fillers of a 3-cell whose boundary has six pentagons and three naturality squares. |
| [`PointwisePaths`](PointwisePaths.agda) | Paths of paths between functions of two arguments are pointwise, compatibly with pasting squares. |
| [`EndProjections`](EndProjections.agda) | The projections from the two ends of a collage to the domain and to the codomain are compatible with composing and whiskering paths, component by component. |
| [`IdentityPrinciple2`](IdentityPrinciple2.agda) | The structure identity principle for pentagonators: transport along an equivalence of graphs lands on a given pentagonator exactly when a multiplihedron J₄ is filled. |
| [`MultiplihedronValues`](MultiplihedronValues.agda) | Evaluated at a further arrow, a hexagon for the Cayley map is a pentagon, and the top face of the multiplihedron J₄ is a pentagon composed with that arrow. |
| [`Base2`](Base2.agda) | The explicit base at level 2: an equivalence from functoriality witnesses with hexagon fillers to homomorphisms of level-1 structures, whose two ends are given by explicit relational data. |
| [`MultiplihedronFaces`](MultiplihedronFaces.agda) | At the Cayley map, the multiplihedron J₄ evaluates to K₅: its five lateral squares become the five lateral faces of K₅. |
| [`TopEnd`](TopEnd.agda) | The condition at the end ⊤ of a homomorphism between pentagonators is, pointwise, an equation between 2-paths in the domain. |
| [`Base2Opaque`](Base2Opaque.agda) | An opaque copy of the explicit base at level 2, so that comparing two instances of it does not unfold it. |
| [`BottomEnd`](BottomEnd.agda) | The condition at the end ⊥ of a homomorphism between pentagonators says that the codomain part of its normal form is trivial. |
| [`CanonicalPoints`](CanonicalPoints.agda) | At the canonical points of the collage, the two sides of the pentagon evaluate to the two pastings of hexagons in the boundary of the multiplihedron J₄. |
| [`BaseFibration`](BaseFibration.agda) | The explicit base at level 2 lies over the one at level 1, and its fibres are the core lemma of level 2. |
| [`CoreLemma1`](CoreLemma1.agda) | A homomorphism between pentagonators has a normal form: data on the codomain and on the fibres of the map, with one condition at each end. |
| [`Clause1`](Clause1.agda) | Top cells at level 2 are fillers of the pentagon, over every structure of level 1 on every graph. |
| [`CoreLemma2`](CoreLemma2.agda) | Once the condition at ⊥ is used to remove the codomain part, a homomorphism between pentagonators is data on the fibres with the condition at ⊤. |
| [`CoreLemma3`](CoreLemma3.agda) | At the canonical points of the fibres, the condition at ⊤ is the multiplihedron J₄, which completes the core lemma at level 3. |
| [`Oracle2`](Oracle2.agda) | There is only one oracle at level 2: every polymorphic filler of the pentagon for function composition is trivial. |
| [`Clause2Ingredients`](Clause2Ingredients.agda) | The canonical pentagonator of a graph of functions is the trivial one, and the other inputs to the description of top cells at level 3. |
| [`CoreLemma`](CoreLemma.agda) | The core lemma at level 3: homomorphisms between pentagonators, into a strict target, are fillers of the multiplihedron J₄. |
| [`Clause2`](Clause2.agda) | Top cells at level 3 are fillers of the multiplihedron J₄ at the Cayley map. |
| [`ClauseCompatibility`](ClauseCompatibility.agda) | The two ways of reading an associator and a pentagonator off a structure of level 2 agree. |
| [`Coordinates`](Coordinates.agda) | Structures of levels 1, 2, and 3 in coordinates: a composition law, a functoriality witness for its Cayley map, a hexagon filler, and a filler of the multiplihedron. |
| [`Correctness`](Correctness.agda) | Correctness at level 3: a structure of level 3 on a graph is a composition law with an associator, a filler of the pentagon, and a filler of Mac Lane's associahedron K₅. |
| [`Oracle3`](Oracle3.agda) | There is only one oracle at level 3: every polymorphic filler of K₅ for function composition is trivial. |
