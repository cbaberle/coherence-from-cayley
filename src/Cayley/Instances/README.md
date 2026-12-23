# Instances

Semigroups, set-valued graphs, and semi-simplicial types, with their levelwise-set and levelwise-groupoid parts.

The recursion is specialised to one object, which gives ∞-semigroups, and to semi-simplicial types, which are ∞-functors from the opposite of the semi-simplex category to types. `SetValuedGraphs` shows that on a graph with sets of arrows an ∞-semicategory structure is just an associative composition, and `SimplexStructure` uses this to define semi-simplicial types without further assumptions. `SemiSimplicialSets` and `SemiSimplicialGroupoids` show that, when the simplices are sets or 1-types, the definition gives semi-simplicial sets or pseudofunctors to groupoids, in all degrees at once. Start with `Semigroups` and `SemiSimplicialTypes`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`SemiSimplicialTypes`](SemiSimplicialTypes.agda) | Semi-simplicial types: families of types X₀, X₁, … with an ∞-functor from the opposite of the semi-simplex category Δ₊ to the types X a → X b. |
| [`Semigroups`](Semigroups.agda) | The type of ∞-semigroup structures on a type, as ∞-semicategory structures with one object. |
| [`SetValuedGraphs`](SetValuedGraphs.agda) | On a graph whose types of arrows are sets, an ∞-semicategory structure is just an associative composition. |
| [`FamilyHomsLevel1`](FamilyHomsLevel1.agda) | Homomorphisms of level 1 into a graph of functions are functoriality paths together with, for each composable triple, a square of paths in the fibres. |
| [`SimplexStructure`](SimplexStructure.agda) | The category Δ₊ᵒᵖ carries exactly one ∞-semicategory structure over its composition, so the type SST∞ of semi-simplicial types is defined without further assumptions. |
| [`SemiSimplicialSets`](SemiSimplicialSets.agda) | Semi-simplicial types whose types of simplices are sets are the same as semi-simplicial sets. |
| [`SemiSimplicialGroupoids`](SemiSimplicialGroupoids.agda) | Semi-simplicial types whose types of simplices are 1-types are the same as non-unital pseudofunctors from Δ₊ᵒᵖ to groupoids. |
| [`FamilyHomsLevel2`](FamilyHomsLevel2.agda) | Homomorphisms of level 2 into a graph of functions are homomorphisms of level 1 together with fillers of the multiplihedron J₄. |
