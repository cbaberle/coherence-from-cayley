# Comparison/Model/Interpretation

The interpretation of the language in the model.

Here the clauses and conversion rules of the simplicial model are put
together into an interpretation of the outer language (`Base`), by one
mutual recursion with a clause for each constructor.  Its only parameters
are the composition of arrows and the rule JN, which
`Model/Conversions/Main` proves.  `Composition` obtains composition over all
contexts, with its two laws, from the composite of a single generic pair of
arrows.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Base`](Base.agda) | The outer language, with all its conversions, is interpreted in the simplicial model over Δ^d, given composition of arrows and the rule JN. |
| [`Composition`](Composition.agda) | Composition of arrows in the simplicial model, over every context, from the composite of one generic pair of composable arrows. |
