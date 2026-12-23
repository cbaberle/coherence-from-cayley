# Correctness/Syntax

The outer language, its conversions, its relational model, and identity extension.

The outer language is a small dependent type theory with arrows, composition, identity types, and path induction, defined in the outer level of two-level type theory, with its interpretation in any graph with a composition. `RelationalModel` interprets it in relations along a map of graphs, which is the relational translation of the paper. The modules on identity extension show that, along the identity map, the relation of a type is its identity type, and the induction uses this as a structure identity principle. Start with `Base`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Base`](Base.agda) | The outer language 𝓛, in which the coherence cells are written: a small dependent type theory with identity types and path induction, and its interpretation in any graph with a composition. |
| [`Conversions`](Conversions.agda) | The conversions of the outer language that later constructions need, stated so that coercions between convertible types can be ignored. |
| [`RelationalModel`](RelationalModel.agda) | The relational model of the outer language: along a map of graphs with a functoriality witness, every type becomes a relation between its two interpretations, and every term preserves it. |
| [`IdentityExtensionGeneric`](IdentityExtensionGeneric.agda) | Predicates that say when an element of a relational model over the diagonal is reflexive, and the lemma that each conversion of the language needs about them. |
| [`IdentityExtension`](IdentityExtension.agda) | Along the identity map of a graph, every term of the outer language sends reflexive relational points to reflexive relational values. |
| [`IdentityExtensionStatements`](IdentityExtensionStatements.agda) | Identity extension: along the identity map of a graph, the relation of every type is a one-to-one correspondence with a reflexive element at every value, and so is its identity type. |
