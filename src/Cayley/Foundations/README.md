# Foundations

Paths, equivalences, propositions, iterated identity types, and the first consequence of the parametricity axiom.

These modules hold the homotopy type theory that everything else uses, without a library. Most of it is standard. Two things are not: `Parametricity` derives from the parametricity axiom that every map from the type of propositions to a small type is constant, which is the only form in which the axiom is used, and `IteratedIdentity` shows that fixing the ends of a section over the propositions raises the dimension of an iterated identity type by one, which is the lemma behind the dimension theorem. Start with `Prelude`, and then read `Parametricity`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Prelude`](Prelude.agda) | The basic definitions of homotopy type theory used throughout: paths, equivalences, function extensionality, univalence, contractible types, propositions, fibres, and the type hProp of small propositions. |
| [`Equivalences`](Equivalences.agda) | Closure properties of equivalences under Σ, Π, and ×, with the path algebra and the contractions of singletons that the correctness proofs use. |
| [`Propositions`](Propositions.agda) | Being a proposition and being contractible are propositions, and logically equivalent propositions are equal. |
| [`IteratedIdentity`](IteratedIdentity.agda) | Fixing the two ends of a section over hProp raises the dimension of a family of iterated identity types by one. |
| [`Parametricity`](Parametricity.agda) | Under the parametricity axiom, every map from hProp to a small type is constant, so that hProp behaves as a connected interval as far as small types can see. |
| [`SigmaSplitting`](SigmaSplitting.agda) | An equivalence of Σ-types that lies over an equivalence of the bases is an equivalence on the fibres, and its inverse is computed fibrewise. |
