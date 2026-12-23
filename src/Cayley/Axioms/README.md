# Axioms

The four postulates, and the few definitions needed to state them: function extensionality and univalence, the parametricity axiom, and function extensionality for outer equality.

Everything that the development assumes is stated here, in the smallest modules possible, so that it can be read in a few minutes. `Univalence` has function extensionality and univalence, and `Parametricity` has Lord's parametricity axiom. `OuterFunext` has function extensionality for the strict equality of two-level type theory, and only the two-level modules use it. No other module contains a postulate.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Basics`](Basics.agda) | The definitions needed to state the postulates: basic types, paths, equivalences, and the maps that function extensionality and univalence assert to be equivalences. |
| [`OuterEquality`](OuterEquality.agda) | Outer equality: strict equality of inner terms, as a type of the outer level of two-level type theory. |
| [`OuterFunext`](OuterFunext.agda) | Function extensionality for outer equality: the only postulate that is special to the two-level modules. |
| [`Parametricity`](Parametricity.agda) | Lord's parametricity axiom: for every small type A, the map A → (Set → A) that sends a point to the constant function at it is an equivalence. |
| [`Univalence`](Univalence.agda) | The two postulates of homotopy type theory, function extensionality and univalence, each as the statement that a canonical map is an equivalence. |
