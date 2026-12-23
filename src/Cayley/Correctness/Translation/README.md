# Correctness/Translation

The Cayley translation of the outer language, and the tower of cells it generates.

The Cayley translation sends a term of the outer language to its value at a further arrow, a world, together with a lift: a path to the right-bracketed normal form. A cell with composite arguments is translated by path induction on the lifts of the arguments, its J-extension. `Translation` defines the translation on the whole language, with the lemmas for its clauses in the modules before it. The modules from `Words` to `Tower` build the tower of cells K₃, K₄, K₅, … by iterating it, and `CanonicalPoint` shows that the J-extension of a cell, at reflexive lifts, is the cell. Start with `Tower`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Generic`](Generic.agda) | The translations of the type formers, over any context: Π-types over arrows and over objects, identity types, and based path types, with path induction over the last. |
| [`Words`](Words.agda) | Words of composable letters, and Π-types over a word: the form of every cell type. |
| [`ConversionLemmas`](ConversionLemmas.agda) | Lemmas for the translation of conversions: substitutions into an extended context are compared componentwise, conversions of contexts compose, and translated conversions satisfy the groupoid laws. |
| [`Kernel`](Kernel.agda) | The clauses of the Cayley translation, each as a definition of its own over free substitutions, types, and terms. |
| [`Composition`](Composition.agda) | The translation of a composite: its lift is an associator followed by the lifts of the two factors. |
| [`Lambda`](Lambda.agda) | The translations of abstraction and application satisfy the conversion rules of Π-types. |
| [`TypeNaturality`](TypeNaturality.agda) | The translated types are natural in the substitution and respect conversion. |
| [`JBeta`](JBeta.agda) | The translated eliminator J satisfies its computation rule. |
| [`JNaturality`](JNaturality.agda) | The translated eliminator J is natural: it commutes with the translations of substitutions. |
| [`Translation`](Translation.agda) | The Cayley translation 𝒞 of the outer language, which sends each cell to the next: an arrow goes to its lift, a path to its normal form, and an identity type to a type of squares. |
| [`CanonicalSubstitution`](CanonicalSubstitution.agda) | The substitution that puts the canonical worlds and lifts into a translated word: each world is a composite of letters, and each lift is a reflexivity. |
| [`CellShapes`](CellShapes.agda) | The Cayley translation of an iterated identity type over a type of arrows is again one. |
| [`JExtension`](JExtension.agda) | A term over the letters of a word extends to all worlds and lifts over the word, because these form a chain of singletons. |
| [`PulledBackTelescope`](PulledBackTelescope.agda) | The translated word of a cell can be pulled back along a substitution into a translated context. |
| [`SingletonChain`](SingletonChain.agda) | The chain of singletons over a word maps into the translated word. |
| [`JExtensionBase`](JExtensionBase.agda) | The base case of the J-extension of a cell is the cell applied to its word: the substitutions on the two sides agree. |
| [`TelescopeToChain`](TelescopeToChain.agda) | The translated word, pulled back to another context, maps into the chain of singletons over the word. |
| [`Application`](Application.agda) | Applying a term to all the variables of a word, one binder at a time, agrees with applying it along the translated word pulled back to another context. |
| [`ApplicationNaturality`](ApplicationNaturality.agda) | Applying a term to a word commutes with substitution. |
| [`CellExtension`](CellExtension.agda) | The J-extension of a cell: a cell given at letters extends to words of composites, by path induction on their lifts. |
| [`Tower`](Tower.agda) | The tower of cells K₃, K₄, K₅, …: each cell type is the Cayley translation of the one before, over all the cells below it. |
| [`CanonicalPoint`](CanonicalPoint.agda) | At its canonical point, where all lifts are reflexivities, the J-extension of a cell is the cell itself, for words of every length. |
| [`Levels`](Levels.agda) | The contexts and types of the cells, indexed by outer natural numbers and independent of the type of objects. |
