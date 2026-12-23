# Comparison/Support

The free-face property, and which cells each datum actually reads.

This folder has two parts. The first proves the free-face property: a cell through a face contains the matching cell of the face's own cone once, so the pairs of the two form a contractible type (`FreeFaceProperty`). The second asks what the rest of the cell depends on. The canonical substitution κ places a cell in its context, and it reads the cells below only at words that start at the new root, never at the free face; this follows from the naturality of the J-extension of a cell in its base context (`Factorisation`, then `CanonicalSubstitution`). Start with `FreeFaceProperty`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`FreeFaceGeneric`](FreeFaceGeneric.agda) | The free-face property on free data: at hom, and at an identity type over a type that has it, the lifts of a value form a contractible type. |
| [`FreeFaceIdentityType`](FreeFaceIdentityType.agda) | In the strict lifts Ω, the translated identity type at a free path is a path over, whose far end is transported back along that path. |
| [`SingletonChain`](SingletonChain.agda) | The chain of singletons over a word, its section, and the J-extension along it commute with a change of base. |
| [`ChainMap`](ChainMap.agda) | The chain map, which sends a chain of singletons into the translated context, commutes with a change of base. |
| [`WordLambda`](WordLambda.agda) | λ-abstraction over a whole word, and the β-law for applying the result to that word. |
| [`Telescope`](Telescope.agda) | The translated word, pulled back along a substitution, commutes with a change of base, and so does λ-abstraction over it. |
| [`BodyHeads`](BodyHeads.agda) | Every cell body is built from hom by identity types and substitutions, and the Cayley translation keeps types in this form. |
| [`CanonicalSubstitution`](CanonicalSubstitution.agda) | The canonical substitution κ, which places a cell in its context, factors through any factorisation of θ, the base point of the level. |
| [`CanonicalSubstitutionBase`](CanonicalSubstitutionBase.agda) | At every level, the base part of the canonical substitution κ is θ, the base point of the level, at the new root of the word. |
| [`CellExtension`](CellExtension.agda) | The J-extension of a cell commutes with substitution in its base context, so it reads that context only through the base point, the cell, and the base case. |
| [`Factorisation`](Factorisation.agda) | At every level, the base point θ of the next level reads the next cell only through its values at the words that start at the base object. |
| [`FreeFaceProperty`](FreeFaceProperty.agda) | The free-face property, in every degree: the pairs of a pointwise cell through a face and the cell of that face's own cone inside it form a contractible type. |
| [`RootedWords`](RootedWords.agda) | A pointwise cell, as a product over words, splits by the object at which the words start: those that start at one chosen object are a factor. |

**Subfolders**, in reading order

| | |
|---|---|
| [`LevelZero`](LevelZero/README.md) | The same at the lowest level, where the associator needs separate treatment. |
