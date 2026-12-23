# Correctness/Evaluation

What the translated cells mean: the evaluation relation, and the evaluation half of the step.

A relational cell of the Cayley map can be evaluated at a world, and the evaluation lemma (`NextLevel`) says that this identifies the relational cells with the cells of the next level. The argument is a logical relation between the relational value of a term, its strict value with its lifts, and its translated value (`EvaluationRelation`). At a cell type this relation is a one-to-one correspondence (`CellTypes`), and a family of translated cells is determined by its values at the canonical worlds (`Restriction`). The modules with `Generic` in their names compute the interpretation of the translation clause by clause, because evaluating it at a closed term is too expensive. Start with `NextLevel`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`ApComposition`](ApComposition.agda) | The strict associator has a canonical lift at the worlds, because ap commutes with composition of functions. |
| [`StrictLifts`](StrictLifts.agda) | The strict lifts Ω: every type of the language becomes a predicate on its strict values, saying how they act on worlds, and every term preserves it. |
| [`K4Template`](K4Template.agda) | The pentagon with its composites and transports written by J, as the interpretation of the tower's K₄ produces them, is equivalent to the K₄ computed directly in LowLevels.Cells. |
| [`Generic`](Generic.agda) | The interpretation of the translated types of arrows and identity types, and of the translated composite, computed at generic terms. |
| [`GenericConstructors`](GenericConstructors.agda) | The interpretation of every constructor of the translation other than J, computed at generic arguments. |
| [`OuterFunext`](OuterFunext.agda) | Consequences of function extensionality for outer equality, used to remove coercions under binders. |
| [`RelationalGeneric`](RelationalGeneric.agda) | The relational interpretation of inverses, transports, composites, and images of paths, computed at generic terms. |
| [`GenericJ`](GenericJ.agda) | The interpretation of the translated J is a double J, on a path and on the path over it that the translation adds. |
| [`RelationalIdentityType`](RelationalIdentityType.agda) | The relational interpretation of a translated identity type is a type of paths over, computed at generic terms. |
| [`Chaining`](Chaining.agda) | The computation rules of the interpreted translation, in a form that can be chained along the syntax of a term. |
| [`StrictUniqueness`](StrictUniqueness.agda) | A strict cell, together with its lifts at all worlds, is unique. |
| [`EvaluationRelationBase`](EvaluationRelationBase.agda) | The lemmas behind the evaluation relation that do not mention it: how coercions, transports, and the interpretation of J behave on its three sides. |
| [`GenericApplication`](GenericApplication.agda) | Applying a translated function to translated arguments computes as expected, one binder at a time, at generic terms. |
| [`CellExtension`](CellExtension.agda) | The J-extension of a cell, interpreted and applied to a translated word, agrees layer by layer with a function on the pulled-back telescope. |
| [`EvaluationRelation`](EvaluationRelation.agda) | The evaluation relation says when a translated value is the value of a relational one at the worlds, and every term and conversion of the language preserves it. |
| [`Correspondences`](Correspondences.agda) | One-to-one correspondences between relational values and families of translated values over the worlds: at arrows, and at identity types over a correspondence. |
| [`IdentityTowers`](IdentityTowers.agda) | At an iterated identity type over a type of arrows, the evaluation relation is a one-to-one correspondence over the worlds. |
| [`CellTypes`](CellTypes.agda) | At every cell type, the evaluation relation is a one-to-one correspondence between relational cells and families of translated cells. |
| [`Restriction`](Restriction.agda) | Families of translated cells over all worlds are determined by their values at the canonical points, and these values are the cells of the next level. |
| [`ExplicitTower`](ExplicitTower.agda) | The explicit structures of every level, a composition law with fillers of the cells, with the relational homomorphisms between them and the structure identity principle for them. |
| [`JBeta`](JBeta.agda) | The interpreted J-extension of a cell, read at the canonical points, is the cell applied to its word. |
| [`TelescopeBeta`](TelescopeBeta.agda) | A translated cell applied to a word agrees with the function on the pulled-back telescope that it comes from, for words of every length. |
| [`JBetaRestricted`](JBetaRestricted.agda) | Restricting the J-extension of a cell to the canonical points gives the cell back. |
| [`NextLevel`](NextLevel.agda) | The evaluation lemma, one level at a time: a relational cell of the Cayley map into the strict target is the same as a cell of the next level. |
