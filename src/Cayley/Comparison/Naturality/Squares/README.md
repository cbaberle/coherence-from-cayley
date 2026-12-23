# Comparison/Naturality/Squares

Squares of naturality relations, and dividing one relation by another.

When a cone is restricted in two different ways, the results have to
agree.  This folder has the tools for such squares: relations along two
maps compose uniquely (`IdentityTowers`, `Composites`), and a relation
along the second map can be recovered from those along the first and along
the composite (`Division`).  The other modules prepare the main example, in
which the square consists of the lower data, the cone of a label, the
small cone, and the model at a face.  Start with `IdentityTowers` and
`Division`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`IdentityTowers`](IdentityTowers.agda) | At identity towers, naturality relations along composable maps compose and divide uniquely, if the relations of arrows do. |
| [`Composites`](Composites.agda) | Naturality relations along two composable maps have a unique composite at every cell type and cell context, if the relations of arrows compose and divide uniquely and the first is functional. |
| [`ConeRestriction`](ConeRestriction.agda) | A Π over the words of the model at a face is the Π over the words of the small cone, if its components at the second object are contractible. |
| [`Division`](Division.agda) | Given cells related along a map ι₁ and along a composite ι₂ ∘ ι₁, we build the relation along ι₂ and the triangle between the three. |
| [`RestWords`](RestWords.agda) | The words whose second object is not a given one can be singled out inside the leaf of a Π over words, by a guard. |
| [`RestLevel`](RestLevel.agda) | At one level, the words of the model at a face that start at the top and whose second object is not the face form the small cone, given a naturality relation below that level. |
| [`Letters`](Letters.agda) | The arrows of the two triangles of models that make up the square of the second peel at a face. |
| [`Models`](Models.agda) | The ternary naturality relations of the two triangles in the square of the second peel at a face. |
