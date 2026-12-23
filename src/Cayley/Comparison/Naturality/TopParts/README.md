# Comparison/Naturality/TopParts

Hypothesis (R2): the part at the top object is a product over the top simplices.

This folder proves hypothesis (R2): the part of the big model at the words
that start at the top object is the product, over the top simplices x, of
the same part of the cone over x.  The equivalence restricts words along the
inclusion that sends the top object of the cone to x (`Inclusion`, `Words`,
`Level`).  To pass to the next level, the relation along this inclusion is
extended by division (`Invariant`), and `Tower` runs the recursion.  `Main`
states (R1) and (R2) together, as the assembly needs them, and `Joint` does
degree 2, where the explicit low degrees meet the general step.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | (R1) and (R2) for the big model and the cones over its top simplices, at every level: all that is needed to split off the top simplices. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Counit`](Counit.agda) | The second triangle identity of an equivalence with half-adjoint data: the inverse sends the counit to the unit. |
| [`CounitCoherence`](CounitCoherence.agda) | A general lemma for equivalences built level by level: the counit at level i + 1 projects to the counit at level i. |
| [`PeelingCoherence`](PeelingCoherence.agda) | For the equivalences that peel the cells level by level, the counit at level i + 1 projects to the counit at level i. |
| [`JointBigSide`](JointBigSide.agda) | In degree 2, at level 0, the big cone's words through the triangles are a Π-type of path equations. |
| [`Relocation`](Relocation.agda) | Towers built separately over one small model can be compared at a common canonical point, and moving to it commutes with passing to the next level. |
| [`Inclusion`](Inclusion.agda) | The cone over a top simplex x includes into the big model, by sending its top object to x. |
| [`Joint`](Joint.agda) | (R2) in degree 2, at level 0: the big cone's words through the triangles are the product, over the triangles θ, of the words of the model at θ. |
| [`TowerRelocation`](TowerRelocation.agda) | The inverse of a peel returns the top part it was given: the top part of the cell it builds is the given one. |
| [`Triangle`](Triangle.agda) | The ternary naturality relation for the triangle of the lower data, the cone over a top simplex x, and the big model. |
| [`Words`](Words.agda) | A Π over words restricts along the inclusion of the cone over x into the big model, if its components at words that start at a top object are contractible. |
| [`Level`](Level.agda) | (R2) at one level: the top part of the big model is the product, over the top simplices, of the top parts of their cones, given relations between the points below it. |
| [`Invariant`](Invariant.agda) | What the proof of (R2) carries from level to level: for every top simplex x, the big model's cells and those of the cone over x are related along the inclusion ι_x. |
| [`Tower`](Tower.agda) | (R2) at every level and at the last one, by recursion on the level, together with the invariant that carries the recursion. |
