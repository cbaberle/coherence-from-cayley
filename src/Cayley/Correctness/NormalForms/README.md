# Correctness/NormalForms

Interpretation at the collage commutes with normal forms.

A value at the collage of a map is in normal form when it is given by a value in the codomain and, to the extent that the proposition holds, a related value in the domain. The theorem says that every term of the outer language sends normal forms to normal forms, and that a cell type at the collage has exactly one normal form over each such pair of values. It is proved by one induction over the syntax, in which being in normal form is a triangle of relations between the collage, the domain, and the codomain. Start with `Statement`, and then read `Main`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Interpretation at the collage commutes with normal forms: every term sends points in normal form to values in normal form. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Types`](Types.agda) | Normal-form evidence as triangles of relational values, for every type former of the language, and its compatibility with the conversions of types. |
| [`J`](J.agda) | Normal-form evidence respects the conversion that moves J along a morphism of based path spaces. |
| [`Lambda`](Lambda.agda) | Normal-form evidence respects the conversions that move application along a conversion of Π-types. |
| [`Terms`](Terms.agda) | Normal-form evidence respects the conversions of substitutions and terms. |
| [`Collage`](Collage.agda) | At the collage of a map F : H → K, a value over an arrow type is in normal form when its fibre part is the given relational value. |
| [`Interface`](Interface.agda) | What the induction needs to know about normal forms at the collage: when a point is in normal form, and its two ends. |
| [`Model`](Model.agda) | At each point of the proposition, every term of the language preserves the triangles that say that a value at the collage is in normal form. |
| [`Statement`](Statement.agda) | The statement that interpretation at the collage commutes with normal forms, for every context, type, and term of the language. |
| [`GlueEvidence`](GlueEvidence.agda) | Evidence that a value at the collage is the normal form of a glue value, for arbitrary relations, and its behaviour at identity types and at Π-types. |
