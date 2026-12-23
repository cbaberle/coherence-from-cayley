# Comparison/Model/Triangle

At a triangle, the model is the ternary naturality relation.

At a triangle, the simplicial model is the ternary naturality relation.
Precisely, every context, type, object, substitution, and term of the language
has the same meaning in both, up to outer equality; at the edges the same
holds with the binary relation.  The two comparisons are called FL₂ and FL₁.
`Statement` says what they mean, and `Main` proves them by one recursion over
the language, given two hypotheses on composition that
`Letters/TriangleComposition` verifies.  The steps treat one former of the
language each, first at an edge (Steps 02 to 05, 10, 11, and 25) and then at the
triangle.  All equalities are outer, so that each clause is a congruence.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | At a triangle, the simplicial model is the ternary naturality relation, for every context, type, object, substitution, and term, given hypotheses on composition and J. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Generic`](Generic.agda) | Outer equality between elements of different types, and congruences for Σ, Π, identity types, and J over it. |
| [`Model`](Model.agda) | The simplicial model over a triangle of graphs: two maps, a naturality relation on each of the three edges, and a ternary relation between them. |
| [`EdgeStatement`](EdgeStatement.agda) | What it means for the simplicial model at an edge to agree with the naturality relation, and agreement for the empty context, extension by a variable, and Π. |
| [`Statement`](Statement.agda) | What it means for the simplicial model at a triangle to agree with the ternary naturality relation, and agreement for the empty context and extension by a variable. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The hypothesis on composition at the triangle: the label of a composite of two terms is the ternary relation's composition of their labels. |
| [`Step02`](Step02.agda) | At an edge, coercion along a conversion, λ-abstraction, and its inverse mean the same in the model as in the naturality relation. |
| [`Step03`](Step03.agda) | At an edge, substitutions, and their action on types and terms, mean the same in the model as in the naturality relation. |
| [`Step04`](Step04.agda) | At an edge, the object type, the term that an object gives along a substitution, and the type of arrows mean the same in the model as in the naturality relation. |
| [`Step05`](Step05.agda) | At an edge, composition of terms means the same in the model as in the naturality relation, given that it does on labels. |
| [`Step06`](Step06.agda) | At the triangle, substitutions, and their action on types and terms, mean the same in the model as in the ternary relation. |
| [`Step07`](Step07.agda) | At the triangle, the label of a composite term is the ternary relation's composition, given the hypothesis of Step01. |
| [`Step08`](Step08.agda) | At the triangle, composition of terms means the same in the model as in the ternary relation, given the hypotheses of Step01 and Step05. |
| [`Step09`](Step09.agda) | At the triangle, coercion along a conversion means the same in the model as in the ternary relation. |
| [`Step10`](Step10.agda) | At an edge, identity types, reflexivity, and types of based paths mean the same in the model as in the naturality relation. |
| [`Step11`](Step11.agda) | At an edge, J means the same in the model as in the naturality relation. |
| [`Step12`](Step12.agda) | The identity types and the arrow type of the ternary relation respect outer equality in all their arguments. |
| [`Step13`](Step13.agda) | At the triangle, the lifting of a substitution along a type means the same in the model as in the ternary relation. |
| [`Step14`](Step14.agda) | At the triangle, the type of objects, extension by an object, and object variables mean the same in the model as in the ternary relation. |
| [`Step15`](Step15.agda) | At the triangle, the type of arrows between two objects means the same in the model as in the ternary relation. |
| [`Step16`](Step16.agda) | At the triangle, the type of paths from a given term means the same in the model as in the ternary relation. |
| [`Step17`](Step17.agda) | At the triangle, identity types and reflexivity mean the same in the model as in the ternary relation. |
| [`Step18`](Step18.agda) | Related labels of a context and related boundary values of a type give related labels of the extended context. |
| [`Step19`](Step19.agda) | The J-term at a triangle, as one datum that pairs the model's J with the J of the interpretation and of the naturality relations. |
| [`Step20`](Step20.agda) | The ternary relation's J respects outer equality in all its arguments: types, relations, motives, points, paths, and bases. |
| [`Step21`](Step21.agda) | At a triangle, each argument of the model's J is related to the matching argument of the ternary relation's J. |
| [`Step22`](Step22.agda) | At the triangle, J means the same in the model as in the ternary relation. |
| [`Step23`](Step23.agda) | The readings of the language in the model over a triangle and in the naturality relations, paired, and the clause of J stated for them. |
| [`Step24`](Step24.agda) | At the triangle, every J-term of the language means the same in the model as in the ternary relation. |
| [`Step25`](Step25.agda) | At an edge, applying the label of a Π-boundary in the model is applying the naturality relation's function. |
| [`Step26`](Step26.agda) | At the triangle, Π, and the product over objects, mean the same in the model as in the ternary relation. |
| [`Step27`](Step27.agda) | At the triangle, λ-abstraction means the same in the model as in the ternary relation. |
| [`Step28`](Step28.agda) | At the triangle, the inverse of λ-abstraction means the same in the model as in the ternary relation. |
| [`Step29`](Step29.agda) | At the triangle, abstraction over an object, and its inverse, mean the same in the model as in the ternary relation. |
| [`Step30`](Step30.agda) | At the triangle, extending a substitution by an object means the same in the model as in the ternary relation. |
| [`Step31`](Step31.agda) | At the triangle, the lifting of a substitution along an object means the same in the model as in the ternary relation. |
| [`Step32`](Step32.agda) | Agreement at the triangle for the contexts, types, and objects of the language: the clauses of Main's recursion for them. |
| [`Step33`](Step33.agda) | Agreement at the triangle for the substitutions of the language: the clauses of Main's recursion for them. |
| [`Step34`](Step34.agda) | Agreement at the triangle for all terms of the language but coercions and composites (and J, which is Step24): the clauses of Main's recursion. |
| [`Step35`](Step35.agda) | Agreement at the triangle for coercions and composites: the clauses of Main's recursion for them, over the hypotheses on composition. |
