# Comparison/Model/Conversions

The model respects every conversion of the language.

In the simplicial model the conversion rules of the language do not hold on
the nose, but as relations between types, substitutions, and terms, which
act on labels by coercions (`Base`, `Relations`).  The numbered modules
prove the rules, a few at a time: substitution and its laws (`Step01` to
`Step06`), λ-abstraction, the identity types, Π-types, arrow types, and J
along a morphism of based path spaces (`Step08` to `Step18`, and `Step36`).
`Interface` lists the rules in the order of the language, and `Step34` and
`Main` supply its last parameters, up to those for composition, which
depend on the graph.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The simplicial model respects J along a morphism of based path spaces, in the form of the conversion rule JN of the outer language. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Base`](Base.agda) | Conversions between types of the simplicial model, their action on terms, and their reflexivity, symmetry, and transitivity. |
| [`Relations`](Relations.agda) | Conversions between terms and between substitutions in the simplicial model; converting a substitution converts the types and terms it is applied to. |
| [`Interface`](Interface.agda) | The conversion rules of the outer language, one by one, as statements about the simplicial model, for use in the interpretation. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Substitution into types respects identity and composition, and composition of substitutions is unital and associative. |
| [`Step02`](Step02.agda) | Substitution into terms respects identity and composition, substitution into types respects conversions, and weakening an extended substitution forgets the added term. |
| [`Step03`](Step03.agda) | The conversion rules for substitutions into an extended context: pairing with a term, its η-rule, lifting under a binder, and the empty context. |
| [`Step04`](Step04.agda) | The conversion rules for substitutions extended by an object, and for lifting under an object binder. |
| [`Step05`](Step05.agda) | The conversion rules for terms that involve only coercion, substitution, and the variable. |
| [`Step06`](Step06.agda) | Extending a substitution by an object respects conversion of the object, and the variable for objects reads the object back. |
| [`Step07`](Step07.agda) | The β- and η-rules for λ-abstraction, over types and over objects. |
| [`Step08`](Step08.agda) | J over one based path, or over a tuple of them, gives results that are related by coercions when all its data are. |
| [`Step09`](Step09.agda) | Two boundaries over different contexts and types can be related level by level by coercions; between boundaries of one type this is equality. |
| [`Step10`](Step10.agda) | Based path types at edges and at triangles are equal when their data are related by coercions. |
| [`Step11`](Step11.agda) | The J rules at edges and at triangles give results that are related by coercions when all their data are. |
| [`Step12`](Step12.agda) | The J rule on diagrams of based paths commutes with a morphism of based path spaces, up to coercions, at every face. |
| [`Step13`](Step13.agda) | Based path types at the faces of dimension ≥ 3 commute with a morphism of based path spaces, up to coercions. |
| [`Step14`](Step14.agda) | The J rule for terms commutes with a morphism of based path spaces, at the vertices of the simplex. |
| [`Step15`](Step15.agda) | The J rule for terms commutes with a morphism of based path spaces, at edges and at faces of dimension ≥ 3. |
| [`Step16`](Step16.agda) | Lemmas on the data of the J rule at a triangle, for comparing it along a morphism of based path spaces. |
| [`Step17`](Step17.agda) | For the J rule at a triangle, along a morphism of based path spaces, the data at the vertices and at the edges are related. |
| [`Step18`](Step18.agda) | The J rule for terms commutes with a morphism of based path spaces, at triangles, and so at every face of positive dimension. |
| [`Step19`](Step19.agda) | Curried Π-types over the boundaries of a type respect conversions of the type and substitution into it. |
| [`Step20`](Step20.agda) | Substitution into a based path type along a lifted substitution, the conversion IdV↑, proved together with J along a substitution. |
| [`Step21`](Step21.agda) | Identity types and based path types commute with substitution, the conversions Id[] and IdV[]; the conversion reflV≈ also holds. |
| [`Step22`](Step22.agda) | A conversion A ≈ B induces a map of contexts from Γ ▷ A to Γ ▷ B whose components are given judgmentally. |
| [`Step23`](Step23.agda) | Identity types respect conversion of the type and of both endpoints, the conversion IdC, proved together with J along a conversion. |
| [`Step24`](Step24.agda) | Substitution into a Π-type is the Π-type of the substituted domain and codomain, the conversion Π[]. |
| [`Step25`](Step25.agda) | Π-types respect conversion of the domain and of the codomain over it, the conversion ΠC. |
| [`Step26`](Step26.agda) | Π-types respect conversion of the codomain over a fixed domain; over objects this is the conversion ΠoC. |
| [`Step27`](Step27.agda) | The inverse of λ-abstraction commutes with conversion of the Π-type and with substitution, the conversions unlam-ΠC and unlam[]. |
| [`Step28`](Step28.agda) | λ-abstraction and its inverse respect conversion of terms, over types and over objects. |
| [`Step29`](Step29.agda) | λ-abstraction commutes with substitution, the conversion lam[], and its inverse with conversion of the codomain. |
| [`Step30`](Step30.agda) | Substitution into a Π-type over objects is the Π-type of the substituted codomain, the conversion Πo[]. |
| [`Step31`](Step31.agda) | λ-abstraction over objects, and its inverse, commute with substitution, the conversions lamo[] and unlamo[]. |
| [`Step32`](Step32.agda) | The conversion rules for reflexivity, the β-rule for J, and the model's clauses for coercion along a conversion. |
| [`Step33`](Step33.agda) | Arrow types commute with substitution and respect conversion of their endpoints, the conversions hom[] and homC. |
| [`Step34`](Step34.agda) | The conversion rules for identity types, collected in the form that the outer language gives them. |
| [`Step35`](Step35.agda) | The two maps from Γ ▷ A to Γ ▷ B that a conversion A ≈ B induces, in Conversions.Step22 and in Conversions.Step25, agree. |
| [`Step36`](Step36.agda) | The J rule for terms commutes with a morphism of based path spaces, as a conversion between terms. |
