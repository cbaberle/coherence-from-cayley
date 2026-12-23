# Comparison/Naturality/Triangles

Naturality along a composite of two maps is the composite of the naturalities.

For two composable maps of graphs, there are three naturality relations: one
for each map, and one for the composite.  This folder shows that they fit
together: the three witnesses that naturality gives for a term form a
triangle.  The proof is a second model of the language, a ternary relation
over the three binary ones, and `Main` puts it together from the clauses for
objects, arrows, Π-types, and J.  It is used wherever a restriction in two
steps has to be compared with the direct one.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Naturality is compatible with composites of maps: along ι₁, ι₂, and ι₂ ∘ ι₁, the three naturality witnesses of every term form a triangle. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Generic`](Generic.agda) | Generic notions and lemmas for a ternary relation that lies over three binary relations, as used for a composite of two maps of graphs. |
| [`J`](J.agda) | The ternary relation at J: from triangles over the type, the point, the motive, and the base case, a triangle over the three naturality witnesses of a J-term. |
| [`Objects`](Objects.agda) | At objects the ternary relation is a triangle of paths, and it respects quantification over objects and the conversions that mention objects. |
| [`Pi`](Pi.agda) | The ternary relation respects Π-types along conversions of the domain and the codomain, and it respects unlam along them. |
| [`JNaturality`](JNaturality.agda) | The ternary relation respects J along a morphism of based path spaces, the conversion JN of the outer language. |
| [`Letters`](Letters.agda) | The ternary relation at arrows: a relation on triangles of arrows, closed under composition, lying over the three relations of arrows. |
