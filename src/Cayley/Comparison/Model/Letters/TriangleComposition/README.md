# Comparison/Model/Letters/TriangleComposition

The composition hypotheses of `Model/Triangle`, checked for the actual composition.

`Model/Triangle` identifies the model at a triangle with the ternary relation
for any composition of terms whose labels are the composites of the labels.
This folder proves that the composition built in `Letters/Composition` has
this property.  The label of a composite is buried under coercions and
substitutions; `Step02`, `Step03`, and `Step06` strip them off over arbitrary
data, `Step04`, `Step07`, and `Step08` do so for the composite of two terms at
an edge, at the triangle, and at a vertex, and `Main` draws the conclusion.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | At the composition built in Letters.Composition, the simplicial model at a triangle is the ternary naturality relation, with no hypotheses left. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The three laws that the interpretation asks for, congruence and naturality of composition and naturality of J, restated over abstract object and arrow types. |
| [`Step02`](Step02.agda) | The label of a composite at an edge: lemmas that strip coercions and substitutions from it, over arbitrary towers, maps, and terms. |
| [`Step03`](Step03.agda) | The label of a composite at a triangle: lemmas that strip coercions and substitutions from it, over arbitrary towers, maps, and terms. |
| [`Step04`](Step04.agda) | At an edge or a vertex of a triangle, the label of a composite of terms is the composite of their labels, for any composition of arrows. |
| [`Step05`](Step05.agda) | The actual composition of terms over a triangle of graphs: the one that the composition of arrows of Letters.Composition gives. |
| [`Step06`](Step06.agda) | For a composable pair of terms over a triangle, each component of its boundary is the matching component of one of the terms, over arbitrary towers and maps. |
| [`Step07`](Step07.agda) | At the triangle itself, the label of a composite of terms is the composite of their labels, for any composition of arrows. |
| [`Step08`](Step08.agda) | At a vertex, the label of a composite equals the composite of the labels, as an outer equality between elements of one type. |
| [`Step09`](Step09.agda) | At the three edges of a triangle, the actual composition satisfies the hypothesis on composition that Triangle.Main makes there. |
