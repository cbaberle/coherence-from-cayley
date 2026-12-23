# Comparison/Naturality/Elements

Pointwise cells are cells of the interpretation over the category of elements.

On the Cayley side a cell has four readings at once: in the source graph, in
the target, in the relation between them, and as a strict lift.  This folder
replaces them by one.  The category of elements ∫F of a family graph F
(`Graph`) has the simplices with a label as objects, and `Relation` shows
that every term read in ∫F agrees with its four readings.  `Main` concludes
that each point of the Cayley side has exactly one partner over ∫F, so that
pointwise cells can be treated as ordinary cells of the language.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Every point of a cell context on the Cayley side, with its four readings, has exactly one related point over the category of elements. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Generic`](Generic.agda) | Generic notions and lemmas for a relation with five sides, which compares the category of elements with the four readings on the Cayley side. |
| [`Graph`](Graph.agda) | The category of elements ∫F of a family graph F: an object is an object of the graph with a label, and an arrow is an arrow with a path between labels. |
| [`J`](J.agda) | The five-sided relation respects J along a morphism of based path spaces, the conversion JN of the outer language. |
| [`SigmaOverProposition`](SigmaOverProposition.agda) | A Σ-type over a proposition is equivalent to its fibre over any given point of the proposition. |
| [`Relation`](Relation.agda) | Every term, read over the category of elements, agrees with its four readings on the Cayley side: source, target, relational, and strict lift. |
| [`IdentityTowers`](IdentityTowers.agda) | At an identity tower, a value over the category of elements is a value of the source graph together with its pointwise reading. |
