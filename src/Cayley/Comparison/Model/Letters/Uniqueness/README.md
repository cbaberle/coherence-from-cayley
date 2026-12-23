# Comparison/Model/Letters/Uniqueness

Uniqueness for the types of objects and arrows: the value at the first vertex determines the rest.

The uniqueness that the model needs from its types of objects and arrows: a
section over a face is determined by its value at the first vertex.  `Step02`
proves this for objects, at faces of every dimension, and `Step01` and
`Step05` prove it for arrows over a triangle, where the given naturality and
ternary relations must be functional.  `Step04` is the general lemma: it is
enough to check, at each face through the first vertex, that boundary and
label together are determined.  `Graphs/Step04` combines these for arrows at
all faces.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | At a triangle, an arrow's last edge and its filler are together unique given the other two edges, if the given ternary relation has this property. |
| [`Step02`](Step02.agda) | An object of the model is determined by its value at the first vertex, at every face of positive dimension and every level above that dimension. |
| [`Step03`](Step03.agda) | Two facts about the outer order on natural numbers: j + 1 is at least 1, and K ≥ m + 1 implies K ≥ m. |
| [`Step04`](Step04.agda) | For any type in the model, a section over a face is determined at the first vertex if, at each face through that vertex, boundary and label together are. |
| [`Step05`](Step05.agda) | An arrow over a triangle, with its boundary, is determined by its letter at the first vertex, if the given relations at edges and triangles are functional. |
