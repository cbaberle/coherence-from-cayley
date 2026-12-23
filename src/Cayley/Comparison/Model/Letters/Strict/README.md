# Comparison/Model/Letters/Strict

Arrows over a strictly commuting chain of maps.

Arrows over a chain of maps that compose strictly.  Over each letter at the
first vertex there is then a canonical arrow over the whole face, and above
dimension 2 the labels of H are defined as the fibres of its boundary; this is
what makes an arrow determined by its first letter.  `HigherLevels` builds the
labels and the canonical arrows together, by one recursion on the dimension.
Its input, the canonical arrow up to triangles, is constructed in `Step01` to
`Step04`, and `Main` obtains the strict data from a chain of maps of graphs.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | A chain of maps of graphs over a chain of functions gives strictly composing maps of letters between the vertices of every face. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`CanonicalSections`](CanonicalSections.agda) | Outer lemmas about canonical sections of a type in the model: sections whose labels are all coercions of one base element. |
| [`HigherLevels`](HigherLevels.agda) | The arrow type above dimension 2: a label at a face is a fibre of the canonical boundary, and the canonical arrows are built at the same time. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | One level of a canonical section: from the section one level down and a natural generator for the labels, the section one level up and its naturality. |
| [`Step02`](Step02.agda) | The arrow data of a triangle when its edges are moved to the triangle's own vertices, and a criterion for the ternary relation between the moved data. |
| [`Step03`](Step03.agda) | The canonical arrow over a first letter, at vertices and edges, and the type of the witnesses that triangles need. |
| [`Step04`](Step04.agda) | The canonical arrow over a first letter, at triangles, with its naturality and the fact that its first letter is the given one. |
