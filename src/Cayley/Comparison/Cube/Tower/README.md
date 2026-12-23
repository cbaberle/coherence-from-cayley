# Comparison/Cube/Tower

The top part of the cube, level by level.

Up to `Step14`, this folder proves the equivalence that the cube speaks about,
at a single level: the cells of the big cone at the words through both top
objects are the product, over the faces θ, of those of the model at θ
(`Step11`).  From `Step15` on, it moves the naturality relations of the
earlier folders to the points that the cube uses.  `State` and
`StateAllFaces` define what the induction on levels carries, and its step;
start with `State` and `Step11`.  In the lists of the headers, Top2 is the
part of a cell at the words through both top objects, and the WG side and the
HX side are the squares (L, c, U, T) and (L, c, U′, T′).

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Junction`](Junction.agda) | A relation that depends on a proof of a negation can be moved from one such proof to another, compatibly with the passage to the previous level. |
| [`State`](State.agda) | What the induction on levels carries at a face θ: a naturality relation along T → T′ that fits the triangles from c, U, and L; and its step. |
| [`StateAllFaces`](StateAllFaces.agda) | The state of Tower.State at every face θ at once, with its step. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The part of a cell at the words through both top objects, the top and the second, written as a product over words in the category of elements. |
| [`Step02`](Step02.agda) | The part of a cell at the words through both top objects can be read off its partner over the category of elements. |
| [`Step03`](Step03.agda) | A product over all objects is the product over those other than the first two, if its values at the first two are contractible. |
| [`Step04`](Step04.agda) | The map ι_θ from the model at a face to the big cone is an equivalence on the letters that do not end in the second object. |
| [`Step05`](Step05.agda) | Products over words of lower objects are the same in the big cone and in the model at a face θ: restriction along ι_θ is an equivalence. |
| [`Step06`](Step06.agda) | At the words whose letter to the second object is θ, a cell of the big cone has the same type of values as a cell of the model at θ. |
| [`Step07`](Step07.agda) | In the big cone, a letter from the top to a simplex is a face with that simplex as label, so a product over both is a product over faces. |
| [`Step08`](Step08.agda) | The part of a cell of the big cone at the words through both top objects is a family of such parts, one for each face θ, over the category of elements. |
| [`Step09`](Step09.agda) | The body of a cell ends at the last object of its word, so the condition of Step04 holds at the words through both top objects. |
| [`Step10`](Step10.agda) | The equivalence of Step08 at the lowest level, where the words have length 1. |
| [`Step11`](Step11.agda) | At every level, the cells of the big cone at the words through both top objects are the product, over the faces θ, of those of the model at θ. |
| [`Step12`](Step12.agda) | If a cell of the model at θ is the θ-component of a cell of the big cone, naturality relates the two at the words through both top objects. |
| [`Step13`](Step13.agda) | The relation of Step12 holds at every word of the model at θ that starts in the small cone and leaves it, which is the form that the agreement needs. |
| [`Step14`](Step14.agda) | The relation of Step13 follows from the hypothesis that the tower supplies: the part of the pointwise cell at θ is the θ-component of the big cone's. |
| [`Step15`](Step15.agda) | A relation at the point of the small cone that the big cone's square supplies can be moved to the point that the cube uses, compatibly with the levels. |
| [`Step16`](Step16.agda) | The path along which Step15 moves the point of the small cone is compatible with the passage from one level to the next. |
| [`Step17`](Step17.agda) | The counit of the second peel, on the side of the label cone, is compatible with the passage from one level to the next. |
| [`Step18`](Step18.agda) | The naturality relation along c → T′ at the cube's points, and its step from one level to the next. |
| [`Step19`](Step19.agda) | The naturality relation along c → T at the cube's points, and its step from one level to the next. |
| [`Step20`](Step20.agda) | The two naturality relations out of the small cone, along c → T and c → T′, in the exact form that Tower.State asks for. |
| [`Step21`](Step21.agda) | The naturality relation along U → T′ is the composite of those along U → U′ and U′ → T′, and its step is the composite of their steps. |
| [`Step22`](Step22.agda) | The relation along U → U′ that hypothesis (R2) supplies can be moved to canonical points at both ends, compatibly with the levels. |
| [`Step23`](Step23.agda) | If the counits of two equivalences are compatible with projections between them, then so are their units. |
| [`Step24`](Step24.agda) | The relation along U → U′ at the point of U′ that the cube uses, which differs from that of (R2) by the unit of the big cone's peel, and its step. |
| [`Step25`](Step25.agda) | The naturality relation along U → T′ at the cube's points, built from what hypothesis (R2) carries, and its step from one level to the next. |
