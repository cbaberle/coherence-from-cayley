# Comparison/FreeFace/LevelZero

(H1) at level 0.

At level 0 the cell is the associator, and (H1) is stated over the data of one identity type (`Support/LevelZero/Statement`). The difficulty is that these data still seem to read the whole associator. Steps 2 to 5 factor them, in the language itself, through the associator restricted to the words that start at the top object. Steps 8, 9, and 17 to 20 read this factorisation in the models, which gives a point that is fixed before the rest of the cell is known. The other steps from 10 on compare the free face's value there with the cell's own value. In the comments, `sec` is the second object of a word, that is, the face; the canonical chain is the word from the top object through `sec`. Start with `Step24`, which states the result.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | For any notion of free face, (H1) at a layer of the relation at a face follows from its statement at the model of the face; used at level 0. |
| [`Step02`](Step02.agda) | The associator restricted to the words that start at a given object, as an operation of the language, and the base point of its readings. |
| [`Step03`](Step03.agda) | The restricted associator, applied at a word, is the associator there, and a map Ψ sends it to the context V that holds only four of its values. |
| [`Step04`](Step04.agda) | Along Ψ, the type of the free face is the associator's type at a prefix of the word, so it does not read the restricted associator. |
| [`Step05`](Step05.agda) | The level-0 data factor through the restricted associator: dX ∘ κ₀ ≈ Ψ ∘ rst as substitutions. |
| [`Step06`](Step06.agda) | The cells through a face unfold into products over words, at every level at once and in a form that can be used at level 0. |
| [`Step07`](Step07.agda) | At level 0, the cells rooted at a face and the cells one level up through it are products over words, so (H1) reduces to one word at a time. |
| [`Step08`](Step08.agda) | The strict lifts of a canonical word can be built from its target reading alone, without the relational base point. |
| [`Step09`](Step09.agda) | A point of V built from the associator restricted to the new root, and a path to it from the point at which the level-0 data are read. |
| [`Step10`](Step10.agda) | Any two outer paths between the same types give the same coercion, so a transport along J is any outer coercion with the same ends. |
| [`Step11`](Step11.agda) | At the point of V from LevelZero.Step09, the type of the free face is the associator's pointwise type at a prefix of the word, for every restricted value. |
| [`Step12`](Step12.agda) | The type of the free face does not depend on the restricted value: for each value, an outer path identifies it with one fixed type. |
| [`Step13`](Step13.agda) | The path of LevelZero.Step09 to the point of V is a fixed path followed by a move along the restricted value. |
| [`Step14`](Step14.agda) | The path between the free face's points at the cell and at the fixed datum follows from one equation at the cell's own datum, for generic data. |
| [`Step15`](Step15.agda) | At every level-0 cell, the free face's point is the cell's value at a prefix of the word: the equation that LevelZero.Step14 asks for. |
| [`Step16`](Step16.agda) | A level-0 cell read at a word through the face has the value that its part rooted at the face has there, in any model. |
| [`Step17`](Step17.agda) | The relational cell restricted to the words that start at the top object depends only on the top part of a level-0 cell, in any model. |
| [`Step18`](Step18.agda) | At the model of a face, the restricted relational cell depends only on the top part of the level-0 cell. |
| [`Step19`](Step19.agda) | Given a point of V that does not read the cell, and a path to it, (H1) at one word follows from its statement with the data read at that point. |
| [`Step20`](Step20.agda) | At the model of a face, the point of V is built from the top part of the cell alone, and the path to it is LevelZero.Step09's. |
| [`Step21`](Step21.agda) | At level 0, (H1) at one word reduces to a fixed type for the free face and, for each rest part of the cell, one path between points. |
| [`Step22`](Step22.agda) | At the model of a face, the fixed type of the free face, and its equivalence with the cells rooted at the face. |
| [`Step23`](Step23.agda) | (H1) at level 0 follows if, at every word, the cell's own reading is the value of its part rooted at the face. |
| [`Step24`](Step24.agda) | (H1) at level 0, for the layer below the top and for the top layer, given only that the first peel's (R1) splits by root. |
