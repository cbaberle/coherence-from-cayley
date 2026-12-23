# Comparison/FreeFace/Generic

(H1) at the cells, for any level: reading a cell at a canonical word.

The cells of a cone are products over words of arrows, and they read a base point throughout, which makes them awkward to compare. This folder rewrites them as products over words that do not mention the base point, and computes every operation involved (substitution, application, and the equivalences of `CayleySide`) at the canonical word over a point. The result, in `Step08`, is that (H1) above level 0 follows from its case at a single word, called `KCore`, which `FreeFace/Word` proves. `Step05` and `Step06` are stated for any notion of free face, because level 0 uses them too.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Source words written without mention of a base point, and the canonical word over a given point, in all four readings of the language. |
| [`Step02`](Step02.agda) | The Cayley side's equivalences between cells, which are products over words, can be computed at one canonical word at a time. |
| [`Step03`](Step03.agda) | Substitution under a word, and moving a word's first object to the front, take canonical words to canonical words, in all four readings. |
| [`Step04`](Step04.agda) | A term applied to a word, read at a canonical word, is the term's value applied to the canonical word over the substituted base, in all four readings. |
| [`Step05`](Step05.agda) | On abstract data: if the cells through a face are lifts over a free face at the face's model, they are so over the cells of the label's cone, for a split (R1). |
| [`Step06`](Step06.agda) | For any notion of free face, the statement of (H1) at the model of a face reduces to one pointwise cell at each canonical word. |
| [`Step07`](Step07.agda) | At the model of a face, the cells rooted at the face, and the cells one level up through it, are products over the same words. |
| [`Step08`](Step08.agda) | The free face at a word is the value there of the cells rooted at the face, so (H1) above level 0 follows from its case at one word. |
| [`Step09`](Step09.agda) | The canonical substitution, factorised through the restricted cell, projects to the word and the base, without reading the restricted cell. |
