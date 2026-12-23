# Comparison/FreeFace/Word

(H1) at a single word, at the levels above 0.

Hypothesis (H1) says that each cell through a face contains the matching cell of the smaller cone exactly once, as a free face. This folder proves it for one word of arrows. `FreeFace/Generic` reduces the general case to this one, and `FreeFace/Main` puts the two together.

The idea: read the cell at the word through the new face. The value reads the smaller cone's cell in two places, once as the free face and once through a restriction. Steps 4 to 7 show that the restriction does not depend on the free face, so the first place is the only one.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Points of a context in all four readings of the language at once, and how data are carried from one point to another. |
| [`Step02`](Step02.agda) | The canonical word over a point, in one reading at a time, so that nothing mentions the relational cell. |
| [`Step03`](Step03.agda) | The point where the free face is read, and the equivalence that carries the cell's value there; neither depends on the cell. |
| [`Step04`](Step04.agda) | Restricting a cell to the words through an object, then reading it at a word, gives the cell's value at the longer word. |
| [`Step05`](Step05.agda) | The type of the restricted cell at a word is the type of the cell at the longer word, as syntax. |
| [`Step06`](Step06.agda) | In the relational reading too, the type of the restricted cell at a word is the type of the cell at the longer word. |
| [`Step07`](Step07.agda) | The restricted cell depends only on the words that start at the top object, not on the rest of the cell. |
| [`Step08`](Step08.agda) | (H1) at a single word, from the steps above. |
