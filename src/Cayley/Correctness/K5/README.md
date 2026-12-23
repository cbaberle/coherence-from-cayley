# Correctness/K5

A check: the tower's K₅, interpreted, is the K₅ computed by hand. The main theorem does not use it.

The tower of cells is defined for all levels at once, and these modules check that at the first interesting level it gives the expected answer: the tower's K₅, interpreted in a graph, is Mac Lane's K₅. The interpretation is too large to be evaluated directly, so it is computed from lemmas about generic terms. Steps 1 to 13 compute the body of K₅, a twice-translated identity type, from its parts, and steps 14 to 20 show that its translated associator is the pentagonator. The remaining steps match the two hemispheres and the pentagon with those of `LowLevels/Cells/K4K5K6`. The main theorem does not use this folder. Start with `Main`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The tower's K₅, interpreted in a graph with a composition, is Mac Lane's K₅, the one with which correctness at level 3 is stated. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Cells`](Cells.agda) | The cells K₄ and K₅ of the tower, and the contexts of the cells before them. |
| [`K4`](K4.agda) | The tower's K₄, interpreted in a graph with a composition, is the K₄ computed directly from the clauses of the translation. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Applying a translated cell to the variables of a word gives the translated cell at the components of the translated word. |
| [`Step02`](Step02.agda) | The translation of an associator α(g,f,h) is the translated associator applied to the translations of g, f, and h. |
| [`Step03`](Step03.agda) | The translations of a composite of paths and of the image of a path are the composite and the image of the paths over them. |
| [`Step04`](Step04.agda) | A translated identity type, translated once more, is an identity type between a value and a transport, over the given path and the path over it. |
| [`Step05`](Step05.agda) | The twice-translated identity type depends only on its data (the two ends, the paths, and the values over them), up to equality. |
| [`Step06`](Step06.agda) | The canonical worlds and lifts of K₄'s word, translated: each component of the translated canonical substitution, in explicit form. |
| [`Step07`](Step07.agda) | The body of a cell, translated twice, at a substituted point is the twice-translated identity type at the components of that point. |
| [`Step08`](Step08.agda) | The body of K₅ at a point with named components is the twice-translated identity type at explicit data, given the values of the two twice-translated composites. |
| [`Step09`](Step09.agda) | The translation of a coerced, substituted term is computed at the translated substitution, which reduces the translated composite to its template. |
| [`Step10`](Step10.agda) | The template of a translated composite, translated once more, is a composite of paths over a composite, at any point of its context. |
| [`Step11`](Step11.agda) | The translated template in explicit form: a function of the named components of the point and of three paths over paths. |
| [`Step12`](Step12.agda) | The explicit form of the template respects equality in all its arguments, and its letters and paths at an instance are those of the composite. |
| [`Step13`](Step13.agda) | The translation of a translated composite is the explicit template at the instance's point, kept behind an opaque name. |
| [`Step14`](Step14.agda) | At reflexive lifts, the pulled-back telescope of a word of length one goes to the section of the chain of singletons, and the J-extension to its base case. |
| [`Step15`](Step15.agda) | The J-extension of a cell at a word of length one, with reflexive lifts, is its base case. |
| [`Step16`](Step16.agda) | The J-extension of the pentagonator, at reflexive lifts, is the pentagonator. |
| [`Step17`](Step17.agda) | The body of K₅ has the shape of the K₅ computed directly from the clauses, for any values of the composites, the associator square, and the pentagon. |
| [`Step18`](Step18.agda) | At reflexive lifts, the square of the translated associator is the pentagonator, as a square of Cells.K4K5K6. |
| [`Step19`](Step19.agda) | In the body of K₅ at reflexive lifts, the square of the translated associator is the pentagonator at the four letters g, f, h, x̂. |
| [`Step20`](Step20.agda) | K₅, interpreted, is the product over its word of its body at the canonical point, where all lifts are reflexivities and the translated associator is the J-extension of the pentagonator. |
| [`Step21`](Step21.agda) | At any lifts, the square of the translated associator at three letters is that of the pentagonator in Cells.K4K5K6. |
| [`Step22`](Step22.agda) | The square of a composite of paths over paths is the pasting of their squares. |
| [`Step23`](Step23.agda) | Converting the sides of a pasted square is converting the sides of the squares it is pasted from. |
| [`Step24`](Step24.agda) | The two cells in the left hemisphere of K₅ are translated associators, and their squares are the pentagons Cα of Cells.K4K5K6. |
| [`Step25`](Step25.agda) | The left hemisphere of the tower's K₅ is the left hemisphere CL₄ of Cells.K4K5K6. |
| [`Step26`](Step26.agda) | The image of a cell under a translated function has as its square the naturality square of the cell's, also after its sides are converted. |
| [`Step27`](Step27.agda) | The two cells in the right hemisphere of K₅ also have the pentagons Cα of Cells.K4K5K6 as their squares. |
| [`Step28`](Step28.agda) | The right hemisphere of the tower's K₅, apart from the associator square, is the pasting of Ŝ4 and Ŝ5 in Cells.K4K5K6. |
| [`Step29`](Step29.agda) | At K₅'s canonical point, the components of the template instance for the composite f · h. |
| [`Step30`](Step30.agda) | The twice-translated composite f · h, at K₅'s canonical point, in explicit form. |
| [`Step31`](Step31.agda) | At K₅'s canonical point, the components of the template instance for the composite g · f. |
| [`Step32`](Step32.agda) | The twice-translated composite g · f, at K₅'s canonical point, in explicit form: the translated associator at (g, f, h · k). |
| [`Step33`](Step33.agda) | At K₅'s canonical point, the components of the template instance for the composite (g · f) · h. |
| [`Step34`](Step34.agda) | The twice-translated composite (g · f) · h, at K₅'s canonical point, in explicit form. |
| [`Step35`](Step35.agda) | At K₅'s canonical point, the components of the template instance for the composite g · (f · h). |
| [`Step36`](Step36.agda) | The twice-translated composite g · (f · h), at K₅'s canonical point, in explicit form. |
| [`Step37`](Step37.agda) | The square of the pentagon in K₅'s body is the pentagonator at g, f, h, k, whatever form its sides are given in. |
