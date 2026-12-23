# Comparison/Cube/LastLevel

The last level of the cube. `Main` gives the comparison over six remaining inputs.

The last output of the cube is about the last level, where the small cone has
no part of its own.  The steps construct it by relating the new cells along
each map between the graphs, and `TopParts` states the result.  `Main` then
gives the comparison SST≤ N ≃ Dep≤ N over six inputs, for each of chains 1 and
2 an agreement κ, its cell part κ′, and their compatibility N3 with the next
level.  Start with `Main`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The comparison SST≤ N ≃ Dep≤ N holds for every N, given three agreements, κ, κ′, and N3, for each of the cube's chains 1 and 2. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`TopParts`](TopParts.agda) | The third output f2 of the cube, given only the inputs of the induction on levels. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The first two outputs of the cube, g2 and q2, given the inputs of the induction on levels. |
| [`Step02`](Step02.agda) | The third output of the cube, f2, in general form: the product over the faces at the last level, given the points and relations of that level. |
| [`Step03`](Step03.agda) | The output f2 with the exact type that SecondPeel.Main asks for, given the points and relations of the last level. |
| [`Step04`](Step04.agda) | The points and relations of the last level come from the state one level below, given two edges at that level and the values at both top objects. |
| [`Step05`](Step05.agda) | The output f2, given for the last level only the edges out of c and U, and the values at both top objects. |
| [`Step06`](Step06.agda) | At the last level, the edges out of c and U exist once the new cells are related along c → T, c → T′, and U → T′. |
| [`Step07`](Step07.agda) | The output f2, given for the last level only the cell relations along c → T, c → T′, and U → T′, and the values at both top objects. |
| [`Step08`](Step08.agda) | Lemmas for the last level: long words can start only at the top object, and the inverse of the last peel returns the rest part it was given. |
| [`Step09`](Step09.agda) | At the last level the new cells of c and T are related, given that the top part of c's cell is the rest part of T's. |
| [`Step10`](Step10.agda) | At the last level the new cells of c and T are related. |
| [`Step11`](Step11.agda) | The output f2, given for the last level only the cell relations along c → T′ and U → T′, and the values at both top objects. |
| [`Step12`](Step12.agda) | The inverse of the last peel returns the top part it was given. |
| [`Step13`](Step13.agda) | At the last level, the part of T's new cell at the words through both top objects is the θ-component of that of T′'s. |
| [`Step14`](Step14.agda) | At the last level the new cells of T and T′ are related at the words through both top objects, given the lemma of Tower.Step14 as an argument. |
| [`Step15`](Step15.agda) | At level 0, the equivalence of Tower.Step11 is the explicit composite of TowerState.Step10, by refl. |
| [`Step16`](Step16.agda) | The lemma of Tower.Step14 at every level, in the form that Step14 takes as an argument. |
| [`Step17`](Step17.agda) | The inverse of the last peel of the big lower data returns its top part, and a relation moves along a path of points together with its projection. |
| [`Step18`](Step18.agda) | At the last level the new cells of U and U′ are related, at the points that the (R2) tower uses. |
| [`Step19`](Step19.agda) | The relation of Step18 can be moved to the points of U and U′ that the cube uses. |
| [`Step20`](Step20.agda) | At the last level the new cells of U and T′ are related if those of U and U′ are. |
| [`Step21`](Step21.agda) | At the last level the new cells of U and U′ are related, at the cube's points. |
| [`Step22`](Step22.agda) | At the last level the new cells of c and T′ are related, given that the top part of c's cell is the rest part of T′'s. |
| [`Step23`](Step23.agda) | At the last level the new cells of c and T′ are related. |
| [`Step24`](Step24.agda) | The output f2, given for the last level only the cell relation along U → U′ and the values at both top objects. |
| [`Step25`](Step25.agda) | The output f2, given for the last level only the values at both top objects. |
