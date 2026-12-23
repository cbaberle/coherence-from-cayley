# Correctness

The first metatheorem. `Main` states and proves correctness at every level.

The theorem in `Main` says that, for every outer natural number k, a structure of level k is a composition law with fillers of the cells K₃, …, K_{k+2}. The cells are defined by iterating the Cayley translation of a small type theory, the outer language, in which associativity and its higher analogues can be written. The proof is by induction on k and has two halves. The hom-operator half identifies the top cells over a structure with the relational cells of its Cayley map (`NormalForms` and `Induction`), and the evaluation half identifies these with the next cells (`Evaluation`). Start with `Main`, then `Syntax/Base`, `Translation/Tower`, and `Induction/Interface`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Correctness at every level: a structure of level k on a graph is a composition law with fillers of the associahedral cells K₃, …, K_{k+2}. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Syntax`](Syntax/README.md) | The outer language, its conversions, its relational model, and identity extension. |
| [`Translation`](Translation/README.md) | The Cayley translation of the outer language, and the tower of cells it generates. |
| [`Evaluation`](Evaluation/README.md) | What the translated cells mean: the evaluation relation, and the evaluation half of the step. |
| [`NormalForms`](NormalForms/README.md) | Interpretation at the collage commutes with normal forms. |
| [`Induction`](Induction/README.md) | The interface that the induction carries, its base case, its step, and the assembly. |
| [`K5`](K5/README.md) | A check: the tower's K₅, interpreted, is the K₅ computed by hand. The main theorem does not use it. |
