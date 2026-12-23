# Comparison/Cube/TowerState

What the induction carries from one level to the next, at the cube's own graphs.

The induction on levels at the cube's own graphs and points.  `State` and
`StateStep` give the state and its step, and `EdgeSteps` its six edges.
`Step16` proves the first input of the step, that the cells of T and T′ are
related at the words through both top objects.  The other two are transfers of
triangles, which come from uniqueness of completion at a tetrahedron
(`Step03`, `Step05`) and exist only at suitable states.  `ContextState` is the
induction itself, over a condition that ensures them: start there.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`State`](State.agda) | The state of the induction at the cube's own graphs and points: a point of each graph at every level, and the naturality relations between them. |
| [`StateStep`](StateStep.agda) | The state passes from level i to level i + 1, given the steps of its six edges, the values at the words through both top objects, and two transfers. |
| [`EdgeSteps`](EdgeSteps.agda) | The six naturality relations between the graphs of a state pass from each level to the next, at the cube's points. |
| [`ContextState`](ContextState.agda) | The induction on levels for the cube: given five inputs, the state of Tower.State and a further condition on it pass from each level to the next. |
| [`ParameterTypes`](ParameterTypes.agda) | The types of the five inputs of the induction as named definitions, and the product over the faces at the last small level. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Parallel paths in a contractible type are equal, and a Σ-type of contractible types over a contractible type is contractible. |
| [`Step02`](Step02.agda) | What the edge U → T′ needs in order to step: the relation that the (R2) tower carries at one level must project to the one at the level below. |
| [`Step03`](Step03.agda) | Uniqueness of completion at a tetrahedron and at its faces through the apex turns a label of the base face into a label of the third face. |
| [`Step04`](Step04.agda) | A map of Σ-types over an equivalence, given by an equivalence on each fibre, is an equivalence. |
| [`Step05`](Step05.agda) | The data of the cube's three tetrahedra one cell up, and the two transfers of triangles and the three tetrahedra that they give. |
| [`Step06`](Step06.agda) | Any two transfers of triangles have the form that the induction asks for, and the tetrahedra of chains 1 and 2 are determined by their base faces. |
| [`Step07`](Step07.agda) | The relation that the (R2) tower carries at one level projects to the one at the level below, so the edge U → T′ steps. |
| [`Step08`](Step08.agda) | The statement, at the cube's points, that the top part of the big cone is the product over the faces, in the form that the induction on levels uses. |
| [`Step09`](Step09.agda) | At every level the bodies of the cells are propositions, and the cube's points of T and T′ are related to their partners by (R1). |
| [`Step10`](Step10.agda) | At level 0, a cell of the model at θ that is the θ-component of a cell of the big cone is related to it at the words through both top objects. |
| [`Step11`](Step11.agda) | The equivalence of Tower.Step11 at the cube's points and at every level, by cases: a separate term at level 0, and R2levθ above it. |
| [`Step12`](Step12.agda) | At the cube's points, the part of the cells of T and T′ at the words through both top objects is the top component of the points. |
| [`Step13`](Step13.agda) | At the last level, where L has no point of its own, the relation N_θ can still be extended by a cell. |
| [`Step14`](Step14.agda) | At the cube's points, the part of T's cell at the words through both top objects is the θ-component of that of T′'s cell. |
| [`Step15`](Step15.agda) | The cells of T and T′ at the cube's points are related at the words through both top objects, given the lemma of Tower.Step14 as an argument. |
| [`Step16`](Step16.agda) | At every level, the cells of T and T′ at the cube's points are related at the words through both top objects. |
| [`Step17`](Step17.agda) | The proof that nothing maps into the top object, as the towers for (R1) use it, given as a function of the top simplex. |
| [`Step18`](Step18.agda) | Uniqueness of completion passes from a context to its extension by a type, so it holds for every context of the tower if it holds for every cell. |
| [`Step19`](Step19.agda) | At a state, the data of the three tetrahedra one cell up give the two transfers of triangles, and the condition that they agree on (L, T, T′). |
