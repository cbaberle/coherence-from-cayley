# Comparison/Coherence

Hypothesis (C): the comparison commutes with restriction to a face. `Main` leaves only the cube open.

Hypothesis (C) says that the comparison with the dependent side commutes with
restriction to a face: carry a cone to the dependent side, restrict it there,
carry it back, and the result is related to the cone by the data through the
face.  The proof goes level by level, on a presentation of the cones whose
restriction is strictly functorial (`Relations`).  Two restrictions of a cone,
both polymorphic in the data, can differ only by polymorphic loops, and the
parametricity axiom makes these trivial (`Loops`).  What the induction then
needs is that restriction keeps the labels of a cone (`Lower`, `Keep`,
`Transfer`), and `NextLevel` puts the steps together.  `Main` states the
result: SST≤ N ≃ Dep≤ N for every N, with only the cube open.  Start there.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The comparison SST≤ N ≃ Dep≤ N holds for every N, given only the three outputs g2, q2, and f2 of the cube. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`FreeFaceInstance`](FreeFaceInstance.agda) | For the split of the cones that the cube provides, each cell through a face contains the matching cell of the smaller cone exactly once, as a free face. |

**Subfolders**, in reading order

| | |
|---|---|
| [`Relations`](Relations/README.md) | The induction step for (C), and table cones, whose restriction to a face is strictly functorial. |
| [`Loops`](Loops/README.md) | The parametricity axiom makes the relevant polymorphic loops trivial. |
| [`Lower`](Lower/README.md) | The relation of the next level splits into the one below and the new part, given that it keeps labels. |
| [`Keep`](Keep/README.md) | The relation of (C) keeps the labels of a cone. |
| [`Transfer`](Transfer/README.md) | Carrying (C) from one level to the next. |
| [`NextLevel`](NextLevel/README.md) | The step at every level, and the lowest level. |
