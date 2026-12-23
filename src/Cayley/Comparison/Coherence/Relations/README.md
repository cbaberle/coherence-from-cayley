# Comparison/Coherence/Relations

The induction step for (C), and table cones, whose restriction to a face is strictly functorial.

`Hypotheses` states (C) in the form that passes from level to level: the
strict restriction of a cone to a face is related to the cone by the data
through that face.  `Level` is the abstract induction step, and `Step06` shows
that at every level the cones of the assembly are equivalent to table cones,
whose restriction is strictly functorial; start with these three.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Level`](Level.agda) | If the strict restriction of a cone is related to the cone along faces and along pairs of faces, then the same holds along faces one level up. |
| [`Hypotheses`](Hypotheses.agda) | The statement that carries (C) from level to level: the strict restriction of a cone to a face is related to the cone by the data through that face. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Lemmas on contractible total spaces: the fundamental theorem of identity types, path induction over such a total space, and tables of paths. |
| [`Step02`](Step02.agda) | A relation along faces with contractible total spaces determines a relation on triangles of faces that has unique fillers. |
| [`Step03`](Step03.agda) | The relation along faces can be given separately at the faces that carry a new label and at the higher ones, and the strict restriction can be checked on each part. |
| [`Step04`](Step04.agda) | The relation of the next level splits into the relation of this level and one triangle at each new face, once the two agree at a single point. |
| [`Step05`](Step05.agda) | The comparison of a cone with the dependent side at a new face, written as the path that the contractibility of the data through the face provides. |
| [`Step06`](Step06.agda) | At every level, the cones of the assembly are equivalent to table cones, whose restriction to faces is strictly functorial, compatibly with the comparison with the dependent side. |
| [`Step07`](Step07.agda) | The comparison of the cones with the table cones at dimensions 2 and 3, where the iteration of Step06 starts. |
