# Comparison/Coherence/NextLevel

The step at every level, and the lowest level.

The induction for (C).  At every level above the lowest, `Step05` builds a
relation that keeps labels and splits; `Step06` is the recursion, which
`Step07` and `Step08` start from the lowest level.  That level sits on the
joint, in degree 2, and `Step09` and `Step10` treat it.  `Step11` concludes:
(C) holds at every level.  `Step01` collects what the cube provides.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The splitting data and hypothesis (H1), assembled from the three outputs of the cube at every level. |
| [`Step02`](Step02.agda) | For a cone c and a face θ, there is exactly one cone that is related to c by the data through θ, given (H1). |
| [`Step03`](Step03.agda) | The relation of the next level has contractible total spaces, given the same for its part above the label faces. |
| [`Step04`](Step04.agda) | At every level above the lowest, a cone related to c by the data through θ has at σ the label that the tower reads for c at θ ⊙ σ. |
| [`Step05`](Step05.agda) | At every level above the lowest, a relation for (C) is built that keeps labels, depends only on the lower part of the data, and splits. |
| [`Step06`](Step06.agda) | If at every level there is a relation for (C) that splits, then (C) holds at every level by recursion, starting from its lowest instance. |
| [`Step07`](Step07.agda) | The recursion of Step06 applies: at every level above the lowest the relation of Step05 has the form that it needs, so (C) follows from the lowest level. |
| [`Step08`](Step08.agda) | The comparison SST≤ N ≃ Dep≤ N holds for every N, given (C) at the lowest level. |
| [`Step09`](Step09.agda) | At the lowest level too, a cone related to c by the data through θ has at σ the label that c has at θ ⊙ σ. |
| [`Step10`](Step10.agda) | At the joint, the relation for the lowest instance of (C) splits, so the strict restriction satisfies it. |
| [`Step11`](Step11.agda) | Hypothesis (C) holds at the lowest level, hence at every level, and the comparison SST≤ N ≃ Dep≤ N follows without it. |
