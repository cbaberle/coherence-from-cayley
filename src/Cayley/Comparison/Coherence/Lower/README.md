# Comparison/Coherence/Lower

The relation of the next level splits into the one below and the new part, given that it keeps labels.

The relation of (C) at one level has to split into the relation at the level
below and a triangle at each new face.  This folder proves the splitting from
a single hypothesis, that the relation keeps the labels of a cone (`Step08`;
the folder `Keep` proves it).  By parametricity it is enough to look at one
representable family of labels (`Step01`, `Step02`), and there a polymorphic
map that agrees with a restriction on the lower faces is that restriction
(`Step04`, `Step05`).

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | By the parametricity axiom, a polymorphic point of a type family is one of the points it was given, transported along a path. |
| [`Step02`](Step02.agda) | The relation of the next level splits, in the sense of Relations.Step04, for every family of labels, once two conditions hold at the representable family. |
| [`Step03`](Step03.agda) | Along arrows that lower a rank, a word of length j starts at an object of rank above j + 1, so the longest words can start only at the top object. |
| [`Step04`](Step04.agda) | A map between cones of the dependent side that is polymorphic in the data and agrees with a restriction on every face of lower dimension is that restriction. |
| [`Step05`](Step05.agda) | A polymorphic map of table cones that agrees with a restriction on the faces of one dimension is that restriction. |
| [`Step06`](Step06.agda) | The lower part of the next level's restriction is the strict restriction, if at the representable family its label at each face σ is the one at ψ ⊙ σ. |
| [`Step07`](Step07.agda) | The relation of the next level splits at every datum, family of labels, and cone, if at the representable family restriction moves the label at ψ ⊙ σ to σ. |
| [`Step08`](Step08.agda) | The relation of the next level splits at every cone, if it keeps labels: the label of a related cone at σ is that of the given cone at ψ ⊙ σ. |
| [`Step09`](Step09.agda) | Transport of thinnings along equalities of degrees commutes with composition, and the inclusion of a face does not depend on the proof that its degree is smaller. |
