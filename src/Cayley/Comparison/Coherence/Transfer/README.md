# Comparison/Coherence/Transfer

Carrying (C) from one level to the next.

The proof of (C) at one level depends on the proofs at the levels below, so it
is carried out only along the data that the recursion itself produces
(`Step01`).  The splitting lemma of `Lower` asks for the relation at every
family of labels.  To supply it, one moves the relation between data with the
same lower part: `Step03`, `Step06`, and `Step07` show that it depends on
nothing else, using parametricity, and `Step05` deduces the splitting.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The comparison SST≤ N ≃ Dep≤ N follows if (C) is proved one level at a time, each time only for the data that the proofs at the levels below produce. |
| [`Step02`](Step02.agda) | The ingredients of the data through a face θ, named over big data in split form, and the same names over big data with no new simplices. |
| [`Step03`](Step03.agda) | The data through a face depend on the new top simplices only through two of their hypotheses: apart from these, they are the data over the empty top. |
| [`Step04`](Step04.agda) | From (C) at one level, the tools to prove it at the next: the compatibility with pairs of faces (by parametricity), and the split relation of the next level. |
| [`Step05`](Step05.agda) | The relation of the next level splits for every datum, if it keeps labels and depends on the datum only through its lower part. |
| [`Step06`](Step06.agda) | By the parametricity axiom, the relation of the next level depends on a datum only through its lower part, given the same for the data through a face. |
| [`Step07`](Step07.agda) | The data through a face move along every path between the lower parts of two data. |
| [`Step08`](Step08.agda) | The peel and the split of the assembly's tower at each level, along the sequence of data that the proof of (C) builds. |
