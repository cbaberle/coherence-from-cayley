# Comparison

The second metatheorem. `Main` states and proves SST≤ N ≃ Dep≤ N for every N.

`SST≤ N` is the definition of semi-simplicial types by the Cayley recursion, truncated at degree N, and `Dep≤ N` is the usual tower of families over boundaries. This folder proves that they are equivalent for every outer natural number N, with no hypotheses beyond the postulates of `Axioms`.

`DependentSide` and `CayleySide` put the two definitions in comparable form, and `Assembly` compares them by induction on the degree, given four kinds of hypotheses about the cells. The remaining folders prove these hypotheses, except for `LowDegrees`, which is an independent proof for N ≤ 4.

Start with `Main`, then `CayleySide/TruncatedTypes` and `DependentSide/Tower` for the two definitions, and `Assembly/Interface` for the induction.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | SST≤ N ≃ Dep≤ N for every N: the Cayley definition of semi-simplicial types, truncated at degree N, agrees with the usual tower of families over boundaries. |

**Subfolders**, in reading order

| | |
|---|---|
| [`DependentSide`](DependentSide/README.md) | Thinnings, and the dependent tower Dep≤ N in every degree. |
| [`CayleySide`](CayleySide/README.md) | SST≤ N in every degree, rewritten as pointwise data. |
| [`LowDegrees`](LowDegrees/README.md) | The comparison by hand for N ≤ 4. `Main` shows that the every-degree tower agrees with the explicit ones. |
| [`Support`](Support/README.md) | The free-face property, and which cells each datum actually reads. |
| [`Assembly`](Assembly/README.md) | The induction on N over an interface: peeling off the top simplices, and splitting a cone face by face. |
| [`FreeFace`](FreeFace/README.md) | Hypothesis (H1): each cell through a face contains the matching cell of the smaller cone exactly once, as a free face. |
| [`Naturality`](Naturality/README.md) | The interpretation of the language is natural in the type of objects. |
| [`Model`](Model/README.md) | A model of the language in diagrams over the faces of a simplex: contexts, types, terms, Π, identity types, and J. |
| [`Coherence`](Coherence/README.md) | Hypothesis (C): the comparison commutes with restriction to a face. `Main` leaves only the cube open. |
| [`Cube`](Cube/README.md) | The last hypothesis, the cube. `Main` reduces the comparison to one step, which `Chain3` supplies. |
