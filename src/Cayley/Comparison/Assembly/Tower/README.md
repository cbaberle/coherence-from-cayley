# Comparison/Assembly/Tower

The comparison in every degree, over the four kinds of hypotheses still to be proved at that point.

Here the steps are put together into `SST≤ N ≃ Dep≤ N` for every N, still over the hypotheses. The modules replace one another's assumptions: `Comparison` takes the steps of the tower as inputs, `Inputs` and `InputsBuilt` construct them, `OverHypotheses` assumes only (R1), (R2), (H1), and (C), and `Main` proves the last two at degree 2. Start with `Main`, which also explains why (C) cannot be proved for arbitrary (R1) and (R2).

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | SST≤ N ≃ Dep≤ N for every N, given (R1) and (R2) at every level and (H1) and (C) above degree 2; at the joint, (H1) and (C) are proved. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Comparison`](Comparison.agda) | SST≤ N ≃ Dep≤ N for every N, with the steps of the tower above degree 1 taken as inputs. |
| [`Inputs`](Inputs.agda) | The steps of the tower above degree 2, built level by level over the joint, with (C) at each level stated over the comparison built below it. |
| [`OverInputs`](OverInputs.agda) | SST≤ N ≃ Dep≤ N for every N, over the four hypotheses, with the layered relation at each face still taken as an input. |
| [`InputsBuilt`](InputsBuilt.agda) | The inputs of the tower from the hypotheses (R1), (R2), (H1), and (C) in the forms in which later modules prove them. |
| [`OverHypotheses`](OverHypotheses.agda) | SST≤ N ≃ Dep≤ N for every N, over the four hypotheses (R1), (R2), (H1), and (C), at every level and at the joint. |
