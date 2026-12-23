# Comparison/Cube/Assembly

The six inputs, discharged in turn.

The comparison over six inputs (`LastLevel/Main`), with the inputs filled in
one after the other.  Three of the inputs belong to chain 1 and three to
chain 2: that the canonical third face has the given lower data (κ), that
the same holds one level up for the cells (κ′), and that both are compatible
with the step to the next level (N3).  `OverChain2` fills in chain 1's three
and chain 2's κ.  `OverChain3` fills in the last two, given that the face
(L, U, T′) supplied by chain 3 steps along the state's own edges.  `Cube/Main`
continues from there.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`OverChain2`](OverChain2.agda) | SST≤ N ≃ Dep≤ N for every N, over the two inputs of chain 2 that are still open at this point, κ′ and N3. |
| [`OverChain3`](OverChain3.agda) | SST≤ N ≃ Dep≤ N for every N, over one input: the face (L, U, T′) that chain 3 supplies steps from level to level along the state's own edges. |
