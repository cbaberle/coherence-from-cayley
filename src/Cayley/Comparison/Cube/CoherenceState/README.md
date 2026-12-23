# Comparison/Cube/CoherenceState

The coherence condition on states, and its step.

The tower of top parts can pass a cell from the base triangle of a chain to
the third triangle (L, T, T′) only if that triangle is the right one.  The
coherence condition says what this means: read in the chain's model, the
state's third triangle is the canonical third face, moved along κ, the path
from the canonical lower data to the given ones.  This folder states the
condition for chains 1 and 2 (`Predicate1`, `Predicate2`, `State`), uses it to
define the transfer of cells (`Step05` to `Step07`), and shows that a
coherent state is followed by a coherent state (`Main`).  The paths κ, κ′,
and the compatibility N3 are assumptions here, and the chains supply them.
Start with `Step03`, which has the whole argument for arbitrary data, and
then read `State` and `Main`.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | The coherence state passes from each level to the next, for both chains, given κ, κ′, and what κ and the given side are one level up. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Predicate1`](Predicate1.agda) | Chain 1's coherence condition: at every state and face, the state's third triangle is the chain's canonical third face, moved along κ. |
| [`Predicate2`](Predicate2.agda) | Chain 2's coherence condition: at every state and face, the state's third triangle is the chain's canonical third face, moved along κ. |
| [`State`](State.agda) | The coherence state of the cube: at every face, the coherence conditions of chains 1 and 2; at the lowest level it holds trivially. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | If κ is a composite of three paths, then κ′ and the compatibility N3 follow from how these paths project from one level to the level below. |
| [`Step02`](Step02.agda) | Restricting a closure to the third face {0,2,3} commutes with moving the closure along the identification of a 3-face with the identity. |
| [`Step03`](Step03.agda) | The coherence condition for arbitrary data: a third face equal to the canonical one along a path κ of lower data stays so at the next level. |
| [`Step04`](Step04.agda) | At the third face of any graph chain, the coherence condition, and the path of boundaries that it gives together with κ′. |
| [`Step05`](Step05.agda) | Chain 1's transfer: at a coherent state, a cell over the base triangle (c, T, T′) gives a cell over the third triangle (L, T, T′). |
| [`Step06`](Step06.agda) | Chain 2's transfer: at a coherent state, a cell over the base triangle (U, T, T′) gives a cell over the third triangle (L, T, T′). |
| [`Step07`](Step07.agda) | At coherent states, the transfers of chains 1 and 2 give the cell fibres that the tower of top parts asks for. |
| [`Step08`](Step08.agda) | The leg that moves a triangle onto a chain's data is compatible with extending the context, and moving a type triangle there and back is the identity. |
| [`Step09`](Step09.agda) | Over an extended context, the given side of chains 1 and 2 is the given side below, paired with the cells and the third triangle's top cell. |
| [`Step10`](Step10.agda) | Over an extended context, the canonical side is the canonical side below, paired with the cells and the top cell that the closure reads. |
| [`Step11`](Step11.agda) | At the third face of any graph chain, the canonical side over an extended context is the pair of the one below and the cells read there. |
| [`Step12`](Step12.agda) | At the third face of any graph chain, the coherence condition passes to the next level, given the given side and κ at that level. |
| [`Step13`](Step13.agda) | At the next level, chain 1's given side consists of the step's lower data and cells, and the third triangle with the transferred top cell. |
| [`Step14`](Step14.agda) | At the next level, chain 2's given side consists of the step's lower data and cells, and the third triangle with the transferred top cell. |
| [`Step15`](Step15.agda) | The base readings of chains 1 and 2 commute with projecting to the level below: three general lemmas about transports of triangles. |
| [`Step16`](Step16.agda) | Chain 1's canonical closure at the next level restricts to the canonical closure of the state. |
| [`Step17`](Step17.agda) | Chain 2's canonical closure at the next level restricts to the canonical closure of the state. |
| [`Step18`](Step18.agda) | Chain 1's coherence condition holds at the next level's state, given what the given side and κ are there. |
| [`Step19`](Step19.agda) | Chain 2's coherence condition holds at the next level's state, given what the given side and κ are there. |
| [`Step20`](Step20.agda) | At the cube's own next state, the given side of each chain is the pair that the coherence step asks for. |
