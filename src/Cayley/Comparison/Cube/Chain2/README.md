# Comparison/Cube/Chain2

Chain 2's three inputs, for any choice of the face (L, U, T′).

Chain 2 is the chain of graphs L → U → T → T′: lower data, label cone, the
model at a face θ, and big cone.  The folder proves for it what `Chain1`
proves for chain 1: the canonical third face (L, T, T′) has the given lower
data (κ), the same holds one level up for the cells (κ′), and both are
compatible with the step to the next level (N3).  The argument is chain 1's,
and each module names the step that it repeats.  One thing is different: of
the two given triangles through L, the triangle (L, U, T′) is not at hand, so
everything here is proved for any choice of it, and `Chain3` then supplies
one.  Start with `Main` for the results and `WedgeAsParameter` for the
choice.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Chain 2's κ, κ′, and N3 for any choice of the face (L, U, T′) that steps from level to level along the state's own edges. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Wedge`](Wedge.agda) | Chain 2's given triangles, read in the simplicial model, form a wedge: they agree along the edges (L, U), (U, T), (U, T′) and at the vertex U. |
| [`WedgeAsParameter`](WedgeAsParameter.agda) | The type of chain 2's given wedge as a parameter, and the wedge that any choice of the face (L, U, T′) gives. |
| [`LevelStep`](LevelStep.agda) | Chain 2's N3 at the κ and κ′ built from Ξ, over the level steps of their pieces, for any choice of the face (L, U, T′). |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | Two of the three pieces of chain 2's κ: the canonical third face's lower data are the reading of its horn, and that horn is the wedge's. |
| [`Step02`](Step02.agda) | Chain 2's N3 for an arbitrary κ and κ′, from a composite one level up that splits as the pair of them. |
| [`Step03`](Step03.agda) | Chain 2's κ from Ξ: the canonical third face has the given lower data as soon as the horn of the given wedge, read back, does. |
| [`Step04`](Step04.agda) | Chain 2's κ′, the agreement of the cells one level up, from the level steps of the three pieces E, κC, and Ξ of κ. |
| [`Step05`](Step05.agda) | The statement of chain 2's N3 at the κ and κ′ built from Ξ, and the one condition from which it will follow. |
| [`Step06`](Step06.agda) | The one condition on Ξ that chain 2's N3 needs: Ξ at the stepped state is Ξ one level up. |
| [`Step07`](Step07.agda) | Chain 2's κ at the stepped state is the composite of its three pieces one level up, given the condition on Ξ of Chain2.Step06. |
| [`Step08`](Step08.agda) | Chain 2's N3 in the form that the comparison needs, given that Ξ at the stepped state is Ξ one level up. |
| [`Step09`](Step09.agda) | For chain 2, the path that computes the given side of a stepped state is, on lower data, the pairing of the lower data below with the step's cells. |
| [`Step10`](Step10.agda) | The context tower of chain 2's model in three spellings, and that they agree. |
| [`Step11`](Step11.agda) | Chain 2's Ξ: the horn of the given wedge, read back, is the given lower data, at every level. |
| [`Step12`](Step12.agda) | Chain 2's given lower data as a function of a state's value alone. |
| [`Step13`](Step13.agda) | The statement of the level step of chain 2's Ξ, for any legs, and its pieces at trivial legs, where they all come from outer equalities. |
| [`Step14`](Step14.agda) | At trivial legs, the level steps of the readings of chain 2's given triangles come from outer equalities. |
| [`Step15`](Step15.agda) | Chain 2's Ξ at one level projects to Ξ at the level below, for any step of the given wedge. |
| [`Step16`](Step16.agda) | Chain 2's Ξ at every state, and one level up at the step's cells, for any choice f of the face (L, U, T′). |
| [`Step17`](Step17.agda) | Two proofs that the reading of chain 2's base triangle (U, T, T′) projects to the reading at the level below are equal. |
| [`Step18`](Step18.agda) | Chain 2's apex face (L, U, T) steps along the state's own edges, and the statement SfT₂ that the face (L, U, T′) does too. |
| [`Step19`](Step19.agda) | The three given triangles of chain 2 at a stepped state project to those of the state below, and their lower data to the lower data below. |
| [`Step20`](Step20.agda) | For chain 2, the horns of the third face and of the given wedge, and the path between them, project to those at the level below. |
| [`Step21`](Step21.agda) | Reading an extended horn back as lower data, in chain 2's model, commutes with the projection to the level below. |
| [`Step22`](Step22.agda) | Two facts about chain 2's stepped state: its given lower data are those of the state's round trip, and Ξ one level up is Ξ at the step's value. |
| [`Step23`](Step23.agda) | Chain 2's Ξ at the stepped state is Ξ one level up, which is the one condition left for N3. |
| [`Step24`](Step24.agda) | For chain 2, the path from the canonical third face to the third face over a wedge projects to the same path at the level below. |
| [`Step25`](Step25.agda) | The hypotheses of the generic level step of the canonical end (Horns.Step20.PE), supplied for chain 2. |
| [`Step26`](Step26.agda) | The canonical end E₂ of chain 2's κ projects to the canonical end at the level below. |
| [`Step27`](Step27.agda) | Two ways of projecting the horn of chain 2's given wedge at a state agree: along the wedge's own step, and along the step of the given triangles. |
| [`Step28`](Step28.agda) | The level step of chain 2's Ξ (Chain2.Step15) at the triangles of a state, in the names that the state uses. |
| [`Step29`](Step29.agda) | The level step of chain 2's Ξ at a state, and its passage from the names used by Ξ to the names used by the construction of κ′. |
| [`Step30`](Step30.agda) | The level step of chain 2's Ξ at a state, in the form in which the construction of κ′ takes it. |
