# Comparison/Cube/Chain1

Chain 1's three inputs.

Chain 1 is the chain of graphs L → c → T → T′: lower data, small cone, the
model at a face θ, and big cone.  Naturality gives the triangles (L, c, T),
(L, c, T′), and (c, T, T′), and uniqueness of completion then gives a third
face (L, T, T′).  The folder proves that this canonical face has the given
vertices and edges (κ), that the same holds one level up for the cells (κ′),
and that both are compatible with the step to the next level (N3).  The idea
is to compare the two through horns, the three edges of the face glued at
their vertices.  κ is proved in three pieces: the canonical face is read off
its horn (E), its horn is that of the given triangles (κC), and the latter,
read back, is what was given (Ξ).  Start with `LowerAgreement` and `Main` for
the results, and with `Step02` for the three pieces.  `Step05`, `Step06`, and
`Step08` prove Ξ.  `Step03`, `Step09` to `Step14`, `Step18` to `Step21`,
`Step25`, and `Step26` give the level steps of the pieces, and with them κ′.
`Step04`, `Step07`, `Step15` to `Step17`, and `Step22` to `Step24` give N3.

**Main result**

| | |
|---|---|
| [`Main`](Main.agda) | Chain 1's κ′ and N3, which together with κ are all that the comparison needs from chain 1. |

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Wedge`](Wedge.agda) | Chain 1's given triangles, read in the simplicial model, form a wedge: they agree along the edges (L, c), (c, T), (c, T′) and at the vertex c. |
| [`LowerAgreement`](LowerAgreement.agda) | Chain 1's κ: the canonical third face of chain 1 has the given lower data, at every state and face. |
| [`LevelStep`](LevelStep.agda) | Chain 1's N3 at the κ and κ′ built from Ξ, over the level steps of the pieces that κ and κ′ are made of. |

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | The given wedge of chain 1 at a state: the triangles (L, c, T) and (L, c, T′), read in the simplicial model, over the reading of the state's triangle (c, T, T′). |
| [`Step02`](Step02.agda) | Chain 1's κ from Ξ: the canonical third face has the given lower data as soon as the horn of the given wedge, read back, does. |
| [`Step03`](Step03.agda) | Chain 1's κ′, the agreement of the cells one level up, from the level steps of the three pieces E, κC, and Ξ of κ. |
| [`Step04`](Step04.agda) | The statement of chain 1's N3 at the κ and κ′ built from Ξ, and the one condition from which it will follow. |
| [`Step05`](Step05.agda) | The context tower of chain 1's model in three spellings, and that they agree. |
| [`Step06`](Step06.agda) | Chain 1's Ξ: the horn of the given wedge, read back, is the given lower data, at every level. |
| [`Step07`](Step07.agda) | The one condition on Ξ that chain 1's N3 needs: Ξ at the stepped state is Ξ one level up. |
| [`Step08`](Step08.agda) | Chain 1's Ξ at every state and face, and one level up at the step's cells. |
| [`Step09`](Step09.agda) | The statement of the level step of chain 1's Ξ, for any legs, and its pieces at trivial legs, where they all come from outer equalities. |
| [`Step10`](Step10.agda) | At trivial legs, the level steps of the readings of chain 1's given triangles come from outer equalities. |
| [`Step11`](Step11.agda) | Chain 1's Ξ at one level projects to Ξ at the level below, for any step of the given wedge. |
| [`Step12`](Step12.agda) | For chain 1, the horns of the third face and of the given wedge, and the path between them, project to those at the level below. |
| [`Step13`](Step13.agda) | Reading an extended horn back as lower data, in chain 1's model, commutes with the projection to the level below. |
| [`Step14`](Step14.agda) | For chain 1, the path from the canonical third face to the third face over a wedge projects to the same path at the level below. |
| [`Step15`](Step15.agda) | Chain 1's κ at the stepped state is the composite of its three pieces one level up, given the condition on Ξ of Chain1.Step07. |
| [`Step16`](Step16.agda) | Chain 1's N3 for an arbitrary κ and κ′, from a composite one level up that splits as the pair of them. |
| [`Step17`](Step17.agda) | Chain 1's N3 in the form that the comparison needs, given that Ξ at the stepped state is Ξ one level up. |
| [`Step18`](Step18.agda) | The three given triangles of chain 1 at a stepped state project to those of the state below, and their lower data to the lower data below. |
| [`Step19`](Step19.agda) | Two ways of projecting the horn of chain 1's given wedge at a state agree: along the wedge's own step, and along the step of the given triangles. |
| [`Step20`](Step20.agda) | The level step of chain 1's Ξ (Chain1.Step11) at the triangles of a state, in the names that the state uses. |
| [`Step21`](Step21.agda) | The level step of chain 1's Ξ at a state, in the form in which the construction of κ′ takes it. |
| [`Step22`](Step22.agda) | For chain 1, the path that computes the given side of a stepped state is, on lower data, the pairing of the lower data below with the step's cells. |
| [`Step23`](Step23.agda) | Two facts about chain 1's stepped state: its given lower data are those of the state's round trip, and Ξ one level up is Ξ at the step's value. |
| [`Step24`](Step24.agda) | Chain 1's Ξ at the stepped state is Ξ one level up, which is the one condition left for N3. |
| [`Step25`](Step25.agda) | The hypotheses of the generic level step of the canonical end (Horns.Step20.PE), supplied for chain 1. |
| [`Step26`](Step26.agda) | The canonical end E₁ of chain 1's κ projects to the canonical end at the level below. |
