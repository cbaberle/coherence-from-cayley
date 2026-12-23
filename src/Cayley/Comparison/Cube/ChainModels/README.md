# Comparison/Cube/ChainModels

The simplicial model at the three chains.

The simplicial model over each of the cube's three chains.  Its composition of
arrows needs a condition at the tetrahedron, which holds by computation at
these chains (`ClosureCube`); `Interpretations` collects the resulting
composition and its laws.  `Models` interprets the contexts and cells of the
tower there, and proves uniqueness of completion at the tetrahedron and at its
faces through L.  Start with `Models`; `ContextTetrahedra` is the small
interface that later folders use.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`ContextTetrahedra`](ContextTetrahedra.agda) | What the cube uses of a chain model at a context: the points over the tetrahedron and over four of its faces, with their restrictions, and how they extend by a type. |
| [`ExtensionInterface`](ExtensionInterface.agda) | The points and labels of the simplicial model at a tetrahedron and its faces, in the form that ContextTetrahedra asks for. |
| [`ClosureCube`](ClosureCube.agda) | Over each of the cube's three chains, the boundary of a composite of two arrows over the tetrahedron is the composite of their boundaries. |
| [`Models`](Models.agda) | The contexts and cells of the tower, interpreted in the simplicial model over the cube's three chains, and uniqueness of completion at the tetrahedron and its faces through the apex. |
| [`TransferAtChains`](TransferAtChains.agda) | The composition of arrows over a chain of three maps, at the level of the tetrahedron, exists for every chain that satisfies the condition of ClosureCube. |
| [`CompositionAtChain`](CompositionAtChain.agda) | The composition of arrows over a chain of three maps, cut down from level 4 to level 3. |
| [`Transfers`](Transfers.agda) | The composition of arrows over the tetrahedron, at each of the cube's three chains. |
| [`Interpretations`](Interpretations.agda) | The composition of arrows over each of the cube's three chains, with its laws: the parameters that the interpretation of the language in the chain models needs. |
| [`CompositionAtCube`](CompositionAtCube.agda) | At each of the cube's three chains, the opaque composition of arrows has the explicit lower part of CompositionAtChain, by unfolding. |
