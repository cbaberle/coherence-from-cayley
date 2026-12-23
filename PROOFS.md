# A guide to the two long proofs

The paper has the mathematics. This guide says how the two main proofs are
laid out in the code, what the hard points are, and in which order to read
them. The folder guides go into detail, and [`GLOSSARY.md`](GLOSSARY.md)
explains the recurring words.

## Correctness at every level

**Statement** ([`Correctness/Main`](src/Cayley/Correctness/Main.agda)). For
every outer natural number k and every graph H, a structure of level k on H,
as defined by the Cayley recursion, is the same as a composition law on H with
fillers of the cells K₃, …, K_{k+2}.

**The two sides.** On the left is the recursion of
[`Recursion/Step`](src/Cayley/Recursion/Step.agda): a structure of the next
level is a structure of this level with a *top cell*, which extends the
homomorphism data that the structure already provides for its Cayley map. Homs
are sections over collages, so nothing on this side mentions associahedra. On
the right, the cells have to be defined for all k at once. For this there is a
small dependent type theory, the *outer language*
([`Correctness/Syntax`](src/Cayley/Correctness/Syntax/README.md)), in which
associativity can be written down. The *Cayley translation*
([`Correctness/Translation`](src/Cayley/Correctness/Translation/README.md))
turns each cell into the next: K₃ is associativity, K₄ is Mac Lane's pentagon,
and K₅ is his K₅. [`LowLevels`](src/Cayley/LowLevels/README.md) proves the first
three levels by hand and is a good place to see the argument in small.

**The proof** is by induction on k, in two halves.

1. *Homs are relational cells.* The top cells over a structure are sections
   over a collage. By the parametricity axiom such a section has a normal form,
   and the theorem that every term of the language sends normal forms to normal
   forms ([`NormalForms`](src/Cayley/Correctness/NormalForms/README.md))
   identifies the sections with the *relational* cells of the Cayley map: a
   relation between two cells along a map of graphs
   ([`Induction/CoreLemma`](src/Cayley/Correctness/Induction/CoreLemma.agda)).
2. *Relational cells are the next cells.* Evaluating a relational cell of the
   Cayley map at one more arrow gives a cell of the next level, and this loses
   nothing ([`Evaluation`](src/Cayley/Correctness/Evaluation/README.md)). The
   proof is a logical relation with three sides, and an analysis of the
   canonical points of a translated word.

[`Induction/Interface`](src/Cayley/Correctness/Induction/Interface.agda) lists
what the induction carries. The hard points are the translation of path
induction, where a cell given at letters has to be extended to words of
composites, and the size of the terms: evaluating the translation at a closed
cell is out of reach, so everything is proved at generic syntax.

*Read:* `Correctness/Main`, `Syntax/Base`, `Translation/Tower`,
`Induction/Interface`, `NormalForms/Statement`, `Evaluation/NextLevel`.

## The comparison of semi-simplicial types

**Statement** ([`Comparison/Main`](src/Cayley/Comparison/Main.agda)). For every
outer natural number N, `SST≤ N ≃ Dep≤ N`. On the left are the semi-simplicial
types that the recursion defines, truncated at degree N
([`CayleySide/TruncatedTypes`](src/Cayley/Comparison/CayleySide/TruncatedTypes.agda)).
On the right is the usual tower of a type of vertices, a family of edges over
pairs of vertices, a family of triangles over their boundaries, and so on
([`DependentSide/Tower`](src/Cayley/Comparison/DependentSide/Tower.agda)).
There are no conditions on the types of simplices.

**The idea.** The first theorem turns the left side into explicit data: types of
simplices, face maps, and cells for all chains of faces. The top simplices
then form a type with a map to *cones*, the compatible boundaries of a simplex
of that degree, and a type over the cones is a family over them. So everything
comes down to showing, by induction on the degree, that cones on the left are
boundaries on the right. A cone contains far more data than a boundary, and
the extra data have to contract.

**The proof** has three parts.

1. *The induction*
   ([`Assembly`](src/Cayley/Comparison/Assembly/README.md)). It is carried out
   over four kinds of hypotheses, which are stated there and proved elsewhere:

   | | What it says | Proved in |
   |---|---|---|
   | (R1) | the part of a cone that does not involve the top object is the smaller cone | [`Naturality`](src/Cayley/Comparison/Naturality/README.md) |
   | (R2) | the part at the top object is a product over the top simplices | [`Naturality`](src/Cayley/Comparison/Naturality/README.md) |
   | (H1) | each cell through a face contains the matching cell of the smaller cone exactly once, as a free face | [`Support`](src/Cayley/Comparison/Support/README.md), [`FreeFace`](src/Cayley/Comparison/FreeFace/README.md) |
   | (C) | the comparison commutes with restriction to a face | [`Coherence`](src/Cayley/Comparison/Coherence/README.md) |

2. *One, two, and more maps.* Every restriction of a cone compares a cell in one
   graph with the same cell in another, so the language has to be natural along
   maps of graphs, and naturality has to be compatible with composites. For one
   map this is a relation, and for two composable maps a relation between three
   relations. The last hypothesis needs chains of three maps. Instead of a third
   ad hoc construction there is one model of the language, uniform in the number
   of maps: diagrams over the faces of a simplex
   ([`Model`](src/Cayley/Comparison/Model/README.md)).

3. *The cube* ([`Cube`](src/Cayley/Comparison/Cube/README.md)). What is left is
   the instance of (R2) for the second split of a cone, where the top parts of two
   different cones have to agree at every level. Six graphs take part, on three
   chains of maps, and each chain spans a tetrahedron. Naturality supplies
   some of the faces, and the model supplies the others by uniqueness. The two
   must agree, and stay in agreement from each level to the next. This is the
   longest part of the development, because the agreement itself carries data
   that have to be carried along.

[`LowDegrees`](src/Cayley/Comparison/LowDegrees/README.md) proves the cases
N ≤ 4 independently, by enumerating the faces, and checks that the tower of the
general theorem agrees with the explicit ones there.

*Read:* `Comparison/Main`, `CayleySide/Main`, `Assembly/Interface`,
`Assembly/Tower/Main`, `Naturality/Relation`, `Coherence/Main`, `Cube/Main`,
`Cube/Setup/Vertices`.

## Where the parametricity axiom is used

- In the homomorphism principles
  ([`Collage`](src/Cayley/Collage/README.md)), and through them in every
  statement about homs, including the first half of the first theorem.
- For the uniqueness of the canonical structures (`Ax∞`,
  [`Recursion/TowerUniqueness`](src/Cayley/Recursion/TowerUniqueness.agda)): the
  universe has only one polymorphic composition of m functions, for every m.
- In hypothesis (C), where two restrictions of a cone that are both polymorphic in
  the data can differ only by polymorphic loops, which the axiom makes trivial.
