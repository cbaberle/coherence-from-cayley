# Comparison/Coherence/Loops

The parametricity axiom makes the relevant polymorphic loops trivial.

The parametricity axiom implies that a value polymorphic in a type family does
not see the family, by a collage argument (`Step01`).  It follows, by
induction on the outer degree, that a loop at a restriction of a cone is
trivial if it is polymorphic in the data and in the cone (`Step04`), and the
same for the table cones (`Step05`).  `Step02` says why this matters: it gives
the compatibility of a restriction with composites of two faces.

**The proof, step by step**

| | |
|---|---|
| [`Step01`](Step01.agda) | By the parametricity axiom, a value that is polymorphic in a type family with chosen points is its value at the representable family. |
| [`Step02`](Step02.agda) | If polymorphic loops are trivial, a restriction of cones that satisfies the relation along single faces satisfies it along composites of two faces. |
| [`Step03`](Step03.agda) | A product over the outer faces of a simplex is a product over the inner set of faces, and a loop in such a product is trivial if its components are. |
| [`Step04`](Step04.agda) | On the dependent side, a loop at the restriction of a cone to a face that is polymorphic in the data and in the cone is trivial, in every outer degree. |
| [`Step05`](Step05.agda) | Polymorphic loops at the restrictions of table cones are trivial, by transport along their comparison with the dependent side. |
