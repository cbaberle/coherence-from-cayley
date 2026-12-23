# Comparison/Support/LevelZero

The same at the lowest level, where the associator needs separate treatment.

At level 0 the canonical substitution contains the whole associator, and with it the free face, so the argument for the other levels does not apply. Instead, the translated body of the associator is taken apart: its two ends read the associator only at four words, each starting at the base object. So the data that matter factor through a context V that holds only these four values. `Statement` gives the form that the free-face hypothesis takes at level 0; the main steps are `Body` and `Transport`.

**Modules**, in the order they build on each other

| | |
|---|---|
| [`Paths`](Paths.agda) | Composition of paths and the action of a function on a path, as derived in the language, commute with substitution up to conversion of all their data. |
| [`Template`](Template.agda) | The template from which translated composites are built reads the associator only at one word, which starts at the template's base object. |
| [`Body`](Body.agda) | The two ends of the associator's translated body read the associator only at four words, each of which starts at the base object. |
| [`Ends`](Ends.agda) | At level 0, the data of the lift family factor through a context without the associator, which holds only its values at four words. |
| [`Statement`](Statement.agda) | At level 0 the free-face hypothesis is stated over the data of one identity type, because there the canonical substitution contains the whole associator. |
| [`TransportGeneric`](TransportGeneric.agda) | The lifts at a translated identity type can be carried along a type conversion and along a substitution: the generic part of the level-0 transport. |
| [`Transport`](Transport.agda) | The level-0 lift family at a point is equivalent to one over a context that does not contain the associator. |
