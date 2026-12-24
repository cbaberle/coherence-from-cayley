# Coherence from Cayley: the Agda formalisation

This is the formalisation that accompanies the paper *Coherence from Cayley:
A Solution to the Coherence Problem in Homotopy Type Theory (plus one axiom)*. It defines
∞-semigroups, ∞-semicategories, and semi-simplicial types by one recursion,
in homotopy type theory with a parametricity axiom, and proves two theorems
about the result:

- **Correctness at every level** (`Cayley.Correctness.Main`). A structure of
  level k is a composition law with fillers for the associahedra K₃, …,
  K_{k+2}, each generated from the one before.
- **The comparison of semi-simplicial types** (`Cayley.Comparison.Main`). For
  every N, the semi-simplicial types that the recursion defines, truncated at
  degree N, are the usual towers of families over boundaries.

**Start with [`Theorems`](src/Cayley/Theorems.agda).** It writes out every
theorem of the paper that is formalised, with its number in the paper, and
says which module proves it. The whole development can also be
[browsed on the web](https://cbaberle.github.io/coherence-from-cayley/), with
every name linked to its definition. The paper is
[arXiv:2612.38271](https://arxiv.org/abs/2612.38271), and there is a copy in
[`paper/`](paper/coherence-from-cayley.pdf).

## What is assumed

Agda with `--without-K`, no standard library, and four postulates, all in
[`src/Cayley/Axioms`](src/Cayley/Axioms/README.md):

| Postulate | Where it is used |
|---|---|
| function extensionality, univalence | everywhere |
| Lord's parametricity axiom: for every small type A, every map from the universe to A is constant | from the first homomorphism principles on |
| function extensionality for outer equality, a common assumption of two-level type theory | only in modules with `--two-level` |

That the canonical structures exist and are unique (`Ax∞`) is a theorem here,
not an axiom. There are no holes and no unsafe options;
`python3 src/tools/check_axioms.py` confirms this in a few seconds.

Both main theorems range over the outer natural numbers of two-level type
theory. Everything that does not need them is plain homotopy type theory, and
is kept apart: `src/Everything.agda` imports only plain modules, and
`src/EverythingMeta.agda` imports the whole development.

## Finding your way

Every folder has a guide (`README.md`) with an introduction, its main result,
and one sentence on every module. The folders are listed here in reading
order. A module uses only modules from its own folder and from folders
before it; the exception is a folder's `Main`, its main result, which comes
after the folder's subfolders.

| Folder in `src/Cayley` | Contents |
|---|---|
| [`Axioms`](src/Cayley/Axioms/README.md), [`Foundations`](src/Cayley/Foundations/README.md) | the postulates; paths, equivalences, and propositions |
| [`Collage`](src/Cayley/Collage/README.md) | the collage of a map, the hom operator, and the structure-homomorphism principles |
| [`Recursion`](src/Cayley/Recursion/README.md) | the recursion, its canonical towers, and the dimension theorem |
| [`LowLevels`](src/Cayley/LowLevels/README.md) | correctness at levels 1, 2, and 3, by hand |
| [`Correctness`](src/Cayley/Correctness/README.md) | correctness at every level |
| [`Instances`](src/Cayley/Instances/README.md) | semigroups, set-valued graphs, and semi-simplicial types |
| [`Comparison`](src/Cayley/Comparison/README.md) | the comparison of semi-simplicial types, by hand for N ≤ 4 and then for every N |

[`PROOFS.md`](PROOFS.md) is a guide to the two long proofs: the idea, the hard
points, and an order to read them in.

Long proofs are split into numbered steps, for the sake of checking time. A
step uses only earlier steps of its own run, and the folder's guide says what
each step proves. Comments refer to modules by the last parts of their names,
such as `Chain1.Step07`.

| | Modules | Lines |
|---|---|---|
| Correctness at every level, with all that it uses | 112 | 32,300 |
| The comparison, with all that it uses | 1,053 | 183,700 |
| Everything | 1,176 | 207,100 |

## Checking it

With Agda 2.9.0:

```
python3 src/tools/check_all.py --agda agda
```

This checks one module per process, in dependency order, and as many side by
side as the memory allows. It can be interrupted, and takes up where it left
off. Expect a little over nine hours of processor time in all: 70 minutes on a laptop
with 18 cores and 128 GB. The largest module needs 28 GB, so a machine
with 32 GB can check everything, one large module at a time.

To check less:

```
cd src
agda Everything.agda                                  # the plain part: 17 minutes, 9 GB
agda +RTS -M24G -RTS Cayley/Correctness/Main.agda     # correctness at every level: 22 minutes, 26 GB
```

The plain part is also checked automatically on every change to this repository.
The option in the second command limits Agda's memory: without a limit it takes
more than it needs.

## Words used in a fixed sense

The headers use some words, and a few short names such as FL₂ and κ′, in a
fixed sense: see [`GLOSSARY.md`](GLOSSARY.md).

## How it was made

The formalisation was written largely by Anthropic's Claude, in Claude Code,
from proof sketches and plans by the author. The author has checked that the
formal statements of the results marked as formalised in the paper correspond
to their statements there. The paper describes the collaboration in more
detail.

[`PERFORMANCE.md`](PERFORMANCE.md) collects what we learned about keeping a
development of this size checkable.

## Licence and citation

The code is under the [MIT licence](LICENSE), and the paper under
[CC BY 4.0](https://creativecommons.org/licenses/by/4.0/). To cite the
formalisation, see [`CITATION.cff`](CITATION.cff), and please cite the paper as
well:

```bibtex
@misc{Aberle2026Coherence,
  author        = {Aberl{\'e}, Corinthia Beatrix},
  title         = {Coherence from {Cayley}: A Solution to the Coherence Problem
                   in Homotopy Type Theory (plus one axiom)},
  year          = {2026},
  eprint        = {2612.38271},
  archivePrefix = {arXiv},
  primaryClass  = {cs.LO},
  url           = {https://arxiv.org/abs/2612.38271}
}
```
