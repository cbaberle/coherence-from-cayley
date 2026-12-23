# Keeping a large Agda proof checkable

This development has 1,178 modules and about 207,000 lines, uses `--without-K`
and no library, and checks with Agda 2.9.0. Some modules once needed over 90 GB
of memory; now none needs more than 28.

Most problems here have one cause. Agda first tests whether two terms are
syntactically equal. If they differ anywhere, even in an implicit argument, it
generally reduces both to weak head normal form, unfolding definitions, and
compares the results, which can be enormous.

Most figures are from a laptop with 18 cores and 128 GB, with Agda 2.8.0 or
2.9.0. Memory means the peak, unless noted. Many of the modules have changed
since. Module names are relative to `src/Cayley`.

## Profile before changing anything

*Symptom.* A module is slow, and you have a suspect.

*Cause.* Expensive and cheap terms often print identically.

*Remedy.* Delete the module's `.agdai` file, or Agda will not recheck it. Run
`agda --profile=definitions` for the time per definition, then
`--profile=internal` for the time per phase. Long occurs checks and
serialisation usually mean that metavariables were solved by large terms. A
large "Miscellaneous" can be copied modules or, again, serialisation. If
neither profile settles it, cut down a scratch copy, stubbing subterms with a
postulate `junk : {X : Set} → X`. The `-v` options print only if Agda was built
with its `debug` flag.

*Figure.* In one module the suspect took 5 s, and the culprit 105 s.

## Spell a term one way

*Symptom.* A comparison that looks trivial does not finish.

*Cause.* The sides differ somewhere small: an abbreviation against its
definition, a hidden context, or a numeral against something that reduces to
it. Agda unfolds the large definition around the difference first.

*Remedy.* Find the difference with `--show-implicit`. Spell each term as the
definition it has to meet spells it, without local abbreviations. Where two
spellings must meet, transport along `refl`, with both endpoints given:

```agda
SST≃Dep₄ : SST≤ ⌈ 4ᵉ ⌉ ≃ Dep≤ 4ᵉ
SST≃Dep₄ = tr (λ k → SST≤ k ≃ Dep≤ 4ᵉ) {4} {⌈ 4ᵉ ⌉} refl …
```

Now Agda compares `4` with `⌈ 4ᵉ ⌉`, and never the types around them.

*Figure.* Stated directly, this did not finish in 10 minutes; with the
transport, its whole module took 2 s.

## Make large definitions opaque, with a β-law

*Symptom.* Agda unfolds a definition although only its type matters.

*Cause.* `F a` and `F b` are compared by unfolding `F`.

*Remedy.* Opaque definitions are compared by their arguments. State the
unfolding as a lemma, for the few proofs that need it:

```agda
opaque
  F : A → Set
  F a = …

  F-β : (a : A) → F a ≡ …
  F-β a = refl
```

For an equivalence, hide only the proof that the map is one, so that the map
still computes. Agda does not unfold opaque definitions in type signatures, even
under `unfolding`. An `abstract` definition cannot be unfolded from another
module, so export its β-law with it.

*Figure.* Comparing two spellings of one identity type in
`Correctness/Translation` took 117 s for a single `refl`. With the type opaque,
it is instant.

## Write large implicit arguments out

*Symptom.* Applying a lemma is slow, although its explicit arguments are small.

*Cause.* Unification finds the right solution in a bad form: unfolded, or
η-expanded (`λ a b → G a b` for a graph `G`, or the tuple of a record's
reduced components). This second spelling is copied at every use.

*Remedy.* Give implicit arguments by name when they are functions, records,
contexts, or points, or occur only under a function that is not injective.

*Figure.* Giving one record-typed argument took an application from over 20 GB
to 0.15 s.

## Prove it over variables, then instantiate

*Symptom.* A `refl` at a concrete instance runs out of memory.

*Cause.* Reduction stops at variables, but at closed arguments everything
computes. Checking a conversion can cost far more than normalising.

*Remedy.* State the lemma over variables, and prove it by path induction. Put
compositions and changes of spelling inside such lemmas too, and only apply them
at the instance.

*Figure.* Agda normalised one closed composite in under a second, but checking
it against that normal form by `refl` exhausted 12 GB. A generic lemma,
instantiated with four small facts, took 1.4 s.

## Name the large pieces of a lemma's type

*Symptom.* One application of a generic lemma dominates a module.

*Cause.* The lemma's type spells out nested terms, and the instance multiplies
them. In `Comparison/Naturality/Triangles/Main`, one clause applies a lemma on
the naturality of J that nested three layers of coercions. There its conclusion
was a term of about 10⁸ nodes. As long as the remaining arguments are all
explicit, Agda compares the conclusion with the goal at each, and it recomputed
the term every time.

*Remedy.* Make each nested piece a variable, with an equation (here a strict
one, of two-level type theory) that the caller proves by `refl`. Then make the
last hypothesis implicit, which stops the repeated comparison:

```agda
lemma : (w : T) → w ≡ big (bigger a) → … → {h : H w} → C w
```

*Figure.* 91 GB and 2 min 15 s became 20 GB and 34 s.

## Infer intermediate types, and state final ones

*Symptom.* A definition is slow only when it has a type signature.

*Cause.* The stated type is a second spelling of the inferred one.

*Remedy.* For a step that is used once, write `step : _`. Don't do this along a
chain, since inferred types are large and each is stored: put the chain in a
generic lemma, and give the result one compact type.

*Figure.* In `Correctness/Induction/ClauseCompatibility`, a step took 92 s with
its type stated and 0.03 s without. In `Correctness/K5/Main`, a chain of
inferred types took 483 s and 42.5 GB, two thirds of it for checking and
serialising five types.

## Keep mutual blocks thin, and order them

*Symptom.* Each new clause in a mutual block makes the others slower.

*Cause.* For each metavariable whose solution mentions the block, Agda's occurs
check rereads the bodies already checked in the block, `where` clauses included.

*Remedy.* Move every lemma that does not mention the block into its own module.
Put the clause with the most metavariables as early as it can go. Make the
solutions small, by naming implicit arguments.

*Figure.* These steps took `Correctness/Evaluation/EvaluationRelation` from
95 GB and 30 minutes to 21 GB and 9.5 minutes. At one lemma call, naming the
implicit points and transports cut a term from 4.2 million nodes to 0.2 million.

## Module applications are copies

*Symptom.* A short module spends its time on serialisation and dead-code
analysis, not on type checking.

*Cause.* `open M args` and `module A = M args` copy every definition of `M`,
with its type. A copy also has a different head from the original, so comparing
the two unfolds both.

*Remedy.* For a large `M`, write `M.f args`. Copy a small `M` once if its
arguments are large, since every full application checks them again (47 s
against 14 s in one case).

*Figure.* A module that copied a large one took 50 s and 18.6 GB, of which type
checking was 3.8 s. With full references it took 6.8 s.

## Split modules, and know what that saves

*Symptom.* Every definition is cheap alone, but the module runs out of memory.

*Cause.* Agda keeps each definition's elaborated term and solved metavariables
until it writes the interface. So one module's peak is a sum over its
definitions, and two modules' peak is the larger of theirs.

*Remedy.* Put independent facts in one module, and their use in another. This
does not help with a single huge type, whose memory stays in one piece.

*Figure.* One module of `Correctness/K5` went from 14.1 GB to 7.2 and 8.1 GB
(now `Step29` and `Step30`), in about the same time.

## Try `--lossy-unification`

*Symptom.* `f x` meets `f y`, with `x` and `y` convertible, and Agda unfolds `f`.

*Cause.* Two spellings again.

*Remedy.* With the flag, Agda compares the arguments before it unfolds `f`. This
is sound, but can miss solutions of metavariables, and it does nothing when the
heads differ. Here 688 modules set it.

*Figure.* `Comparison/Assembly/Tower/Inputs` had not finished after 300 s and
16 GB. With the flag it took 1.6 s and 0.74 GB. But
`Correctness/Evaluation/CellExtension` went from 164 s and 10.6 GB to 153 s and
18 GB, and does without.

## Give the runtime a heap limit

*Symptom.* The process is far larger than its live data.

*Cause.* By default GHC collects by copying, and lets the old generation double
first. Here the peak was near three times the live data. Once the live data
pass 30% of the limit set by `-M`, GHC compacts instead, which needs less room.
So a tighter limit lowers the peak.

*Remedy.*

```
agda +RTS -M20G -A64m -s -RTS File.agda
```

Set `-M` a little above what the module needs: with too tight a limit, one full
check spent a third of its time collecting. `-F1.2` to `-F1.4` keeps the peak
near one and a half times the live data, for some extra time. A larger nursery
(`-A64m`) helped where collection took about half the time. Compare versions by
the maximum residency that `-s` prints, not by process size (10 GB against 23
for one module).

*Figure.* One group of modules peaked at 19 GB under `-M24G`, and 9 GB under
`-M20G`.

## Run one process per module, in parallel

*Symptom.* The full check is slow, and most cores are idle.

*Cause.* By default, one Agda process checks one module at a time.

*Remedy.* Check each module in its own process, imports first, as many at once
as memory allows. `src/tools/check_all.py` does this, and resumes after an
interruption. (We have not measured Agda 2.9.0's experimental `-j`.) Don't edit a
source file while a check that will reach it is running.

*Figure.* A little over nine hours of process time takes 70 minutes on 18 cores.

## Watch for a regression in Agda 2.9.0

*Symptom.* A module that 2.8.0 checks runs away under 2.9.0.

*Cause.* In the released 2.9.0, the syntactic equality test no longer stops at
the first difference in an argument list, but walks through the rest,
instantiating metavariables and rebuilding terms.

*Remedy.* In `Correctness/K5/Main` it was enough to reorder a lemma's arguments,
so that the one whose type determines the metavariables comes first.

*Figure.* That module took 73 s and 12.6 GB with 2.8.0, and was stopped after 17
minutes at over 80 GB with 2.9.0. Reordered, it took 20 s and 3.4 GB. Otherwise
2.9.0 is faster here: 16.7 minutes for the plain part, against 29.9.
