{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Top cells at level 2 are fillers of the pentagon, over every structure of
-- level 1 on every graph.
--
-- This is the theorem at level 2, stated fibrewise and in the coordinates
-- that level 3 uses.  It is needed for all graphs, the collages of the
-- Cayley map included.
--
-- The statement is
--
--   T₁ : Top (Stage∞ 1) s ≃ Pent m (assoc₁ s)
--
-- where m is the composition of s and assoc₁ s its associator.
--
-- Both are read through the explicit bases that level 3 uses: the associator
-- through Θ₀ (as Θ₀ᵒ), and the core lemma is CoreAssoc₀ (as CoreAssoc₀ᵒ),
-- the fibre of the explicit base Θ₁ˣ over Θ₀ (Level3.BaseFibration).  This
-- makes the two readings of a level-2 structure compatible by construction
-- (Level3.ClauseCompatibility).  The standalone level-2 theorem
-- (Level2.Correctness.S₂≃Pent) reads the same data through ΘI and CoreI
-- instead.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Clause1 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
import Cayley.Collage.HomSigma as HS
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc ; Top₀E)
open import Cayley.LowLevels.Level2.Explicit Ob using (Top₀Fam ; AssocFam ; oracle-unique)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (hA ; hAE ; Pent ; HexPent ; zig)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA)
open import Cayley.LowLevels.Level3.BaseFibration Ob using (Θ₀ᵒ ; CoreAssoc₀ᵒ)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1ᵘ
import Cayley.LowLevels.Level3.BaseFibration as LOᵘ

------------------------------------------------------------------------
-- Level-1 top cells as functoriality witnesses and as associators,
-- through the explicit base Θ₀.

Φ₀ : {G : Graph} (m : Comp G) → isFunctor (L m) m (famcomp (YonP G)) ≃ Top₀Fam G (lift m)
Φ₀ {G} m = Θ₀ᵒ (L m) m (famcomp (YonP G)) ● ≃-sym (Top₀E m)

AE₀ : {G : Graph} (u : S₀ G) → Top₀Fam G u ≃ AssocFam G u
AE₀ {G} u =
    Top₀E (lower u)
  ● ≃-sym (Θ₀ᵒ (L (lower u)) (lower u) (famcomp (YonP G)))
  ● hAE (lower u)
  ● liftE

AE₀-Φ₀ : {G : Graph} (m : Comp G) (φ : isFunctor (L m) m (famcomp (YonP G)))
       → fst (AE₀ (lift m)) (fst (Φ₀ m) φ) ≡ lift (hA m φ)
AE₀-Φ₀ {G} m φ = zig (Θ₀ᵒ (L m) m (famcomp (YonP G))) (Top₀E m) (hAE m ● liftE) φ

-- An explicit level-0 oracle: on family graphs the Cayley map is
-- strictly functorial.
oracle₀ᵒ : Oracle stage₀
oracle₀ᵒ Ob' P = fst (Φ₀ (famcomp P)) (λ a b c g f → refl)

-- The same oracle for every type of objects X (spelled with the original
-- names, at X); at X = Ob it is oracle₀ᵒ judgmentally.
oracle₀ᵖ : Oracle' stage₀'
oracle₀ᵖ X Ob' P =
  fst (  LOᵘ.Θ₀ᵒ X (RC.L X (RC.famcomp X P)) (RC.famcomp X P) (RC.famcomp X (RC.YonP X (RC.Fam X P)))
       ● ≃-sym (L1ᵘ.Top₀E X (RC.famcomp X P)))
      (λ a b c g f → refl)

-- The canonical associator on a family graph is refl (Ax∞ at level 1 in
-- form (B), a theorem, and the explicit level-0 oracle).
-- (Opaque: it is only ever transported along.)
abstract
  canonicalP : (Ob' : Set) (P : Ob → Ob' → Set)
             → fst (AE₀ {Fam P} (lift (famcomp P))) (ext 0 (canon 0) Ob' P) ≡ lift (reflA P)
  canonicalP Ob' P =
      ap (fst (AE₀ {Fam P} (lift (famcomp P))))
         (happly (happly (happly (oracle-unique (ext' 0 (canon' 0)) oracle₀ᵖ) Ob) Ob') P)
    ∙ AE₀-Φ₀ (famcomp P) (λ a b c g f → refl)

------------------------------------------------------------------------
-- Clause 1 at level 2.

-- The associator of a level-1 structure.
assoc₁ : {G : Graph} (s : S 1 G) → Assoc (lower (fst s))
assoc₁ {G} s = hA (lower (fst s))
                  (inv (Θ₀ᵒ (L (lower (fst s))) (lower (fst s)) (famcomp (YonP G))) (fst (snd s)))

-- The level-1 hom data that clause 1 reads off a level-1 structure.
φ* : {G : Graph} (s : S 1 G) → isFunctor (L (lower (fst s))) (lower (fst s)) (famcomp (YonP G))
φ* {G} s = inv (Θ₀ᵒ (L (lower (fst s))) (lower (fst s)) (famcomp (YonP G))) (fst (snd s))

-- Level-1 top cells, as the stage-0 family of the recursion (S 1 G is
-- judgmentally Σ (S 0 G) (T0 G); stating T₁h over Top₀Fam instead makes
-- later comparisons with clause 2 re-reduce Stage∞ 1).
T0 : (G : Graph) → S 0 G → Set₁
T0 G u = Top (Stage∞ 0) {G} u

AE₀T : {G : Graph} (u : S 0 G) → T0 G u ≃ AssocFam G u
AE₀T u = AE₀ u

-- Level-2 top cells are hexagons for the Cayley map, ...
-- (Collage.HomSigma's names are used unapplied, so that this chain is
-- syntactically the one that Collage.HomSigmaNatural.Lgen computes:
-- Level3.ClauseCompatibility.)
T₁h : {G : Graph} (s : S 1 G)
    → Top (Stage∞ 1) s
    ≃ Hex' (L (lower (fst s))) (lower (fst s)) (famcomp (YonP G)) (φ* s) (assoc₁ s) (reflA (YonP G))
T₁h {G} s =
    HS.Top-Σ Ob T0 (L (lower (fst s))) {s = fst s} {t = snd s}
             {s' = lift (famcomp (YonP G))} {t' = ext 0 (canon 0) Ob (YonP G)} (fst (snd s))
  ● HS.HomD-fib Ob {S = S 0} {T = T0} {T' = AssocFam} AE₀T (L (lower (fst s)))
                {s = fst s} {s' = lift (famcomp (YonP G))}
                (fst (snd s)) (snd s) (ext 0 (canon 0) Ob (YonP G))
  ● HS.HomD-ends Ob AssocFam (L (lower (fst s))) (fst (snd s)) refl (canonicalP Ob (YonP G))
  ● CoreAssoc₀ᵒ (L (lower (fst s))) (lower (fst s)) (famcomp (YonP G)) (assoc₁ s) (reflA (YonP G)) (fst (snd s))

-- ... and so filled pentagons.
T₁ : {G : Graph} (s : S 1 G) → Top (Stage∞ 1) s ≃ Pent (lower (fst s)) (assoc₁ s)
T₁ {G} s = T₁h s ● HexPent (lower (fst s)) (φ* s)

-- An opaque copy of T₁ (comparing T₁ applied to its inverse with a
-- pentagonator would normalise both).  It is here rather than in
-- Level3.Clause2Ingredients so that the explicit level-2 oracle can be stated
-- for every type of objects (Level3.Clause2Ingredients.oracle₁ᵖ).
abstract
  T₁ᵒ : {G : Graph} (s : S 1 G) → Top (Stage∞ 1) s ≃ Pent (lower (fst s)) (assoc₁ s)
  T₁ᵒ = T₁

  T₁ᵒ-β : {G : Graph} (s : S 1 G) → T₁ᵒ s ≡ T₁ s
  T₁ᵒ-β s = refl
