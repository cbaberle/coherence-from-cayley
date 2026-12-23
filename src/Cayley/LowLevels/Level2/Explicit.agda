{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A top cell at level 2 is a dependent hom of associators, from the
-- associator of the structure to the trivial one of the strict target.
--
--  * canonical-assoc: by the uniqueness of oracles (Level2.Oracle), the
--    canonical level-1 oracle is the explicit one, so its associator on a
--    strict target is refl.
--
--  * Top₁≃HomD: a level-2 top cell over s = (m , t) is a dependent hom,
--    over the level-0 hom data k that t provides, of the associativity
--    family, from the associator of s to the canonical (refl) associator
--    of the strict target.
--
--  * S₂≃HomD: combining the two.
--
-- The core lemma, stated here as CoreAssoc, says that such a dependent hom
-- is a filler for the hexagon of the Cayley map.  Given CoreAssoc, S₂≃Hex
-- computes S 2 H as composition laws with an associator and a filler of the
-- hexagon.
--
-- Level2.Correctness proves the core lemma with the explicit base
-- equivalence ΘInv in place of SHP-comp (CoreAssoc'), and with it the
-- theorem at level 2, S₂≃Pent.
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.Explicit (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob
import Cayley.LowLevels.Level1 as L1ᵘ
open import Cayley.LowLevels.Level2.Oracle using (PolyOracle₁-contr)

------------------------------------------------------------------------
-- The families involved.

Top₀Fam : (G : Graph) → S₀ G → Set₁
Top₀Fam G u = Top stage₀ {G} u

AssocFam : (G : Graph) → S₀ G → Set₁
AssocFam G u = Lift₁ (Assoc {G} (lower u))

Top₀≃AssocFam : {G : Graph} (u : S₀ G) → Top₀Fam G u ≃ AssocFam G u
Top₀≃AssocFam u = Top₀≃Assoc (lower u) ● liftE

-- The canonical associator of a strict target is refl.
refl-assoc : (H : Graph) → Assoc (famcomp (YonP H))
refl-assoc H a b c g f x h = refl

------------------------------------------------------------------------
-- Level-1 oracles, polymorphic in the type of objects, are unique (the
-- first instance of Ax∞ in form (B), a theorem: Level2.Oracle; the
-- postulate is not used), so the canonical
-- one supplies the refl associator on strict targets.  Every explicit
-- oracle compared with the canonical one below is defined uniformly in
-- the type of objects.

oracle-unique : (c c' : Oracle' stage₀') → c ≡ c'
oracle-unique = isContr→isProp PolyOracle₁-contr

-- The associator carried by an oracle on the Yoneda target of H.
oracle-assoc : (c : Oracle stage₀) (H : Graph) → Assoc (famcomp (YonP H))
oracle-assoc c H = fst (Top₀≃Assoc (famcomp (YonP H))) (c Ob (YonP H))

canonical-assoc : (H : Graph) → oracle-assoc (ext 0 (canon 0)) H ≡ refl-assoc H
canonical-assoc H =
    ap (λ c → oracle-assoc c H) (happly (oracle-unique (ext' 0 (canon' 0)) L1ᵘ.oracle₀) Ob)
  ∙ inv-ε (Top₀≃Assoc (famcomp (YonP H))) (λ a b c g f x h → refl)

------------------------------------------------------------------------
-- Level-2 top cells are dependent homs of the associativity family.

module _ (c : Oracle stage₀) {H : Graph} (s : Σ (S₀ H) (Top₀Fam H)) where

  private
    m : Comp H
    m = lower (fst s)

    k : Hom S₀ (L m) (lift m) (lift (famcomp (YonP H)))
    k = fst (snd s)

  -- The associator of s, and that of the oracle on the Yoneda target.
  assoc-of : AssocFam H (fst s)
  assoc-of = fst (Top₀≃AssocFam (fst s)) (snd s)

  Top₁≃HomD : Top (step stage₀ c) s
            ≃ HomD AssocFam (L m) k assoc-of
                   (fst (Top₀≃AssocFam (lift (famcomp (YonP H)))) (c Ob (YonP H)))
  Top₁≃HomD =
      Top-Σ Top₀Fam (L m) {s = fst s} {t = snd s}
            {s' = lift (famcomp (YonP H))} {t' = c Ob (YonP H)} k
    ● HomD-fib {S = S₀} {T = Top₀Fam} {T' = AssocFam} Top₀≃AssocFam (L m)
               {s = fst s} {s' = lift (famcomp (YonP H))} k (snd s) (c Ob (YonP H))

-- Level-2 structures, with the canonical associator rewritten to refl.
S₂≃HomD : {H : Graph}
        → S 2 H ≃ Σ (S 1 H) (λ s →
            HomD AssocFam (L (lower (fst s))) (fst (snd s))
                 (assoc-of (ext 0 (canon 0)) s) (lift (refl-assoc H)))
S₂≃HomD {H} = Σ-fib (λ s →
    Top₁≃HomD (ext 0 (canon 0)) s
  ● HomD-ends AssocFam (L (lower (fst s))) (fst (snd s)) refl (ap lift (canonical-assoc H)))

------------------------------------------------------------------------
-- The core lemma, stated.
--
-- For a hom k of composition laws along F (equivalently, by SHP-comp, a
-- functoriality witness φ), a dependent hom of associators over k is a
-- filler for the hexagon
--
--   F(α) · φ · n(Fg, φ)  =  φ · n(φ, Fh) · α'
--
-- between the two ways from F((g∘f)∘h) to Fg ∘' (Ff ∘' Fh).

Hex : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
    → isFunctor F m n → Assoc m → Assoc n → Set
Hex {H} F m n φ α α' =
  (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
  → ap (F x c) (α a b c g f x h)
    ∙ φ x b c g (m x a b f h)
    ∙ ap (n x b c (F b c g)) (φ x a b f h)
  ≡ φ x a c (m a b c g f) h
    ∙ ap (λ u → n x a c u (F x a h)) (φ a b c g f)
    ∙ α' a b c (F b c g) (F a b f) x (F x a h)

CoreAssoc : Set₁
CoreAssoc = {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
            (k : Hom S₀ F (lift m) (lift n)) (α : Assoc m) (α' : Assoc n)
          → HomD AssocFam F k (lift α) (lift α') ≃ Hex F m n (fst (SHP-comp F m n) k) α α'

-- Given the core lemma, level-2 structures are composition laws with an
-- associator and a hexagon filler for their Cayley map.
module _ (core : CoreAssoc) where

  S₂≃Hex : {H : Graph}
         → S 2 H ≃ Σ (S 1 H) (λ s →
             Hex (L (lower (fst s))) (lower (fst s)) (famcomp (YonP H))
                 (fst (SHP-comp (L (lower (fst s))) (lower (fst s)) (famcomp (YonP H)))
                      (fst (snd s)))
                 (fst (Top₀≃Assoc (lower (fst s))) (snd s))
                 (refl-assoc H))
  S₂≃Hex {H} = S₂≃HomD ● Σ-fib (λ s →
    core (L (lower (fst s))) (lower (fst s)) (famcomp (YonP H)) (fst (snd s))
         (fst (Top₀≃Assoc (lower (fst s))) (snd s)) (refl-assoc H))
