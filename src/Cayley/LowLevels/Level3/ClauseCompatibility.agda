{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The two ways of reading an associator and a pentagonator off a structure
-- of level 2 agree.
--
-- One reading is that of the level-2 theorem (Level3.Clause1), and the other
-- is that of the hom data that the structure provides for its Cayley map,
-- which is what the top cells at level 3 refer to (Level3.Clause2).
--
-- For a level-2 structure s₂ = (s₁ , t₁), Level3.Clause2 reads the level-1
-- hom data (φ₂ , h₂) of t₁ through the inverse of the explicit base Θ₁ˣ,
-- while Level3.Clause1 reads its associator α₂ and its pentagonator π₂
-- through Θ₀ and the core lemma (φ* and T₁h there).  They agree:
--
--   bridge   : (φ₂ , h₂) ≡ (φ* s₁ , T₁h s₁ t₁)
--   π-bridge : π₂ ≡ T₁ s₁ t₁ = HexPent (φ* s₁) (T₁h s₁ t₁)
--
-- and α₂ = hA (φ* s₁) judgmentally.  The proof is the splitting of the
-- explicit base (Θ₁ˣ-split in Level3.BaseFibration) and the naturality of
-- Hom-Σ (Lgen in Collage.HomSigmaNatural); nothing particular to the level
-- is used.  Hence
--
--   T₂ᶜ : Top (Stage∞ 2) s₂ ≃ J₄ᶜ m (φ* s₁) (T₁h s₁ t₁)
--
-- where J₄ᶜ m φ h is the multiplihedron for the Cayley map at the Cayley
-- data (φ , h), with associator hA φ and pentagonator HexPent φ h.
--
-- Conversion checking: the big equivalences are compared only through opaque
-- names (Θ₁ˣᵒ, Θ₀ᵒ, CoreAssoc₀ᵒ, T₁ᵒ, J₄ᴬ, canonicalP), whose instances are
-- compared by their arguments.  Two instances of a transparent big
-- definition whose implicit arguments are written differently (a graph G, or
-- λ a b → G a b, as unification produces it) are otherwise unfolded, at a
-- cost that grows with the unfolded size.  So the implicit graph argument
-- {G} of every name from another module is written out, names from other
-- modules are used by their original names (unapplied imports), and terms
-- that meet terms of Level3.Clause1 are spelled as they are there.  The one
-- judgmental identification across spellings, π = HexPent φ h, is made
-- generically (πj) and used at s₂.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.ClauseCompatibility (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
import Cayley.Collage.HomSigma as HS
import Cayley.Collage.HomSigmaNatural as HN
import Cayley.LowLevels.Level2.Correctness as A2
import Cayley.LowLevels.Level3.TopEnd as LTo
import Cayley.LowLevels.Level3.Base2Opaque as LC2o
import Cayley.LowLevels.Level3.CoreLemma as LC6
import Cayley.LowLevels.Level3.BaseFibration as LO
import Cayley.LowLevels.Level3.Clause1 as LCl
import Cayley.LowLevels.Level3.Clause2 as LL

------------------------------------------------------------------------
-- The multiplihedron for the Cayley map, at given Cayley data.

J₄ᶜ : {H : Graph} (m : Comp H) (φ : isFunctor (L {H} m) m (famcomp (YonP H)))
      (h : Hex' (L {H} m) m (famcomp (YonP H)) φ (A2.hA Ob {H} m φ) (LTo.reflA Ob (YonP H))) → Set
J₄ᶜ {H} m φ h =
  LC6.J₄ᴬ Ob {H} {Ob} (YonP H) (L {H} m) m φ (A2.hA Ob {H} m φ) h (fst (A2.HexPent Ob {H} m φ) h)

-- Clause 1's pentagonator is HexPent of clause 1's hexagon.
πj : {G : Graph} (s : S 1 G) (t : Top (Stage∞ 1) s)
   → fst (LCl.T₁ᵒ Ob {G} s) t
   ≡ fst (A2.HexPent Ob {G} (lower (fst s)) (LCl.φ* Ob {G} s)) (fst (LCl.T₁h Ob {G} s) t)
πj {G} s t = ap (λ e → fst e t) (LCl.T₁ᵒ-β Ob {G} s)

-- The right end point of a path.
rhs : {A : Set₁} {x y : A} → x ≡ y → A
rhs {y = y} _ = y

------------------------------------------------------------------------
-- The bridge.

module _ {G : Graph} (s₂ : S 2 G) where

  -- The restricted top cell of s₂, spelled as Collage.HomSigmaNatural.Lgen
  -- spells it.
  X' : Hom (HS.ΣS Ob AssocFam) (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
           (fst (LL.s₁ Ob {G} s₂) , fst (LCl.AE₀T Ob {G} (fst (LL.s₁ Ob {G} s₂))) (snd (LL.s₁ Ob {G} s₂)))
           (lift (famcomp (YonP G)) , lift (LTo.reflA Ob (YonP G)))
  X' = tr (Hom (HS.ΣS Ob AssocFam) (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
               (fst (LL.s₁ Ob {G} s₂) , fst (LCl.AE₀T Ob {G} (fst (LL.s₁ Ob {G} s₂))) (snd (LL.s₁ Ob {G} s₂))))
          (ap (λ a → lift (famcomp (YonP G)) , a) (LCl.canonicalP Ob Ob (YonP G)))
          (restrict {S = HS.ΣS Ob (LCl.T0 Ob)} {S' = HS.ΣS Ob AssocFam}
                    (HN.πe Ob {S = S 0} {T = LCl.T0 Ob} {T' = AssocFam} (LCl.AE₀T Ob))
                    {F = L (lower (fst (LL.s₁ Ob {G} s₂)))} {s = fst (LL.s₁ Ob {G} s₂) , snd (LL.s₁ Ob {G} s₂)}
                    {t = lift (famcomp (YonP G)) , ext 0 (canon 0) Ob (YonP G)} (LL.k₁ Ob {G} s₂))

  B2a : LL.h₁ Ob {G} s₂ ≡ X'
  B2a = refl

  -- Clause 2 restricts first and decomposes after; clause 1 decomposes
  -- first.  The results agree (the right-hand side, a pair (k , d₁), is
  -- the one that Lgen computes).
  B2 : fst (HS.Hom-Σ Ob AssocFam (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
              {s = fst (LL.s₁ Ob {G} s₂)} {t = fst (LCl.AE₀T Ob {G} (fst (LL.s₁ Ob {G} s₂))) (snd (LL.s₁ Ob {G} s₂))}
              {s' = lift (famcomp (YonP G))} {t' = lift (LTo.reflA Ob (YonP G))})
           X'
     ≡ _
  B2 = HN.Lgen Ob {S = S 0} {T = LCl.T0 Ob} {T' = AssocFam} (LCl.AE₀T Ob) (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
            {s = fst (LL.s₁ Ob {G} s₂)} {t = snd (LL.s₁ Ob {G} s₂)}
            {s' = lift (famcomp (YonP G))} {t' = ext 0 (canon 0) Ob (YonP G)}
            (LL.k₁ Ob {G} s₂) {k = fst (snd (LL.s₁ Ob {G} s₂))}
            (fst (pre∙ (sym (HS.restrict-fst Ob (LCl.T0 Ob) (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
                               {s = fst (LL.s₁ Ob {G} s₂)} {t = snd (LL.s₁ Ob {G} s₂)}
                               {s' = lift (famcomp (YonP G))} {t' = ext 0 (canon 0) Ob (YonP G)}
                               (LL.k₁ Ob {G} s₂))))
                 (snd (LL.t₁ Ob {G} s₂)))
            {a₁ = lift (LTo.reflA Ob (YonP G))} (LCl.canonicalP Ob Ob (YonP G))

  -- The level-2 cell of s₂ over its level-1 hom datum, as a dependent hom
  -- of associators: the cell that clause 1 at level 2 reads.
  d₁ : LO.HD Ob (L {G} (lower (fst (LL.s₁ Ob {G} s₂)))) (lower (fst (LL.s₁ Ob {G} s₂))) (famcomp (YonP G))
             (LCl.assoc₁ Ob {G} (LL.s₁ Ob {G} s₂)) (LTo.reflA Ob (YonP G)) (fst (snd (LL.s₁ Ob {G} s₂)))
  d₁ = snd (rhs B2)

  -- The restricted top cell is the hom with Hom-Σ components (k , d₁).
  Pth : LL.h₁ Ob {G} s₂
      ≡ inv (LO.HΣ Ob (L {G} (lower (fst (LL.s₁ Ob {G} s₂)))) (lower (fst (LL.s₁ Ob {G} s₂))) (famcomp (YonP G))
                   (LCl.assoc₁ Ob {G} (LL.s₁ Ob {G} s₂)) (LTo.reflA Ob (YonP G)))
            (fst (snd (LL.s₁ Ob {G} s₂)) , d₁)
  Pth =
      B2a
    ∙ sym (inv-η (HS.Hom-Σ Ob AssocFam (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
                    {s = fst (LL.s₁ Ob {G} s₂)} {t = fst (LCl.AE₀T Ob {G} (fst (LL.s₁ Ob {G} s₂))) (snd (LL.s₁ Ob {G} s₂))}
                    {s' = lift (famcomp (YonP G))} {t' = lift (LTo.reflA Ob (YonP G))})
                 X')
    ∙ ap (inv (HS.Hom-Σ Ob AssocFam (L {G} (lower (fst (LL.s₁ Ob {G} s₂))))
                 {s = fst (LL.s₁ Ob {G} s₂)} {t = fst (LCl.AE₀T Ob {G} (fst (LL.s₁ Ob {G} s₂))) (snd (LL.s₁ Ob {G} s₂))}
                 {s' = lift (famcomp (YonP G))} {t' = lift (LTo.reflA Ob (YonP G))}))
         B2

  -- The level-1 hom data of the top cell, through the explicit base, are
  -- the level-1 data of s₂ that clause 1 reads.
  bridge : LL.rh₂ Ob {G} s₂ ≡ (LCl.φ* Ob {G} (LL.s₁ Ob {G} s₂) , fst (LCl.T₁h Ob {G} (LL.s₁ Ob {G} s₂)) (LL.t₁ Ob {G} s₂))
  bridge =
      ap (inv (LC2o.Θ₁ˣᵒ Ob (L {G} (lower (fst (LL.s₁ Ob {G} s₂)))) (lower (fst (LL.s₁ Ob {G} s₂))) (famcomp (YonP G))
                          (LCl.assoc₁ Ob {G} (LL.s₁ Ob {G} s₂)) (LTo.reflA Ob (YonP G))))
         Pth
    ∙ LO.Θ₁ˣ-split Ob (L {G} (lower (fst (LL.s₁ Ob {G} s₂)))) (lower (fst (LL.s₁ Ob {G} s₂))) (famcomp (YonP G))
                   (LCl.assoc₁ Ob {G} (LL.s₁ Ob {G} s₂)) (LTo.reflA Ob (YonP G))
                   (fst (snd (LL.s₁ Ob {G} s₂))) d₁

  -- The pentagonator of s₂ is clause 1's reading of its level-2 cell.
  -- (Its right-hand side, fst (HexPent φ* s₁) (T₁h s₁ t₁), is left to
  -- inference: restating it makes the checker compare two spellings of
  -- the type of pentagonators, at α₂ and at hA (φ* s₁).)
  π-bridge : LL.π₂ Ob {G} s₂ ≡ _
  π-bridge = πj (LL.s₁ Ob {G} s₂) (LL.t₁ Ob {G} s₂)

  -- Clause 2 at level 3, at the data read by clause 1.
  T₂ᶜ : Top (Stage∞ 2) s₂
      ≃ J₄ᶜ {G} (lower (fst (LL.s₁ Ob {G} s₂))) (LCl.φ* Ob {G} (LL.s₁ Ob {G} s₂))
                (fst (LCl.T₁h Ob {G} (LL.s₁ Ob {G} s₂)) (LL.t₁ Ob {G} s₂))
  T₂ᶜ =
      LL.T₂ Ob {G} s₂
    ● trE (λ rh → LC6.J₄ᴬ Ob {G} {Ob} (YonP G) (L {G} (LL.m Ob {G} s₂)) (LL.m Ob {G} s₂) (fst rh)
                          (LL.α₂ Ob {G} s₂) (snd rh) (LL.π₂ Ob {G} s₂))
          bridge
    ● trE (λ π → LC6.J₄ᴬ Ob {G} {Ob} (YonP G) (L {G} (LL.m Ob {G} s₂)) (LL.m Ob {G} s₂)
                         (LCl.φ* Ob {G} (LL.s₁ Ob {G} s₂)) (LL.α₂ Ob {G} s₂)
                         (fst (LCl.T₁h Ob {G} (LL.s₁ Ob {G} s₂)) (LL.t₁ Ob {G} s₂)) π)
          π-bridge
