{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The level-0 lift family at a point is equivalent to one over a context
-- that does not contain the associator.
--
-- The context is V of LevelZero.Body.  At a point δ of 𝒞C (ε ▷W 1), the lift
-- family of (H1) is the identity step's lift family of a datum over V, at
-- the point ⟦ dX ⟧ δ.
--
-- Over V, bodyα's pieces are
--
--   A = hom xV cV [ id ],  T = homT id yV wxV wcV (spelled out below,
--       never abbreviated: see the last paragraph),
--   sV, tV = the composites (gV · fV) · hV and gV · (fV · hV),
--   ŝV, t̂V = ÊL and ÊR (the four templates at V's four values),
--
-- and LevelZero.Ends' conversions are the five pieces of
-- Translation.ConversionLemmas.IdTrN along dX.  Its nat gives the conversion
-- of the translated body
--
--   e'  𝒞T bodyα ≈ IdTr.IdT T sV tV ŝV t̂V [ dX ↑ ∘ cc eK ]
--
-- (eK : bodyα [ 𝒞p ] ≈ Id A sV tV [ dX ], SQ the square of
-- substitutions).  At a model (Tr.At), at every δ, z₁, l₁,
-- LevelZero.TransportGeneric.GenB.TrG along dX gives
--
--   rd̂     the identity step's datum over V's pieces at (⟦ dX ⟧ᴿ δᵣ ,
--          ΩS dX δω), the source point and lift carried along eK and e'
--          (with V's free-face property grV, grHomG at id): it reads δᵣ
--          only through ⟦ dX ⟧ᴿ δᵣ;
--   ptE    the Cmp-points of bodyα [ 𝒞p ] at δ ≃ IdPt rd̂ (the base point
--          carried by cc eK);
--   liftE  the lift family of bodyα at z (Support.FreeFaceProperty.Lift
--          bodyα δᵣ δω z₁ l₁ z, by reflᶠ) ≃ IdLift rd̂ (ptE z).
--
-- LevelZero.TransportGeneric.GenB.TrC adds the constancy step: at a point
-- with ⟦ dX ⟧ᴿ δᵣ ≡ vᵣ, the datum is the one at vᵣ.
--
-- The instance is one application of the generic TrG, with its types left to
-- inference.  Applying the interpretations to dX here directly (⟦ dX ⟧Sᴿ δᵣ
-- as a definition's body) took 30 s and 9 GB per occurrence; restating
-- IdLift rd̂ … against TrG's spelling passed 24 GB (the checker evaluates
-- the datum's fields through dX); and with LevelZero.TransportGeneric.GrG's
-- points implicit, the instance grV took 48 s and 7 GB (implicit insertion
-- compares the unfolded Π-types at V).
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.Transport where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic using (module IdTr ; homAtG)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.ConversionLemmas using (module IdTrN ; ≈sV ; wkL ; vzL)
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX ; yV ; xV ; cV ; wxV ; wcV ; gV ; fV ; hV ; ÊL ; ÊR ; endL ; endR)
open import Cayley.Comparison.Support.LevelZero.Ends using (homF ; homTF ; sF ; tF)
open import Cayley.Comparison.Support.LevelZero.TransportGeneric

------------------------------------------------------------------------
-- bodyα's pieces over V.

sV tV : Tm V (hom xV cV [ id ]T)
sV = coe (sym≈ [id]) ((gV · fV) · hV)
tV = coe (sym≈ [id]) (gV · (fV · hV))

-- The translated hom at the ends.
cL : Id (hom yV cV) (((gV · fV) · hV) · wxV) wcV ≈ homT {a = xV} {b = cV} id yV wxV wcV [ ⟨ sV ⟩ ]T
cL = sym≈ (tr≈ (homAtG {a = xV} {b = cV} id yV wxV wcV sV)
               (IdC refl≈ (≅→≈t (≅coe ≅∙ ≅· (≅coe ≅∙ ≅coe) ≅refl)) (≅→≈t ≅coe)))

cR : Id (hom yV cV) ((gV · (fV · hV)) · wxV) wcV ≈ homT {a = xV} {b = cV} id yV wxV wcV [ ⟨ tV ⟩ ]T
cR = sym≈ (tr≈ (homAtG {a = xV} {b = cV} id yV wxV wcV tV)
               (IdC refl≈ (≅→≈t (≅coe ≅∙ ≅· (≅coe ≅∙ ≅coe) ≅refl)) (≅→≈t ≅coe)))

ŝV : Tm V (homT {a = xV} {b = cV} id yV wxV wcV [ ⟨ sV ⟩ ]T)
ŝV = coe cL ÊL

t̂V : Tm V (homT {a = xV} {b = cV} id yV wxV wcV [ ⟨ tV ⟩ ]T)
t̂V = coe cR ÊR

------------------------------------------------------------------------
-- The five pieces along dX (LevelZero.Ends).

eA : hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T ≈ hom xV cV [ id ]T [ dX ]T
eA = tr≈ homF (sym≈ ([]≈ [id]))

es : coe eA (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t) ≈t sV [ dX ]t
es = ≅→≈t (≅coe ≅∙ sF ≅∙ ≅[] (≅sym ≅coe))

et : coe eA ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t) ≈t tV [ dX ]t
et = ≅→≈t (≅coe ≅∙ tF ≅∙ ≅[] (≅sym ≅coe))

pŝ : 𝒞t ((g₇ · f₇) · h₇) ≅ ŝV [ dX ]t
pŝ = endL ≅∙ ≅[] (≅sym ≅coe)

pt̂ : 𝒞t (g₇ · (f₇ · h₇)) ≅ t̂V [ dX ]t
pt̂ = endR ≅∙ ≅[] (≅sym ≅coe)

-- The lift of dX to the path variable, and the naturality of IdTr.IdT.
ρY : Sub (𝒞C (ε ▷W suc zero) ▷ Id (hom x₇ c₇ [ 𝒞p (ε ▷W suc zero) ]T)
                                    (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t)
                                    ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t))
         (V ▷ Id (hom xV cV [ id ]T) sV tV)
ρY = IdTrN.ρY dX (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V (𝒞T (hom x₇ c₇))
              (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t) ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t)
              (𝒞t ((g₇ · f₇) · h₇)) (𝒞t (g₇ · (f₇ · h₇))) eA es et homTF pŝ pt̂

natV : IdTr.IdT (𝒞T (hom x₇ c₇)) (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t) ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t)
                (𝒞t ((g₇ · f₇) · h₇)) (𝒞t (g₇ · (f₇ · h₇)))
       ≈ IdTr.IdT (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V [ ρY ]T
natV = IdTrN.nat dX (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V (𝒞T (hom x₇ c₇))
                 (((g₇ · f₇) · h₇) [ 𝒞p (ε ▷W suc zero) ]t) ((g₇ · (f₇ · h₇)) [ 𝒞p (ε ▷W suc zero) ]t)
                 (𝒞t ((g₇ · f₇) · h₇)) (𝒞t (g₇ · (f₇ · h₇))) eA es et homTF pŝ pt̂

------------------------------------------------------------------------
-- The point type and the translated body, along dX.

eK : bodyα [ 𝒞p (ε ▷W suc zero) ]T ≈ Id (hom xV cV [ id ]T) sV tV [ dX ]T
eK = tr≈ Id[] (tr≈ (IdC eA es et) (sym≈ Id[]))

SQ : ρY ∘ cc (Id[] {A = hom x₇ c₇} {s = (g₇ · f₇) · h₇} {t = g₇ · (f₇ · h₇)} {σ = 𝒞p (ε ▷W suc zero)})
     ≈s dX ↑ ∘ cc eK
SQ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s sym≈s wkL)
         (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[] ≅coe ≅∙ ≅vzcc ≅∙ ≅sym (vzL ≅∙ ≅coe))

e' : 𝒞T bodyα ≈ IdTr.IdT (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V [ dX ↑ ∘ cc eK ]T
e' = tr≈ ([]≈ natV) (tr≈ [∘] ([≈s] SQ))

------------------------------------------------------------------------
-- At a model.

module Tr {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC)
  open GenB H m Q F φ using (GrG ; grHomG ; module TrG)

  -- V's (FF).
  grV : GrG (homT {a = xV} {b = cV} id yV wxV wcV)
  grV = grHomG {Γ = V} {X = V} {a = xV} {b = cV} id yV wxV wcV

  -- The transport at a point δ: LevelZero.TransportGeneric.GenB.TrG along dX.
  module At {δ₁ : I₁.⟦ 𝒞C (ε ▷W suc zero) ⟧C} {δ₂ : I₂.⟦ 𝒞C (ε ▷W suc zero) ⟧C}
            (δᵣ : ⟦ 𝒞C (ε ▷W suc zero) ⟧Cᴿ δ₁ δ₂) (δω : ΩC (𝒞C (ε ▷W suc zero)) δ₂)
            (z₁ : I₁.⟦ bodyα [ 𝒞p (ε ▷W suc zero) ]T ⟧T δ₁) (l₁ : I₁.⟦ 𝒞T bodyα ⟧T (δ₁ , z₁)) where

    -- The lift family.
    liftE : _
    liftE = TrG.liftE dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V grV eK e' {δ₁} {δ₂} δᵣ δω z₁ l₁
