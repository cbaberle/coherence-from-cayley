{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- J over the restricted data is the restricted J-term, if its motive
-- converts to the restricted motive and the bases have related labels.
--
-- For a face τ : Δ^{d'} → Δ^d, over abstract Γ, A, a, C, d and any τ,
-- along FaceRestriction.Step75.ιJg e (ι▷ twice along any conversion e of the
-- restricted IdV with the reindexed one):
--
--   rJH   TeqH eC (Jt (Rτ Γ) (RτD A) (RτS a) C′ d′) ((RτS (Jt Γ A a C d))
--         [ιJg e]) for any C′ with eC : C′ ≈ (RτD C) [ιJg e], the relations
--         HC0 … HC2 of C′ and C, and any base d′ with SX0 … SX2 against d
--         (d′'s labels at σ are coercions of d's at τ ⊙ σ);
--   rJ    the same with HC0 … HC2 from eC (FaceRestriction.Step75.HC): the
--         base relations SX0 … SX2 are its only hypotheses.
--
-- Each level is one c-same: Teq's own coercion, coeT's label, the level's
-- comparison (FaceRestriction.Step69.lab0, FaceRestriction.Step73.lab1,
-- FaceRestriction.Step72.lab2) at the image of the closure under ιJg
-- (FaceRestriction.Step75.HC.M1, M2), and coe2 from that closure (as lab₁,
-- lab₂ spell it) to the image itself, against tx's label and RτS's.
--
-- Spelling.  coeT's and tx's labels are taken from coeTlab₂₃, txlab₂₃,
-- stated with the projections of the K = 3 sections (sndᵉ (fstᵉ
-- (tx N3 f A t))), as Teq's statement has them; tx-lab at the level-2 data
-- (tx N2 (fstᵉ f) …) meets Teq's labels only after both are reduced through
-- tx-dsk, and their types (rx N2 (fstᵉ f) vs fstᵉ (rx N3 f)) only through φ
-- along the composite ιJg (> 60 s).  coe2 moves the J label from lab₁'s
-- closure ((s , q*) , r*) to the image closure with the comparison at the
-- closure's own record type (reflᶠ, reflᶠ); c-same across the two spellings
-- at the label type unfolds Jlab (> 60 s).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step76 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; c-same ; CMap ; cmS ; LvlM ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jt ; Jlab)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (coeT-lab ; tx-lab ; module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)
open import Cayley.Comparison.Model.FaceRestriction.Step72 using (module RJ4)
open import Cayley.Comparison.Model.FaceRestriction.Step73 using (module RJ5)
open import Cayley.Comparison.Model.FaceRestriction.Step75 using (module IJ ; module HC)

-- A dependent function at a pair along a path of the first component and
-- a path over it.  At reflᶠ, reflᶠ this moves a label from one spelling
-- of its closure and label to another (eta) with the comparison at the
-- closure's and label's own (record) types, never at the function's.
coe2 : {X : Set} {Y : X → Set} {F : (x : X) → Y x → Set} (g : (x : X) (y : Y x) → F x y) {u u' : X} (p : u ≡ᶠ u')
       {v : Y u} {v' : Y u'} → coeᶠ (apᶠ Y p) v ≡ᶠ v' → CoeOf (g u' v') (g u v)
coe2 g reflᶠ reflᶠ = cmk reflᶠ reflᶠ

-- coeT's and tx's labels, at levels 1 and 2 of K = 3 data, in the spelling
-- of the projections of the K = 3 sections (so that they meet Teq's own
-- statement on the nose); stated over abstract data, where the labels'
-- coercion paths are neutral.
coeTlab₂ : {d : ℕᵉ} {Γ : CTw N3 d} {A B : DTw N3 Γ} (e : Cv N3 Γ A B) (t : DSec N3 Γ A) (σ : Thᵉ N2 (suc d))
           (s : CS N1 (fstᵉ (fstᵉ Γ)) σ) (x : LvlR.CL (sndᵉ (fstᵉ Γ)) σ s)
         → CoeOf (sndᵉ (fstᵉ (coeT N3 {Γ = Γ} {A} {B} e t)) σ s x) (sndᵉ (fstᵉ t) σ s x)
coeTlab₂ {d} {Γ} {A} {B} e t σ s x = coeT-lab N1 {d} {fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ t) σ s x

coeTlab₃ : {d : ℕᵉ} {Γ : CTw N3 d} {A B : DTw N3 Γ} (e : Cv N3 Γ A B) (t : DSec N3 Γ A) (σ : Thᵉ N3 (suc d))
           (s : CS N2 (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
         → CoeOf (sndᵉ (coeT N3 {Γ = Γ} {A} {B} e t) σ s x) (sndᵉ t σ s x)
coeTlab₃ {d} {Γ} {A} {B} e t σ s x = coeT-lab N2 {d} {Γ} {A} {B} e t σ s x

txlab₂ : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Γ A) (σ : Thᵉ N2 (suc d))
         (s : CS N1 (fstᵉ (fstᵉ Δ)) σ) (x : LvlR.CL (sndᵉ (fstᵉ Δ)) σ s)
       → CoeOf (sndᵉ (fstᵉ (tx N3 {d} {Δ} {Γ} f A t)) σ s x)
               (sndᵉ (fstᵉ t) σ (cmS N1 {d} {fstᵉ (fstᵉ Δ)} {fstᵉ (fstᵉ Γ)} (fstᵉ (fstᵉ f)) σ s) (LvlM.mL (sndᵉ (fstᵉ f)) σ s x))
txlab₂ {d} {Δ} {Γ} f A t σ s x = tx-lab N1 {d} {fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) (fstᵉ A) (fstᵉ t) σ s x

txlab₃ : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (A : DTw N3 Γ) (t : DSec N3 Γ A) (σ : Thᵉ N3 (suc d))
         (s : CS N2 (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
       → CoeOf (sndᵉ (tx N3 {d} {Δ} {Γ} f A t) σ s x)
               (sndᵉ t σ (cmS N2 {d} {fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))
txlab₃ {d} {Δ} {Γ} f A t σ s x = tx-lab N2 {d} {Δ} {Γ} f A t σ s x

module RJ8 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A)
  (e : Cv N3 (ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)) (P N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a))
           (rx N3 {d'} {ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)} {Restr.Rτ₃ τ (ext N3 Γ A)}
               (IX.ι▷ τ Γ A) (Restr.RτD₃ τ (ext N3 Γ A) (P N3 Γ A a))))
  (C : DTw N3 (DppN N3 Γ A a))
  (d₁ : DSec N3 Γ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C))
  (C' : DTw N3 (DppN N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)))
  (eC : Cv N3 (DppN N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)) C'
           (rx N3 {d'} {DppN N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)} {Restr.Rτ₃ τ (DppN N3 Γ A a)}
               (IJ.ιJg τ Γ A a e) (Restr.RτD₃ τ (DppN N3 Γ A a) C)))
  (d₁' : DSec N3 (Restr.Rτ₃ τ Γ)
              (rx N3 {d'} {Restr.Rτ₃ τ Γ} {ext N3 (ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)) (P N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a))}
                  (reflV N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)) C'))
  where
  open Restr τ
  open RS τ
  open RT τ using (RτS₂-lab ; RτS₃-lab)
  open RJ1 τ
  open RJ4 τ using (lab2)
  open RJ5 τ using (lab1)
  open IJ τ using (ιJg)
  module H = HC τ Γ A a e C C' eC

  rJH : (hC₀ : HC0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ C')))
        (hC₁ : HC1 (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ C'))
        (hC₂ : HC2 Γ A a C C')
        (hd₀ : SX0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C)))
                   (fstᵉ (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                                   (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')))
                   (fstᵉ (fstᵉ d₁)) (fstᵉ (fstᵉ d₁')))
        (hd₁ : SX1 (fstᵉ Γ) (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C))
                   (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                             (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
                   (fstᵉ d₁) (fstᵉ d₁'))
        (hd₂ : SX2 Γ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C)
                   (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                       (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')
                   d₁ d₁')
      → TeqH N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {C'}
             {rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)}
             eC (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁')
             (tx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)
                 (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₁)))
  rJH hC₀ hC₁ hC₂ hd₀ hd₁ hd₂ = ((record {} ,ᵉ t1) ,ᵉ t2) ,ᵉ t3
    where
      t1 = λ σ c x →
        c-same (c-∘ (c-co _ _)
                    (c-∘ (coeT-lab zero {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ C')}
                                   {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)}
                                                   (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))}
                                   (fstᵉ (fstᵉ eC)) (fstᵉ (fstᵉ (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁'))) σ c x)
                         (lab0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ d₁))
                               (fstᵉ (fstᵉ C')) (fstᵉ (fstᵉ d₁')) hC₀ hd₀ σ c x
                               (snd (fst x)) (snd (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (ιJg Γ A a e)))) σ c x)) (cmk reflᶠ reflᶠ) (c-co _ _))))
               (tx-lab zero {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))}
                       (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C)))
                       (fstᵉ (fstᵉ (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₁)))) σ c x)

      t2 = λ σ c x →
        c-same (c-∘ (c-co _ _)
                    (c-∘ (coeTlab₂ {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {C'}
                                   {rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)}
                                   eC (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁') σ c x)
                         (c-∘ (lab1 (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d₁) (fstᵉ C') (fstᵉ d₁')
                               (hc0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ C')) hC₀)
                               hC₁
                               (sx0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C))) (fstᵉ (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')))
                                     (fstᵉ (fstᵉ d₁)) (fstᵉ (fstᵉ d₁')) hd₀)
                               hd₁ σ c x
                               (H.M1.qI σ (fst (fst c)) (snd (fst c)) (snd c)) (H.M1.rI σ (fst (fst c)) (snd (fst c)) (snd c))
                               (snd (fst x)) (snd (LvlM.mL (sndᵉ (fstᵉ (ιJg Γ A a e))) σ c x))
                               (H.M1.dqI σ (fst (fst c)) (snd (fst c)) (snd c)) (H.M1.drI σ (fst (fst c)) (snd (fst c)) (snd c))
                               (cmk reflᶠ reflᶠ) (c-co _ _))
                         (c-inv (coe2 (Jlab N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d₁) (τ ⊙ᵉ σ))
                                      {(fst (fst c) , H.M1.qI σ (fst (fst c)) (snd (fst c)) (snd c)) , H.M1.rI σ (fst (fst c)) (snd (fst c)) (snd c)}
                                      {cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))}
                                           (fstᵉ (fstᵉ (ιJg Γ A a e))) σ c}
                                      reflᶠ
                                      {(fst (fst x) , snd (fst x)) , snd (LvlM.mL (sndᵉ (fstᵉ (ιJg Γ A a e))) σ c x)}
                                      {LvlM.mL (sndᵉ (fstᵉ (ιJg Γ A a e))) σ c x}
                                      reflᶠ)))))
               (c-∘ (txlab₂ {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)
                            (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₁)) σ c x)
                    (RτS₂-lab (fstᵉ (DppN N3 Γ A a)) (fstᵉ C) (fstᵉ (Jt N3 Γ A a C d₁)) σ
                              (cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))}
                                   (fstᵉ (fstᵉ (ιJg Γ A a e))) σ c)
                              (LvlM.mL (sndᵉ (fstᵉ (ιJg Γ A a e))) σ c x)))

      t3 = λ σ c x →
        c-same (c-∘ (c-co _ _)
                    (c-∘ (coeTlab₃ {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {C'}
                                   {rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)}
                                   eC (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁') σ c x)
                         (c-∘ (lab2 Γ A a C d₁ C' d₁'
                               (hc0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ C')) hC₀)
                               (hc1P (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ C') hC₁)
                               hC₂
                               (sx0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C))) (fstᵉ (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')))
                                     (fstᵉ (fstᵉ d₁)) (fstᵉ (fstᵉ d₁')) hd₀)
                               (sx1P (fstᵉ Γ) (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C)) (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
                                     (fstᵉ d₁) (fstᵉ d₁') hd₁)
                               hd₂ σ c x
                               (H.M2.qI σ (fst (fst c)) (snd (fst c)) (snd c)) (H.M2.rI σ (fst (fst c)) (snd (fst c)) (snd c))
                               (snd (fst x)) (snd (LvlM.mL (sndᵉ (ιJg Γ A a e)) σ c x))
                               (H.M2.dqI σ (fst (fst c)) (snd (fst c)) (snd c)) (H.M2.drI σ (fst (fst c)) (snd (fst c)) (snd c))
                               (cmk reflᶠ reflᶠ) (c-co _ _))
                         (c-inv (coe2 (Jlab N2 Γ A a C d₁ (τ ⊙ᵉ σ))
                                      {(fst (fst c) , H.M2.qI σ (fst (fst c)) (snd (fst c)) (snd c)) , H.M2.rI σ (fst (fst c)) (snd (fst c)) (snd c)}
                                      {cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))}
                                           (fstᵉ (ιJg Γ A a e)) σ c}
                                      reflᶠ
                                      {(fst (fst x) , snd (fst x)) , snd (LvlM.mL (sndᵉ (ιJg Γ A a e)) σ c x)}
                                      {LvlM.mL (sndᵉ (ιJg Γ A a e)) σ c x}
                                      reflᶠ)))))
               (c-∘ (txlab₃ {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)
                            (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₁)) σ c x)
                    (RτS₃-lab (DppN N3 Γ A a) C (Jt N3 Γ A a C d₁) σ
                              (cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))}
                                   (fstᵉ (ιJg Γ A a e)) σ c)
                              (LvlM.mL (sndᵉ (ιJg Γ A a e)) σ c x)))

  rJ : (hd₀ : SX0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C)))
                  (fstᵉ (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                                  (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')))
                  (fstᵉ (fstᵉ d₁)) (fstᵉ (fstᵉ d₁')))
       (hd₁ : SX1 (fstᵉ Γ) (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C))
                  (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                            (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
                  (fstᵉ d₁) (fstᵉ d₁'))
       (hd₂ : SX2 Γ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C)
                  (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                      (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')
                  d₁ d₁')
     → TeqH N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {C'}
            {rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)}
            eC (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C' d₁')
            (tx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)
                (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₁)))
  rJ = rJH H.hc0 H.hc1 H.hc2
