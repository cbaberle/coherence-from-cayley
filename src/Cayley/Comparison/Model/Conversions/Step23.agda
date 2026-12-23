{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Identity types respect conversion of the type and of both endpoints, the
-- conversion IdC, proved together with J along a conversion.
--
-- Conversions.Step20's proof with the conversion's action cvS e in place of
-- φ f, and Conversions.Step22's χc e in place of f ↑.  The context does not
-- move, so no path of closures is carried: at each level the image of
-- a point is cvS e q, judgmentally the pair of the image one level
-- down and the converted top tuple.
--
--   hlabc          b's labels are coercions of a's, for coe e a ≈t b;
--   AuxC, WithE    the pieces of the successor step (base tuples hxs,
--                  base point first₀, the top tuples' paths P₁, XP, YP;
--                  with a conversion ε into IdV B b [χc e]: ψ₀, chainU,
--                  P₂, pR, and the reflexive labels wA, wB);
--   Ψc             the action on P-diagrams: cvS IdVc, then φ (χc e),
--                  coerced along symᶠ χcD (judgmentally φ at suc);
--   IdVc           IdV A a ≈ IdV B b [χc e] (labels LABc: at levels 0
--                  and ≥ 3 by JDcv at the motive of PF, read back with
--                  cl-app along e's label path; at the hybrid levels 1–2
--                  by Conversions.Step10's PF1s-rel/PF2s-rel, the data
--                  related by dco-cvS, dco-φ, coeT-dsk and teq-dsk, the
--                  labels by HAc and hlabc);
--   JDcv           JD over A, a at s, with a motive C′ over C ∘ (cvS e,
--                  Ψc) and a base c′ over c, is a coercion of JD over B,
--                  b at (cvS e q, Ψc q r);
--   ψreflc         Ψc takes the reflexive diagram of a to that of b;
--   IdCv           IdC: Id A s t ≈ Id B s′ t′ for coe e s ≈t s′ and
--                  coe e t ≈t t′: rxCv ⟨t⟩ IdVC, [∘]T⁻¹, and rxEq along
--                  Conversions.Step22.smχ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step23 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)
open import Cayley.Comparison.Model.JOnTuples using (reflΠ-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.BasedPaths using (FA ; xs ; P ; PF ; Plab ; TG ; reflD ; JD ; E ; module JFY)
open import Cayley.Comparison.Model.IdentityTypes using (sm ; IdT)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT-dsk ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH ; teq-dsk ; rxEq)
open import Cayley.Comparison.Model.MapComposition using (cm∘)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Step19 using (module RxP ; module CvP)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-∘ ; dco-eq ; dco-φ ; dco-cvS)
open import Cayley.Comparison.Model.Conversions.Step10 using (PF1s-rel ; PF2s-rel ; HAc)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc ; χcD ; χcL ; smχ)

------------------------------------------------------------------------
-- b's labels are coercions of a's.

hlabc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B)
        (a : DSec (suc k) Γ A) (b : DSec (suc k) Γ B) (hb : TeqH (suc k) {Γ = Γ} {A} {B} e a b)
        (σ : Thᵉ (suc k) (suc d)) (c : CS k (fstᵉ Γ) σ) (y : LvlR.CL (sndᵉ Γ) σ c)
      → CoeOf (sndᵉ b σ c y) (sndᵉ a σ c y)
hlabc k {Γ = Γ} {A} {B} e a b hb σ c y =
  c-eq (symᶠ (sndᵉ hb σ c y)) (c-∘ (c-co _ _) (coeTc k {Γ = Γ} {A} {B} e a σ c y))

------------------------------------------------------------------------
-- The pieces of the successor step.

module AuxC (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B)
            (a : DSec (suc k) Γ A) (b : DSec (suc k) Γ B) (hb : TeqH (suc k) {Γ = Γ} {A} {B} e a b)
            {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) where

  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  B₀ = fstᵉ B
  a₀ = fstᵉ a
  b₀ = fstᵉ b
  e₀ = fstᵉ e
  hb₀ = fstᵉ hb
  U = χc (suc k) {Γ = Γ} {A} {B} e
  PA = P (suc k) Γ A a
  PB = P (suc k) Γ B b
  module X = CvP k {Γ = Γ} {A} {B} e
  module LΓ = LvlR (sndᵉ Γ)
  s₀ = LΓ.dec σ s

  cv₀ : DSk k Γ₀ A₀ σ s₀ → DSk k Γ₀ B₀ σ s₀
  cv₀ q' = cvS k {Γ = Γ₀} {A₀} {B₀} e₀ σ s₀ q'

  cv₁ : DSk (suc k) Γ A σ s → DSk (suc k) Γ B σ s
  cv₁ qQ = cvS (suc k) {Γ = Γ} {A} {B} e σ s qQ

  d₀' = dsk k Γ₀ A₀ a₀ σ s₀
  r₀' = reflD k Γ₀ A₀ a₀ σ s₀
  d₀ = dsk k Γ₀ B₀ b₀ σ s₀
  r₀ = reflD k Γ₀ B₀ b₀ σ s₀

  -- The base tuples are coercions of each other.
  hxs : (τ : Thᵉ (suc k) (suc m)) → CoeOf (xs k Γ B b σ s τ) (xs k Γ A a σ s τ)
  hxs τ = c-∘ (c-co _ _) (c-∘ (hlabc k e a b hb (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀) (LΓ.lab σ s τ)) (c-inv (c-co _ _)))

  -- cvS takes the base point to the base point.
  first₀ : cv₀ d₀' ≡ᶠ d₀
  first₀ = coeT-dsk k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ σ s₀ ∙ᶠ teq-dsk k hb₀ σ s₀

  -- cvS's top labels are coercions.
  cvLc : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q')) (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {FA k Γ B σ s (cv₀ q')} (snd (cv₁ (q' , Q'))) τ)
               (ix {suc k} {suc m} {FA k Γ A σ s q'} Q' τ)
  cvLc q' Q' τ =
    c-eq (ix-tab {suc k} {suc m} {X.CS.FB' σ s (cv₀ q')}
                 (λ τ' → X.CS.cvL σ s q' τ' (ix {suc k} {suc m} {X.CS.FA' σ s q'} Q' τ')) τ)
         (X.CS.cvL-c σ s q' τ (ix {suc k} {suc m} {X.CS.FA' σ s q'} Q' τ))

  P₁ : (q' : DSk k Γ₀ A₀ σ s₀) → ΠTh (suc k) (suc m) (FA k Γ A σ s q') ≡ᶠ ΠTh (suc k) (suc m) (FA k Γ B σ s (cv₀ q'))
  P₁ q' = ΠTh-≡ (suc k) (suc m) (X.CE σ s q')

  tq : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
     → snd (cv₁ (q' , Q')) ≡ᶠ coeᶠ (P₁ q') Q'
  tq q' Q' = tup-same (suc k) (suc m) {FA k Γ B σ s (cv₀ q')} (ix {suc k} {suc m} {FA k Γ A σ s q'} Q')
                      (snd (cv₁ (q' , Q'))) (coeᶠ (P₁ q') Q')
                      (cvLc q' Q') (c-ix (suc k) (suc m) (X.CE σ s q') Q')

  -- At the base points: the domain paths of the base's two Π's.
  XP : ΠTh (suc k) (suc m) (FA k Γ B σ s d₀) ≡ᶠ ΠTh (suc k) (suc m) (FA k Γ A σ s d₀')
  XP = ΠTh-≡ (suc k) (suc m) (λ τ → symᶠ (CoeOf.cp (hxs τ)))

  YP : (Q₀ : ΠTh (suc k) (suc m) (FA k Γ B σ s d₀))
     → ΠTh (suc k) (suc m) (TG k Γ B b σ s d₀ r₀ Q₀) ≡ᶠ ΠTh (suc k) (suc m) (TG k Γ A a σ s d₀' r₀' (coeᶠ XP Q₀))
  YP Q₀ = ΠTh-≡ (suc k) (suc m)
            (λ τ → E k Γ B b σ s Q₀ τ
                   ∙ᶠ Id≡ (c-inv (hxs τ)) (c-ix (suc k) (suc m) (λ τ' → symᶠ (CoeOf.cp (hxs τ'))) Q₀ τ)
                   ∙ᶠ symᶠ (E k Γ A a σ s (coeᶠ XP Q₀) τ))

  -- The parts that read a conversion ε into IdV B b [χc e] (IdVc).
  module WithE (ε : Cv (suc k) (ext (suc k) Γ A) PA (rx (suc k) U PB)) where

    module CE = CvP k {Γ = ext (suc k) Γ A} {PA} {rx (suc k) U PB} ε
    module XU = RxP k {Δ = ext (suc k) Γ A} {ext (suc k) Γ B} U PB

    cvS₀ : (q' : DSk k Γ₀ A₀ σ s₀) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q')
         → DSk k (ext k Γ₀ A₀) (rx k (χc k {Γ = Γ₀} {A₀} {B₀} e₀) (P k Γ₀ B₀ b₀)) σ (pairCS k Γ₀ A₀ σ s₀ q')
    cvS₀ q' r' = cvS k {Γ = ext k Γ₀ A₀} {P k Γ₀ A₀ a₀} {rx k (χc k {Γ = Γ₀} {A₀} {B₀} e₀) (P k Γ₀ B₀ b₀)} (fstᵉ ε) σ
                   (pairCS k Γ₀ A₀ σ s₀ q') r'

    cvS₁ : (sq : CS (suc k) (ext (suc k) Γ A) σ) → DSk (suc k) (ext (suc k) Γ A) PA σ sq
         → DSk (suc k) (ext (suc k) Γ A) (rx (suc k) U PB) σ sq
    cvS₁ sq x = cvS (suc k) {Γ = ext (suc k) Γ A} {PA} {rx (suc k) U PB} ε σ sq x

    -- The lower part of Ψc, as XU reads it.
    ψ₀ : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
         (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
       → DSk k (ext k Γ₀ B₀) (P k Γ₀ B₀ b₀) σ (pairCS k Γ₀ B₀ σ s₀ (cv₀ q'))
    ψ₀ q' Q' r' = XU.R.φ₁ σ (s , (q' , Q')) (cvS₀ q' r')

    -- Ψc's top labels are coercions.
    chainU : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
             (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
             (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q')) (τ : Thᵉ (suc k) (suc m))
           → CoeOf (ix {suc k} {suc m} {TG k Γ B b σ s (cv₀ q') (ψ₀ q' Q' r') (snd (cv₁ (q' , Q')))}
                       (snd (φ (suc k) U PB σ (s , (q' , Q')) (cvS₁ (s , (q' , Q')) (r' , R')))) τ)
                   (ix {suc k} {suc m} {TG k Γ A a σ s q' r' Q'} R' τ)
    chainU q' Q' r' R' τ =
      c-eq (ix-tab {suc k} {suc m} {XU.R.GΓ σ (XU.M.mS σ sq) (ψ₀ q' Q' r')}
                   (λ τ' → XU.R.φL σ sq r₁ τ' (ix {suc k} {suc m} {XU.R.QF σ sq r₁} R₁ τ')) τ)
           (c-∘ (XU.R.φL-c σ sq r₁ τ (ix {suc k} {suc m} {XU.R.QF σ sq r₁} R₁ τ))
                (c-eq (ix-tab {suc k} {suc m} {CE.CS.FB' σ sq r₁}
                              (λ τ' → CE.CS.cvL σ sq r' τ' (ix {suc k} {suc m} {CE.CS.FA' σ sq r'} R' τ')) τ)
                      (CE.CS.cvL-c σ sq r' τ (ix {suc k} {suc m} {CE.CS.FA' σ sq r'} R' τ))))
      where
        sq : CS (suc k) (ext (suc k) Γ A) σ
        sq = s , (q' , Q')
        r₁ : DSk k (ext k Γ₀ A₀) (rx k (χc k {Γ = Γ₀} {A₀} {B₀} e₀) (P k Γ₀ B₀ b₀)) σ (pairCS k Γ₀ A₀ σ s₀ q')
        r₁ = cvS₀ q' r'
        R₁ : ΠTh (suc k) (suc m) (XU.R.QF σ sq r₁)
        R₁ = snd (cvS₁ sq (r' , R'))

    P₂ : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
         (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
       → ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q')
         ≡ᶠ ΠTh (suc k) (suc m) (TG k Γ B b σ s (cv₀ q') (ψ₀ q' Q' r') (snd (cv₁ (q' , Q'))))
    P₂ q' Q' r' = ΠTh-≡ (suc k) (suc m)
                    (λ τ → CE.CE σ (s , (q' , Q')) r' τ
                           ∙ᶠ XU.RE σ (s , (q' , Q')) (cvS₀ q' r') τ)

    pR : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
         (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
         (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q'))
       → snd (φ (suc k) U PB σ (s , (q' , Q')) (cvS₁ (s , (q' , Q')) (r' , R'))) ≡ᶠ coeᶠ (P₂ q' Q' r') R'
    pR q' Q' r' R' =
      tup-same (suc k) (suc m) {TG k Γ B b σ s (cv₀ q') (ψ₀ q' Q' r') (snd (cv₁ (q' , Q')))}
               (ix {suc k} {suc m} {TG k Γ A a σ s q' r' Q'} R') _ _ (chainU q' Q' r' R')
               (c-ix (suc k) (suc m) (λ τ → CE.CE σ (s , (q' , Q')) r' τ
                                            ∙ᶠ XU.RE σ (s , (q' , Q')) (cvS₀ q' r') τ) R')

    -- The reflexive top labels on both sides are coercions of refl.
    wB : (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {TG k Γ B b σ s d₀ r₀ (tab (xs k Γ B b σ s))} (snd (reflD (suc k) Γ B b σ s)) τ)
               (refl {x = xs k Γ B b σ s τ})
    wB τ =
      c-eq (ix-tab {suc k} {suc m} {TG k Γ B b σ s d₀ r₀ (tab (xs k Γ B b σ s))}
                   (λ w → coeᶠ (symᶠ (E k Γ B b σ s (tab (xs k Γ B b σ s)) w))
                               (ix {suc k} {suc m} {λ u → xs k Γ B b σ s u ≡ ix {suc k} {suc m} {FA k Γ B σ s d₀} (tab (xs k Γ B b σ s)) u}
                                   (reflΠ (xs k Γ B b σ s)) w)) τ)
           (c-∘ (c-co (symᶠ (E k Γ B b σ s (tab (xs k Γ B b σ s)) τ)) _)
                (c-eq (reflΠ-ix (xs k Γ B b σ s) τ) (c-co _ refl)))

    wA : (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {TG k Γ A a σ s d₀' r₀' (tab (xs k Γ A a σ s))} (snd (reflD (suc k) Γ A a σ s)) τ)
               (refl {x = xs k Γ A a σ s τ})
    wA τ =
      c-eq (ix-tab {suc k} {suc m} {TG k Γ A a σ s d₀' r₀' (tab (xs k Γ A a σ s))}
                   (λ w → coeᶠ (symᶠ (E k Γ A a σ s (tab (xs k Γ A a σ s)) w))
                               (ix {suc k} {suc m} {λ u → xs k Γ A a σ s u ≡ ix {suc k} {suc m} {FA k Γ A σ s d₀'} (tab (xs k Γ A a σ s)) u}
                                   (reflΠ (xs k Γ A a σ s)) w)) τ)
           (c-∘ (c-co (symᶠ (E k Γ A a σ s (tab (xs k Γ A a σ s)) τ)) _)
                (c-eq (reflΠ-ix (xs k Γ A a σ s) τ) (c-co _ refl)))

------------------------------------------------------------------------
-- IdVc, the Reedy J along a conversion, and the reflexive diagram.

mutual
  Ψc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (a : DSec k Γ A) (b : DSec k Γ B)
       (hb : TeqH k {Γ = Γ} {A} {B} e a b) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (q : DSk k Γ A σ s)
     → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q)
     → DSk k (ext k Γ B) (P k Γ B b) σ (pairCS k Γ B σ s (cvS k {Γ = Γ} {A} {B} e σ s q))
  Ψc k {Γ = Γ} {A} {B} e a b hb σ s q r =
    coeᶠ (apᶠ (DSk k (ext k Γ B) (P k Γ B b) σ) (symᶠ (χcD k {Γ = Γ} {A} {B} e σ s q)))
         (φ k (χc k {Γ = Γ} {A} {B} e) (P k Γ B b) σ (pairCS k Γ A σ s q)
            (cvS k {Γ = ext k Γ A} {P k Γ A a} {rx k (χc k {Γ = Γ} {A} {B} e) (P k Γ B b)} (IdVc k e a b hb) σ
                 (pairCS k Γ A σ s q) r))

  IdVc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (a : DSec k Γ A) (b : DSec k Γ B)
         (hb : TeqH k {Γ = Γ} {A} {B} e a b)
       → Cv k (ext k Γ A) (P k Γ A a) (rx k (χc k {Γ = Γ} {A} {B} e) (P k Γ B b))
  IdVc zero    e a b hb = ttᵉ
  IdVc (suc k) {Γ = Γ} {A} {B} e a b hb =
    IdVc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ a) (fstᵉ b) (fstᵉ hb) ,ᵉ LABc k e a b hb

  LABc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B)
         (a : DSec (suc k) Γ A) (b : DSec (suc k) Γ B) (hb : TeqH (suc k) {Γ = Γ} {A} {B} e a b)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (x : CLΣ k Γ A σ s)
         (r : DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ s)
       → Plab k Γ A a σ s x r
         ≡ᶠ Plab k Γ B b σ (cmS k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) σ s) (χcL k e σ s x)
                 (φ k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (P k (fstᵉ Γ) (fstᵉ B) (fstᵉ b)) σ s
                    (cvS k {Γ = ext k (fstᵉ Γ) (fstᵉ A)} {P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)}
                         {rx k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (P k (fstᵉ Γ) (fstᵉ B) (fstᵉ b))}
                         (IdVc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ a) (fstᵉ b) (fstᵉ hb)) σ s r))
  LABc zero    e a b hb σ s x r = LABcb zero e a b hb σ tt tt (fst x) (snd x) r
  LABc (suc zero) {Γ = Γ} {A} {B} e a b hb σ s x r =
    let ε = IdVc (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀
        w = cvS (suc zero) {Γ = ext (suc zero) Γ₀ A₀} {P (suc zero) Γ₀ A₀ a₀} {rx (suc zero) χ PB} ε σ s r in
    PF1s-rel {Γ₁ = Γ} {Γ₂ = Γ} {A₁ = A} {A₂ = B} {a₁ = a} {a₂ = b} {σ = σ} {s₁ = fst s} {s₂ = fst s} {q₁ = snd s}
             {q₂ = cvS (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀ σ (fst s) (snd s)} {γ₁ = fst x} {γ₂ = fst x} {y₁ = snd x}
             {y₂ = coeᶠ (sndᵉ e σ (fst s) (fst x) (snd s)) (snd x)} {r₁ = r} {r₂ = φ (suc zero) χ PB σ s w}
             (HAc (suc zero) {Γ = Γ} {A} {B} e σ (fst s) (fst x))
             (dco-cvS (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀ σ (fst s) (snd s))
             (dco-∘ (suc zero) (φ (suc zero) χ PB σ s w) w r (dco-φ (suc zero) χ PB σ s w)
                    (dco-cvS (suc zero) {Γ = ext (suc zero) Γ₀ A₀} {P (suc zero) Γ₀ A₀ a₀} {rx (suc zero) χ PB} ε σ s r))
             (dco-eq (suc zero) (dsk (suc zero) Γ₀ A₀ a₀ σ (fst s))
                     (symᶠ (coeT-dsk (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀ a₀ σ (fst s) ∙ᶠ teq-dsk (suc zero) hb₀ σ (fst s)))
                     (dco-cvS (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀ σ (fst s) (dsk (suc zero) Γ₀ A₀ a₀ σ (fst s))))
             (hlabc (suc zero) e a b hb σ (fst s) (fst x))
             (c-co (sndᵉ e σ (fst s) (fst x) (snd s)) (snd x))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      a₀ = fstᵉ a
      b₀ = fstᵉ b
      e₀ = fstᵉ e
      hb₀ = fstᵉ hb
      χ = χc (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀
      PB = P (suc zero) Γ₀ B₀ b₀
  LABc (suc (suc zero)) {Γ = Γ} {A} {B} e a b hb σ s x r =
    let ε = IdVc (suc (suc zero)) {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀
        w = cvS (suc (suc zero)) {Γ = ext (suc (suc zero)) Γ₀ A₀} {P (suc (suc zero)) Γ₀ A₀ a₀} {rx (suc (suc zero)) χ PB} ε σ s r in
    PF2s-rel {Γ₁ = Γ} {Γ₂ = Γ} {A₁ = A} {A₂ = B} {a₁ = a} {a₂ = b} {σ = σ} {s₁ = fst s} {s₂ = fst s} {q₁ = snd s}
             {q₂ = cvS (suc (suc zero)) {Γ = Γ₀} {A₀} {B₀} e₀ σ (fst s) (snd s)} {γ₁ = fst x} {γ₂ = fst x} {y₁ = snd x}
             {y₂ = coeᶠ (sndᵉ e σ (fst s) (fst x) (snd s)) (snd x)} {r₁ = r} {r₂ = φ (suc (suc zero)) χ PB σ s w}
             (HAc (suc (suc zero)) {Γ = Γ} {A} {B} e σ (fst s) (fst x))
             (λ υ → HAc (suc zero) {Γ = Γ₀} {A₀} {B₀} e₀ (σ ⊙ᵉ υ) (res (suc zero) (fstᵉ Γ₀) σ υ (LvlR.dec (sndᵉ Γ₀) σ (fst s)))
                        (LvlR.lab (sndᵉ Γ₀) σ (fst s) υ))
             (dco-cvS (suc (suc zero)) {Γ = Γ₀} {A₀} {B₀} e₀ σ (fst s) (snd s))
             (dco-∘ (suc (suc zero)) (φ (suc (suc zero)) χ PB σ s w) w r (dco-φ (suc (suc zero)) χ PB σ s w)
                    (dco-cvS (suc (suc zero)) {Γ = ext (suc (suc zero)) Γ₀ A₀} {P (suc (suc zero)) Γ₀ A₀ a₀} {rx (suc (suc zero)) χ PB} ε σ s r))
             (dco-eq (suc (suc zero)) (dsk (suc (suc zero)) Γ₀ A₀ a₀ σ (fst s))
                     (symᶠ (coeT-dsk (suc (suc zero)) {Γ = Γ₀} {A₀} {B₀} e₀ a₀ σ (fst s) ∙ᶠ teq-dsk (suc (suc zero)) hb₀ σ (fst s)))
                     (dco-cvS (suc (suc zero)) {Γ = Γ₀} {A₀} {B₀} e₀ σ (fst s) (dsk (suc (suc zero)) Γ₀ A₀ a₀ σ (fst s))))
             (hlabc (suc (suc zero)) e a b hb σ (fst s) (fst x))
             (c-co (sndᵉ e σ (fst s) (fst x) (snd s)) (snd x))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      a₀ = fstᵉ a
      b₀ = fstᵉ b
      e₀ = fstᵉ e
      hb₀ = fstᵉ hb
      χ = χc (suc (suc zero)) {Γ = Γ₀} {A₀} {B₀} e₀
      PB = P (suc (suc zero)) Γ₀ B₀ b₀
  LABc (suc (suc (suc k))) {Γ = Γ} {A} {B} e a b hb σ s x r =
    LABcb (suc (suc (suc k))) {Γ = Γ} {A} {B} e a b hb σ (fst s) (snd s) (fst x) (snd x) r

  LABcb : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B)
          (a : DSec (suc k) Γ A) (b : DSec (suc k) Γ B) (hb : TeqH (suc k) {Γ = Γ} {A} {B} e a b)
          (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
          (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
          (r : DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q))
        → PF k Γ A a σ s q γ y r
          ≡ᶠ PF k Γ B b σ s (cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) σ s q) γ (coeᶠ (sndᵉ e σ s γ q) y)
                (Ψc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ a) (fstᵉ b) (fstᵉ hb) σ s q r)
  LABcb k {Γ = Γ} {A} {B} e a b hb σ s q γ y r =
    cl-same (cl-refl _)
            (cl-app (sndᵉ e σ s γ q) {F = λ _ → Set} {G = λ _ → Set} (λ _ → reflᶠ)
                    (cl-inv (JDcv k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀ σ s Cm Cm' hC {c = bB} {c' = bA} hb' q r)) y reflᶠ)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      a₀ = fstᵉ a
      b₀ = fstᵉ b
      e₀ = fstᵉ e
      hb₀ = fstᵉ hb
      Cm : (q' : DSk k Γ₀ B₀ σ s) → DSk k (ext k Γ₀ B₀) (P k Γ₀ B₀ b₀) σ (pairCS k Γ₀ B₀ σ s q') → Set₁
      Cm q' r' = sndᵉ B σ s γ q' → Set
      Cm' : (q' : DSk k Γ₀ A₀ σ s) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s q') → Set₁
      Cm' q' r' = sndᵉ A σ s γ q' → Set
      hC : (q' : DSk k Γ₀ A₀ σ s) (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s q'))
         → Cm' q' r' ≡ᶠ Cm (cvS k {Γ = Γ₀} {A₀} {B₀} e₀ σ s q') (Ψc k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀ σ s q' r')
      hC q' r' = apᶠ (λ T → T → Set) (sndᵉ e σ s γ q')
      bB : sndᵉ B σ s γ (dsk k Γ₀ B₀ b₀ σ s) → Set
      bB y' = sndᵉ b σ s γ ≡ y'
      bA : sndᵉ A σ s γ (dsk k Γ₀ A₀ a₀ σ s) → Set
      bA y' = sndᵉ a σ s γ ≡ y'
      Pa : sndᵉ B σ s γ (dsk k Γ₀ B₀ b₀ σ s) ≡ᶠ sndᵉ A σ s γ (dsk k Γ₀ A₀ a₀ σ s)
      Pa = symᶠ (sndᵉ e σ s γ (dsk k Γ₀ A₀ a₀ σ s)
                 ∙ᶠ apᶠ (sndᵉ B σ s γ) (coeT-dsk k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ σ s ∙ᶠ teq-dsk k hb₀ σ s))
      hb' : CoeL bA bB
      hb' = cl-λ Pa bB bA (λ y' → ckL reflᶠ (symᶠ (Id≡ (c-inv (hlabc k e a b hb σ s γ)) (c-co Pa y'))))

  JDcv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (a : DSec k Γ A) (b : DSec k Γ B)
         (hb : TeqH k {Γ = Γ} {A} {B} e a b) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) {lv : Level}
         (C : (q : DSk k Γ B σ s) → DSk k (ext k Γ B) (P k Γ B b) σ (pairCS k Γ B σ s q) → Set lv)
         (C' : (q : DSk k Γ A σ s) → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q) → Set lv)
       → ((q : DSk k Γ A σ s) (r : DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q))
          → C' q r ≡ᶠ C (cvS k {Γ = Γ} {A} {B} e σ s q) (Ψc k e a b hb σ s q r))
       → {c : C (dsk k Γ B b σ s) (reflD k Γ B b σ s)} {c' : C' (dsk k Γ A a σ s) (reflD k Γ A a σ s)}
       → CoeL c' c
       → (q : DSk k Γ A σ s) (r : DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q))
       → CoeL (JD k Γ A a σ s C' c' q r) (JD k Γ B b σ s C c (cvS k {Γ = Γ} {A} {B} e σ s q) (Ψc k e a b hb σ s q r))
  JDcv zero    e a b hb σ s C C' hC hc q r = hc
  JDcv (suc k) {d} {Γ} {A} {B} e a b hb {m} σ s {lv} C C' hC {c} {c'} hc (q , Q) (r , R) =
    cl-inv (cl-app (W.P₂ q Q r) {F = λ R' → C' (q , Q) (r , R')}
                   {G = λ R₂ → C (cv₀ q , snd (cv₁ (q , Q))) (W.ψ₀ q Q r , R₂)}
                   (hcod q Q r) step₁ R (symᶠ (W.pR q Q r R)))
    where
      open AuxC k {Γ = Γ} {A} {B} e a b hb {m} σ s
      module W = WithE (IdVc (suc k) e a b hb)

      M' : (q' : DSk k Γ₀ A₀ σ s₀) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q') → Set lv
      M' q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q')) (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q'))
               → C' (q' , Q') (r' , R')
      M : (q' : DSk k Γ₀ B₀ σ s₀) → DSk k (ext k Γ₀ B₀) (P k Γ₀ B₀ b₀) σ (pairCS k Γ₀ B₀ σ s₀ q') → Set lv
      M q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Γ B σ s q')) (R' : ΠTh (suc k) (suc m) (TG k Γ B b σ s q' r' Q'))
              → C (q' , Q') (r' , R')

      L' : M' d₀' r₀'
      L' Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Γ A σ s d₀'} (xs k Γ A a σ s) (TG k Γ A a σ s d₀' r₀') (E k Γ A a σ s)
                         (λ Q'' R'' → C' (d₀' , Q'') (r₀' , R'')) c' Q' R'
      L : M d₀ r₀
      L Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Γ B σ s d₀} (xs k Γ B b σ s) (TG k Γ B b σ s d₀ r₀) (E k Γ B b σ s)
                        (λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')) c Q' R'

      hcod : (q' : DSk k Γ₀ A₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
             (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
             (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q'))
           → C' (q' , Q') (r' , R')
             ≡ᶠ C (cv₀ q' , snd (cv₁ (q' , Q'))) (W.ψ₀ q' Q' r' , coeᶠ (W.P₂ q' Q' r') R')
      hcod q' Q' r' R' =
        hC (q' , Q') (r' , R')
        ∙ᶠ apᶠ (λ Z → C (cv₀ q' , snd (cv₁ (q' , Q'))) (W.ψ₀ q' Q' r' , Z)) (W.pR q' Q' r' R')

      hQ : (q' : DSk k Γ₀ A₀ σ s₀) (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
           (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q'))
         → ((R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q')) → C' (q' , Q') (r' , R'))
           ≡ᶠ ((R₂ : ΠTh (suc k) (suc m) (TG k Γ B b σ s (cv₀ q') (W.ψ₀ q' Q' r') (coeᶠ (P₁ q') Q')))
               → C (cv₀ q' , coeᶠ (P₁ q') Q') (W.ψ₀ q' Q' r' , R₂))
      hQ q' r' Q' =
        ΠcongL (W.P₂ q' Q' r') (hcod q' Q' r')
        ∙ᶠ apᶠ (λ Z → (R₂ : ΠTh (suc k) (suc m) (TG k Γ B b σ s (cv₀ q') (W.ψ₀ q' Q' r') Z))
                      → C (cv₀ q' , Z) (W.ψ₀ q' Q' r' , R₂))
               (tq q' Q')

      hM : (q' : DSk k Γ₀ A₀ σ s₀) (r' : DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q'))
         → M' q' r' ≡ᶠ M (cv₀ q') (Ψc k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀ σ s₀ q' r')
      hM q' r' = ΠcongL (P₁ q') (hQ q' r')

      -- The base's motive, at related tuples.
      hJC : (Y' : ΠTh (suc k) (suc m) (FA k Γ A σ s d₀')) (Q' : ΠTh (suc k) (suc m) (TG k Γ A a σ s d₀' r₀' Y'))
            (Y : ΠTh (suc k) (suc m) (FA k Γ B σ s d₀)) (Q₀ : ΠTh (suc k) (suc m) (TG k Γ B b σ s d₀ r₀ Y))
          → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ B σ s d₀} Y τ) (ix {suc k} {suc m} {FA k Γ A σ s d₀'} Y' τ))
          → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {TG k Γ B b σ s d₀ r₀ Y} Q₀ τ)
                                                (ix {suc k} {suc m} {TG k Γ A a σ s d₀' r₀' Y'} Q' τ))
          → C' (d₀' , Y') (r₀' , Q') ≡ᶠ C (d₀ , Y) (r₀ , Q₀)
      hJC Y' Q' Y Q₀ h₁ h₂ =
        hC (d₀' , Y') (r₀' , Q')
        ∙ᶠ Capp {D = λ z → DSk (suc k) (ext (suc k) Γ B) PB σ (pairCS (suc k) Γ B σ s z)} C pq
                (c-pairD {S = DSk (suc k) Γ B σ s}
                         {D₁ = λ z → DSk k (ext k Γ₀ B₀) (P k Γ₀ B₀ b₀) σ (pairCS k Γ₀ B₀ σ s₀ (fst z))}
                         {D₂ = λ z r' → ΠTh (suc k) (suc m) (TG k Γ B b σ s (fst z) r' (snd z))}
                         pq (ψreflc k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀ σ s₀)
                         (c-tup (suc k) (suc m) _ Q₀ (λ τ → c-∘ (h₂ τ) (c-inv (W.chainU d₀' Y' r₀' Q' τ)))))
        where
          pq : _≡ᶠ_ {A = DSk (suc k) Γ B σ s} (cv₀ d₀' , snd (cv₁ (d₀' , Y'))) (d₀ , Y)
          pq = pair≡ {V = λ z → ΠTh (suc k) (suc m) (FA k Γ B σ s z)} first₀
                     (c-tup (suc k) (suc m) _ Y (λ τ → c-∘ (h₁ τ) (c-inv (cvLc d₀' Y' τ))))

      hL : CoeL L' L
      hL = cl-λ XP L L'
             (λ Q₀ → cl-λ (YP Q₀) (L Q₀) (L' (coeᶠ XP Q₀))
                (λ R₀ → JΠᶠ-rel (suc k) (suc m) hxs (TG k Γ A a σ s d₀' r₀') (TG k Γ B b σ s d₀ r₀)
                                (E k Γ A a σ s) (E k Γ B b σ s)
                                {C' = λ Q'' R'' → C' (d₀' , Q'') (r₀' , R'')} {C = λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')}
                                hJC hc (coeᶠ XP Q₀) (coeᶠ (YP Q₀) R₀) Q₀ R₀
                                (λ τ → c-inv (c-ix (suc k) (suc m) (λ τ' → symᶠ (CoeOf.cp (hxs τ'))) Q₀ τ))
                                (λ τ → c-inv (c-ix (suc k) (suc m)
                                                    (λ τ' → E k Γ B b σ s Q₀ τ'
                                                            ∙ᶠ Id≡ (c-inv (hxs τ')) (c-ix (suc k) (suc m) (λ τ'' → symᶠ (CoeOf.cp (hxs τ''))) Q₀ τ')
                                                            ∙ᶠ symᶠ (E k Γ A a σ s (coeᶠ XP Q₀) τ'))
                                                    R₀ τ))))

      ih : CoeL (JD k Γ₀ A₀ a₀ σ s₀ M' L' q r) (JD k Γ₀ B₀ b₀ σ s₀ M L (cv₀ q) (W.ψ₀ q Q r))
      ih = JDcv k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀ σ s₀ M M' hM hL q r

      step₁ : CoeL (JD k Γ₀ B₀ b₀ σ s₀ M L (cv₀ q) (W.ψ₀ q Q r) (snd (cv₁ (q , Q))))
                   (JD k Γ₀ A₀ a₀ σ s₀ M' L' q r Q)
      step₁ = cl-app (P₁ q) (hQ q r) (cl-inv ih) Q (symᶠ (tq q Q))

  ψreflc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (a : DSec k Γ A) (b : DSec k Γ B)
           (hb : TeqH k {Γ = Γ} {A} {B} e a b) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
         → CoeOf (reflD k Γ B b σ s) (Ψc k e a b hb σ s (dsk k Γ A a σ s) (reflD k Γ A a σ s))
  ψreflc zero    e a b hb σ s = cmk reflᶠ reflᶠ
  ψreflc (suc k) {d} {Γ} {A} {B} e a b hb {m} σ s =
    c-pairD {S = DSk (suc k) Γ B σ s}
            {D₁ = λ z → DSk k (ext k Γ₀ B₀) (P k Γ₀ B₀ b₀) σ (pairCS k Γ₀ B₀ σ s₀ (fst z))}
            {D₂ = λ z r' → ΠTh (suc k) (suc m) (TG k Γ B b σ s (fst z) r' (snd z))}
            (coeT-dsk (suc k) {Γ = Γ} {A} {B} e a σ s ∙ᶠ teq-dsk (suc k) hb σ s)
            (ψreflc k {Γ = Γ₀} {A₀} {B₀} e₀ a₀ b₀ hb₀ σ s₀)
            (c-tup (suc k) (suc m) _ (snd (reflD (suc k) Γ B b σ s))
                   (λ τ → c-∘ (W.wB τ) (c-∘ (c-rfl (hxs τ))
                                            (c-inv (c-∘ (W.chainU d₀' (tab (xs k Γ A a σ s)) r₀' (snd (reflD (suc k) Γ A a σ s)) τ)
                                                        (W.wA τ))))))
    where
      open AuxC k {Γ = Γ} {A} {B} e a b hb {m} σ s
      module W = WithE (IdVc (suc k) e a b hb)

-- IdVC : IdV A a ≈ IdV B b [χc e], for coe e a ≈t b.
IdVC : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (a : DSec k Γ A) (b : DSec k Γ B)
     → TeqH k {Γ = Γ} {A} {B} e a b
     → Cv k (ext k Γ A) (P k Γ A a) (rx k (χc k {Γ = Γ} {A} {B} e) (P k Γ B b))
IdVC = IdVc

-- IdC : Id A s t ≈ Id B s′ t′, for coe e s ≈t s′ and coe e t ≈t t′.
IdCv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {s t : DSec k Γ A} {s' t' : DSec k Γ B}
     → TeqH k {Γ = Γ} {A} {B} e s s' → TeqH k {Γ = Γ} {A} {B} e t t'
     → Cv k Γ (IdT k Γ A s t) (IdT k Γ B s' t')
IdCv k {Γ = Γ} {A} {B} e {s} {t} {s'} {t'} hs ht =
  cv-trans k {Γ = Γ} {rx k St (P k Γ A s)} {rx k St (rx k X PB)} {IdT k Γ B s' t'}
    (rxCv k St {P k Γ A s} {rx k X PB} (IdVC k e s s' hs))
    (cv-trans k {Γ = Γ} {rx k St (rx k X PB)} {rx k (cm∘ k X St) PB} {IdT k Γ B s' t'}
      (cv-sym k {Γ = Γ} {rx k (cm∘ k X St) PB} {rx k St (rx k X PB)} (compT k X St PB))
      (rxEq k (smχ k {Γ = Γ} {A} {B} e ht) PB))
  where
    St = sm k Γ A t
    X = χc k {Γ = Γ} {A} {B} e
    PB = P k Γ B s'
