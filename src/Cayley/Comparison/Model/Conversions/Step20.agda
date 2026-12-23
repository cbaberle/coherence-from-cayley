{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into a based path type along a lifted substitution, the
-- conversion IdV↑, proved together with J along a substitution.
--
--   Φ, UPth        φ f moved along a path of closures, and the matching
--                  path of f ↑'s closures (as upm's mS-dec reads it, so
--                  that one level down it is upm's φ₁ judgmentally);
--   Ψ              the action on P-diagrams: cvS IdVd, then φ (f ↑);
--   IdVd           IdV (A [f]) (a [f]) ≈ IdV A a [f ↑] (labels LAB: at
--                  levels 0 and ≥ 3 by JDrx at the motive of PF; at the
--                  hybrid levels 1–2 by Conversions.Step10's
--                  PF1s-rel/PF2s-rel, the data related by dco-φ, dco-cvS and
--                  tx-dsk, A's labels by HAr); IdV↑ is its inverse;
--   JDrx           JD over A [f], a [f] at s, with a motive C′ over
--                  C ∘ (Φ, Ψ) and a base c′ over c, is a coercion of JD
--                  over A, a at f's closure, at (Φ q, Ψ q r).  By
--                  recursion on the level: the motive one level down is a
--                  Π over the top layer (ΠcongL along RxP.RE and
--                  CvP.CE ; RxP.RE), the base is JFY.JΠᶠ (JΠᶠ-rel, with
--                  ψrefl and tx-dsk at the base points), and the result
--                  is read back with cl-app twice;
--   ψrefl          Ψ takes the reflexive diagram to the reflexive one.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step20 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)
open import Cayley.Comparison.Model.JOnTuples using (happ ; reflΠ-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.SectionMaps using (apd2)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk)
open import Cayley.Comparison.Model.MapComposition using (upm ; up-S ; upL)
open import Cayley.Comparison.Model.BasedPaths using (c-sec ; FA ; xs ; P ; PF ; Plab ; TG ; reflD ; JD ; E ; module JFY)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Step19 using (module RxP ; module CvP)
open import Cayley.Comparison.Model.Conversions.Step08
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-∘ ; dco-eq ; dco-φ ; dco-cvS)
open import Cayley.Comparison.Model.Conversions.Step10 using (PF1s-rel ; PF2s-rel ; HAr)

------------------------------------------------------------------------
-- φ along a path of closures, and f ↑'s closure at a pair.

Φ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
    {sΓ : CS k Γ σ} → cmS k f σ s ≡ᶠ sΓ → DSk k Δ (rx k f A) σ s → DSk k Γ A σ sΓ
Φ k {Γ = Γ} f A σ s pth q = coeᶠ (apᶠ (DSk k Γ A σ) pth) (φ k f A σ s q)

UPth : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
       {sΓ : CS k Γ σ} (pth : cmS k f σ s ≡ᶠ sΓ) (q : DSk k Δ (rx k f A) σ s)
     → cmS k (upm k f A) σ (pairCS k Δ (rx k f A) σ s q) ≡ᶠ pairCS k Γ A σ sΓ (Φ k f A σ s pth q)
UPth k {Γ = Γ} f A σ s pth q =
  symᶠ (apd2 (DSk k Γ A σ) (pairCS k Γ A σ) pth (φ k f A σ s q) ∙ᶠ symᶠ (up-S k f A σ s q))

------------------------------------------------------------------------
-- The pieces of the successor step that do not mention IdVd.

module Aux (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
           {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) where

  Δ₀ = fstᵉ Δ
  Γ₀ = fstᵉ Γ
  f₀ = fstᵉ f
  A₀ = fstᵉ A
  a₀ = fstᵉ a
  A' = rx (suc k) f A
  a' = tx (suc k) f A a
  A'₀ = rx k f₀ A₀
  a'₀ = tx k f₀ A₀ a₀
  U = upm (suc k) f A
  PΓ = P (suc k) Γ A a
  PΔ = P (suc k) Δ A' a'
  module X = RxP k {Δ = Δ} {Γ} f A
  module Mf = LvlM (sndᵉ f)
  module LΔ = LvlR (sndᵉ Δ)
  module LΓ = LvlR (sndᵉ Γ)
  S = Mf.mS σ s
  s₀ = LΔ.dec σ s
  S₀ = LΓ.dec σ S
  Pd : cmS k f₀ σ s₀ ≡ᶠ S₀
  Pd = symᶠ (Mf.mS-dec σ s)
  d₀' = dsk k Δ₀ A'₀ a'₀ σ s₀
  r₀' = reflD k Δ₀ A'₀ a'₀ σ s₀
  d₀ = dsk k Γ₀ A₀ a₀ σ S₀
  r₀ = reflD k Γ₀ A₀ a₀ σ S₀

  -- The base tuples are coercions of each other.
  hxs : (τ : Thᵉ (suc k) (suc m)) → CoeOf (xs k Γ A a σ S τ) (xs k Δ A' a' σ s τ)
  hxs τ = c-∘ (c-co _ _) (c-∘ csec (c-inv (c-∘ (c-co _ _) (c-co _ _))))
    where
      csec : CoeOf (sndᵉ a (σ ⊙ᵉ τ) (res k Γ₀ σ τ S₀) (LΓ.lab σ S τ))
                   (sndᵉ a (σ ⊙ᵉ τ) (cmS k f₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ s₀)) (Mf.mL (σ ⊙ᵉ τ) (res k Δ₀ σ τ s₀) (LΔ.lab σ s τ)))
      csec = c-sec {S = λ i → CS k Γ₀ i} {T = λ i c → LΓ.CL i c} (λ i c y → sndᵉ A i c y (dsk k Γ₀ A₀ a₀ i c))
                   (sndᵉ a) reflᵉ (X.R.pp σ s τ) (Mf.mL-lab σ s τ (X.R.pp σ s τ))

  -- φ₁ takes the base point to the base point.
  first₀ : X.R.φ₁ σ s d₀' ≡ᶠ d₀
  first₀ = apᶠ (coeᶠ (apᶠ (DSk k Γ₀ A₀ σ) Pd)) (tx-dsk k f₀ A₀ a₀ σ s₀) ∙ᶠ apdCoe (DSk k Γ₀ A₀ σ) (dsk k Γ₀ A₀ a₀ σ) Pd

  -- φ's top labels are coercions.
  φLc : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q')) (τ : Thᵉ (suc k) (suc m))
      → CoeOf (ix {suc k} {suc m} {FA k Γ A σ S (X.R.φ₁ σ s q')} (snd (φ (suc k) f A σ s (q' , Q'))) τ)
              (ix {suc k} {suc m} {FA k Δ A' σ s q'} Q' τ)
  φLc q' Q' τ =
    c-eq (ix-tab {suc k} {suc m} {X.R.GΓ σ S (X.R.φ₁ σ s q')}
                 (λ τ' → X.R.φL σ s q' τ' (ix {suc k} {suc m} {X.R.QF σ s q'} Q' τ')) τ)
         (X.R.φL-c σ s q' τ (ix {suc k} {suc m} {X.R.QF σ s q'} Q' τ))

  P₁ : (q' : DSk k Δ₀ A'₀ σ s₀) → ΠTh (suc k) (suc m) (FA k Δ A' σ s q') ≡ᶠ ΠTh (suc k) (suc m) (FA k Γ A σ S (X.R.φ₁ σ s q'))
  P₁ q' = ΠTh-≡ (suc k) (suc m) (X.RE σ s q')

  tq : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
     → snd (φ (suc k) f A σ s (q' , Q')) ≡ᶠ coeᶠ (P₁ q') Q'
  tq q' Q' = tup-same (suc k) (suc m) {FA k Γ A σ S (X.R.φ₁ σ s q')} (ix {suc k} {suc m} {FA k Δ A' σ s q'} Q')
                      (snd (φ (suc k) f A σ s (q' , Q'))) (coeᶠ (P₁ q') Q')
                      (φLc q' Q') (c-ix (suc k) (suc m) (X.RE σ s q') Q')

  -- At the base points: the domain paths of the base's two Π's.
  XP : ΠTh (suc k) (suc m) (FA k Γ A σ S d₀) ≡ᶠ ΠTh (suc k) (suc m) (FA k Δ A' σ s d₀')
  XP = ΠTh-≡ (suc k) (suc m) (λ τ → symᶠ (CoeOf.cp (hxs τ)))

  YP : (Q₀ : ΠTh (suc k) (suc m) (FA k Γ A σ S d₀))
     → ΠTh (suc k) (suc m) (TG k Γ A a σ S d₀ r₀ Q₀) ≡ᶠ ΠTh (suc k) (suc m) (TG k Δ A' a' σ s d₀' r₀' (coeᶠ XP Q₀))
  YP Q₀ = ΠTh-≡ (suc k) (suc m)
            (λ τ → E k Γ A a σ S Q₀ τ
                   ∙ᶠ Id≡ (c-inv (hxs τ)) (c-ix (suc k) (suc m) (λ τ' → symᶠ (CoeOf.cp (hxs τ'))) Q₀ τ)
                   ∙ᶠ symᶠ (E k Δ A' a' σ s (coeᶠ XP Q₀) τ))

  -- The parts that read a conversion e into IdV A a [f ↑] (IdVd).
  module WithE (e : Cv (suc k) (ext (suc k) Δ A') PΔ (rx (suc k) U PΓ)) where

    module CE = CvP k {Γ = ext (suc k) Δ A'} {PΔ} {rx (suc k) U PΓ} e
    module XU = RxP k {Δ = ext (suc k) Δ A'} {ext (suc k) Γ A} U PΓ

    -- e's actions, with the implicits given.
    cvS₀ : (q' : DSk k Δ₀ A'₀ σ s₀) → DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q')
         → DSk k (ext k Δ₀ A'₀) (rx k (upm k f₀ A₀) (P k Γ₀ A₀ a₀)) σ (pairCS k Δ₀ A'₀ σ s₀ q')
    cvS₀ q' r' = cvS k {Γ = ext k Δ₀ A'₀} {P k Δ₀ A'₀ a'₀} {rx k (upm k f₀ A₀) (P k Γ₀ A₀ a₀)} (fstᵉ e) σ (pairCS k Δ₀ A'₀ σ s₀ q') r'

    cvS₁ : (sq : CS (suc k) (ext (suc k) Δ A') σ) → DSk (suc k) (ext (suc k) Δ A') PΔ σ sq
         → DSk (suc k) (ext (suc k) Δ A') (rx (suc k) U PΓ) σ sq
    cvS₁ sq x = cvS (suc k) {Γ = ext (suc k) Δ A'} {PΔ} {rx (suc k) U PΓ} e σ sq x

    -- The lower part of Ψ, as XU reads it.
    ψ₀ : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
         (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
       → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ (X.R.φ₁ σ s q'))
    ψ₀ q' Q' r' = XU.R.φ₁ σ (s , (q' , Q')) (cvS₀ q' r')

    -- Ψ's top labels are coercions.
    chainU : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
             (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
             (R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q')) (τ : Thᵉ (suc k) (suc m))
           → CoeOf (ix {suc k} {suc m} {TG k Γ A a σ S (X.R.φ₁ σ s q') (ψ₀ q' Q' r') (snd (φ (suc k) f A σ s (q' , Q')))}
                       (snd (φ (suc k) U PΓ σ (s , (q' , Q')) (cvS₁ (s , (q' , Q')) (r' , R')))) τ)
                   (ix {suc k} {suc m} {TG k Δ A' a' σ s q' r' Q'} R' τ)
    chainU q' Q' r' R' τ =
      c-eq (ix-tab {suc k} {suc m} {XU.R.GΓ σ (XU.M.mS σ sq) (ψ₀ q' Q' r')}
                   (λ τ' → XU.R.φL σ sq r₁ τ' (ix {suc k} {suc m} {XU.R.QF σ sq r₁} R₁ τ')) τ)
           (c-∘ (XU.R.φL-c σ sq r₁ τ (ix {suc k} {suc m} {XU.R.QF σ sq r₁} R₁ τ))
                (c-eq (ix-tab {suc k} {suc m} {CE.CS.FB' σ sq r₁}
                              (λ τ' → CE.CS.cvL σ sq r' τ' (ix {suc k} {suc m} {CE.CS.FA' σ sq r'} R' τ')) τ)
                      (CE.CS.cvL-c σ sq r' τ (ix {suc k} {suc m} {CE.CS.FA' σ sq r'} R' τ))))
      where
        sq : CS (suc k) (ext (suc k) Δ A') σ
        sq = s , (q' , Q')
        r₁ : DSk k (ext k Δ₀ A'₀) (rx k (upm k f₀ A₀) (P k Γ₀ A₀ a₀)) σ (pairCS k Δ₀ A'₀ σ s₀ q')
        r₁ = cvS₀ q' r'
        R₁ : ΠTh (suc k) (suc m) (XU.R.QF σ sq r₁)
        R₁ = snd (cvS₁ sq (r' , R'))

    P₂ : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
         (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
       → ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q')
         ≡ᶠ ΠTh (suc k) (suc m) (TG k Γ A a σ S (X.R.φ₁ σ s q') (ψ₀ q' Q' r') (snd (φ (suc k) f A σ s (q' , Q'))))
    P₂ q' Q' r' = ΠTh-≡ (suc k) (suc m)
                    (λ τ → CE.CE σ (s , (q' , Q')) r' τ
                           ∙ᶠ XU.RE σ (s , (q' , Q')) (cvS₀ q' r') τ)

    pR : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
         (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
         (R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q'))
       → snd (φ (suc k) U PΓ σ (s , (q' , Q')) (cvS₁ (s , (q' , Q')) (r' , R'))) ≡ᶠ coeᶠ (P₂ q' Q' r') R'
    pR q' Q' r' R' =
      tup-same (suc k) (suc m) {TG k Γ A a σ S (X.R.φ₁ σ s q') (ψ₀ q' Q' r') (snd (φ (suc k) f A σ s (q' , Q')))}
               (ix {suc k} {suc m} {TG k Δ A' a' σ s q' r' Q'} R') _ _ (chainU q' Q' r' R')
               (c-ix (suc k) (suc m) (λ τ → CE.CE σ (s , (q' , Q')) r' τ
                                            ∙ᶠ XU.RE σ (s , (q' , Q')) (cvS₀ q' r') τ) R')

    -- The reflexive top labels on both sides are coercions of refl.
    wΓ : (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {TG k Γ A a σ S d₀ r₀ (tab (xs k Γ A a σ S))} (snd (reflD (suc k) Γ A a σ S)) τ)
               (refl {x = xs k Γ A a σ S τ})
    wΓ τ =
      c-eq (ix-tab {suc k} {suc m} {TG k Γ A a σ S d₀ r₀ (tab (xs k Γ A a σ S))}
                   (λ w → coeᶠ (symᶠ (E k Γ A a σ S (tab (xs k Γ A a σ S)) w))
                               (ix {suc k} {suc m} {λ u → xs k Γ A a σ S u ≡ ix {suc k} {suc m} {FA k Γ A σ S d₀} (tab (xs k Γ A a σ S)) u}
                                   (reflΠ (xs k Γ A a σ S)) w)) τ)
           (c-∘ (c-co (symᶠ (E k Γ A a σ S (tab (xs k Γ A a σ S)) τ)) _)
                (c-eq (reflΠ-ix (xs k Γ A a σ S) τ) (c-co _ refl)))

    wΔ : (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {TG k Δ A' a' σ s d₀' r₀' (tab (xs k Δ A' a' σ s))} (snd (reflD (suc k) Δ A' a' σ s)) τ)
               (refl {x = xs k Δ A' a' σ s τ})
    wΔ τ =
      c-eq (ix-tab {suc k} {suc m} {TG k Δ A' a' σ s d₀' r₀' (tab (xs k Δ A' a' σ s))}
                   (λ w → coeᶠ (symᶠ (E k Δ A' a' σ s (tab (xs k Δ A' a' σ s)) w))
                               (ix {suc k} {suc m} {λ u → xs k Δ A' a' σ s u ≡ ix {suc k} {suc m} {FA k Δ A' σ s d₀'} (tab (xs k Δ A' a' σ s)) u}
                                   (reflΠ (xs k Δ A' a' σ s)) w)) τ)
           (c-∘ (c-co (symᶠ (E k Δ A' a' σ s (tab (xs k Δ A' a' σ s)) τ)) _)
                (c-eq (reflΠ-ix (xs k Δ A' a' σ s) τ) (c-co _ refl)))

------------------------------------------------------------------------
-- IdV↑, the Reedy J along a reindexing, and the reflexive diagram.

mutual
  Ψ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ}
      (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) {sΓ : CS k Γ σ} (pth : cmS k f σ s ≡ᶠ sΓ)
      (q : DSk k Δ (rx k f A) σ s)
    → DSk k (ext k Δ (rx k f A)) (P k Δ (rx k f A) (tx k f A a)) σ (pairCS k Δ (rx k f A) σ s q)
    → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ sΓ (Φ k f A σ s pth q))
  Ψ k {Δ = Δ} {Γ} f A a σ s pth q r =
    coeᶠ (apᶠ (DSk k (ext k Γ A) (P k Γ A a) σ) (UPth k f A σ s pth q))
         (φ k (upm k f A) (P k Γ A a) σ (pairCS k Δ (rx k f A) σ s q)
            (cvS k {Γ = ext k Δ (rx k f A)} {P k Δ (rx k f A) (tx k f A a)} {rx k (upm k f A) (P k Γ A a)}
                 (IdVd k f A a) σ (pairCS k Δ (rx k f A) σ s q) r))

  IdVd : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A)
       → Cv k (ext k Δ (rx k f A)) (P k Δ (rx k f A) (tx k f A a)) (rx k (upm k f A) (P k Γ A a))
  IdVd zero    f A a = ttᵉ
  IdVd (suc k) f A a = IdVd k (fstᵉ f) (fstᵉ A) (fstᵉ a) ,ᵉ LAB k f A a

  LAB : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ)
        (x : CLΣ k Δ (rx (suc k) f A) σ s)
        (r : DSk k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) (P k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (tx k (fstᵉ f) (fstᵉ A) (fstᵉ a))) σ s)
      → Plab k Δ (rx (suc k) f A) (tx (suc k) f A a) σ s x r
        ≡ᶠ Plab k Γ A a σ (cmS k (upm k (fstᵉ f) (fstᵉ A)) σ s) (upL k f A σ s x)
                (φ k (upm k (fstᵉ f) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ s
                   (cvS k (IdVd k (fstᵉ f) (fstᵉ A) (fstᵉ a)) σ s r))
  LAB zero    f A a σ s x r = LABb zero f A a σ tt tt (fst x) (snd x) r
  LAB (suc zero) {Δ = Δ} {Γ} f A a σ s x r =
    let e = IdVd (suc zero) f₀ A₀ a₀
        w = cvS (suc zero) {Γ = ext (suc zero) Δ₀ A'₀} {PΔ} {rx (suc zero) U PΓ} e σ s r in
    PF1s-rel {Γ₁ = Δ} {Γ₂ = Γ} {A₁ = rx (suc (suc zero)) f A} {A₂ = A} {a₁ = tx (suc (suc zero)) f A a} {a₂ = a} {σ = σ}
             {s₁ = fst s} {s₂ = fs} {q₁ = snd s} {q₂ = φ (suc zero) f₀ A₀ σ (fst s) (snd s)} {γ₁ = fst x} {γ₂ = γ'}
             {y₁ = snd x} {y₂ = snd x} {r₁ = r} {r₂ = φ (suc zero) U PΓ σ s w}
             (HAr (suc zero) f A σ (fst s) (fst x) reflᶠ reflᶠ)
             (dco-φ (suc zero) f₀ A₀ σ (fst s) (snd s))
             (dco-∘ (suc zero) (φ (suc zero) U PΓ σ s w) w r (dco-φ (suc zero) U PΓ σ s w)
                    (dco-cvS (suc zero) {Γ = ext (suc zero) Δ₀ A'₀} {PΔ} {rx (suc zero) U PΓ} e σ s r))
             (dco-eq (suc zero) (dsk (suc zero) Δ₀ A'₀ a'₀ σ (fst s)) (symᶠ (tx-dsk (suc zero) f₀ A₀ a₀ σ (fst s)))
                     (dco-φ (suc zero) f₀ A₀ σ (fst s) (dsk (suc zero) Δ₀ A'₀ a'₀ σ (fst s))))
             (c-inv (c-co (apᶠ (sndᵉ A σ fs γ') (symᶠ (tx-dsk (suc zero) f₀ A₀ a₀ σ (fst s)))) (sndᵉ a σ fs γ')))
             (cmk reflᶠ reflᶠ)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      A'₀ = rx (suc zero) f₀ A₀
      a'₀ = tx (suc zero) f₀ A₀ a₀
      U = upm (suc zero) f₀ A₀
      PΓ = P (suc zero) Γ₀ A₀ a₀
      PΔ = P (suc zero) Δ₀ A'₀ a'₀
      fs = cmS (suc zero) f₀ σ (fst s)
      γ' = LvlM.mL (sndᵉ f) σ (fst s) (fst x)
  LAB (suc (suc zero)) {Δ = Δ} {Γ} f A a σ s x r =
    let e = IdVd (suc (suc zero)) f₀ A₀ a₀
        w = cvS (suc (suc zero)) {Γ = ext (suc (suc zero)) Δ₀ A'₀} {PΔ} {rx (suc (suc zero)) U PΓ} e σ s r in
    PF2s-rel {Γ₁ = Δ} {Γ₂ = Γ} {A₁ = rx (suc (suc (suc zero))) f A} {A₂ = A} {a₁ = tx (suc (suc (suc zero))) f A a} {a₂ = a} {σ = σ}
             {s₁ = fst s} {s₂ = fs} {q₁ = snd s} {q₂ = φ (suc (suc zero)) f₀ A₀ σ (fst s) (snd s)} {γ₁ = fst x} {γ₂ = γ'}
             {y₁ = snd x} {y₂ = snd x} {r₁ = r} {r₂ = φ (suc (suc zero)) U PΓ σ s w}
             (HAr (suc (suc zero)) f A σ (fst s) (fst x) reflᶠ reflᶠ)
             (λ υ → HAr (suc zero) f₀ A₀ (σ ⊙ᵉ υ) (res (suc zero) (fstᵉ Δ₀) σ υ (LvlR.dec (sndᵉ Δ₀) σ (fst s)))
                        (LvlR.lab (sndᵉ Δ₀) σ (fst s) υ) (X.pp σ (fst s) υ) (LvlM.mL-lab (sndᵉ f₀) σ (fst s) υ (X.pp σ (fst s) υ)))
             (dco-φ (suc (suc zero)) f₀ A₀ σ (fst s) (snd s))
             (dco-∘ (suc (suc zero)) (φ (suc (suc zero)) U PΓ σ s w) w r (dco-φ (suc (suc zero)) U PΓ σ s w)
                    (dco-cvS (suc (suc zero)) {Γ = ext (suc (suc zero)) Δ₀ A'₀} {PΔ} {rx (suc (suc zero)) U PΓ} e σ s r))
             (dco-eq (suc (suc zero)) (dsk (suc (suc zero)) Δ₀ A'₀ a'₀ σ (fst s)) (symᶠ (tx-dsk (suc (suc zero)) f₀ A₀ a₀ σ (fst s)))
                     (dco-φ (suc (suc zero)) f₀ A₀ σ (fst s) (dsk (suc (suc zero)) Δ₀ A'₀ a'₀ σ (fst s))))
             (c-inv (c-co (apᶠ (sndᵉ A σ fs γ') (symᶠ (tx-dsk (suc (suc zero)) f₀ A₀ a₀ σ (fst s)))) (sndᵉ a σ fs γ')))
             (cmk reflᶠ reflᶠ)
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      A'₀ = rx (suc (suc zero)) f₀ A₀
      a'₀ = tx (suc (suc zero)) f₀ A₀ a₀
      U = upm (suc (suc zero)) f₀ A₀
      PΓ = P (suc (suc zero)) Γ₀ A₀ a₀
      PΔ = P (suc (suc zero)) Δ₀ A'₀ a'₀
      fs = cmS (suc (suc zero)) f₀ σ (fst s)
      γ' = LvlM.mL (sndᵉ f) σ (fst s) (fst x)
      module X = RxStep (suc zero) (rx (suc zero)) (φ (suc zero)) (φ-nat (suc zero)) f₀ A₀
  LAB (suc (suc (suc k))) f A a σ s x r = LABb (suc (suc (suc k))) f A a σ (fst s) (snd s) (fst x) (snd x) r

  LABb : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (q : DSk k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) σ s)
         (γ : LvlR.CL (sndᵉ Δ) σ s) (y : sndᵉ (rx (suc k) f A) σ s γ q)
         (r : DSk k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) (P k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (tx k (fstᵉ f) (fstᵉ A) (fstᵉ a))) σ
                  (pairCS k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) σ s q))
       → PF k Δ (rx (suc k) f A) (tx (suc k) f A a) σ s q γ y r
         ≡ᶠ PF k Γ A a σ (cmS k (fstᵉ f) σ s) (φ k (fstᵉ f) (fstᵉ A) σ s q) (LvlM.mL (sndᵉ f) σ s γ) y
               (Ψ k (fstᵉ f) (fstᵉ A) (fstᵉ a) σ s reflᶠ q r)
  LABb k {Δ = Δ} {Γ} f A a σ s q γ y r =
    happ (cl-same (JDrx k (fstᵉ f) (fstᵉ A) (fstᵉ a) σ s reflᶠ Cm Cm' (λ _ _ → reflᶠ) {c = bΓ} {c' = bΔ} hb q r) (cl-refl _)) y
    where
      fs = cmS k (fstᵉ f) σ s
      γ' = LvlM.mL (sndᵉ f) σ s γ
      Cm : (q' : DSk k (fstᵉ Γ) (fstᵉ A) σ fs)
         → DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ fs q') → Set₁
      Cm q' r' = sndᵉ A σ fs γ' q' → Set
      Cm' : (q' : DSk k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) σ s)
          → DSk k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) (P k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (tx k (fstᵉ f) (fstᵉ A) (fstᵉ a))) σ
                (pairCS k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) σ s q') → Set₁
      Cm' q' r' = sndᵉ (rx (suc k) f A) σ s γ q' → Set
      bΓ : sndᵉ A σ fs γ' (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ fs) → Set
      bΓ y' = sndᵉ a σ fs γ' ≡ y'
      bΔ : sndᵉ (rx (suc k) f A) σ s γ (dsk k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (tx k (fstᵉ f) (fstᵉ A) (fstᵉ a)) σ s) → Set
      bΔ y' = sndᵉ (tx (suc k) f A a) σ s γ ≡ y'
      Pa : sndᵉ A σ fs γ' (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ fs)
           ≡ᶠ sndᵉ (rx (suc k) f A) σ s γ (dsk k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (tx k (fstᵉ f) (fstᵉ A) (fstᵉ a)) σ s)
      Pa = apᶠ (sndᵉ A σ fs γ') (symᶠ (tx-dsk k (fstᵉ f) (fstᵉ A) (fstᵉ a) σ s))
      hb : CoeL bΔ bΓ
      hb = cl-λ Pa bΓ bΔ (λ y' → ckL reflᶠ (symᶠ (Id≡ (c-co Pa (sndᵉ a σ fs γ')) (c-co Pa y'))))

  JDrx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ}
         (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) {sΓ : CS k Γ σ} (pth : cmS k f σ s ≡ᶠ sΓ) {lv : Level}
         (C : (q : DSk k Γ A σ sΓ) → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ sΓ q) → Set lv)
         (C' : (q : DSk k Δ (rx k f A) σ s)
             → DSk k (ext k Δ (rx k f A)) (P k Δ (rx k f A) (tx k f A a)) σ (pairCS k Δ (rx k f A) σ s q) → Set lv)
       → ((q : DSk k Δ (rx k f A) σ s)
          (r : DSk k (ext k Δ (rx k f A)) (P k Δ (rx k f A) (tx k f A a)) σ (pairCS k Δ (rx k f A) σ s q))
          → C' q r ≡ᶠ C (Φ k f A σ s pth q) (Ψ k f A a σ s pth q r))
       → {c : C (dsk k Γ A a σ sΓ) (reflD k Γ A a σ sΓ)}
         {c' : C' (dsk k Δ (rx k f A) (tx k f A a) σ s) (reflD k Δ (rx k f A) (tx k f A a) σ s)}
       → CoeL c' c
       → (q : DSk k Δ (rx k f A) σ s)
         (r : DSk k (ext k Δ (rx k f A)) (P k Δ (rx k f A) (tx k f A a)) σ (pairCS k Δ (rx k f A) σ s q))
       → CoeL (JD k Δ (rx k f A) (tx k f A a) σ s C' c' q r) (JD k Γ A a σ sΓ C c (Φ k f A σ s pth q) (Ψ k f A a σ s pth q r))
  JDrx zero    f A a σ s pth C C' hC hc q r = hc
  JDrx (suc k) {d} {Δ} {Γ} f A a {m} σ s reflᶠ {lv} C C' hC {c} {c'} hc (q , Q) (r , R) =
    cl-inv (cl-app (W.P₂ q Q r) {F = λ R' → C' (q , Q) (r , R')}
                   {G = λ R₂ → C (X.R.φ₁ σ s q , snd (φ (suc k) f A σ s (q , Q))) (W.ψ₀ q Q r , R₂)}
                   (hcod q Q r) step₁ R (symᶠ (W.pR q Q r R)))
    where
      open Aux k {Δ = Δ} {Γ} f A a {m} σ s
      module W = WithE (IdVd (suc k) f A a)

      M' : (q' : DSk k Δ₀ A'₀ σ s₀) → DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q') → Set lv
      M' q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q')) (R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q'))
               → C' (q' , Q') (r' , R')
      M : (q' : DSk k Γ₀ A₀ σ S₀) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ q') → Set lv
      M q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ S q')) (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ S q' r' Q'))
              → C (q' , Q') (r' , R')

      L' : M' d₀' r₀'
      L' Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Δ A' σ s d₀'} (xs k Δ A' a' σ s) (TG k Δ A' a' σ s d₀' r₀') (E k Δ A' a' σ s)
                         (λ Q'' R'' → C' (d₀' , Q'') (r₀' , R'')) c' Q' R'
      L : M d₀ r₀
      L Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Γ A σ S d₀} (xs k Γ A a σ S) (TG k Γ A a σ S d₀ r₀) (E k Γ A a σ S)
                        (λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')) c Q' R'

      hcod : (q' : DSk k Δ₀ A'₀ σ s₀) (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
             (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
             (R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q'))
           → C' (q' , Q') (r' , R')
             ≡ᶠ C (X.R.φ₁ σ s q' , snd (φ (suc k) f A σ s (q' , Q'))) (W.ψ₀ q' Q' r' , coeᶠ (W.P₂ q' Q' r') R')
      hcod q' Q' r' R' =
        hC (q' , Q') (r' , R')
        ∙ᶠ apᶠ (λ Z → C (X.R.φ₁ σ s q' , snd (φ (suc k) f A σ s (q' , Q'))) (W.ψ₀ q' Q' r' , Z)) (W.pR q' Q' r' R')

      hQ : (q' : DSk k Δ₀ A'₀ σ s₀) (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
           (Q' : ΠTh (suc k) (suc m) (FA k Δ A' σ s q'))
         → ((R' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s q' r' Q')) → C' (q' , Q') (r' , R'))
           ≡ᶠ ((R₂ : ΠTh (suc k) (suc m) (TG k Γ A a σ S (X.R.φ₁ σ s q') (W.ψ₀ q' Q' r') (coeᶠ (P₁ q') Q')))
               → C (X.R.φ₁ σ s q' , coeᶠ (P₁ q') Q') (W.ψ₀ q' Q' r' , R₂))
      hQ q' r' Q' =
        ΠcongL (W.P₂ q' Q' r') (hcod q' Q' r')
        ∙ᶠ apᶠ (λ Z → (R₂ : ΠTh (suc k) (suc m) (TG k Γ A a σ S (X.R.φ₁ σ s q') (W.ψ₀ q' Q' r') Z))
                      → C (X.R.φ₁ σ s q' , Z) (W.ψ₀ q' Q' r' , R₂))
               (tq q' Q')

      hM : (q' : DSk k Δ₀ A'₀ σ s₀) (r' : DSk k (ext k Δ₀ A'₀) (P k Δ₀ A'₀ a'₀) σ (pairCS k Δ₀ A'₀ σ s₀ q'))
         → M' q' r' ≡ᶠ M (Φ k f₀ A₀ σ s₀ Pd q') (Ψ k f₀ A₀ a₀ σ s₀ Pd q' r')
      hM q' r' = ΠcongL (P₁ q') (hQ q' r')

      -- The base's motive, at related tuples.
      hJC : (Y' : ΠTh (suc k) (suc m) (FA k Δ A' σ s d₀')) (Q' : ΠTh (suc k) (suc m) (TG k Δ A' a' σ s d₀' r₀' Y'))
            (Y : ΠTh (suc k) (suc m) (FA k Γ A σ S d₀)) (Q₀ : ΠTh (suc k) (suc m) (TG k Γ A a σ S d₀ r₀ Y))
          → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ S d₀} Y τ) (ix {suc k} {suc m} {FA k Δ A' σ s d₀'} Y' τ))
          → ((τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {TG k Γ A a σ S d₀ r₀ Y} Q₀ τ)
                                                (ix {suc k} {suc m} {TG k Δ A' a' σ s d₀' r₀' Y'} Q' τ))
          → C' (d₀' , Y') (r₀' , Q') ≡ᶠ C (d₀ , Y) (r₀ , Q₀)
      hJC Y' Q' Y Q₀ h₁ h₂ =
        hC (d₀' , Y') (r₀' , Q')
        ∙ᶠ Capp {D = λ z → DSk (suc k) (ext (suc k) Γ A) PΓ σ (pairCS (suc k) Γ A σ S z)} C pq
                (c-pairD {S = DSk (suc k) Γ A σ S}
                         {D₁ = λ z → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ (fst z))}
                         {D₂ = λ z r' → ΠTh (suc k) (suc m) (TG k Γ A a σ S (fst z) r' (snd z))}
                         pq (ψrefl k f₀ A₀ a₀ σ s₀ Pd)
                         (c-tup (suc k) (suc m) _ Q₀ (λ τ → c-∘ (h₂ τ) (c-inv (W.chainU d₀' Y' r₀' Q' τ)))))
        where
          pq : _≡ᶠ_ {A = DSk (suc k) Γ A σ S} (X.R.φ₁ σ s d₀' , snd (φ (suc k) f A σ s (d₀' , Y'))) (d₀ , Y)
          pq = pair≡ {V = λ z → ΠTh (suc k) (suc m) (FA k Γ A σ S z)} first₀
                     (c-tup (suc k) (suc m) _ Y (λ τ → c-∘ (h₁ τ) (c-inv (φLc d₀' Y' τ))))

      hL : CoeL L' L
      hL = cl-λ XP L L'
             (λ Q₀ → cl-λ (YP Q₀) (L Q₀) (L' (coeᶠ XP Q₀))
                (λ R₀ → JΠᶠ-rel (suc k) (suc m) hxs (TG k Δ A' a' σ s d₀' r₀') (TG k Γ A a σ S d₀ r₀)
                                (E k Δ A' a' σ s) (E k Γ A a σ S)
                                {C' = λ Q'' R'' → C' (d₀' , Q'') (r₀' , R'')} {C = λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')}
                                hJC hc (coeᶠ XP Q₀) (coeᶠ (YP Q₀) R₀) Q₀ R₀
                                (λ τ → c-inv (c-ix (suc k) (suc m) (λ τ' → symᶠ (CoeOf.cp (hxs τ'))) Q₀ τ))
                                (λ τ → c-inv (c-ix (suc k) (suc m)
                                                    (λ τ' → E k Γ A a σ S Q₀ τ'
                                                            ∙ᶠ Id≡ (c-inv (hxs τ')) (c-ix (suc k) (suc m) (λ τ'' → symᶠ (CoeOf.cp (hxs τ''))) Q₀ τ')
                                                            ∙ᶠ symᶠ (E k Δ A' a' σ s (coeᶠ XP Q₀) τ'))
                                                    R₀ τ))))

      ih : CoeL (JD k Δ₀ A'₀ a'₀ σ s₀ M' L' q r) (JD k Γ₀ A₀ a₀ σ S₀ M L (X.R.φ₁ σ s q) (W.ψ₀ q Q r))
      ih = JDrx k f₀ A₀ a₀ σ s₀ Pd M M' hM hL q r

      step₁ : CoeL (JD k Γ₀ A₀ a₀ σ S₀ M L (X.R.φ₁ σ s q) (W.ψ₀ q Q r) (snd (φ (suc k) f A σ s (q , Q))))
                   (JD k Δ₀ A'₀ a'₀ σ s₀ M' L' q r Q)
      step₁ = cl-app (P₁ q) (hQ q r) (cl-inv ih) Q (symᶠ (tq q Q))

  ψrefl : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ}
          (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) {sΓ : CS k Γ σ} (pth : cmS k f σ s ≡ᶠ sΓ)
        → CoeOf (reflD k Γ A a σ sΓ)
                (Ψ k f A a σ s pth (dsk k Δ (rx k f A) (tx k f A a) σ s) (reflD k Δ (rx k f A) (tx k f A a) σ s))
  ψrefl zero    f A a σ s pth = cmk reflᶠ reflᶠ
  ψrefl (suc k) {d} {Δ} {Γ} f A a {m} σ s reflᶠ =
    c-pairD {S = DSk (suc k) Γ A σ S}
            {D₁ = λ z → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ S₀ (fst z))}
            {D₂ = λ z r' → ΠTh (suc k) (suc m) (TG k Γ A a σ S (fst z) r' (snd z))}
            (tx-dsk (suc k) f A a σ s) (ψrefl k f₀ A₀ a₀ σ s₀ Pd)
            (c-tup (suc k) (suc m) _ (snd (reflD (suc k) Γ A a σ S))
                   (λ τ → c-∘ (W.wΓ τ) (c-∘ (c-rfl (hxs τ))
                                            (c-inv (c-∘ (W.chainU d₀' (tab (xs k Δ A' a' σ s)) r₀' (snd (reflD (suc k) Δ A' a' σ s)) τ)
                                                        (W.wΔ τ))))))
    where
      open Aux k {Δ = Δ} {Γ} f A a {m} σ s
      module W = WithE (IdVd (suc k) f A a)

-- IdV↑ : IdV A a [f ↑] ≈ IdV (A [f]) (a [f]).
IdV↑ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A)
     → Cv k (ext k Δ (rx k f A)) (rx k (upm k f A) (P k Γ A a)) (P k Δ (rx k f A) (tx k f A a))
IdV↑ k f A a = cv-sym k (IdVd k f A a)
