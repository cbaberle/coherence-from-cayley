{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Curried Π-types over the boundaries of a type respect conversions of the
-- type and substitution into it.
--
-- Π's label at a face is a curried Π-type ΠD over the A-boundaries.  For
-- Π[] and ΠC its two sides are ΠD's over different boundary types (of
-- A [f] over Δ and of A over Γ, or of A and of A′), related by φ f or
-- by cvS e, which are coercions level by level but not identities.  So
-- the conversion's label path needs function extensionality for the outer
-- equality: a pointwise outer path of the codomains under an inner binder.
-- This is Evaluation.OuterFunext.funextᶠ, carried over to
-- DependentSide.Tower's outer equality (funextᴺ).  Coercions along these
-- paths do not compute; the term actions read them through the CoeOf lemmas
-- below (outer K).
--
--   funextᴺ        funextᶠ for DependentSide.Tower's _≡ᶠ_ (private:
--                  Conversions.Step07 exports one);
--   Πcong, c-appΠ  Π-types over related domains with pointwise related
--                  codomains; a coerced function at a coerced argument
--                  is a coercion of the value;
--   ΠThD-cong, appTh-coe
--                  the same for the curried products over tuples;
--   ΠThV-cong, appThV-coe, ΠThW-cong, appThW-coe
--                  the same for the hybrid curried products (Model.Pi's
--                  Vw): at v23 three nested Πcong's and three c-appΠ's
--                  joined by c-same, else the ΠThD lemmas; the ΠD lemmas
--                  below are over ΠThW;
--   ΠD-tr, appD-tr ΠD along a path of closures;
--   ΠD-cv, appD-cv ΠD along a conversion: ΠD A T = ΠD B T′ when
--                  T q = T′ (cvS e q);
--   ΠD-rx, appD-rx ΠD along a reindexing: ΠD (A [f]) T′ = ΠD A T (at
--                  f's closure) when T′ q = T (φ f q).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step19 where

open import Agda.Primitive using (Level)
open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trG≡ ; _∙ᶠ_ ; coe-trᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.Pi using (ΠThD ; appTh ;
                                    Vw ; v23 ; vgen ; vw ; ΠThV ; appThV ; ΠThW ; appThW ; t01 ; t12 ; t02 ; ΠD ; appD)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
import Cayley.Correctness.Syntax.Base as S
open import Cayley.Correctness.Evaluation.OuterFunext using (funextᶠ)

------------------------------------------------------------------------
-- Outer funext for DependentSide.Tower's outer equality.

private
  toS : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → S._≡ᶠ_ x y
  toS reflᶠ = S.reflᶠ

  fromS : {ℓ : Level} {A : Set ℓ} {x y : A} → S._≡ᶠ_ x y → x ≡ᶠ y
  fromS S.reflᶠ = reflᶠ

  funextᴺ : {ℓ ℓ' : Level} {A : Set ℓ} {B : A → Set ℓ'} {f g : (a : A) → B a} → ((a : A) → f a ≡ᶠ g a) → f ≡ᶠ g
  funextᴺ h = fromS (funextᶠ (λ a → toS (h a)))

------------------------------------------------------------------------
-- Π-types.

Πcong : {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set} {G : Y → Set} → ((x : X) → F x ≡ᶠ G (coeᶠ P x))
      → ((x : X) → F x) ≡ᶠ ((y : Y) → G y)
Πcong {X} reflᶠ {F} {G} h = apᶠ (λ T → (x : X) → T x) (funextᴺ {f = F} {g = G} h)

coe-apΠ : {X : Set} {F G : X → Set} (p : F ≡ᶠ G) (f : (x : X) → F x) (x : X)
        → coeᶠ (apᶠ (λ T → (x : X) → T x) p) f x ≡ᶠ coeᶠ (apᶠ (λ T → T x) p) (f x)
coe-apΠ reflᶠ f x = reflᶠ

c-appΠ : {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set} {G : Y → Set} (h : (x : X) → F x ≡ᶠ G (coeᶠ P x))
         (f : (x : X) → F x) (z : X) → CoeOf (coeᶠ (Πcong P {F} {G} h) f (coeᶠ P z)) (f z)
c-appΠ reflᶠ {F} {G} h f z = c-eq (coe-apΠ (funextᴺ {f = F} {g = G} h) f z) (c-co _ _)

-- A dependent function of two arguments at related arguments.
c-ap2 : {X Y : Set} {W : Y → Set} (f : X → (y : Y) → W y) {x x' : X} {y y' : Y} → x ≡ᶠ x' → y ≡ᶠ y'
      → CoeOf (f x' y') (f x y)
c-ap2 f reflᶠ reflᶠ = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Curried products over tuples.

ΠThD-cong : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (E : (θ : Thᵉ a b) → P θ ≡ᶠ P' θ)
            {T : ΠTh a b P → Set} {T' : ΠTh a b P' → Set}
          → ((x : ΠTh a b P) → T x ≡ᶠ T' (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
          → ΠThD a b P T ≡ᶠ ΠThD a b P' T'
ΠThD-cong zero    zero    E {T} {T'} h = Πcong (E done) {T} {T'} h
ΠThD-cong (suc a) zero    E h = h tt
ΠThD-cong zero    (suc b) E h = ΠThD-cong zero b (λ θ → E (skip θ)) h
ΠThD-cong (suc a) (suc b) {P} {P'} E {T} {T'} h =
  ΠThD-cong a b (λ θ → E (keep θ))
            {T = λ x → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y → T (x , y))}
            {T' = λ x' → ΠThD (suc a) b (λ θ → P' (skip θ)) (λ y' → T' (x' , y'))}
            (λ x → ΠThD-cong (suc a) b (λ θ → E (skip θ)) (λ y → h (x , y)))

appTh-coe : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (E : (θ : Thᵉ a b) → P θ ≡ᶠ P' θ)
            {T : ΠTh a b P → Set} {T' : ΠTh a b P' → Set}
            (h : (x : ΠTh a b P) → T x ≡ᶠ T' (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
            (F : ΠThD a b P T) (x : ΠTh a b P)
          → CoeOf (appTh {a} {b} {P'} {T'} (coeᶠ (ΠThD-cong a b E h) F) (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
                  (appTh {a} {b} {P} {T} F x)
appTh-coe zero    zero    E {T} {T'} h F x = c-appΠ (E done) {T} {T'} h F x
appTh-coe (suc a) zero    E h F x = c-co (h tt) F
appTh-coe zero    (suc b) E h F x = appTh-coe zero b (λ θ → E (skip θ)) h F x
appTh-coe (suc a) (suc b) {P} {P'} E {T} {T'} h F (x , y) =
  c-eq (apᶠ (λ G → appTh {suc a} {b} {λ θ → P' (skip θ)} {λ y'' → T' (x' , y'')} G y')
            (c-same (appTh-coe a b (λ θ → E (keep θ)) {T = T₁} {T' = T₁'} h₁ F x) (c-co (h₁ x) G₀)))
       (appTh-coe (suc a) b (λ θ → E (skip θ)) {T = λ y'' → T (x , y'')} {T' = λ y'' → T' (x' , y'')} (λ y'' → h (x , y'')) G₀ y)
  where
    x' = tab {a} {b} {λ θ → P' (keep θ)} (λ θ → coeᶠ (E (keep θ)) (ix {a} {b} {λ θ' → P (keep θ')} x θ))
    y' = tab {suc a} {b} {λ θ → P' (skip θ)} (λ θ → coeᶠ (E (skip θ)) (ix {suc a} {b} {λ θ' → P (skip θ')} y θ))
    T₁ = λ x₀ → ΠThD (suc a) b (λ θ → P (skip θ)) (λ y₀ → T (x₀ , y₀))
    T₁' = λ x₀ → ΠThD (suc a) b (λ θ → P' (skip θ)) (λ y₀ → T' (x₀ , y₀))
    h₁ = λ x₀ → ΠThD-cong (suc a) b (λ θ → E (skip θ)) {T = λ y₀ → T (x₀ , y₀)}
                          {T' = λ y₀ → T' (tab {a} {b} {λ θ → P' (keep θ)} (λ θ → coeᶠ (E (keep θ)) (ix {a} {b} {λ θ' → P (keep θ')} x₀ θ)) , y₀)}
                          (λ y₀ → h (x₀ , y₀))
    G₀ = appTh {a} {b} {λ θ → P (keep θ)} {T₁} F x

------------------------------------------------------------------------
-- The hybrid curried products (Model.Pi's Vw): at v23 three nested Πcong's,
-- else ΠThD-cong and appTh-coe.

ΠThV-cong : {a b : ℕᵉ} (v : Vw a b) {P P' : Thᵉ a b → Set} (E : (θ : Thᵉ a b) → P θ ≡ᶠ P' θ)
            {T : ΠTh a b P → Set} {T' : ΠTh a b P' → Set}
          → ((x : ΠTh a b P) → T x ≡ᶠ T' (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
          → ΠThV a b v P T ≡ᶠ ΠThV a b v P' T'
ΠThV-cong v23 {P} {P'} E {T} {T'} h =
  Πcong (E t01) {λ x01 → (x12 : P t12) (x02 : P t02) → T ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))}
                {λ y01 → (y12 : P' t12) (y02 : P' t02) → T' ((y01 , (y02 , tt)) , ((y12 , tt) , (tt , tt)))}
        (λ x01 → Πcong (E t12) {λ x12 → (x02 : P t02) → T ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))}
                               {λ y12 → (y02 : P' t02) → T' ((coeᶠ (E t01) x01 , (y02 , tt)) , ((y12 , tt) , (tt , tt)))}
                       (λ x12 → Πcong (E t02) {λ x02 → T ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt)))}
                                              {λ y02 → T' ((coeᶠ (E t01) x01 , (y02 , tt)) , ((coeᶠ (E t12) x12 , tt) , (tt , tt)))}
                                      (λ x02 → h ((x01 , (x02 , tt)) , ((x12 , tt) , (tt , tt))))))
ΠThV-cong (vgen a b) E h = ΠThD-cong a b E h

appThV-coe : {a b : ℕᵉ} (v : Vw a b) {P P' : Thᵉ a b → Set} (E : (θ : Thᵉ a b) → P θ ≡ᶠ P' θ)
             {T : ΠTh a b P → Set} {T' : ΠTh a b P' → Set}
             (h : (x : ΠTh a b P) → T x ≡ᶠ T' (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
             (F : ΠThV a b v P T) (x : ΠTh a b P)
           → CoeOf (appThV v {P'} {T'} (coeᶠ (ΠThV-cong v E h) F) (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
                   (appThV v {P} {T} F x)
appThV-coe v23 {P} {P'} E {T} {T'} h F x =
  c-eq (apᶠ (λ g → g y12 y02) e1 ∙ᶠ apᶠ (λ g → g y02) e2)
       (c-appΠ (E t02) {λ x02' → T ((x01 , (x02' , tt)) , ((x12 , tt) , (tt , tt)))}
                       {λ y02' → T' ((y01 , (y02' , tt)) , ((y12 , tt) , (tt , tt)))}
               (h₃ x01 x12) (F x01 x12) x02)
  where
    x01 = fst (fst x)
    x12 = fst (fst (snd x))
    x02 = fst (snd (fst x))
    y01 = coeᶠ (E t01) x01
    y12 = coeᶠ (E t12) x12
    y02 = coeᶠ (E t02) x02
    h₃ = λ (x01' : P t01) (x12' : P t12) (x02' : P t02) → h ((x01' , (x02' , tt)) , ((x12' , tt) , (tt , tt)))
    h₂ = λ (x01' : P t01) (x12' : P t12)
         → Πcong (E t02) {λ x02' → T ((x01' , (x02' , tt)) , ((x12' , tt) , (tt , tt)))}
                         {λ y02' → T' ((coeᶠ (E t01) x01' , (y02' , tt)) , ((coeᶠ (E t12) x12' , tt) , (tt , tt)))}
                 (h₃ x01' x12')
    h₁ = λ (x01' : P t01)
         → Πcong (E t12) {λ x12' → (x02' : P t02) → T ((x01' , (x02' , tt)) , ((x12' , tt) , (tt , tt)))}
                         {λ y12' → (y02' : P' t02) → T' ((coeᶠ (E t01) x01' , (y02' , tt)) , ((y12' , tt) , (tt , tt)))}
                 (h₂ x01')
    e1 = c-same (c-appΠ (E t01) {λ x01' → (x12' : P t12) (x02' : P t02) → T ((x01' , (x02' , tt)) , ((x12' , tt) , (tt , tt)))}
                                {λ y01' → (y12' : P' t12) (y02' : P' t02) → T' ((y01' , (y02' , tt)) , ((y12' , tt) , (tt , tt)))}
                        h₁ F x01)
                (c-co (h₁ x01) (F x01))
    e2 = c-same (c-appΠ (E t12) {λ x12' → (x02' : P t02) → T ((x01 , (x02' , tt)) , ((x12' , tt) , (tt , tt)))}
                                {λ y12' → (y02' : P' t02) → T' ((y01 , (y02' , tt)) , ((y12' , tt) , (tt , tt)))}
                        (h₂ x01) (F x01) x12)
                (c-co (h₂ x01 x12) (F x01 x12))
appThV-coe (vgen a b) E h F x = appTh-coe a b E h F x

ΠThW-cong : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (E : (θ : Thᵉ a b) → P θ ≡ᶠ P' θ)
            {T : ΠTh a b P → Set} {T' : ΠTh a b P' → Set}
          → ((x : ΠTh a b P) → T x ≡ᶠ T' (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
          → ΠThW a b P T ≡ᶠ ΠThW a b P' T'
ΠThW-cong a b = ΠThV-cong (vw a b)

appThW-coe : (a b : ℕᵉ) {P P' : Thᵉ a b → Set} (E : (θ : Thᵉ a b) → P θ ≡ᶠ P' θ)
             {T : ΠTh a b P → Set} {T' : ΠTh a b P' → Set}
             (h : (x : ΠTh a b P) → T x ≡ᶠ T' (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
             (F : ΠThW a b P T) (x : ΠTh a b P)
           → CoeOf (appThW {a} {b} {P'} {T'} (coeᶠ (ΠThW-cong a b E h) F) (tab {a} {b} {P'} (λ θ → coeᶠ (E θ) (ix {a} {b} {P} x θ))))
                   (appThW {a} {b} {P} {T} F x)
appThW-coe a b = appThV-coe (vw a b)

------------------------------------------------------------------------
-- ΠD along a path of closures.

ΠD-tr : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) {c c' : CS k Γ σ} (p : c ≡ᶠ c')
        (T : DSk k Γ A σ c' → Set) → ΠD k Γ A σ c (λ r → T (coeᶠ (apᶠ (DSk k Γ A σ) p) r)) ≡ᶠ ΠD k Γ A σ c' T
ΠD-tr k Γ A σ reflᶠ T = reflᶠ

appD-tr : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) {c c' : CS k Γ σ} (p : c ≡ᶠ c')
          (T : DSk k Γ A σ c' → Set) (F : ΠD k Γ A σ c (λ r → T (coeᶠ (apᶠ (DSk k Γ A σ) p) r))) (r : DSk k Γ A σ c)
        → CoeOf (appD k Γ A σ c' {T} (coeᶠ (ΠD-tr k Γ A σ p T) F) (coeᶠ (apᶠ (DSk k Γ A σ) p) r))
                (appD k Γ A σ c {λ r' → T (coeᶠ (apᶠ (DSk k Γ A σ) p) r')} F r)
appD-tr k Γ A σ reflᶠ T F r = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- ΠD along a conversion.

module CvP (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) where

  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  B₀ = fstᵉ B
  e₀ = fstᵉ e
  module L = LvlR (sndᵉ Γ)
  module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B e₀ (sndᵉ e)

  CE : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (q : DSk k Γ₀ A₀ σ (L.dec σ s)) (τ : Thᵉ (suc k) (suc m))
     → CS.FA' σ s q τ ≡ᶠ CS.FB' σ s (cvS k {Γ = Γ₀} {A₀} {B₀} e₀ σ (L.dec σ s) q) τ
  CE σ s q τ = trᶠ (sndᵉ e (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ) (dres k Γ₀ A₀ σ τ (L.dec σ s) q))
                   (apᶠ (sndᵉ B (σ ⊙ᵉ τ) (res k Γ₀ σ τ (L.dec σ s)) (L.lab σ s τ))
                        (cvS-nat k {Γ = Γ₀} {A₀} {B₀} e₀ σ τ (L.dec σ s) q))

  tabE : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (q : DSk k Γ₀ A₀ σ (L.dec σ s))
         (Q : ΠTh (suc k) (suc m) (CS.FA' σ s q))
       → tab {suc k} {suc m} {CS.FB' σ s (cvS k {Γ = Γ₀} {A₀} {B₀} e₀ σ (L.dec σ s) q)}
             (λ τ → CS.cvL σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
         ≡ᶠ tab {suc k} {suc m} {CS.FB' σ s (cvS k {Γ = Γ₀} {A₀} {B₀} e₀ σ (L.dec σ s) q)}
                (λ τ → coeᶠ (CE σ s q τ) (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
  tabE {m} σ s q Q = tab-cong _ _ (λ τ → c-same (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ))
                                              (c-co (CE σ s q τ) (ix {suc k} {suc m} {CS.FA' σ s q} Q τ)))

ΠD-cv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
        {T : DSk k Γ A σ s → Set} {T' : DSk k Γ B σ s → Set}
      → ((q : DSk k Γ A σ s) → T q ≡ᶠ T' (cvS k e σ s q)) → ΠD k Γ A σ s T ≡ᶠ ΠD k Γ B σ s T'
ΠD-cv zero    e σ s h = h tt
ΠD-cv (suc k) {Γ = Γ} {A} {B} e {m} σ s {T} {T'} h =
  ΠD-cv k {Γ = C.Γ₀} {C.A₀} {C.B₀} C.e₀ σ (C.L.dec σ s)
        (λ q → ΠThW-cong (suc k) (suc m) (C.CE σ s q)
                         (λ Q → h (q , Q) ∙ᶠ apᶠ (λ Z → T' (cvS k {Γ = C.Γ₀} {C.A₀} {C.B₀} C.e₀ σ (C.L.dec σ s) q , Z)) (C.tabE σ s q Q)))
  where module C = CvP k {Γ = Γ} {A} {B} e

appD-cv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
          {T : DSk k Γ A σ s → Set} {T' : DSk k Γ B σ s → Set} (h : (q : DSk k Γ A σ s) → T q ≡ᶠ T' (cvS k e σ s q))
          (F : ΠD k Γ A σ s T) (q : DSk k Γ A σ s)
        → CoeOf (appD k Γ B σ s {T'} (coeᶠ (ΠD-cv k e σ s h) F) (cvS k e σ s q)) (appD k Γ A σ s {T} F q)
appD-cv zero    e σ s h F q = c-co (h tt) F
appD-cv (suc k) {Γ = Γ} {A} {B} e {m} σ s {T} {T'} h F (q , Q) =
  c-∘ (c-ap2 (λ G Z → appThW {suc k} {suc m} {C.CS.FB' σ s q'} {λ Q' → T' (q' , Q')} G Z)
              (symᶠ (c-same (appD-cv k {Γ = C.Γ₀} {C.A₀} {C.B₀} C.e₀ σ s₀ h₁ F q) (c-co (h₁ q) G₀)))
              (symᶠ (C.tabE σ s q Q)))
      (appThW-coe (suc k) (suc m) (C.CE σ s q) (h₂ q) G₀ Q)
  where
    module C = CvP k {Γ = Γ} {A} {B} e
    s₀ = C.L.dec σ s
    q' = cvS k {Γ = C.Γ₀} {C.A₀} {C.B₀} C.e₀ σ s₀ q
    h₂ = λ q₀ (Q₀ : ΠTh (suc k) (suc m) (C.CS.FA' σ s q₀))
           → h (q₀ , Q₀) ∙ᶠ apᶠ (λ Z → T' (cvS k {Γ = C.Γ₀} {C.A₀} {C.B₀} C.e₀ σ s₀ q₀ , Z)) (C.tabE σ s q₀ Q₀)
    h₁ = λ q₀ → ΠThW-cong (suc k) (suc m) (C.CE σ s q₀) (h₂ q₀)
    G₀ = appD k C.Γ₀ C.A₀ σ s₀ {λ q₀ → ΠThW (suc k) (suc m) (C.CS.FA' σ s q₀) (λ Q₀ → T (q₀ , Q₀))} F q

------------------------------------------------------------------------
-- ΠD along a reindexing.

module RxP (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) where

  module R = RxStep k (rx k) (φ k) (φ-nat k) f A
  module M = LvlM (sndᵉ f)
  module LΔ = LvlR (sndᵉ Δ)
  module LΓ = LvlR (sndᵉ Γ)
  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A

  RE : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (q : DSk k (fstᵉ Δ) (rx k (fstᵉ f) A₀) σ (LΔ.dec σ s))
       (τ : Thᵉ (suc k) (suc m)) → R.QF σ s q τ ≡ᶠ R.GΓ σ (M.mS σ s) (R.φ₁ σ s q) τ
  RE σ s q τ = trG≡ {S = λ i → CS k Γ₀ i} {T = λ i c → LΓ.CL i c} {U = λ i c → DSk k Γ₀ A₀ i c} (sndᵉ A) reflᵉ (R.pp σ s τ)
                    (M.mL-lab σ s τ (R.pp σ s τ)) (R.pq σ s q τ)

  tabR : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (q : DSk k (fstᵉ Δ) (rx k (fstᵉ f) A₀) σ (LΔ.dec σ s))
         (Q : ΠTh (suc k) (suc m) (R.QF σ s q))
       → tab {suc k} {suc m} {R.GΓ σ (M.mS σ s) (R.φ₁ σ s q)} (λ τ → R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
         ≡ᶠ tab {suc k} {suc m} {R.GΓ σ (M.mS σ s) (R.φ₁ σ s q)} (λ τ → coeᶠ (RE σ s q τ) (ix {suc k} {suc m} {R.QF σ s q} Q τ))
  tabR {m} σ s q Q = tab-cong _ _ (λ τ → c-same (R.φL-c σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ))
                                              (c-co (RE σ s q τ) (ix {suc k} {suc m} {R.QF σ s q} Q τ)))

  -- The path of closures that φ₁ coerces along.
  Pd : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → cmS k (fstᵉ f) σ (LΔ.dec σ s) ≡ᶠ LΓ.dec σ (M.mS σ s)
  Pd σ s = symᶠ (M.mS-dec σ s)

ΠD-rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
        {T' : DSk k Δ (rx k f A) σ s → Set} {T : DSk k Γ A σ (cmS k f σ s) → Set}
      → ((q : DSk k Δ (rx k f A) σ s) → T' q ≡ᶠ T (φ k f A σ s q))
      → ΠD k Δ (rx k f A) σ s T' ≡ᶠ ΠD k Γ A σ (cmS k f σ s) T
ΠD-rx zero    f A σ s h = h tt
ΠD-rx (suc k) {Δ = Δ} {Γ} f A {m} σ s {T'} {T} h =
  trᶠ (ΠD-rx k (fstᵉ f) (fstᵉ A) σ (X.LΔ.dec σ s) {T = λ r → G (coeᶠ (apᶠ (DSk k X.Γ₀ X.A₀ σ) (X.Pd σ s)) r)}
             (λ q → ΠThW-cong (suc k) (suc m) (X.RE σ s q)
                              (λ Q → h (q , Q) ∙ᶠ apᶠ (λ Z → T (X.R.φ₁ σ s q , Z)) (X.tabR σ s q Q))))
      (ΠD-tr k X.Γ₀ X.A₀ σ (X.Pd σ s) G)
  where
    module X = RxP k {Δ = Δ} {Γ} f A
    G : DSk k X.Γ₀ X.A₀ σ (X.LΓ.dec σ (X.M.mS σ s)) → Set
    G q' = ΠThW (suc k) (suc m) (X.R.GΓ σ (X.M.mS σ s) q') (λ Q → T (q' , Q))

appD-rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
          {T' : DSk k Δ (rx k f A) σ s → Set} {T : DSk k Γ A σ (cmS k f σ s) → Set}
          (h : (q : DSk k Δ (rx k f A) σ s) → T' q ≡ᶠ T (φ k f A σ s q))
          (F : ΠD k Δ (rx k f A) σ s T') (q : DSk k Δ (rx k f A) σ s)
        → CoeOf (appD k Γ A σ (cmS k f σ s) {T} (coeᶠ (ΠD-rx k f A σ s h) F) (φ k f A σ s q)) (appD k Δ (rx k f A) σ s {T'} F q)
appD-rx zero    f A σ s h F q = c-co (h tt) F
appD-rx (suc k) {Δ = Δ} {Γ} f A {m} σ s {T'} {T} h F (q , Q) =
  c-∘ (c-ap2 (λ Z W → appThW {suc k} {suc m} {X.R.GΓ σ (X.M.mS σ s) (X.R.φ₁ σ s q)} {λ Q' → T (X.R.φ₁ σ s q , Q')} Z W)
             (symᶠ inner≡) (symᶠ (X.tabR σ s q Q)))
      (appThW-coe (suc k) (suc m) (X.RE σ s q) (h₂ q) G₀ Q)
  where
    module X = RxP k {Δ = Δ} {Γ} f A
    s₀ = X.LΔ.dec σ s
    R₀ = rx k (fstᵉ f) X.A₀
    G : DSk k X.Γ₀ X.A₀ σ (X.LΓ.dec σ (X.M.mS σ s)) → Set
    G q' = ΠThW (suc k) (suc m) (X.R.GΓ σ (X.M.mS σ s) q') (λ Q₀ → T (q' , Q₀))
    TP = λ r → G (coeᶠ (apᶠ (DSk k X.Γ₀ X.A₀ σ) (X.Pd σ s)) r)
    T'₀ = λ q₀ → ΠThW (suc k) (suc m) (X.R.QF σ s q₀) (λ Q₀ → T' (q₀ , Q₀))
    h₂ = λ q₀ (Q₀ : ΠTh (suc k) (suc m) (X.R.QF σ s q₀))
           → h (q₀ , Q₀) ∙ᶠ apᶠ (λ Z → T (X.R.φ₁ σ s q₀ , Z)) (X.tabR σ s q₀ Q₀)
    h₁ = λ q₀ → ΠThW-cong (suc k) (suc m) (X.RE σ s q₀) (h₂ q₀)
    Xp = ΠD-rx k (fstᵉ f) X.A₀ σ s₀ {T'₀} {TP} h₁
    Yp = ΠD-tr k X.Γ₀ X.A₀ σ (X.Pd σ s) G
    G₀ = appD k (fstᵉ Δ) R₀ σ s₀ {T'₀} F q
    inner≡ : appD k X.Γ₀ X.A₀ σ (X.LΓ.dec σ (X.M.mS σ s)) {G} (coeᶠ (trᶠ Xp Yp) F) (X.R.φ₁ σ s q) ≡ᶠ coeᶠ (h₁ q) G₀
    inner≡ = c-same (c-eq (apᶠ (λ Z → appD k X.Γ₀ X.A₀ σ (X.LΓ.dec σ (X.M.mS σ s)) {G} Z (X.R.φ₁ σ s q)) (symᶠ (coe-trᶠ Xp Yp F)))
                          (c-∘ (appD-tr k X.Γ₀ X.A₀ σ (X.Pd σ s) G (coeᶠ Xp F) (φ k (fstᵉ f) X.A₀ σ s₀ q))
                               (appD-rx k (fstᵉ f) X.A₀ σ s₀ {T'₀} {TP} h₁ F q)))
                    (c-co (h₁ q) G₀)
