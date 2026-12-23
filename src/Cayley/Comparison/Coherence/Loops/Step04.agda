{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- On the dependent side, a loop at the restriction of a cone to a face that
-- is polymorphic in the data and in the cone is trivial, in every outer
-- degree.
--
-- We call this statement PL.  It uses the parametricity axiom, through
-- Step01.  The proof goes by outer recursion on the degree.
--
--   PLat k θ     every loop family at res θ ℓ, polymorphic in
--                (D : Dep< k, ℓ : Sk k D n), is refl;
--   pl k         PLat k θ for every face θ, by outer recursion on k;
--   PLSk k θ υ   Loops.Step02.Sections.PL at I = Σ (D : Dep< k). Sk k D n
--                with vertex res υ (res θ ℓ) (along res-⊙);
--   PLSk⁺ k θ υ  the same over Dep< (suc k), with the cones Sk k (fst D) n
--                of the lower levels (the next family is not seen).
--
-- The step (module Step), at points of the form res θ (ℓ, a) over (D, X): a
-- loop there splits along Sk (suc k) = Σ.
--   base        its first part is a loop at res θ ℓ; it does not see
--               (X, a) (FreeFam.famConst over the k-faces, an inner
--               index: Loops.Step03.lw), so it is its value at the
--               representable family, polymorphic in (D, ℓ): PL(k) at θ;
--   comp        its label part at an outer face τ is a loop at
--               ix (tab …) τ, which is coeᶠ along res-⊙ of the label
--               a ⌜θ ⊙ᵉ τ⌝ coerced along lw-⌜⌝ (E); moved back to that
--               label (Lo), it is refl once refl at the representable
--               (famLoop), where it is a loop at (⌜θ ⊙ᵉ τ⌝, refl) in
--               Σ s. w s ≡ w ⌜θ ⊙ᵉ τ⌝ (setΣ, Th-isSet), whose fibre part
--               is a 2-loop at res (θ ⊙ᵉ τ) ℓ, polymorphic in (D, ℓ):
--               PL(k) at θ ⊙ᵉ τ, one dimension up (PL12, Lo2);
--   loopΠ       the label part is refl once its components are;
--   pl-step     the labels in ΠTh form come back along from-to.
-- So the step at derived points res θ ℓ needs PL(k) only at derived
-- points of the same form, res θ ℓ and res (θ ⊙ᵉ τ) ℓ: no strengthening.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Loops.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; Th-isSet)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam ; module setΣ ; module PL12 ; snd≡ ; Σ-η≡ ; Σ-base-refl)
open import Cayley.Comparison.Coherence.Loops.Step03

------------------------------------------------------------------------
-- The statement.

PLat : (k : ℕᵉ) {m n : ℕᵉ} → Thᵉ (suc m) (suc n) → Set₁
PLat k {m} {n} θ =
    (t : (x : Σ (Dep< k) (λ D → Sk k D n)) → res k (fst x) θ (snd x) ≡ res k (fst x) θ (snd x))
    (x : Σ (Dep< k) (λ D → Sk k D n)) → t x ≡ refl

PLk : ℕᵉ → SSet₁
PLk k = {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) → PLat k θ

------------------------------------------------------------------------
-- The step.

module Step (k : ℕᵉ) (ih : PLk k) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n))
  (t : (x : Σ (Dep< (suc k)) (λ D → Sk (suc k) D n)) → res (suc k) (fst x) θ (snd x) ≡ res (suc k) (fst x) θ (snd x))
  where

  -- the k-faces of [n], as an inner set
  Fc : Set
  Fc = Th (suc ⌈ k ⌉) (suc ⌈ n ⌉)

  setFc : (s s' : Fc) (p q : s ≡ s') → p ≡ q
  setFc s s' = Th-isSet s s'

  module A0 (D : Dep< k) (ℓ : Sk k D n) where

    w' : Thᵉ (suc k) (suc n) → Sk k D k
    w' σ = res k D σ ℓ

    w : Fc → Sk k D k
    w = lw (suc k) (suc n) w'

    module FF = FreeFam {W = Sk k D k} {S = Fc} w

    lab : (X : Sk k D k → Set) → FF.Pts X → ΠTh (suc k) (suc n) (λ σ → X (res k D σ ℓ))
    lab X a = fromΠ (suc k) (suc n) X w' a

    pt : (X : Sk k D k → Set) → FF.Pts X → Sk (suc k) (D , X) m
    pt X a = res (suc k) (D , X) θ (ℓ , lab X a)

    T : (X : Sk k D k → Set) (a : FF.Pts X) → pt X a ≡ pt X a
    T X a = t ((D , X) , (ℓ , lab X a))

  -- the first part at the representable family: a level-k loop at res θ ℓ
  G : (x : Σ (Dep< k) (λ D → Sk k D n)) → res k (fst x) θ (snd x) ≡ res k (fst x) θ (snd x)
  G (D , ℓ) = ap fst (A0.T D ℓ (A0.FF.Rep D ℓ) (A0.FF.rep D ℓ))

  module A1 (D : Dep< k) (ℓ : Sk k D n) where
    open A0 D ℓ

    base : (X : Sk k D k → Set) (a : FF.Pts X) → ap fst (T X a) ≡ refl
    base X a = FF.famConst (λ A b → ap fst (T A b)) X a ∙ ih θ G (D , ℓ)

    Pf : (X : Sk k D k → Set) → Sk k D m → Set
    Pf X ℓ' = ΠTh (suc k) (suc m) (λ τ → X (res k D τ ℓ'))

    -- the label part, over the trivial first part
    κ' : (X : Sk k D k → Set) (a : FF.Pts X) → snd (pt X a) ≡ snd (pt X a)
    κ' X a = tr (λ σ → tr (Pf X) σ (snd (pt X a)) ≡ snd (pt X a)) (base X a) (snd≡ (T X a))

    -- the restricted label at τ, before tabulation (DependentSide.Tower.res's
    -- clause)
    fτ : (X : Sk k D k → Set) (a : FF.Pts X) (τ : Thᵉ (suc k) (suc m)) → X (res k D τ (res k D θ ℓ))
    fτ X a τ = coeᶠ (apᶠ X (res-⊙ k D τ θ ℓ)) (ix {suc k} {suc n} {λ σ → X (res k D σ ℓ)} (lab X a) (θ ⊙ᵉ τ))

    comp : (X : Sk k D k → Set) (a : FF.Pts X) (τ : Thᵉ (suc k) (suc m))
         → ix {suc k} {suc m} {λ τ' → X (res k D τ' (res k D θ ℓ))} (snd (pt X a)) τ
         ≡ ix {suc k} {suc m} {λ τ' → X (res k D τ' (res k D θ ℓ))} (snd (pt X a)) τ
    comp X a τ = ap (λ q → ix {suc k} {suc m} {λ τ' → X (res k D τ' (res k D θ ℓ))} q τ) (κ' X a)

    E : (X : Sk k D k → Set) (a : FF.Pts X) (τ : Thᵉ (suc k) (suc m))
      → ix {suc k} {suc m} {λ τ' → X (res k D τ' (res k D θ ℓ))} (snd (pt X a)) τ
      ≡ᶠ coeᶠ (apᶠ X (res-⊙ k D τ θ ℓ)) (coeᶠ (apᶠ X (lw-⌜⌝ w' (θ ⊙ᵉ τ))) (a ⌜ θ ⊙ᵉ τ ⌝))
    E X a τ = trᶠ (ix-tab {suc k} {suc m} {λ τ' → X (res k D τ' (res k D θ ℓ))} (fτ X a) τ)
                  (apᶠ (coeᶠ (apᶠ X (res-⊙ k D τ θ ℓ))) (ixFrom X w' a (θ ⊙ᵉ τ)))

    -- the component at τ, as a polymorphic loop at the point a ⌜θ ⊙ᵉ τ⌝
    t̂ : (τ : Thᵉ (suc k) (suc m)) (X : Sk k D k → Set) (a : FF.Pts X) → a ⌜ θ ⊙ᵉ τ ⌝ ≡ a ⌜ θ ⊙ᵉ τ ⌝
    t̂ τ X a = Lo X (lw-⌜⌝ w' (θ ⊙ᵉ τ)) (res-⊙ k D τ θ ℓ) (E X a τ) (comp X a τ)

  -- at the representable family, the component's fibre part: a 2-loop
  Kf : (τ : Thᵉ (suc k) (suc m)) (x : Σ (Dep< k) (λ D → Sk k D n))
     → _≡_ {A = A0.w (fst x) (snd x) ⌜ θ ⊙ᵉ τ ⌝ ≡ A0.w (fst x) (snd x) ⌜ θ ⊙ᵉ τ ⌝} refl refl
  Kf τ (D , ℓ) = setΣ.κ setFc (A1.t̂ D ℓ τ (A0.FF.Rep D ℓ) (A0.FF.rep D ℓ))

  -- PL(k) at θ ⊙ᵉ τ, one dimension up
  Kf-refl : (τ : Thᵉ (suc k) (suc m)) (x : Σ (Dep< k) (λ D → Sk k D n)) → Kf τ x ≡ refl
  Kf-refl τ x =
    Lo2-refl (lw-⌜⌝ (A0.w' (fst x) (snd x)) (θ ⊙ᵉ τ)) (Kf τ x)
      (PL12.pl12 {Ix = Σ (Dep< k) (λ D → Sk k D n)} (λ y → Sk k (fst y) k) (λ y → res k (fst y) (θ ⊙ᵉ τ) (snd y))
                 (ih (θ ⊙ᵉ τ)) (λ y → Lo2 (lw-⌜⌝ (A0.w' (fst y) (snd y)) (θ ⊙ᵉ τ)) (Kf τ y)) x)

  module A2 (D : Dep< k) (ℓ : Sk k D n) where
    open A0 D ℓ
    open A1 D ℓ

    h : (τ : Thᵉ (suc k) (suc m)) → t̂ τ FF.Rep FF.rep ≡ refl
    h τ = setΣ.triv setFc (t̂ τ FF.Rep FF.rep) (Kf-refl τ (D , ℓ))

    comp-refl : (X : Sk k D k → Set) (a : FF.Pts X) (τ : Thᵉ (suc k) (suc m)) → comp X a τ ≡ refl
    comp-refl X a τ =
      Lo-refl X (lw-⌜⌝ w' (θ ⊙ᵉ τ)) (res-⊙ k D τ θ ℓ) (E X a τ) (comp X a τ) (FF.famLoop ⌜ θ ⊙ᵉ τ ⌝ (t̂ τ) (h τ) X a)

    κ'-refl : (X : Sk k D k → Set) (a : FF.Pts X) → κ' X a ≡ refl
    κ'-refl X a = loopΠ {suc k} {suc m} {λ τ → X (res k D τ (res k D θ ℓ))} (κ' X a) (comp-refl X a)

    T-refl : (X : Sk k D k → Set) (a : FF.Pts X) → T X a ≡ refl
    T-refl X a =
        Σ-η≡ (T X a)
      ∙ Σ-base-refl (ap fst (T X a)) (base X a) (snd≡ (T X a))
      ∙ ap (Σ-path {u = pt X a} {v = pt X a} refl) (κ'-refl X a)

  pl-step : (x : Σ (Dep< (suc k)) (λ D → Sk (suc k) D n)) → t x ≡ refl
  pl-step ((D , X) , (ℓ , p)) =
    loopTr {B = ΠTh (suc k) (suc n) (λ σ → X (res k D σ ℓ))} {F = λ _ → Sk (suc k) (D , X) m}
           (λ b → res (suc k) (D , X) θ (ℓ , b)) (λ b → t ((D , X) , (ℓ , b)))
           (from-to (suc k) (suc n) X (A0.w' D ℓ) p)
           (A2.T-refl D ℓ X (toΠ (suc k) (suc n) X (A0.w' D ℓ) p))

------------------------------------------------------------------------
-- PL at every outer k.

pl : (k : ℕᵉ) → PLk k
pl zero    θ t x = isProp→isSet ⊤-isProp (t x) refl
pl (suc k) θ t x = Step.pl-step k (pl k) θ t x

-- In PA0.Sections' form: vertex res υ (res θ ℓ), over Dep< k.
PLSk : (k : ℕᵉ) {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
       (t : (x : Σ (Dep< k) (λ D → Sk k D n))
          → res k (fst x) υ (res k (fst x) θ (snd x)) ≡ res k (fst x) υ (res k (fst x) θ (snd x)))
       (x : Σ (Dep< k) (λ D → Sk k D n)) → t x ≡ refl
PLSk k θ υ t x =
  LoE-refl (symᶠ (res-⊙ k (fst x) υ θ (snd x))) (t x)
           (pl k (θ ⊙ᵉ υ) (λ y → LoE (symᶠ (res-⊙ k (fst y) υ θ (snd y))) (t y)) x)

-- Over Dep< (suc k), at the cones of the lower levels.
PLSk⁺ : (k : ℕᵉ) {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
        (t : (x : Σ (Dep< (suc k)) (λ D → Sk k (fst D) n))
           → res k (fst (fst x)) υ (res k (fst (fst x)) θ (snd x)) ≡ res k (fst (fst x)) υ (res k (fst (fst x)) θ (snd x)))
        (x : Σ (Dep< (suc k)) (λ D → Sk k (fst D) n)) → t x ≡ refl
PLSk⁺ k θ υ t ((D , X) , ℓ) =
    FreeFam.famConst {W = Sk k D k} {S = ⊥} ⊥-elim (λ A _ → t ((D , A) , ℓ)) X (λ s → ⊥-elim s)
  ∙ PLSk k θ υ (λ y → t ((fst y , FreeFam.Rep {W = Sk k (fst y) k} {S = ⊥} ⊥-elim) , snd y)) (D , ℓ)
