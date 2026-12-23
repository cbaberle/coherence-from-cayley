{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- If A is determined by the first vertex of a face, and B by the face
-- without it, then the Π-type Π A B is determined by the face without it.
--
-- At a face σ (dimension ≥ 1) over γ, with any X and c : X → A-sections
-- over σ, the level-k square
--
--   Π-sections over σ     --∂ (moved along e)-->    Π-sections over σ∂ at s'
--        | w ↦ app∗ w (c x)                         | w' ↦ app∗ w' (c x)|∂
--   B-sections over (γ,c x) --∂ (moved along E x)--> B-sections over σ∂
--
-- (GSq: its targets moved along outer paths e, E x, so that the square of
-- lower parts one level up is again one of these, judgmentally) is a
-- pullback in the sense of Model.Uniqueness.Step03.Sq.Pb, for every outer
-- homotopy (Thm).  The induction (on k):
--   level 0      unit types (Pb-⊤);
--   level k+1    J on e; the E x are then loops, replaced by refl
--                (Pb-chgᶠ, outer K); Step, whose pieces are
--                  φ, χ               re-indexing along topᵉ ⊙ᵉ υ, then
--                                     dlab (reix-equiv, dlab-equiv),
--                  κ = coneΠ          an equivalence by FCΠ
--                                     (Uniqueness.Step04),
--                  the homotopies     inn of app∗-nat (suc k) and of Hcan;
--                                     ap fst of the first is the second
--                                     by outer K (inn-irr).
-- Hcan builds the homotopy of GSq from app∗-nat k (J on e, outer K).
--
-- FCrec, the property FC level by level:
--   FCrec (suc k) = FCrec k (lower part, fst ∘ c) × FCΠ,
-- FCΠ: at every cone face keep τ₁ (k-faces through σ's first vertex),
-- x ↦ c x restricted to it (lower skeleton, label) is an equivalence.
--
-- UC-Π:  FCrec K … c → (∀ x → UCat K (Γ ▷ A) B σ (γ , c x))
--        → UCat K Γ (Π A B) σ γ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ;
                               Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trF≡ ; trF-coe ; trG ; _∙ᶠ_ ; coe-trᶠ)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (⊤ₒ ; ext ; pairCS ; decresΣ ; labΣ)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; app∗ ; app∗-nat ; rp)
open import Cayley.Comparison.Model.JOnTuples using (topᵉ)
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; ×-equiv ; trG-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step04 using (module ConeΠ)
open import Cayley.Comparison.Model.Uniqueness.Step03

------------------------------------------------------------------------
-- Generic: transports along any index path, and re-indexing along topᵉ.

trG-equiv' : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
             {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t) {x : T i s} {x' : T j t}
             (px : trF T e p x ≡ᶠ x') {u : U i s} {u' : U j t} (pu : trF U e p u ≡ᶠ u')
           → isEquiv (trG G e p px pu)
trG-equiv' G reflᵉ p px pu = trG-equiv G p px pu

reix-equiv : {a b : ℕᵉ} {F G : Thᵉ a b → Set} (m : (υ : Thᵉ a b) → F (topᵉ b ⊙ᵉ υ) → G υ)
           → ((υ : Thᵉ a b) → isEquiv (m υ))
           → isEquiv (λ (S : ΠTh a b F) → tab {a} {b} {G} (λ υ → m υ (ix {a} {b} {F} S (topᵉ b ⊙ᵉ υ))))
reix-equiv {zero}  {zero}  m e = e done
reix-equiv {suc a} {zero}  m e = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
reix-equiv {zero}  {suc b} {F} {G} m e =
  reix-equiv {zero} {b} {λ θ → F (skip θ)} {λ θ → G (skip θ)} (λ θ → m (skip θ)) (λ θ → e (skip θ))
reix-equiv {suc a} {suc b} {F} {G} m e =
  ×-equiv _ _ (reix-equiv {a} {b} {λ θ → F (keep θ)} {λ θ → G (keep θ)} (λ θ → m (keep θ)) (λ θ → e (keep θ)))
              (reix-equiv {suc a} {b} {λ θ → F (skip θ)} {λ θ → G (skip θ)} (λ θ → m (skip θ)) (λ θ → e (skip θ)))

-- dlab is an equivalence.
dlab-equiv : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ))
             (Yk : (σ₀ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk k (fstᵉ Γ) Y₀ σ₀ s₀ → Set)
             {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ)
             (q : DSk k (fstᵉ Γ) Y₀ σ (LvlR.dec (sndᵉ Γ) σ s)) → isEquiv (dlab k Γ Y₀ Yk σ τ υ s q)
dlab-equiv k Γ Y₀ Yk σ τ υ s q =
  trG-equiv' {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) Y₀ i c} Yk
             (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (LvlR.lab-res (sndᵉ Γ) σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ Y₀ σ τ υ s q)

------------------------------------------------------------------------
-- FC in per-level form.

-- c x restricted to the cone face keep τ₁, as lower skeleton and label
-- (Model.Uniqueness.Step04.ConeΠ.cρ, without B).
cρ' : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
      (γ : CS (suc k) Γ σ) (X : Set) (c : X → DSk (suc k) Γ A σ γ) (τ₁ : Thᵉ k (suc n))
    → X → Σ (DSk k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ keep τ₁) (res k (fstᵉ Γ) σ (keep τ₁) (LvlR.dec (sndᵉ Γ) σ γ)))
            (sndᵉ A (σ ⊙ᵉ keep τ₁) (res k (fstᵉ Γ) σ (keep τ₁) (LvlR.dec (sndᵉ Γ) σ γ)) (LvlR.lab (sndᵉ Γ) σ γ (keep τ₁)))
cρ' k Γ A {n} σ γ X c τ₁ x =
    dres k (fstᵉ Γ) (fstᵉ A) σ (keep τ₁) (LvlR.dec (sndᵉ Γ) σ γ) (fst (c x))
  , ix {k} {suc n} {λ t → sndᵉ A (σ ⊙ᵉ keep t) (res k (fstᵉ Γ) σ (keep t) (LvlR.dec (sndᵉ Γ) σ γ)) (LvlR.lab (sndᵉ Γ) σ γ (keep t))
                                  (dres k (fstᵉ Γ) (fstᵉ A) σ (keep t) (LvlR.dec (sndᵉ Γ) σ γ) (fst (c x)))}
       (fst (snd (c x))) τ₁

FCrec : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ)
        (X : Set) (c : X → DSk k Γ A σ γ) → SSet
FCrec zero    Γ A σ γ X c = ⊤ₒ
FCrec (suc k) Γ A {n} σ γ X c =
  Σᵉ (FCrec k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ) X (λ x → fst (c x)))
     (λ _ → (τ₁ : Thᵉ k (suc n)) → isEquiv (cρ' k Γ A σ γ X c τ₁))

------------------------------------------------------------------------
-- The level-k square, its targets moved along outer paths.

module GSq (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A))
           {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) (X : Set) (c : X → DSk k Γ A σ γ)
           (s' : CS k Γ (σ ⊙ᵉ δ₀ n)) (e : res k Γ σ (δ₀ n) γ ≡ᶠ s') where

  cΠ : DSk k Γ (ΠT k Γ A B) σ γ → DSk k Γ (ΠT k Γ A B) (σ ⊙ᵉ δ₀ n) s'
  cΠ w = coeᶠ (apᶠ (DSk k Γ (ΠT k Γ A B) (σ ⊙ᵉ δ₀ n)) e) (∂ k Γ (ΠT k Γ A B) σ γ w)

  cA : DSk k Γ A σ γ → DSk k Γ A (σ ⊙ᵉ δ₀ n) s'
  cA q = coeᶠ (apᶠ (DSk k Γ A (σ ⊙ᵉ δ₀ n)) e) (∂ k Γ A σ γ q)

  u : (x : X) → DSk k Γ (ΠT k Γ A B) σ γ → DSk k (ext k Γ A) B σ (pairCS k Γ A σ γ (c x))
  u x w = app∗ k Γ A B σ γ w (c x)

  Tgt : X → SSet
  Tgt x = res k (ext k Γ A) σ (δ₀ n) (pairCS k Γ A σ γ (c x)) ≡ᶠ pairCS k Γ A (σ ⊙ᵉ δ₀ n) s' (cA (c x))

  module _ (E : (x : X) → Tgt x) where

    gE : (x : X) → DSk k (ext k Γ A) B σ (pairCS k Γ A σ γ (c x))
       → DSk k (ext k Γ A) B (σ ⊙ᵉ δ₀ n) (pairCS k Γ A (σ ⊙ᵉ δ₀ n) s' (cA (c x)))
    gE x b = coeᶠ (apᶠ (DSk k (ext k Γ A) B (σ ⊙ᵉ δ₀ n)) (E x)) (∂ k (ext k Γ A) B σ (pairCS k Γ A σ γ (c x)) b)

    u' : (x : X) → DSk k Γ (ΠT k Γ A B) (σ ⊙ᵉ δ₀ n) s'
       → DSk k (ext k Γ A) B (σ ⊙ᵉ δ₀ n) (pairCS k Γ A (σ ⊙ᵉ δ₀ n) s' (cA (c x)))
    u' x w' = app∗ k Γ A B (σ ⊙ᵉ δ₀ n) s' w' (cA (c x))

    HT : SSet
    HT = (x : X) (w : DSk k Γ (ΠT k Γ A B) σ γ) → gE x (u x w) ≡ᶠ u' x (cΠ w)

    PbG : HT → Set
    PbG Hf = Sq.Pb cΠ gE u u' (λ x w → inn (Hf x w))

-- The homotopy of the moved square, from app∗-nat (J on e, outer K).
Hcan : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A))
       {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) (X : Set) (c : X → DSk k Γ A σ γ)
       (s' : CS k Γ (σ ⊙ᵉ δ₀ n)) (e : res k Γ σ (δ₀ n) γ ≡ᶠ s') (E : (x : X) → GSq.Tgt k Γ A B σ γ X c s' e x)
     → GSq.HT k Γ A B σ γ X c s' e E
Hcan k {d} Γ A B {n} σ γ X c _ reflᶠ E x w =
     apᶠ (coeᶠ DE) (symᶠ (app∗-nat k Γ A B σ (δ₀ n) γ w (c x)))
  ∙ᶠ apᶠ (coeᶠ DE) (trF-coe F reflᵉ (rp k Γ A σ (δ₀ n) γ (c x)) Y)
  ∙ᶠ coe-trᶠ (trF≡ F reflᵉ (rp k Γ A σ (δ₀ n) γ (c x))) DE Y
  ∙ᶠ coe-irrᶠ (trᶠ (trF≡ F reflᵉ (rp k Γ A σ (δ₀ n) γ (c x))) DE) reflᶠ Y
  where
    F : (i : Thᵉ (suc n) (suc d)) → CS k (ext k Γ A) i → Set
    F i c' = DSk k (ext k Γ A) B i c'
    DE = apᶠ (DSk k (ext k Γ A) B (σ ⊙ᵉ δ₀ n)) (E x)
    Y = app∗ k Γ A B (σ ⊙ᵉ δ₀ n) (res k Γ σ (δ₀ n) γ) (∂ k Γ (ΠT k Γ A B) σ γ w) (∂ k Γ A σ γ (c x))

------------------------------------------------------------------------
-- One level up: the pieces of Step at level suc k.

module Lv (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
          {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS (suc k) Γ σ) (X : Set) (c : X → DSk (suc k) Γ A σ γ) where

  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  B₀ = fstᵉ B
  Π₀ = ΠT k Γ₀ A₀ B₀
  ΓA₀ = ext k Γ₀ A₀
  ΓA = ext (suc k) Γ A
  σ' = σ ⊙ᵉ δ₀ n
  γ₀ = LvlR.dec (sndᵉ Γ) σ γ
  γ' = res (suc k) Γ σ (δ₀ n) γ
  s₁ = LvlR.dec (sndᵉ Γ) σ' γ'

  c₀ : X → DSk k Γ₀ A₀ σ γ₀
  c₀ x = fst (c x)

  e₁ : res k Γ₀ σ (δ₀ n) γ₀ ≡ᶠ s₁
  e₁ = symᶠ (LvlR.dec-res (sndᵉ Γ) σ (δ₀ n) γ)

  E₁ : (x : X) → GSq.Tgt k Γ₀ A₀ B₀ σ γ₀ X c₀ s₁ e₁ x
  E₁ x = symᶠ (decresΣ k Γ A σ (δ₀ n) (γ , c x))

  H₁ : GSq.HT k Γ₀ A₀ B₀ σ γ₀ X c₀ s₁ e₁ E₁
  H₁ = Hcan k Γ₀ A₀ B₀ σ γ₀ X c₀ s₁ e₁ E₁

  module G₀ = GSq k Γ₀ A₀ B₀ σ γ₀ X c₀ s₁ e₁

  -- Π's top layer over σ (cone and base parts) and over σ'.
  FΠ : DSk k Γ₀ Π₀ σ γ₀ → Thᵉ (suc k) (suc (suc n)) → Set
  FΠ w τ = ΠF k Γ A B (σ ⊙ᵉ τ) (res k Γ₀ σ τ γ₀) (LvlR.lab (sndᵉ Γ) σ γ τ) (dres k Γ₀ Π₀ σ τ γ₀ w)

  CC SS : DSk k Γ₀ Π₀ σ γ₀ → Set
  CC w = ΠTh k (suc n) (λ τ₁ → FΠ w (keep τ₁))
  SS w = ΠTh (suc k) (suc n) (λ τ₁ → FΠ w (skip τ₁))

  FΠ₁ : DSk k Γ₀ Π₀ σ' s₁ → Thᵉ (suc k) (suc n) → Set
  FΠ₁ w' υ = ΠF k Γ A B (σ' ⊙ᵉ υ) (res k Γ₀ σ' υ s₁) (LvlR.lab (sndᵉ Γ) σ' γ' υ) (dres k Γ₀ Π₀ σ' υ s₁ w')

  SS₁ : DSk k Γ₀ Π₀ σ' s₁ → Set
  SS₁ w' = ΠTh (suc k) (suc n) (FΠ₁ w')

  -- B's top layer over (γ , c x) and over its base face.
  PP : X → Set
  PP x = DSk k ΓA₀ B₀ σ (pairCS k Γ₀ A₀ σ γ₀ (c₀ x))

  FB : (x : X) → PP x → Thᵉ (suc k) (suc (suc n)) → Set
  FB x p τ = sndᵉ B (σ ⊙ᵉ τ) (res k ΓA₀ σ τ (pairCS k Γ₀ A₀ σ γ₀ (c₀ x))) (labΣ k Γ A σ (γ , c x) τ)
                    (dres k ΓA₀ B₀ σ τ (pairCS k Γ₀ A₀ σ γ₀ (c₀ x)) p)

  DD TT : (x : X) → PP x → Set
  DD x p = ΠTh k (suc n) (λ τ₁ → FB x p (keep τ₁))
  TT x p = ΠTh (suc k) (suc n) (λ τ₁ → FB x p (skip τ₁))

  PP₁ : X → Set
  PP₁ x = DSk k ΓA₀ B₀ σ' (pairCS k Γ₀ A₀ σ' s₁ (G₀.cA (c₀ x)))

  FB₁ : (x : X) → PP₁ x → Thᵉ (suc k) (suc n) → Set
  FB₁ x p' υ = sndᵉ B (σ' ⊙ᵉ υ) (res k ΓA₀ σ' υ (pairCS k Γ₀ A₀ σ' s₁ (G₀.cA (c₀ x))))
                      (labΣ k Γ A σ' (γ' , dres (suc k) Γ A σ (δ₀ n) γ (c x)) υ)
                      (dres k ΓA₀ B₀ σ' υ (pairCS k Γ₀ A₀ σ' s₁ (G₀.cA (c₀ x))) p')

  TT₁ : (x : X) → PP₁ x → Set
  TT₁ x p' = ΠTh (suc k) (suc n) (FB₁ x p')

  -- The maps.
  φ : (w : DSk k Γ₀ Π₀ σ γ₀) → SS w → SS₁ (G₀.cΠ w)
  φ w S = tab {suc k} {suc n} {FΠ₁ (G₀.cΠ w)}
              (λ υ → dlab k Γ Π₀ (ΠF k Γ A B) σ (δ₀ n) υ γ w (ix {suc k} {suc n} {λ τ₁ → FΠ w (skip τ₁)} S (topᵉ (suc n) ⊙ᵉ υ)))

  eφ : (w : DSk k Γ₀ Π₀ σ γ₀) → isEquiv (φ w)
  eφ w = reix-equiv {suc k} {suc n} {λ τ₁ → FΠ w (skip τ₁)} {FΠ₁ (G₀.cΠ w)}
                    (λ υ → dlab k Γ Π₀ (ΠF k Γ A B) σ (δ₀ n) υ γ w) (λ υ → dlab-equiv k Γ Π₀ (ΠF k Γ A B) σ (δ₀ n) υ γ w)

  χ : (x : X) (p : PP x) → TT x p → TT₁ x (G₀.gE E₁ x p)
  χ x p T = tab {suc k} {suc n} {FB₁ x (G₀.gE E₁ x p)}
                (λ υ → dlab k ΓA B₀ (sndᵉ B) σ (δ₀ n) υ (γ , c x) p (ix {suc k} {suc n} {λ τ₁ → FB x p (skip τ₁)} T (topᵉ (suc n) ⊙ᵉ υ)))

  eχ : (x : X) (p : PP x) → isEquiv (χ x p)
  eχ x p = reix-equiv {suc k} {suc n} {λ τ₁ → FB x p (skip τ₁)} {FB₁ x (G₀.gE E₁ x p)}
                      (λ υ → dlab k ΓA B₀ (sndᵉ B) σ (δ₀ n) υ (γ , c x) p)
                      (λ υ → dlab-equiv k ΓA B₀ (sndᵉ B) σ (δ₀ n) υ (γ , c x) p)

  κ : (w : DSk k Γ₀ Π₀ σ γ₀) → CC w → (x : X) → DD x (G₀.u x w)
  κ w = ConeΠ.coneΠ k Γ A B σ γ X c w

  ρ : (x : X) (w : DSk k Γ₀ Π₀ σ γ₀) → CC w → SS w → TT x (G₀.u x w)
  ρ x w C S = snd (snd (app∗ (suc k) Γ A B σ γ (w , (C , S)) (c x)))

  ρ₁ : (x : X) (w' : DSk k Γ₀ Π₀ σ' s₁) → SS₁ w' → TT₁ x (G₀.u' E₁ x w')
  ρ₁ x w' S' = snd (app∗ (suc k) Γ A B σ' γ' (w' , S') (dres (suc k) Γ A σ (δ₀ n) γ (c x)))

  module W (fc : (τ₁ : Thᵉ k (suc n)) → isEquiv (cρ' k Γ A σ γ X c τ₁)) where

    module St = Step {X} G₀.cΠ (G₀.gE E₁) G₀.u (G₀.u' E₁) (λ x w → inn (H₁ x w))
                     {CC} {SS} {SS₁} {DD} {TT} {TT₁} φ eφ χ eχ κ (λ w → ConeΠ.coneΠ-equiv k Γ A B σ γ X c w fc) ρ ρ₁

    H⁰ : (x : X) (z : DSk (suc k) Γ (ΠT (suc k) Γ A B) σ γ) → St.ĝ x (St.û x z) ≡ᶠ St.û₁ x (St.ĥ z)
    H⁰ x z = symᶠ (app∗-nat (suc k) Γ A B σ (δ₀ n) γ z (c x))

    cp : (x : X) (z : DSk (suc k) Γ (ΠT (suc k) Γ A B) σ γ) → ap fst (inn (H⁰ x z)) ≡ inn (H₁ x (fst z))
    cp x z = ap-inn fst (H⁰ x z) ∙ inn-irr (apᶠ fst (H⁰ x z)) (H₁ x (fst z))

------------------------------------------------------------------------
-- The theorem: every moved level-k square is a pullback.

Thm : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (B : DTw k (ext k Γ A))
      {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS k Γ σ) (X : Set) (c : X → DSk k Γ A σ γ)
    → FCrec k Γ A σ γ X c
    → (s' : CS k Γ (σ ⊙ᵉ δ₀ n)) (e : res k Γ σ (δ₀ n) γ ≡ᶠ s') (E : (x : X) → GSq.Tgt k Γ A B σ γ X c s' e x)
      (Hf : GSq.HT k Γ A B σ γ X c s' e E) → GSq.PbG k Γ A B σ γ X c s' e E Hf
Thm zero    Γ A B σ γ X c fc s' e E Hf = Pb-⊤ _ _ _ _ _
Thm (suc k) Γ A B {n} σ γ X c fc _ reflᶠ E Hf =
  Pb-chgᶠ L.St.ĥ L.St.ĝ (GSq.gE (suc k) Γ A B σ γ X c _ reflᶠ E) L.St.û L.St.û₁ L.H⁰ Hf
          (λ x b → coe-irrᶠ (apᶠ (DSk (suc k) (ext (suc k) Γ A) B (σ ⊙ᵉ δ₀ n)) (E x)) reflᶠ
                            (∂ (suc k) (ext (suc k) Γ A) B σ (γ , c x) b))
          (L.St.step (λ x z → inn (L.H⁰ x z)) L.cp
                     (Thm k L₀.Γ₀ L₀.A₀ L₀.B₀ σ L₀.γ₀ X L₀.c₀ (fstᵉ fc) L₀.s₁ L₀.e₁ L₀.E₁ L₀.H₁))
  where
    module L₀ = Lv k Γ A B σ γ X c
    module L = L₀.W (sndᵉ fc)

------------------------------------------------------------------------
-- UC(Π A B).

UC-Π : (K : ℕᵉ) {d : ℕᵉ} (Γ : CTw K d) (A : DTw K Γ) (B : DTw K (ext K Γ A))
       {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (γ : CS K Γ σ) (X : Set) (c : X → DSk K Γ A σ γ)
     → FCrec K Γ A σ γ X c → ((x : X) → UCat K (ext K Γ A) B σ (pairCS K Γ A σ γ (c x)))
     → UCat K Γ (ΠT K Γ A B) σ γ
UC-Π K Γ A B {n} σ γ X c fc ucB =
  Sq.Pb-equiv (GSq.cΠ K Γ A B σ γ X c _ reflᶠ) (GSq.gE K Γ A B σ γ X c _ reflᶠ E) (GSq.u K Γ A B σ γ X c _ reflᶠ)
              (GSq.u' K Γ A B σ γ X c _ reflᶠ E) (λ x w → inn (Hcan K Γ A B σ γ X c _ reflᶠ E x w))
              (Thm K Γ A B σ γ X c fc _ reflᶠ E (Hcan K Γ A B σ γ X c _ reflᶠ E))
              (λ x → equiv-∘ _ _ (ucB x) (coe-equiv (apᶠ (DSk K (ext K Γ A) B (σ ⊙ᵉ δ₀ n)) (E x))))
  where
    E : (x : X) → GSq.Tgt K Γ A B σ γ X c (res K Γ σ (δ₀ n) γ) reflᶠ x
    E x = symᶠ (rp K Γ A σ (δ₀ n) γ (c x))
