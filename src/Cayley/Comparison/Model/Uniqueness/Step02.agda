{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into a type preserves UC, the property that a value over a
-- face is determined by its restriction to the face without the first
-- vertex.
--
-- The same holds for the property that this restriction is an embedding.
--
--   φ-equiv       Model.Reindexing's boundary map φ : DSk (A [f]) σ s →
--                 DSk A σ (f s) is an equivalence at every level and
--                 face: the first layer is φ one level down followed by
--                 a coercion, the top layer is a tuple of trG coercions
--                 (mapTh-equiv, trG-equiv);
--   UC-rx, Emb-rx
--                 UCat and Emb∂ of A at (σ, f s) give the same of A [f] at
--                 (σ, s): φ-nat makes restriction along any face of σ
--                 commute with φ up to an outer coercion (transfer,
--                 transferE).
--
-- Generic lemmas: equiv-∘, equiv-cancelˡ, emb-htpy, emb-∘, emb-cancelˡ,
-- equiv→emb.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (apE ; ap-∘)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; cmS-res ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Statement

------------------------------------------------------------------------
-- Generic lemmas.

equiv-∘ : {A B C : Set} (f : A → B) (g : B → C) → isEquiv f → isEquiv g → isEquiv (λ a → g (f a))
equiv-∘ f g ef eg = snd ((f , ef) ● (g , eg))

equiv-cancelˡ : {A B C : Set} (f : A → B) (g : B → C) → isEquiv g → isEquiv (λ a → g (f a)) → isEquiv f
equiv-cancelˡ f g eg egf =
  isEquiv-htpy f (λ a → inv (g , eg) (g (f a))) (λ a → sym (inv-η (g , eg) (f a))) (snd ((_ , egf) ● ≃-sym (g , eg)))

equiv→emb : {A B : Set} (f : A → B) → isEquiv f → isEmb f
equiv→emb f ef x x' = snd (apE (f , ef) {x} {x'})

emb-htpy : {A B : Set} (F G : A → B) → ((a : A) → F a ≡ G a) → isEmb G → isEmb F
emb-htpy F G H eG = tr isEmb (sym (funext H)) eG

emb-∘ : {A B C : Set} (f : A → B) (g : B → C) → isEmb f → isEmb g → isEmb (λ a → g (f a))
emb-∘ f g ef eg x x' =
  isEquiv-htpy (ap (λ a → g (f a))) (λ p → ap g (ap f p)) (ap-∘ f g) (equiv-∘ (ap f) (ap g) (ef x x') (eg (f x) (f x')))

emb-cancelˡ : {A B C : Set} (f : A → B) (g : B → C) → isEquiv g → isEmb (λ a → g (f a)) → isEmb f
emb-cancelˡ f g eg egf x x' =
  equiv-cancelˡ (ap f) (ap g) (equiv→emb g eg (f x) (f x'))
                (isEquiv-htpy (λ p → ap g (ap f p)) (ap (λ a → g (f a))) (λ p → sym (ap-∘ f g p)) (egf x x'))

-- trF and trG along reflᵉ are equivalences.
trF-equiv : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i : I} {s t : S i} (p : trᵉ S reflᵉ s ≡ᶠ t)
          → isEquiv (trF F reflᵉ p)
trF-equiv F reflᶠ = qinv→isEquiv (λ x → x) (λ _ → refl) (λ _ → refl)

trG-equiv : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
            {i : I} {s t : S i} (p : trᵉ S reflᵉ s ≡ᶠ t) {x : T i s} {x' : T i t} (px : trF T reflᵉ p x ≡ᶠ x')
            {u : U i s} {u' : U i t} (pu : trF U reflᵉ p u ≡ᶠ u') → isEquiv (trG G reflᵉ p px pu)
trG-equiv G reflᶠ reflᶠ reflᶠ = qinv→isEquiv (λ x → x) (λ _ → refl) (λ _ → refl)

-- A tuple of equivalences, through tab and ix.
×-equiv : {A A' B B' : Set} (f : A → A') (g : B → B') → isEquiv f → isEquiv g → isEquiv (λ (z : A × B) → f (fst z) , g (snd z))
×-equiv f g ef eg =
  qinv→isEquiv (λ z → inv (f , ef) (fst z) , inv (g , eg) (snd z))
               (λ z → ap₂ _,_ (inv-η (f , ef) (fst z)) (inv-η (g , eg) (snd z)))
               (λ z → ap₂ _,_ (inv-ε (f , ef) (fst z)) (inv-ε (g , eg) (snd z)))
  where
    ap₂ : {A B C : Set} (h : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → h a b ≡ h a' b'
    ap₂ h refl refl = refl

mapTh-equiv : {a b : ℕᵉ} {F G : Thᵉ a b → Set} (h : (θ : Thᵉ a b) → F θ → G θ) → ((θ : Thᵉ a b) → isEquiv (h θ))
            → isEquiv (λ (Q : ΠTh a b F) → tab {a} {b} {G} (λ θ → h θ (ix {a} {b} {F} Q θ)))
mapTh-equiv {zero}  {zero}  h e = e _
mapTh-equiv {suc a} {zero}  h e = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
mapTh-equiv {zero}  {suc b} h e = mapTh-equiv {zero} {b} (λ θ → h (skip' θ)) (λ θ → e (skip' θ))
  where skip' = Cayley.Comparison.DependentSide.Tower.skip
mapTh-equiv {suc a} {suc b} {F} {G} h e =
  ×-equiv _ _ (mapTh-equiv {a} {b} (λ θ → h (Cayley.Comparison.DependentSide.Tower.keep θ)) (λ θ → e (Cayley.Comparison.DependentSide.Tower.keep θ)))
              (mapTh-equiv {suc a} {b} (λ θ → h (Cayley.Comparison.DependentSide.Tower.skip θ)) (λ θ → e (Cayley.Comparison.DependentSide.Tower.skip θ)))

-- A map of Σ-types, base and fibres equivalences.
Σ-equiv : {A A' : Set} {B : A → Set} {B' : A' → Set} (f : A → A') (g : (a : A) → B a → B' (f a))
        → isEquiv f → ((a : A) → isEquiv (g a)) → isEquiv (λ (z : Σ A B) → f (fst z) , g (fst z) (snd z))
Σ-equiv {B' = B'} f g ef eg = snd (Σ-fib' ● Σ-base' )
  where
    Σ-fib' = Σ-fibE (λ a → g a , eg a)
      where
        Σ-fibE : {A : Set} {B C : A → Set} → ((x : A) → B x ≃ C x) → Σ A B ≃ Σ A C
        Σ-fibE e = (λ z → fst z , fst (e (fst z)) (snd z))
                 , qinv→isEquiv (λ z → fst z , inv (e (fst z)) (snd z))
                                (λ z → ap (λ v → fst z , v) (inv-η (e (fst z)) (snd z)))
                                (λ z → ap (λ v → fst z , v) (inv-ε (e (fst z)) (snd z)))
    Σ-base' = Cayley.Foundations.Equivalences.Σ-base (f , ef) B'

------------------------------------------------------------------------
-- φ is an equivalence.

φ-equiv : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (s : CS k Δ σ) → isEquiv (φ k f A σ s)
φ-equiv zero    f A σ s = qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl)
φ-equiv (suc k) {d} f A {m} σ s =
  Σ-equiv (R.φ₁ σ s) (λ q Q → tab {suc k} {suc m} {R.GΓ σ (R.M.mS σ s) (R.φ₁ σ s q)}
                                    (λ τ → R.φL σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ)))
          (equiv-∘ (φ k (fstᵉ f) (fstᵉ A) σ (R.LΔ.dec σ s)) (coeᶠ _)
                   (φ-equiv k (fstᵉ f) (fstᵉ A) σ (R.LΔ.dec σ s)) (coe-equiv _))
          (λ q → mapTh-equiv {suc k} {suc m} {R.QF σ s q} {R.GΓ σ (R.M.mS σ s) (R.φ₁ σ s q)} (R.φL σ s q)
                   (λ τ → trG-equiv (sndᵉ A) (R.pp σ s τ) (R.M.mL-lab σ s τ (R.pp σ s τ)) (R.pq σ s q τ)))
  where
    module R = RxStep k (rx k) (φ k) (φ-nat k) f A

------------------------------------------------------------------------
-- Transfer along a commuting square of equivalences.

transfer : {X₁ Y₁ X₂ Y₂ : Set} (r₁ : X₁ → Y₁) (r₂ : X₂ → Y₂) (a : X₁ → X₂) (b : Y₁ → Y₂)
           → isEquiv a → isEquiv b → ((x : X₁) → b (r₁ x) ≡ r₂ (a x)) → isEquiv r₂ → isEquiv r₁
transfer r₁ r₂ a b ea eb H e₂ =
  equiv-cancelˡ r₁ b eb (isEquiv-htpy (λ x → b (r₁ x)) (λ x → r₂ (a x)) H (equiv-∘ a r₂ ea e₂))

transferE : {X₁ Y₁ X₂ Y₂ : Set} (r₁ : X₁ → Y₁) (r₂ : X₂ → Y₂) (a : X₁ → X₂) (b : Y₁ → Y₂)
            → isEquiv a → isEquiv b → ((x : X₁) → b (r₁ x) ≡ r₂ (a x)) → isEmb r₂ → isEmb r₁
transferE r₁ r₂ a b ea eb H e₂ =
  emb-cancelˡ r₁ b eb (emb-htpy (λ x → b (r₁ x)) (λ x → r₂ (a x)) H (emb-∘ a r₂ (equiv→emb a ea) e₂))

module Along (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
             (s : CS k Δ σ) where

  -- Restriction along any face τ of σ, transferred.
  module Face {l : ℕᵉ} (τ : Thᵉ (suc l) (suc m)) where
    b : DSk k Δ (rx k f A) (σ ⊙ᵉ τ) (res k Δ σ τ s) → DSk k Γ A (σ ⊙ᵉ τ) (res k Γ σ τ (cmS k f σ s))
    b y = trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (cmS-res k f σ τ s) (φ k f A (σ ⊙ᵉ τ) (res k Δ σ τ s) y)

    b-equiv : isEquiv b
    b-equiv = equiv-∘ (φ k f A (σ ⊙ᵉ τ) (res k Δ σ τ s)) _ (φ-equiv k f A (σ ⊙ᵉ τ) (res k Δ σ τ s))
                      (trF-equiv {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) (cmS-res k f σ τ s))

    sq : (q : DSk k Δ (rx k f A) σ s) → b (dres k Δ (rx k f A) σ τ s q) ≡ dres k Γ A σ τ (cmS k f σ s) (φ k f A σ s q)
    sq q = inn (φ-nat k f A σ τ s q)

    eq-rx : isEquiv (dres k Γ A σ τ (cmS k f σ s)) → isEquiv (dres k Δ (rx k f A) σ τ s)
    eq-rx = transfer (dres k Δ (rx k f A) σ τ s) (dres k Γ A σ τ (cmS k f σ s)) (φ k f A σ s) b
                     (φ-equiv k f A σ s) b-equiv sq

    emb-rx : isEmb (dres k Γ A σ τ (cmS k f σ s)) → isEmb (dres k Δ (rx k f A) σ τ s)
    emb-rx = transferE (dres k Δ (rx k f A) σ τ s) (dres k Γ A σ τ (cmS k f σ s)) (φ k f A σ s) b
                       (φ-equiv k f A σ s) b-equiv sq

UC-rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
        (s : CS k Δ σ) → UCat k Γ A σ (cmS k f σ s) → UCat k Δ (rx k f A) σ s
UC-rx k f A {n} σ s = Along.Face.eq-rx k f A σ s (δ₀ n)

Emb-rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
         (s : CS k Δ σ) → Emb∂ k Γ A σ (cmS k f σ s) → Emb∂ k Δ (rx k f A) σ s
Emb-rx k f A {n} σ s = Along.Face.emb-rx k f A σ s (δ₀ n)
