{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The explicit comparison in dimension 1, at one edge of a cone, depends
-- only on the restricted vertex labels, the restricted boundary, and a path.
--
--   face₀, ixE, compatG   Assembly.Degrees01's private face step at
--                         dimension 0, its lookup, and compat, the latter
--                         for any target [m] (Assembly.Degrees01 states it
--                         at [1]);
--   GenFace.Ψ, face-β     Face.face as an opaque function of the step's
--                         readings at the face; equal on forward maps by
--                         refl over a generic step;
--   Φ, face₁-β            S₁'s face step at an edge θ of [n] reads θ
--                         and the cone c only through the restricted
--                         vertex labelling cθ, the restricted boundary r
--                         and a path π : r ≡ eS₁ cθ (forward maps);
--   Φ-nat                 so it commutes with transport along paths in
--                         (cθ, r, π) (J), given the square of π's.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; trE)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝)
open import Cayley.Comparison.DependentSide.Layers using (Rel ; RelT ; FFL)
open import Cayley.Comparison.Assembly.FaceStep using (faceAt)
open import Cayley.Comparison.Assembly.Interface
open import Cayley.Comparison.Assembly.Peeling using (Σ⊤)
open import Cayley.Comparison.Assembly.Degrees01 using (T₀ ; P₀ ; S₀ ; T₁ ; P₁ ; S₁ ; Data₁ ; pathsContr)

------------------------------------------------------------------------
-- Face.face, as a function of the readings of the step at the face (Ψ,
-- opaque): over a generic step S it is Ψ by refl (nothing evaluates, S
-- being a variable); its instances are then substitutions.  Compared at
-- S₁ directly, the two spellings evaluated the paths of the final
-- transport, past 8 GB.

module GenFace (k : ℕᵉ) {C : Set₁} {CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set} (e : C ≃ Dep< k)
               (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (fst e L) n)
               {C' : Set₁} (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k ≤r)
               (S : StepS k C CS e eS C' pL pX pC) where

  -- Every name spelled in full (no module copies: a copy's head differs,
  -- and the checker then evaluates both sides, past 8 GB).
  opaque
    Ψ : (L' : C') (Dt : pX L' → Set) (Kθ : RelT (StepS.nL S (pL L')) (StepS.TL S (pL L')))
        (dEt : (t : pX L') → Dt t ≃ Rel (StepS.nL S (pL L')) (StepS.TL S (pL L')) Kθ (fst (StepS.lay S (pL L')) (pC L' t)))
        (ff : FFL (StepS.nL S (pL L')) (StepS.TL S (pL L')) Kθ) (r : Sk k (fst e (pL L')) k)
        (ρ : Rel (StepS.nL S (pL L')) (StepS.TL S (pL L')) Kθ (fst (StepS.lay S (pL L')) (inv (eS (pL L') k ≤r) r)))
      → Σ (pX L') Dt ≃ Face.Qf k e eS pL pX pC S L' r
    Ψ L' Dt Kθ dEt ff r ρ =
        Σ-fib (λ t → dEt t)
      ● Σ-fib (λ t → trE (λ b → Rel _ _ Kθ (fst (StepS.lay S (pL L')) b)) (sym (inv-η (eS (pL L') k ≤r) (pC L' t))))
      ● Σ-base (Face.E k e eS pL pX pC S L') (λ bq → Rel _ _ Kθ (fst (≃-sym (eS (pL L') k ≤r) ● StepS.lay S (pL L')) (fst bq)))
      ● faceAt (StepS.nL S (pL L')) (StepS.TL S (pL L')) (≃-sym (eS (pL L') k ≤r) ● StepS.lay S (pL L'))
               (Face.Qf k e eS pL pX pC S L') Kθ ff (fst (StepS.lay S (pL L')) (inv (eS (pL L') k ≤r) r)) ρ
      ● trE (Face.Qf k e eS pL pX pC S L')
            (ap (fst (eS (pL L') k ≤r)) (inv-η (StepS.lay S (pL L')) (inv (eS (pL L') k ≤r) r)) ∙ inv-ε (eS (pL L') k ≤r) r)

    face-β : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS (pL L') n (≤p h))
           → fst (Face.face k e eS pL pX pC S L' n h θ c)
           ≡ fst (Ψ L' (StepS.D S L' n h ⌜ θ ⌝ c) (StepS.K S L' n h ⌜ θ ⌝ c) (StepS.dE S L' n h ⌜ θ ⌝ c)
                    (StepS.ffl S L' n h ⌜ θ ⌝ c)
                    (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c)) (StepS.centre S L' n h θ c))
    face-β L' n h θ c = refl

------------------------------------------------------------------------
-- Dimension 0 (Assembly.Degrees01's private face₀, Q₀, ixE, faceIndep).

e₁ : Set ≃ Dep< (suc zero)
e₁ = e< (suc zero) T₁

eS₁ : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) → (Th 1 ⌈ suc n ⌉ → X₀) ≃ Sk (suc zero) (fst e₁ X₀) n
eS₁ = eSk (suc zero) T₁

face₀ : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (θ : Thᵉ (suc zero) (suc n))
      → Σ X₀ (λ _ → ⊤) ≃ Face.Qf zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ tt
face₀ X₀ n h θ = Face.face zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ n h θ tt

Q₀ : (X₀ : Set) → Set
Q₀ X₀ = Face.Qf zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ tt

ixE : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (c : Th 1 ⌈ suc n ⌉ → X₀) (θ : Thᵉ (suc zero) (suc n))
    → ix {suc zero} {suc n} {λ _ → Q₀ X₀} (snd (fst (eS₁ X₀ n h) c)) θ ≡ fst (face₀ X₀ n h θ) (c ⌜ θ ⌝ , tt)
ixE X₀ n h c θ =
  Face.coneE-ix zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ n h tt
                (λ θ → c θ , tt) θ

-- compat at any target [m] (Assembly.Degrees01.compat is the case m = 1).
compatG : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (m : ℕᵉ) (h' : suc zero ≤ᵉ m)
          (θ : Thᵉ (suc m) (suc n)) (c : Th 1 ⌈ suc n ⌉ → X₀)
        → res (suc zero) (fst e₁ X₀) θ (fst (eS₁ X₀ n h) c) ≡ fst (eS₁ X₀ m h') (λ σ → c (⌜ θ ⌝ ⊙ σ))
compatG X₀ n h m h' θ c =
  ap (λ z → tt , z)
     (ΠTh-ext (suc zero) (suc m) {λ _ → Q₀ X₀} _ _ (λ τ →
          ≡ᶠ→≡ (ix-tab {suc zero} {suc m} {λ _ → Q₀ X₀}
                       (λ τ → ix {suc zero} {suc n} {λ _ → Q₀ X₀} (snd (fst (eS₁ X₀ n h) c)) (θ ⊙ᵉ τ)) τ)
        ∙ ixE X₀ n h c (θ ⊙ᵉ τ)
        ∙ ap (λ v → fst (face₀ X₀ n h (θ ⊙ᵉ τ)) (c v , tt)) (⌜⊙⌝ θ τ)
        ∙ refl
        ∙ sym (ixE X₀ m h' (λ σ → c (⌜ θ ⌝ ⊙ σ)) τ)))

------------------------------------------------------------------------
-- Dimension 1: S₁'s centre and face step.

module D1 (L : Data₁) where

  -- Spelled as Face.face spells them at S₁: the lower
  -- data as StepP.pL P₁ L in the face step, as fst L in S₁'s centre.
  X₀ : Set
  X₀ = fst L

  B : Set
  B = Sk (suc zero) (fst (e< (suc zero) T₁) (StepP.pL P₁ L)) (suc zero)

  E1f : (Th 1 2 → X₀) ≃ B
  E1f = eSk (suc zero) T₁ (fst L) (suc zero) ≤r

  Qf : B → Set
  Qf = Face.Qf (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁) {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L

  -- The data through an edge at a restricted vertex labelling cθ.
  Dc : (Th 1 2 → X₀) → Set
  Dc cθ = Σ (StepP.pX P₁ L) (λ t → (σ : Th 1 2) → snd (snd L) t σ ≡ cθ σ)

  -- The centre at a path π : r ≡ E1 cθ.
  r₀ : (cθ : Th 1 2 → X₀) (r : B) → r ≡ fst E1f cθ → (σ : Th 1 2) → inv E1f r σ ≡ cθ σ
  r₀ cθ r π = happly (ap (inv E1f) π ∙ inv-η E1f cθ)

  -- S₁'s readings at a face, as functions of the restricted labelling.
  Kc : (Th 1 2 → X₀) → RelT (StepS.nL S₁ (StepP.pL P₁ L)) (StepS.TL S₁ (StepP.pL P₁ L))
  Kc cθ = (λ b → (σ : Th 1 2) → b σ ≡ cθ σ) , (λ _ _ → tt₁)

  -- S₁'s face step, as a function of (cθ, r, π).
  Φ : (cθ : Th 1 2 → X₀) (r : B) (π : r ≡ fst E1f cθ) → Dc cθ ≃ Qf r
  Φ cθ r π = GenFace.Ψ (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁) {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L
               (λ t → (σ : Th 1 2) → snd (snd L) t σ ≡ cθ σ) (Kc cθ) (λ t → ≃-sym Σ⊤) (pathsContr cθ , (λ _ _ → tt))
               r (r₀ cθ r π , tt)

  face₁-β : (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) (θ : Thᵉ (suc (suc zero)) (suc n)) (c : Th 1 ⌈ suc n ⌉ → X₀)
          → fst (Face.face (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁) {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L n h θ c)
          ≡ fst (GenFace.Ψ (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁) {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L
               (λ t → (σ : Th 1 2) → snd (snd L) t σ ≡ c (⌜ θ ⌝ ⊙ σ)) (Kc (λ σ → c (⌜ θ ⌝ ⊙ σ))) (λ t → ≃-sym Σ⊤)
               (pathsContr (λ σ → c (⌜ θ ⌝ ⊙ σ)) , (λ _ _ → tt))
               (res (suc zero) (fst (e< (suc zero) T₁) (StepP.pL P₁ L)) θ (fst (eSk (suc zero) T₁ (StepP.pL P₁ L) n (≤p h)) c))
               (StepS.centre S₁ L n h θ c))
  face₁-β n h θ c = GenFace.face-β (suc zero) {Cᵀ (suc zero) T₁} {CSᵀ (suc zero) T₁} (e< (suc zero) T₁) (eSk (suc zero) T₁) {StepP.C' P₁} (StepP.pL P₁) (StepP.pX P₁) (StepP.pC P₁) S₁ L n h θ c

  -- Φ commutes with transport, given the square of the paths π.
  Φ-nat : {c₁ c₂ : Th 1 2 → X₀} (κ : c₁ ≡ c₂) {r₁ r₂ : B} (P : r₁ ≡ r₂)
          (π₁ : r₁ ≡ fst E1f c₁) (π₂ : r₂ ≡ fst E1f c₂) → π₁ ∙ ap (fst E1f) κ ≡ P ∙ π₂
        → (y : Dc c₁) → tr Qf P (fst (Φ c₁ r₁ π₁) y) ≡ fst (Φ c₂ r₂ π₂) (tr Dc κ y)
  Φ-nat refl refl π₁ π₂ sq y = ap (λ π → fst (Φ _ _ π) y) (sym (∙-unitʳ π₁) ∙ sq)
