{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- An object type restricted to a face is the object type of any data that
-- agree with the restricted data, face by face.
--
-- Skeleta are never unfolded: every label is compared as a coercion of the
-- other side's.
--
-- Over two arbitrary nerves (Nerve.Base.Nerve) N₁ = (X₁, g₁, gc₁, cmp₁)
-- at arity d and N₂ at arity d', and any face τ : Δ^{d'} → Δ^d:
--
--   rO hV hE hT : Cv ε (RτD (N₁.O) [ιε]) (N₂.O)
--
-- given, at every face σ of Δ^{d'} of dimension ≤ 2, the raw data of N₁
-- at τ ⊙ σ and of N₂ at σ as one outer equality (Σ-packed):
--   hV  vertices   X₁ (τ ⊙ σ) ≡ᶠ X₂ σ;
--   hE  edges      the end types and the edge map g σ ν₁';
--   hT  2-faces    the three vertex types and the maps ισ σ e01, ισ σ e12.
-- Nothing else: gc never enters the tower, and cmp enters only through
-- trpc, along which any two proofs agree (trpc-c, outer K).
--
-- The labels are compared relationally, never by
-- unfolding a skeleton: the skeleton of the left side is ρD (φ ιε q),
-- that of the right side cvS e q, both levelwise coercions of q (dco-φ,
-- dco-cvS, dcoX-ρD), and each label is a type former (Lab: X; g a ≡ b;
-- TriO of trp, trpc) applied to coercions of q's labels (idt-c,
-- TriO-c, trp-c, trpc-c).  At a closed τ, hV, hE and hT hold by cases on
-- σ when the data agree on the nose (FaceRestriction.Step13).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; DSk)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS)
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-φ ; dco-cvS)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Model.Nerve.Coercions using (module PkgX)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dco→X ; dcoX-inv ; dcoX-∘)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)

private
  ₑ1 ₑ2 ₑ3 : ℕᵉ
  ₑ1 = suc zero
  ₑ2 = suc ₑ1
  ₑ3 = suc ₑ2

  v0 v1 v2 : Thᵉ ₑ1 ₑ3
  v0 = keep (skip (skip done))
  v1 = skip (keep (skip done))
  v2 = skip (skip (keep done))

  e01 e02 e12 : Thᵉ ₑ2 ₑ3
  e01 = keep (keep (skip done))
  e02 = keep (skip (keep done))
  e12 = skip (keep (keep done))

  w₀ w₁ : Thᵉ ₑ1 ₑ2
  w₀ = keep (skip done)
  w₁ = skip (keep done)

-- The packed raw data at an edge and at a 2-face.
Pk1 : Set₁
Pk1 = Σ Set (λ A → Σ Set (λ B → A → B))

Pk2 : Set₁
Pk2 = Σ Set (λ A₁ → Σ Set (λ A₂ → Σ Set (λ A₃ → Σ (A₁ → A₂) (λ _ → A₂ → A₃))))

------------------------------------------------------------------------
-- Type formers along coercions of every datum.

idt-c : {A A' B B' : Set} {f : A → B} {f' : A' → B'} {a : A} {b : B} {a' : A'} {b' : B'}
      → _≡ᶠ_ {A = Pk1} (A , (B , f)) (A' , (B' , f')) → CoeOf a' a → CoeOf b' b → (f a ≡ b) ≡ᶠ (f' a' ≡ b')
idt-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

TriO-c : {A₁ A₂ A₃ B₁ B₂ B₃ : Set} {ι₁ : A₁ → A₂} {ι₂ : A₂ → A₃} {κ₁ : B₁ → B₂} {κ₂ : B₂ → B₃}
         {o₁ : A₁} {o₂ : A₂} {o₃ : A₃} {o₁' : B₁} {o₂' : B₂} {o₃' : B₃}
         {p₁₂ : ι₁ o₁ ≡ o₂} {p₂₃ : ι₂ o₂ ≡ o₃} {p₁₃ : ι₂ (ι₁ o₁) ≡ o₃}
         {p₁₂' : κ₁ o₁' ≡ o₂'} {p₂₃' : κ₂ o₂' ≡ o₃'} {p₁₃' : κ₂ (κ₁ o₁') ≡ o₃'}
       → _≡ᶠ_ {A = Pk2} (A₁ , (A₂ , (A₃ , (ι₁ , ι₂)))) (B₁ , (B₂ , (B₃ , (κ₁ , κ₂))))
       → CoeOf o₁' o₁ → CoeOf o₂' o₂ → CoeOf o₃' o₃ → CoeOf p₁₂' p₁₂ → CoeOf p₂₃' p₂₃ → CoeOf p₁₃' p₁₃
       → ObjT.TriO ι₁ ι₂ p₁₂ p₂₃ p₁₃ ≡ᶠ ObjT.TriO κ₁ κ₂ p₁₂' p₂₃' p₁₃'
TriO-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

-- PkgX's moves of paths, across two families.
trp-c : {I J : SSet} (Xf : I → Set) (Yf : J → Set) {i i' j j' : I} {k k' l l' : J}
        (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (f₀ : k' ≡ᵉ k) (f₁ : l' ≡ᵉ l) (κ : Yf k → Yf l)
        {x₀ : Xf i'} {x₁ : Xf j'} {x₀' : Xf i} {x₁' : Xf j} {y₀ : Yf k'} {y₁ : Yf l'} {y₀' : Yf k} {y₁' : Yf l}
        (p₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (p₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') (q₀ : trᵉ Yf f₀ y₀ ≡ᶠ y₀') (q₁ : trᵉ Yf f₁ y₁ ≡ᶠ y₁')
        (p : ι x₀' ≡ x₁') (q : κ y₀' ≡ y₁')
      → CoeOf q p → CoeOf (PkgX.trp Yf f₀ f₁ κ q₀ q₁ q) (PkgX.trp Xf e₀ e₁ ι p₀ p₁ p)
trp-c Xf Yf reflᵉ reflᵉ ι reflᵉ reflᵉ κ reflᶠ reflᶠ reflᶠ reflᶠ p q c = c

trpc-c : {I J : SSet} (Xf : I → Set) (Yf : J → Set) {i j : I} {i' j' : J} {ι ι' : Xf i → Xf j} {κ κ' : Yf i' → Yf j'}
         (E : ι ≡ᶠ ι') (E' : κ ≡ᶠ κ') {x₀ : Xf i} {x₁ : Xf j} {y₀ : Yf i'} {y₁ : Yf j'} (r : ι x₀ ≡ x₁) (r' : κ y₀ ≡ y₁)
       → CoeOf r' r → CoeOf (PkgX.trpc Yf E' r') (PkgX.trpc Xf E r)
trpc-c Xf Yf reflᶠ reflᶠ r r' c = c

------------------------------------------------------------------------
-- The labels of two nerves, at related skeleta.

module NP {d₁ d₂ : ℕᵉ}
          (X₁ : Thᵉ ₑ1 (suc d₁) → Set)
          (g₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d₁)) (v : Thᵉ ₑ1 (suc m)) → X₁ (σ ⊙ᵉ ν₀ m) → X₁ (σ ⊙ᵉ v))
          (gc₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d₁)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₁ (σ ⊙ᵉ ν₀ m))
               → trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ v)) (g₁ σ (τ ⊙ᵉ v) x)
                 ≡ᶠ g₁ (σ ⊙ᵉ τ) v (trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g₁ σ (τ ⊙ᵉ ν₀ l) x)))
          (cmp₁ : Mv.CmpTy X₁ g₁)
          (X₂ : Thᵉ ₑ1 (suc d₂) → Set)
          (g₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d₂)) (v : Thᵉ ₑ1 (suc m)) → X₂ (σ ⊙ᵉ ν₀ m) → X₂ (σ ⊙ᵉ v))
          (gc₂ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d₂)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₂ (σ ⊙ᵉ ν₀ m))
               → trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ v)) (g₂ σ (τ ⊙ᵉ v) x)
                 ≡ᶠ g₂ (σ ⊙ᵉ τ) v (trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g₂ σ (τ ⊙ᵉ ν₀ l) x)))
          (cmp₂ : Mv.CmpTy X₂ g₂) where

  module N₁ = Nerve X₁ g₁ gc₁ cmp₁
  module N₂ = Nerve X₂ g₂ gc₂ cmp₂

  -- Packed raw data.
  PE₁ : Thᵉ ₑ2 (suc d₁) → Pk1
  PE₁ σ = X₁ (σ ⊙ᵉ ν₀ ₑ1) , (X₁ (σ ⊙ᵉ ν₁') , g₁ σ ν₁')

  PE₂ : Thᵉ ₑ2 (suc d₂) → Pk1
  PE₂ σ = X₂ (σ ⊙ᵉ ν₀ ₑ1) , (X₂ (σ ⊙ᵉ ν₁') , g₂ σ ν₁')

  PT₁ : Thᵉ ₑ3 (suc d₁) → Pk2
  PT₁ σ = X₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (X₁ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (X₁ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
          (Mv.ισ X₁ g₁ σ e01 , Mv.ισ X₁ g₁ σ e12)))

  PT₂ : Thᵉ ₑ3 (suc d₂) → Pk2
  PT₂ σ = X₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) , (X₂ (σ ⊙ᵉ (e01 ⊙ᵉ ν₁')) , (X₂ (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) ,
          (Mv.ισ X₂ g₂ σ e01 , Mv.ισ X₂ g₂ σ e12)))

  Lab1-rel : (σ₁ : Thᵉ ₑ2 (suc d₁)) (σ₂ : Thᵉ ₑ2 (suc d₂)) (s₁ : CS N1 (ε N1 {d₁}) σ₁) (s₂ : CS N1 (ε N1 {d₂}) σ₂)
             (t₁ t₂ : ⊤) (u : DSk N1 (ε N1) (N₁.O N1) σ₁ s₁) (v : DSk N1 (ε N1) (N₂.O N1) σ₂ s₂)
           → PE₁ σ₁ ≡ᶠ PE₂ σ₂
           → DCoX N1 {Γ = ε N1} {ε N1} {N₂.O N1} {N₁.O N1} {ₑ1} {σ₂} {σ₁} {s₂} {s₁} v u
           → N₁.Lab N1 σ₁ s₁ t₁ u ≡ᶠ N₂.Lab N1 σ₂ s₂ t₂ v
  Lab1-rel σ₁ σ₂ s₁ s₂ t₁ t₂ u v hE h = idt-c hE (sndᵉ h w₀) (sndᵉ h w₁)

  Lab2-rel : (σ₁ : Thᵉ ₑ3 (suc d₁)) (σ₂ : Thᵉ ₑ3 (suc d₂)) (s₁ : CS N2 (ε N2 {d₁}) σ₁) (s₂ : CS N2 (ε N2 {d₂}) σ₂)
             (t₁ t₂ : ⊤) (u : DSk N2 (ε N2) (N₁.O N2) σ₁ s₁) (v : DSk N2 (ε N2) (N₂.O N2) σ₂ s₂)
           → PT₁ σ₁ ≡ᶠ PT₂ σ₂
           → DCoX N2 {Γ = ε N2} {ε N2} {N₂.O N2} {N₁.O N2} {ₑ2} {σ₂} {σ₁} {s₂} {s₁} v u
           → N₁.Lab N2 σ₁ s₁ t₁ u ≡ᶠ N₂.Lab N2 σ₂ s₂ t₂ v
  Lab2-rel σ₁ σ₂ s₁ s₂ t₁ t₂ u v hT h =
    TriO-c hT (sndᵉ (fstᵉ h) v0) (sndᵉ (fstᵉ h) v1) (sndᵉ (fstᵉ h) v2)
           (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ h e01))
           (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ h e12))
           (trpc-c X₁ X₂ (cmp₁ σ₁) (cmp₂ σ₂) _ _ (trp-c X₁ X₂ _ _ _ _ _ _ _ _ _ _ _ _ (sndᵉ h e02)))

------------------------------------------------------------------------
-- Restriction of a nerve along a face.

module RN {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
          (X₁ : Thᵉ ₑ1 (suc d) → Set)
          (g₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X₁ (σ ⊙ᵉ ν₀ m) → X₁ (σ ⊙ᵉ v))
          (gc₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ' : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₁ (σ ⊙ᵉ ν₀ m))
               → trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ' v)) (g₁ σ (τ' ⊙ᵉ v) x)
                 ≡ᶠ g₁ (σ ⊙ᵉ τ') v (trᵉ X₁ (symᵉ (⊙ᵉ-assoc σ τ' (ν₀ l))) (g₁ σ (τ' ⊙ᵉ ν₀ l) x)))
          (cmp₁ : Mv.CmpTy X₁ g₁)
          (X₂ : Thᵉ ₑ1 (suc d') → Set)
          (g₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (v : Thᵉ ₑ1 (suc m)) → X₂ (σ ⊙ᵉ ν₀ m) → X₂ (σ ⊙ᵉ v))
          (gc₂ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (τ' : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : X₂ (σ ⊙ᵉ ν₀ m))
               → trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ' v)) (g₂ σ (τ' ⊙ᵉ v) x)
                 ≡ᶠ g₂ (σ ⊙ᵉ τ') v (trᵉ X₂ (symᵉ (⊙ᵉ-assoc σ τ' (ν₀ l))) (g₂ σ (τ' ⊙ᵉ ν₀ l) x)))
          (cmp₂ : Mv.CmpTy X₂ g₂) where

  open Restr τ
  open RP τ using (ιε₁ ; ιε₂ ; ιε₃)
  open RS τ using (dcoX-ρD₁ ; dcoX-ρD₂)
  open NP X₁ g₁ gc₁ cmp₁ X₂ g₂ gc₂ cmp₂

  HypV : SSet₁
  HypV = (σ : Thᵉ ₑ1 (suc d')) → X₁ (τ ⊙ᵉ σ) ≡ᶠ X₂ σ

  HypE : SSet₁
  HypE = (σ : Thᵉ ₑ2 (suc d')) → PE₁ (τ ⊙ᵉ σ) ≡ᶠ PE₂ σ

  HypT : SSet₁
  HypT = (σ : Thᵉ ₑ3 (suc d')) → PT₁ (τ ⊙ᵉ σ) ≡ᶠ PT₂ σ

  module _ (hV : HypV) (hE : HypE) (hT : HypT) where

    rO₁ : Cv N1 (ε N1 {d'}) (rx N1 ιε₁ (RτD₁ (ε N1) (N₁.O N1))) (N₂.O N1)
    rO₁ = ttᵉ ,ᵉ (λ σ s x q → hV σ)

    rO₂ : Cv N2 (ε N2 {d'}) (rx N2 ιε₂ (RτD₂ (ε N2) (N₁.O N2))) (N₂.O N2)
    rO₂ = rO₁ ,ᵉ
      (λ σ s x q →
        Lab1-rel (τ ⊙ᵉ σ) σ (cmS N1 ιε₁ σ s) s tt x
                 (D1.ρD₁ (ε N1) (N₁.O N1) σ (cmS N1 ιε₁ σ s) (φ N1 ιε₁ (RτD₁ (ε N1) (N₁.O N1)) σ s q))
                 (cvS N1 {d'} {ε N1} {rx N1 ιε₁ (RτD₁ (ε N1) (N₁.O N1))} {N₂.O N1} rO₁ σ s q)
                 (hE σ)
                 (dcoX-∘ N1 (dco→X N1 (dco-cvS N1 {d'} {ε N1} {rx N1 ιε₁ (RτD₁ (ε N1) (N₁.O N1))} {N₂.O N1} rO₁ σ s q))
                       (dcoX-∘ N1 (dcoX-inv N1 (dco→X N1 (dco-φ N1 ιε₁ (RτD₁ (ε N1) (N₁.O N1)) σ s q)))
                                  (dcoX-inv N1 (dcoX-ρD₁ (ε N1) (N₁.O N1) σ (cmS N1 ιε₁ σ s)
                                                         (φ N1 ιε₁ (RτD₁ (ε N1) (N₁.O N1)) σ s q))))))

    rO : Cv N3 (ε N3 {d'}) (rx N3 ιε₃ (RτD₃ (ε N3) (N₁.O N3))) (N₂.O N3)
    rO = rO₂ ,ᵉ
      (λ σ s x q →
        Lab2-rel (τ ⊙ᵉ σ) σ (cmS N2 ιε₂ σ s) s tt x
                 (D2.ρD₂ (ε N2) (N₁.O N2) σ (cmS N2 ιε₂ σ s) (φ N2 ιε₂ (RτD₂ (ε N2) (N₁.O N2)) σ s q))
                 (cvS N2 {d'} {ε N2} {rx N2 ιε₂ (RτD₂ (ε N2) (N₁.O N2))} {N₂.O N2} rO₂ σ s q)
                 (hT σ)
                 (dcoX-∘ N2 (dco→X N2 (dco-cvS N2 {d'} {ε N2} {rx N2 ιε₂ (RτD₂ (ε N2) (N₁.O N2))} {N₂.O N2} rO₂ σ s q))
                       (dcoX-∘ N2 (dcoX-inv N2 (dco→X N2 (dco-φ N2 ιε₂ (RτD₂ (ε N2) (N₁.O N2)) σ s q)))
                                  (dcoX-inv N2 (dcoX-ρD₂ (ε N2) (N₁.O N2) σ (cmS N2 ιε₂ σ s)
                                                         (φ N2 ιε₂ (RτD₂ (ε N2) (N₁.O N2)) σ s q))))))
