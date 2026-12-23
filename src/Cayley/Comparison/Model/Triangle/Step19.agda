{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The J-term at a triangle, as one datum that pairs the model's J with the J
-- of the interpretation and of the naturality relations.
--
--   Jˢ   at a conversion D ≈ C [reflV a]: the model's Jcᴹ′ (whose label
--        at the closed triangle is Model.J's Jlab 2, the opaque Jlab2
--        of Model.JTriangles), Interp's three Jstd, NatI's three JR (as
--        Triangle.EdgeStatement's Jˢ at each edge, so that the projections
--        π01, π12, π02 are that Jˢ judgmentally), and NatTri's opaque JcT
--        (Triangles.J), whose body is JT on the restricted motives and the
--        base coerced along hapT of the triangle conversion.  It takes the
--        model's conversion and Interp's, NatI's and NatTri's (seven outer
--        equalities, as Triangle.Step09's coeˢ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step19 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; rxT)
open import Cayley.Comparison.Naturality.Triangles.J using (JcT)
open import Cayley.Correctness.Syntax.RelationalModel using (hap5 ; JR) renaming (rx to rxR)
import Cayley.Correctness.Syntax.Base as Sy
open import Cayley.Comparison.Model.Triangle.Statement

module FL2JS {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- The J-term at a conversion D ≈ C [reflV a].
  Jˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) (C : TyS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)) {D : TyS Γ}
       (e : M._≈ᴹ_ {cM Γ} (tM D) (tM (C [ reflVˢ a ]ˢ)))
       (e₁ : t₁ D Sy.≡ᶠ t₁ (C [ reflVˢ a ]ˢ)) (e₂ : t₂ D Sy.≡ᶠ t₂ (C [ reflVˢ a ]ˢ)) (e₃ : t₃ D Sy.≡ᶠ t₃ (C [ reflVˢ a ]ˢ))
       (e₁₂ : t₁₂ D Sy.≡ᶠ rxR e₁ e₂ (t₁₂ (C [ reflVˢ a ]ˢ))) (e₂₃ : t₂₃ D Sy.≡ᶠ rxR e₂ e₃ (t₂₃ (C [ reflVˢ a ]ˢ)))
       (e₁₃ : t₁₃ D Sy.≡ᶠ rxR e₁ e₃ (t₁₃ (C [ reflVˢ a ]ˢ)))
       (eᵀ : tT D Sy.≡ᶠ rxT e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ (tT (C [ reflVˢ a ]ˢ)))
     → TmS Γ D → TmS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) C
  Jˢ {Γ} {A} a C {D} e e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ eᵀ d =
    tmˢ (M.Jcᴹ′ {cM Γ} {tM A} {mM a} (tM C) {tM D} e (mM d))
        (λ x → Sy.Jstd (λ z r → t₁ C ((fst (fst x) , z) , r))
                       (Sy.coeᶠ (Sy.hap {F = t₁ D} {G = λ γ' → t₁ C ((γ' , m₁ a γ') , refl)} e₁ (fst (fst x)))
                                (m₁ d (fst (fst x)))) (snd x))
        (λ x → Sy.Jstd (λ z r → t₂ C ((fst (fst x) , z) , r))
                       (Sy.coeᶠ (Sy.hap {F = t₂ D} {G = λ γ' → t₂ C ((γ' , m₂ a γ') , refl)} e₂ (fst (fst x)))
                                (m₂ d (fst (fst x)))) (snd x))
        (λ x → Sy.Jstd (λ z r → t₃ C ((fst (fst x) , z) , r))
                       (Sy.coeᶠ (Sy.hap {F = t₃ D} {G = λ γ' → t₃ C ((γ' , m₃ a γ') , refl)} e₃ (fst (fst x)))
                                (m₃ d (fst (fst x)))) (snd x))
        (λ γ₁ γ₂ γᵣ →
          JR (t₁₂ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))) (m₁₂ a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)))
             (λ z r → t₁ C ((fst (fst γ₁) , z) , r)) (λ z r → t₂ C ((fst (fst γ₂) , z) , r))
             (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁' c₂' → t₁₂ C ((fst (fst γ₁) , z₁) , r₁) ((fst (fst γ₂) , z₂) , r₂) ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁' c₂')
             (Sy.coeᶠ (hap5 {R = t₁₂ D}
                            {R' = rxR e₁ e₂ (λ x₁ x₂ xᵣ → t₁₂ C ((x₁ , m₁ a x₁) , refl) ((x₂ , m₂ a x₂) , refl)
                                                                 ((xᵣ , m₁₂ a x₁ x₂ xᵣ) , refl))}
                            e₁₂ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (m₁ d (fst (fst γ₁))) (m₂ d (fst (fst γ₂))))
                      (m₁₂ d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))))
             (snd γ₁) (snd γ₂) (snd γᵣ))
        (λ γ₁ γ₂ γᵣ →
          JR (t₂₃ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))) (m₂₃ a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)))
             (λ z r → t₂ C ((fst (fst γ₁) , z) , r)) (λ z r → t₃ C ((fst (fst γ₂) , z) , r))
             (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁' c₂' → t₂₃ C ((fst (fst γ₁) , z₁) , r₁) ((fst (fst γ₂) , z₂) , r₂) ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁' c₂')
             (Sy.coeᶠ (hap5 {R = t₂₃ D}
                            {R' = rxR e₂ e₃ (λ x₁ x₂ xᵣ → t₂₃ C ((x₁ , m₂ a x₁) , refl) ((x₂ , m₃ a x₂) , refl)
                                                                 ((xᵣ , m₂₃ a x₁ x₂ xᵣ) , refl))}
                            e₂₃ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (m₂ d (fst (fst γ₁))) (m₃ d (fst (fst γ₂))))
                      (m₂₃ d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))))
             (snd γ₁) (snd γ₂) (snd γᵣ))
        (λ γ₁ γ₂ γᵣ →
          JR (t₁₃ A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))) (m₁₃ a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)))
             (λ z r → t₁ C ((fst (fst γ₁) , z) , r)) (λ z r → t₃ C ((fst (fst γ₂) , z) , r))
             (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁' c₂' → t₁₃ C ((fst (fst γ₁) , z₁) , r₁) ((fst (fst γ₂) , z₂) , r₂) ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁' c₂')
             (Sy.coeᶠ (hap5 {R = t₁₃ D}
                            {R' = rxR e₁ e₃ (λ x₁ x₂ xᵣ → t₁₃ C ((x₁ , m₁ a x₁) , refl) ((x₂ , m₃ a x₂) , refl)
                                                                 ((xᵣ , m₁₃ a x₁ x₂ xᵣ) , refl))}
                            e₁₃ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (m₁ d (fst (fst γ₁))) (m₃ d (fst (fst γ₂))))
                      (m₁₃ d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))))
             (snd γ₁) (snd γ₂) (snd γᵣ))
        (JcT {Γᵀ = cT Γ} {FA₁ = t₁ A} {FA₂ = t₂ A} {FA₃ = t₃ A} {RA₁₂ = t₁₂ A} {RA₂₃ = t₂₃ A} {RA₁₃ = t₁₃ A} (tT A)
             {a₁ = m₁ a} {a₂ = m₂ a} {a₃ = m₃ a} {a₁₂ = m₁₂ a} {a₂₃ = m₂₃ a} {a₁₃ = m₁₃ a} (mT a)
             {FC₁ = t₁ C} {FC₂ = t₂ C} {FC₃ = t₃ C} (t₁₂ C) (t₂₃ C) (t₁₃ C) (tT C)
             {FD₁ = t₁ D} {FD₂ = t₂ D} {FD₃ = t₃ D} {RD₁₂ = t₁₂ D} {RD₂₃ = t₂₃ D} {RD₁₃ = t₁₃ D} {TD = tT D}
             e₁ e₂ e₃ e₁₂ e₂₃ e₁₃ eᵀ
             {d₁ = m₁ d} {d₂ = m₂ d} {d₃ = m₃ d} {d₁₂ = m₁₂ d} {d₂₃ = m₂₃ d} {d₁₃ = m₁₃ d} (mT d))
