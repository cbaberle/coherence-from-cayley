{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, the lifting of a substitution along an object means the
-- same in the model as in the ternary relation.
--
-- Through fl,o at the spelling of Model.ObjectPairing.upo's own arguments
-- (σ ∘ wk at O[!] and upm at !), so that the model's ↑o and the ,o it
-- unfolds to agree on the nose.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step31 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.Reindexing using (!m) renaming (rx to rxm)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step06 using (module FL2S1)
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
open import Cayley.Comparison.Model.Triangle.Step30 using (module FL2ObA)

module FL2ObU {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2S1 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl∘)
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flwko ; floz)
  open FL2ObA ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fl,o)

  σ↑ : {Γ Δ : Cx} → SubS Δ Γ → SubS (Δ ▷oˢ) Γ
  σ↑ {Γ} {Δ} σ =
    sb (cm∘ ₑ3 (sM σ) (wkm ₑ3 (cM Δ) (rxm ₑ3 (!m ₑ3 (cM Δ)) O₃)))
       (λ δ → s₁ σ (fst δ)) (λ δ → s₂ σ (fst δ)) (λ δ → s₃ σ (fst δ))
       (λ δ₁ δ₂ δᵣ → s₁₂ σ (fst δ₁) (fst δ₂) (fst δᵣ)) (λ δ₁ δ₂ δᵣ → s₂₃ σ (fst δ₁) (fst δ₂) (fst δᵣ))
       (λ δ₁ δ₂ δᵣ → s₁₃ σ (fst δ₁) (fst δ₂) (fst δᵣ))
       (λ δ₁ δ₂ δ₃ δ₁₂ δ₂₃ δ₁₃ δᵀ → sT σ (fst δ₁) (fst δ₂) (fst δ₃) (fst δ₁₂) (fst δ₂₃) (fst δ₁₃) (fst δᵀ))

  oz↑ : {Δ : Cx} → ObjS (Δ ▷oˢ)
  oz↑ {Δ} = ob (upm ₑ3 (!m ₑ3 (cM Δ)) O₃) snd snd snd (λ _ _ γᵣ → snd γᵣ) (λ _ _ γᵣ → snd γᵣ) (λ _ _ γᵣ → snd γᵣ)
               (λ _ _ _ _ _ _ γᵀ → snd γᵀ)

  fl↑o : {Γ Δ : Cx} {σ : SubS Δ Γ} → FLC Γ → FLC Δ → FLS σ → FLS (σ ↑oˢ)
  fl↑o {Γ} {Δ} {σ} CΓ CΔ Fσ =
    fl,o {Γ} {Δ ▷oˢ} {σ↑ σ} {oz↑ {Δ}} CΓ (fl∘ {Δ ▷oˢ} {Δ} {Γ} {σ} {wkoˢ {Δ}} Fσ (flwko {Δ} CΔ)) (floz {Δ} CΔ)
