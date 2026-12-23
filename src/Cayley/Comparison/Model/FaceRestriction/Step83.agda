{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Localisation to a face, with the clauses for contexts, Π, identity types,
-- substitution into types, and the simplest substitutions proved.
--
-- This is Recursion applied to its first clauses; the module F5 states the
-- theorem for every context, type, object, substitution, and term.  The
-- remaining clauses are its parameters, in Recursion's order, and
-- OverModelData supplies them.
--
-- Instances are λs whose bodies are the spelled-out composites (never
-- a composite under a defined name), so that Rec's later parameter types,
-- after substitution, meet the generic lemmas' types syntactically.
-- Discharged:
--
--   contexts      ε: ιε₃ (FaceRestriction.Step04); ▷:
--                 FaceRestriction.Step45's step ι▷ ∘ (ι↑ ∘ χm eA); ▷o: the
--                 same step at O [!] along FaceRestriction.Step45.Obj.eAo
--                 (through FaceRestriction.Step31's dcO);
--   inverse       ιε⁻¹₃ with its round trips; FaceRestriction.Step45's
--                 St.Inv (y▷, sec▷, ret▷), also at O [!];
--   types         Id, Π, reindexing (FaceRestriction.Step46);
--   substitutions id, ε, ∘, wk, wko (FaceRestriction.Step47);
--   objects       os, oso (FaceRestriction.Step47).
--
-- Hypothesis on the model data (not a clause): eO, the face's object
-- tower against the restricted one (FaceRestriction.Step13.rOc at a chain's
-- closed face, as FaceRestriction.Step31 takes it).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step83 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Terms using (ext) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4 ; module Setup)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (module CtxStep)
open import Cayley.Comparison.Model.FaceRestriction.Step46 using (module TyG)
open import Cayley.Comparison.Model.FaceRestriction.Step47 using (module SubG)

module Asm {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
  (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp) (JNᴹ : IntM.JNTy O H)
  (O' : DTw N3 (εₜ N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
  (comp' : IntM.CompTy O' H') (compC' : IntM.CompCTy O' H' comp') (compN' : IntM.CompNTy O' H' comp')
  (JNᴹ' : IntM.JNTy O' H')
  (eO : Cv N3 (εₜ N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (εₜ N3) (fstᵉ O)))) where

  open Setup τ O H comp compC compN JNᴹ O' H' comp' compC' compN' JNᴹ'
  open Restr τ using (Rτ₃ ; RτD₃)
  open IX τ using (ι▷)
  open RP τ using (ιε₃ ; ιε⁻¹₃ ; ιε∘₃ ; ιε∘'₃)
  open CtxStep τ using (module St ; module Obj)
  open TyG τ using (t[]G ; tΠG ; tIdG)
  open SubG τ using (sidG ; sεG ; s∘G ; swkG ; oosG)
  open Syntax using (Obj)

  O₃ : DTw N3 (εₜ N3 {d})
  O₃ = fstᵉ O

  ι𝕆 : CMap N3 𝕆' (Rτ₃ 𝕆₃)
  ι𝕆 = CX.χ𝕆 τ O₃ O' eO

  module F5 = Rec ι𝕆 ιε₃
    (λ Γ A ι eA → cm∘ N3 (ι▷ (𝒞 Γ) (𝒯 A))
                       (cm∘ N3 (upm N3 ι (RτD₃ (𝒞 Γ) (𝒯 A))) (χm N3 {Γ = ⟦ Γ ⟧C'} {⟦ A ⟧T'} {rx N3 ι (RτD₃ (𝒞 Γ) (𝒯 A))} eA)))
    (λ Γ ι → cm∘ N3 (ι▷ (𝒞 Γ) (rx N3 (!m N3 (𝒞 Γ)) O₃))
                  (cm∘ N3 (upm N3 ι (RτD₃ (𝒞 Γ) (rx N3 (!m N3 (𝒞 Γ)) O₃)))
                       (χm N3 {Γ = ⟦ Γ ⟧C'} {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 ι (RτD₃ (𝒞 Γ) (rx N3 (!m N3 (𝒞 Γ)) O₃))}
                           (Obj.eAo O₃ O' eO ι))))
    ιε⁻¹₃ ιε∘'₃ ιε∘₃
    (λ Γ A ι ι⁻ sec ret eA →
       cm∘ N3 (cm∘ N3 (St.Inv.Chi ι {⟦ A ⟧T'} {𝒯 A} eA ι⁻ sec)
                      (cm∘ N3 (St.Inv.Ui ι {⟦ A ⟧T'} {𝒯 A} eA ι⁻ sec) (St.Inv.C ι {⟦ A ⟧T'} {𝒯 A} eA ι⁻ sec)))
              (St.Inv.Y ι {⟦ A ⟧T'} {𝒯 A} eA ι⁻ sec))
    (λ Γ A ι ι⁻ sec ret eA → St.Inv.sec▷ ι {⟦ A ⟧T'} {𝒯 A} eA ι⁻ sec)
    (λ Γ A ι ι⁻ sec ret eA → St.Inv.Ret.ret▷ ι {⟦ A ⟧T'} {𝒯 A} eA ι⁻ sec ret)
    (λ Γ ι ι⁻ sec ret →
       cm∘ N3 (cm∘ N3 (St.Inv.Chi ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι⁻ sec)
                      (cm∘ N3 (St.Inv.Ui ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι⁻ sec)
                              (St.Inv.C ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι⁻ sec)))
              (St.Inv.Y ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι⁻ sec))
    (λ Γ ι ι⁻ sec ret → St.Inv.sec▷ ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι⁻ sec)
    (λ Γ ι ι⁻ sec ret → St.Inv.Ret.ret▷ ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι⁻ sec ret)
    (λ Γ A s t ι eA hs ht → tIdG ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ s ⟧t'} {𝓉 s} hs {⟦ t ⟧t'} {𝓉 t} ht)
    (λ Γ A B ι eA eB → tΠG ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ B ⟧T'} {𝒯 B} eB)
    (λ Γ Δ A σ ιΓ ιΔ eA hσ → t[]G ιΓ ιΔ {⟦ A ⟧T'} {𝒯 A} eA {⟦ σ ⟧S'} {𝒮 σ} hσ)
    (λ Γ ι → sidG ι)
    (λ Δ ι → sεG ι)
    (λ Γ Δ Θ σ ρ ιΓ ιΔ ιΘ hσ hρ → s∘G ιΓ ιΔ ιΘ {⟦ σ ⟧S'} {𝒮 σ} hσ {⟦ ρ ⟧S'} {𝒮 ρ} hρ)
    (λ Γ A ι eA → swkG ι {⟦ A ⟧T'} {𝒯 A} eA)
    (λ Γ A x ι eA hx → oosG ι {⟦ A ⟧T'} {𝒯 A} eA ι𝕆 {⟦ x ⟧o'} {𝒪 x} hx)
    (λ Γ ι → swkG ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι))
    (λ Γ x ι hx → oosG ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) ι𝕆 {⟦ x ⟧o'} {𝒪 x} hx)
