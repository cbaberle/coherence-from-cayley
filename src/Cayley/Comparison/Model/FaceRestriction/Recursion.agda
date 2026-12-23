{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restricting the interpretation of the language to a face gives the
-- interpretation over that face, if each former of the language has a clause
-- that says so.
--
-- This is localisation, as one recursion over the language whose clauses are
-- parameters.  Two contexts are compared by a map ιC with an inverse, not by
-- an equality.
--
-- Over a face τ : Δ^{d'} → Δ^d, two models of Syntax.Base:
--
--   the original one, the simplicial model's interpretation at d and level
--   K = 4 (IntM.Interp {4} {d} O H comp compC compN JNᴹ), read at level 3
--   by fstᵉ (𝒞, 𝒯, 𝒪, 𝒮, 𝓉);
--   the face one, the interpretation at d' and K = 3
--   (IntM.Interp {3} {d'} O' H' comp' compC' compN' JNᴹ'; ⟦_⟧C' …).
--
-- Locality, as a pseudo-morphism in the simplicial model's own relations:
--
--   ιC Γ   : ⟦Γ⟧′ → Rτ (𝒞 Γ)                          (CMap)
--   ιT A   : ⟦A⟧′ ≈ (RτD (𝒯 A)) [ιC Γ]                 (Cv)
--   ιO x   : ι𝕆 ∘ ⟦x⟧′ ≈s Rτm (𝒪 x) ∘ ιC Γ             (Seq)
--   ιS σ   : ιC Γ ∘ ⟦σ⟧′ ≈s Rτm (𝒮 σ) ∘ ιC Δ           (Seq)
--   ιt t   : coe (ιT A) ⟦t⟧′ ≈t (RτS (𝓉 t)) [ιC Γ]      (TeqH)
--
-- by the interpretation's own recursion, every clause a module
-- parameter stated at the syntax (the goal's own spelling: the
-- interpretation applied to a constructor, with the inductive
-- hypotheses as arguments), so that the recursion is pure plumbing.
-- The clauses are discharged from model-level lemmas elsewhere
-- (FaceRestriction.Step45–Step82, assembled in FaceRestriction.Step83 by
-- partial application: the parameters are ordered with the discharged ones
-- first).  The inverse of ιC and its round trips (ιC⁻, secC, retC) are a
-- second recursion on contexts, over the clauses y▷, sec▷, ret▷ (and ε, ▷o).
--
-- No conversion clause: the statements for objects, substitutions and
-- terms never mention a conversion, and the two clauses that take one
-- (coe, Jc) take the two interpretations of it as independent
-- arguments (the simplicial model's coercions are irrelevant in the
-- conversion up to Teq: coeT-irr).  oL is not needed either: it only enters
-- conversions.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Recursion where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)

N4 : ℕᵉ
N4 = suc N3

module Setup {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
  (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp) (JNᴹ : IntM.JNTy O H)
  (O' : DTw N3 (εₜ N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
  (comp' : IntM.CompTy O' H') (compC' : IntM.CompCTy O' H' comp') (compN' : IntM.CompNTy O' H' comp')
  (JNᴹ' : IntM.JNTy O' H') where

  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RS τ using (RτS₃)
  open Syntax

  𝕆₃ : CTw N3 d
  𝕆₃ = ext N3 (εₜ N3) (fstᵉ O)
  𝕆' : CTw N3 d'
  𝕆' = ext N3 (εₜ N3) O'

  -- The face interpretation.
  ⟦_⟧C' : Con → CTw N3 d'
  ⟦ Γ ⟧C' = IntM.Interp.⟦_⟧C {N3} {d'} O' H' comp' compC' compN' JNᴹ' Γ
  ⟦_⟧T' : {Γ : Con} → Ty Γ → DTw N3 ⟦ Γ ⟧C'
  ⟦ A ⟧T' = IntM.Interp.⟦_⟧T {N3} {d'} O' H' comp' compC' compN' JNᴹ' A
  ⟦_⟧o' : {Γ : Con} → Obj Γ → CMap N3 ⟦ Γ ⟧C' 𝕆'
  ⟦ x ⟧o' = IntM.Interp.⟦_⟧o {N3} {d'} O' H' comp' compC' compN' JNᴹ' x
  ⟦_⟧S' : {Δ Γ : Con} → Sub Δ Γ → CMap N3 ⟦ Δ ⟧C' ⟦ Γ ⟧C'
  ⟦ σ ⟧S' = IntM.Interp.⟦_⟧S {N3} {d'} O' H' comp' compC' compN' JNᴹ' σ
  ⟦_⟧t' : {Γ : Con} {A : Ty Γ} → Tm Γ A → DSec N3 ⟦ Γ ⟧C' ⟦ A ⟧T'
  ⟦ t ⟧t' = IntM.Interp.⟦_⟧t {N3} {d'} O' H' comp' compC' compN' JNᴹ' t
  ⟦_⟧≈' : {Γ : Con} {A B : Ty Γ} → A ≈ B → Cv N3 ⟦ Γ ⟧C' ⟦ A ⟧T' ⟦ B ⟧T'
  ⟦ e ⟧≈' = IntM.Interp.⟦_⟧≈ {N3} {d'} O' H' comp' compC' compN' JNᴹ' e

  -- The original interpretation, at level 3.
  𝒞 : Con → CTw N3 d
  𝒞 Γ = fstᵉ (IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ)
  𝒯 : {Γ : Con} → Ty Γ → DTw N3 (𝒞 Γ)
  𝒯 A = fstᵉ (IntM.Interp.⟦_⟧T {N4} {d} O H comp compC compN JNᴹ A)
  𝒪 : {Γ : Con} → Obj Γ → CMap N3 (𝒞 Γ) 𝕆₃
  𝒪 x = fstᵉ (IntM.Interp.⟦_⟧o {N4} {d} O H comp compC compN JNᴹ x)
  𝒮 : {Δ Γ : Con} → Sub Δ Γ → CMap N3 (𝒞 Δ) (𝒞 Γ)
  𝒮 σ = fstᵉ (IntM.Interp.⟦_⟧S {N4} {d} O H comp compC compN JNᴹ σ)
  𝓉 : {Γ : Con} {A : Ty Γ} → Tm Γ A → DSec N3 (𝒞 Γ) (𝒯 A)
  𝓉 t = fstᵉ (IntM.Interp.⟦_⟧t {N4} {d} O H comp compC compN JNᴹ t)
  𝓔 : {Γ : Con} {A B : Ty Γ} → A ≈ B → Cv N3 (𝒞 Γ) (𝒯 A) (𝒯 B)
  𝓔 e = fstᵉ (IntM.Interp.⟦_⟧≈ {N4} {d} O H comp compC compN JNᴹ e)

  -- The comparison maps and the four relations, at the syntax.
  Cmp : Con → SSet
  Cmp Γ = CMap N3 ⟦ Γ ⟧C' (Rτ₃ (𝒞 Γ))

  TyR : {Γ : Con} → Cmp Γ → Ty Γ → SSet₁
  TyR {Γ} ι A = Cv N3 ⟦ Γ ⟧C' ⟦ A ⟧T' (rx N3 ι (RτD₃ (𝒞 Γ) (𝒯 A)))

  module _ (ι𝕆 : CMap N3 𝕆' (Rτ₃ 𝕆₃)) where

    ObjR : {Γ : Con} → Cmp Γ → Obj Γ → SSet
    ObjR ι x = Seq N3 (cm∘ N3 ι𝕆 ⟦ x ⟧o') (cm∘ N3 (Rτm₃ (𝒪 x)) ι)

  SubR : {Δ Γ : Con} → Cmp Γ → Cmp Δ → Sub Δ Γ → SSet
  SubR ιΓ ιΔ σ = Seq N3 (cm∘ N3 ιΓ ⟦ σ ⟧S') (cm∘ N3 (Rτm₃ (𝒮 σ)) ιΔ)

  TmR : {Γ : Con} (ι : Cmp Γ) {A : Ty Γ} → TyR ι A → Tm Γ A → SSet
  TmR {Γ} ι {A} eA t =
    TeqH N3 {Γ = ⟦ Γ ⟧C'} {⟦ A ⟧T'} {rx N3 ι (RτD₃ (𝒞 Γ) (𝒯 A))} eA ⟦ t ⟧t'
         (tx N3 ι (RτD₃ (𝒞 Γ) (𝒯 A)) (RτS₃ (𝒞 Γ) (𝒯 A) (𝓉 t)))

  ----------------------------------------------------------------------
  -- The recursion, over the clauses at the syntax.

  module Rec
    (ι𝕆 : CMap N3 𝕆' (Rτ₃ 𝕆₃))
    (xε  : Cmp ε)
    (x▷  : (Γ : Con) (A : Ty Γ) (ι : Cmp Γ) → TyR ι A → Cmp (Γ ▷ A))
    (x▷o : (Γ : Con) (ι : Cmp Γ) → Cmp (Γ ▷o))
    (yε    : CMap N3 (Rτ₃ (𝒞 ε)) ⟦ ε ⟧C')
    (secε  : Seq N3 (cm∘ N3 xε yε) (idm N3 (Rτ₃ (𝒞 ε))))
    (retε  : Seq N3 (cm∘ N3 yε xε) (idm N3 ⟦ ε ⟧C'))
    (y▷    : (Γ : Con) (A : Ty Γ) (ι : Cmp Γ) (ι⁻ : CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C')
             (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 (Rτ₃ (𝒞 Γ)))) (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 ⟦ Γ ⟧C'))
             (eA : TyR ι A) → CMap N3 (Rτ₃ (𝒞 (Γ ▷ A))) ⟦ Γ ▷ A ⟧C')
    (sec▷  : (Γ : Con) (A : Ty Γ) (ι : Cmp Γ) (ι⁻ : CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C')
             (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 (Rτ₃ (𝒞 Γ)))) (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 ⟦ Γ ⟧C'))
             (eA : TyR ι A) → Seq N3 (cm∘ N3 (x▷ Γ A ι eA) (y▷ Γ A ι ι⁻ sec ret eA)) (idm N3 (Rτ₃ (𝒞 (Γ ▷ A)))))
    (ret▷  : (Γ : Con) (A : Ty Γ) (ι : Cmp Γ) (ι⁻ : CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C')
             (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 (Rτ₃ (𝒞 Γ)))) (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 ⟦ Γ ⟧C'))
             (eA : TyR ι A) → Seq N3 (cm∘ N3 (y▷ Γ A ι ι⁻ sec ret eA) (x▷ Γ A ι eA)) (idm N3 ⟦ Γ ▷ A ⟧C'))
    (y▷o   : (Γ : Con) (ι : Cmp Γ) (ι⁻ : CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C')
             (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 (Rτ₃ (𝒞 Γ)))) (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 ⟦ Γ ⟧C'))
           → CMap N3 (Rτ₃ (𝒞 (Γ ▷o))) ⟦ Γ ▷o ⟧C')
    (sec▷o : (Γ : Con) (ι : Cmp Γ) (ι⁻ : CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C')
             (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 (Rτ₃ (𝒞 Γ)))) (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 ⟦ Γ ⟧C'))
           → Seq N3 (cm∘ N3 (x▷o Γ ι) (y▷o Γ ι ι⁻ sec ret)) (idm N3 (Rτ₃ (𝒞 (Γ ▷o)))))
    (ret▷o : (Γ : Con) (ι : Cmp Γ) (ι⁻ : CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C')
             (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 (Rτ₃ (𝒞 Γ)))) (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 ⟦ Γ ⟧C'))
           → Seq N3 (cm∘ N3 (y▷o Γ ι ι⁻ sec ret) (x▷o Γ ι)) (idm N3 ⟦ Γ ▷o ⟧C'))
    (tId  : (Γ : Con) (A : Ty Γ) (s t : Tm Γ A) (ι : Cmp Γ) (eA : TyR ι A) → TmR ι eA s → TmR ι eA t → TyR ι (Id A s t))
    (tΠ   : (Γ : Con) (A : Ty Γ) (B : Ty (Γ ▷ A)) (ι : Cmp Γ) (eA : TyR ι A) → TyR (x▷ Γ A ι eA) B → TyR ι (Π A B))
    (t[]  : (Γ Δ : Con) (A : Ty Γ) (σ : Sub Δ Γ) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ) → TyR ιΓ A → SubR ιΓ ιΔ σ → TyR ιΔ (A [ σ ]T))
    (sid  : (Γ : Con) (ι : Cmp Γ) → SubR ι ι (id {Γ}))
    (sε   : (Δ : Con) (ι : Cmp Δ) → SubR xε ι (ε {Δ}))
    (s∘   : (Γ Δ Θ : Con) (σ : Sub Δ Γ) (ρ : Sub Θ Δ) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ) (ιΘ : Cmp Θ)
          → SubR ιΓ ιΔ σ → SubR ιΔ ιΘ ρ → SubR ιΓ ιΘ (σ ∘ ρ))
    (swk  : (Γ : Con) (A : Ty Γ) (ι : Cmp Γ) (eA : TyR ι A) → SubR ι (x▷ Γ A ι eA) (wk {A = A}))
    (oos  : (Γ : Con) (A : Ty Γ) (x : Obj Γ) (ι : Cmp Γ) (eA : TyR ι A) → ObjR ι𝕆 ι x → ObjR ι𝕆 (x▷ Γ A ι eA) (os {A = A} x))
    (swko : (Γ : Con) (ι : Cmp Γ) → SubR ι (x▷o Γ ι) (wko {Γ}))
    (ooso : (Γ : Con) (x : Obj Γ) (ι : Cmp Γ) → ObjR ι𝕆 ι x → ObjR ι𝕆 (x▷o Γ ι) (oso x))
    (thom : (Γ : Con) (a b : Obj Γ) (ι : Cmp Γ) → ObjR ι𝕆 ι a → ObjR ι𝕆 ι b → TyR ι (hom a b))
    (tIdV : (Γ : Con) (A : Ty Γ) (a : Tm Γ A) (ι : Cmp Γ) (eA : TyR ι A) → TmR ι eA a → TyR (x▷ Γ A ι eA) (IdV A a))
    (tΠo  : (Γ : Con) (B : Ty (Γ ▷o)) (ι : Cmp Γ) → TyR (x▷o Γ ι) B → TyR ι (Πo B))
    (ooz  : (Γ : Con) (ι : Cmp Γ) → ObjR ι𝕆 (x▷o Γ ι) (oz {Γ}))
    (spm  : (Γ Δ : Con) (A : Ty Γ) (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T)) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ) (eA : TyR ιΓ A)
            (hσ : SubR ιΓ ιΔ σ) → TmR ιΔ (t[] Γ Δ A σ ιΓ ιΔ eA hσ) t → SubR (x▷ Γ A ιΓ eA) ιΔ (_,_ {A = A} σ t))
    (spmo : (Γ Δ : Con) (σ : Sub Δ Γ) (a : Obj Δ) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ)
          → SubR ιΓ ιΔ σ → ObjR ι𝕆 ιΔ a → SubR (x▷o Γ ιΓ) ιΔ (σ ,o a))
    (sup  : (Γ Δ : Con) (A : Ty Γ) (σ : Sub Δ Γ) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ) (eA : TyR ιΓ A) (hσ : SubR ιΓ ιΔ σ)
          → SubR (x▷ Γ A ιΓ eA) (x▷ Δ (A [ σ ]T) ιΔ (t[] Γ Δ A σ ιΓ ιΔ eA hσ)) (_↑ {A = A} σ))
    (supo : (Γ Δ : Con) (σ : Sub Δ Γ) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ) → SubR ιΓ ιΔ σ → SubR (x▷o Γ ιΓ) (x▷o Δ ιΔ) (σ ↑o))
    (sreflV : (Γ : Con) (A : Ty Γ) (a : Tm Γ A) (ι : Cmp Γ) (eA : TyR ι A) (ha : TmR ι eA a)
            → SubR (x▷ (Γ ▷ A) (IdV A a) (x▷ Γ A ι eA) (tIdV Γ A a ι eA ha)) ι (reflV {A = A} a))
    (mvz  : (Γ : Con) (A : Ty Γ) (ι : Cmp Γ) (eA : TyR ι A)
          → TmR (x▷ Γ A ι eA) (t[] Γ (Γ ▷ A) A wk ι (x▷ Γ A ι eA) eA (swk Γ A ι eA)) (vz {A = A}))
    (m[]  : (Γ Δ : Con) (A : Ty Γ) (t : Tm Γ A) (σ : Sub Δ Γ) (ιΓ : Cmp Γ) (ιΔ : Cmp Δ) (eA : TyR ιΓ A)
            (hσ : SubR ιΓ ιΔ σ) → TmR ιΓ eA t → TmR ιΔ (t[] Γ Δ A σ ιΓ ιΔ eA hσ) (t [ σ ]t))
    (mlam : (Γ : Con) (A : Ty Γ) (B : Ty (Γ ▷ A)) (t : Tm (Γ ▷ A) B) (ι : Cmp Γ) (eA : TyR ι A)
            (eB : TyR (x▷ Γ A ι eA) B) → TmR (x▷ Γ A ι eA) eB t → TmR ι (tΠ Γ A B ι eA eB) (lam t))
    (munlam : (Γ : Con) (A : Ty Γ) (B : Ty (Γ ▷ A)) (t : Tm Γ (Π A B)) (ι : Cmp Γ) (eA : TyR ι A)
              (eB : TyR (x▷ Γ A ι eA) B) → TmR ι (tΠ Γ A B ι eA eB) t → TmR (x▷ Γ A ι eA) eB (unlam t))
    (mlamo : (Γ : Con) (B : Ty (Γ ▷o)) (t : Tm (Γ ▷o) B) (ι : Cmp Γ) (eB : TyR (x▷o Γ ι) B)
           → TmR (x▷o Γ ι) eB t → TmR ι (tΠo Γ B ι eB) (lamo t))
    (munlamo : (Γ : Con) (B : Ty (Γ ▷o)) (t : Tm Γ (Πo B)) (ι : Cmp Γ) (eB : TyR (x▷o Γ ι) B)
             → TmR ι (tΠo Γ B ι eB) t → TmR (x▷o Γ ι) eB (unlamo t))
    (mrfl : (Γ : Con) (A : Ty Γ) (a : Tm Γ A) (ι : Cmp Γ) (eA : TyR ι A) (ha : TmR ι eA a)
          → TmR ι (tId Γ A a a ι eA ha ha) (rfl a))
    (mJc  : (Γ : Con) (A : Ty Γ) (a : Tm Γ A) (C : Ty (Γ ▷ A ▷ IdV A a)) (D : Ty Γ) (e₀ : D ≈ C [ reflV a ]T) (b : Tm Γ D)
            (ι : Cmp Γ) (eA : TyR ι A) (ha : TmR ι eA a)
            (eC : TyR (x▷ (Γ ▷ A) (IdV A a) (x▷ Γ A ι eA) (tIdV Γ A a ι eA ha)) C) (eD : TyR ι D)
          → TmR ι eD b → TmR (x▷ (Γ ▷ A) (IdV A a) (x▷ Γ A ι eA) (tIdV Γ A a ι eA ha)) eC (Jc C e₀ b))
    (mcoe : (Γ : Con) (A B : Ty Γ) (e : A ≈ B) (t : Tm Γ A) (ι : Cmp Γ) (eA : TyR ι A) (eB : TyR ι B)
          → TmR ι eA t → TmR ι eB (coe e t))
    (mcomp : (Γ : Con) (a b c : Obj Γ) (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (ι : Cmp Γ)
             (ha : ObjR ι𝕆 ι a) (hb : ObjR ι𝕆 ι b) (hc : ObjR ι𝕆 ι c)
           → TmR ι (thom Γ b c ι hb hc) s → TmR ι (thom Γ a b ι ha hb) t → TmR ι (thom Γ a c ι ha hc) (s · t))
    where

    ιC : (Γ : Con) → Cmp Γ
    ιT : {Γ : Con} (A : Ty Γ) → TyR (ιC Γ) A
    ιO : {Γ : Con} (x : Obj Γ) → ObjR ι𝕆 (ιC Γ) x
    ιS : {Δ Γ : Con} (σ : Sub Δ Γ) → SubR (ιC Γ) (ιC Δ) σ
    ιt : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) → TmR (ιC Γ) (ιT A) t

    ιC ε       = xε
    ιC (Γ ▷ A) = x▷ Γ A (ιC Γ) (ιT A)
    ιC (Γ ▷o)  = x▷o Γ (ιC Γ)

    ιT (hom {Γ} a b)       = thom Γ a b (ιC Γ) (ιO a) (ιO b)
    ιT (Id {Γ} A s t)      = tId Γ A s t (ιC Γ) (ιT A) (ιt s) (ιt t)
    ιT (IdV {Γ} A a)       = tIdV Γ A a (ιC Γ) (ιT A) (ιt a)
    ιT (Π {Γ} A B)         = tΠ Γ A B (ιC Γ) (ιT A) (ιT B)
    ιT (Πo {Γ} B)          = tΠo Γ B (ιC Γ) (ιT B)
    ιT (_[_]T {Γ} {Δ} A σ) = t[] Γ Δ A σ (ιC Γ) (ιC Δ) (ιT A) (ιS σ)

    ιO (oz {Γ})       = ooz Γ (ιC Γ)
    ιO (os {Γ} {A} x) = oos Γ A x (ιC Γ) (ιT A) (ιO x)
    ιO (oso {Γ} x)    = ooso Γ x (ιC Γ) (ιO x)

    ιS (id {Γ})              = sid Γ (ιC Γ)
    ιS (ε {Δ})               = sε Δ (ιC Δ)
    ιS (_∘_ {Γ} {Δ} {Θ} σ ρ) = s∘ Γ Δ Θ σ ρ (ιC Γ) (ιC Δ) (ιC Θ) (ιS σ) (ιS ρ)
    ιS (wk {Γ} {A})          = swk Γ A (ιC Γ) (ιT A)
    ιS (wko {Γ})             = swko Γ (ιC Γ)
    ιS (_,_ {Γ} {Δ} {A} σ t) = spm Γ Δ A σ t (ιC Γ) (ιC Δ) (ιT A) (ιS σ) (ιt t)
    ιS (_,o_ {Γ} {Δ} σ a)    = spmo Γ Δ σ a (ιC Γ) (ιC Δ) (ιS σ) (ιO a)
    ιS (_↑ {Γ} {Δ} {A} σ)    = sup Γ Δ A σ (ιC Γ) (ιC Δ) (ιT A) (ιS σ)
    ιS (_↑o {Γ} {Δ} σ)       = supo Γ Δ σ (ιC Γ) (ιC Δ) (ιS σ)
    ιS (reflV {Γ} {A} a)     = sreflV Γ A a (ιC Γ) (ιT A) (ιt a)

    ιt (vz {Γ} {A})                = mvz Γ A (ιC Γ) (ιT A)
    ιt (_[_]t {Γ} {Δ} {A} t σ)     = m[] Γ Δ A t σ (ιC Γ) (ιC Δ) (ιT A) (ιS σ) (ιt t)
    ιt (lam {Γ} {A} {B} t)         = mlam Γ A B t (ιC Γ) (ιT A) (ιT B) (ιt t)
    ιt (unlam {Γ} {A} {B} t)       = munlam Γ A B t (ιC Γ) (ιT A) (ιT B) (ιt t)
    ιt (lamo {Γ} {B} t)            = mlamo Γ B t (ιC Γ) (ιT B) (ιt t)
    ιt (unlamo {Γ} {B} t)          = munlamo Γ B t (ιC Γ) (ιT B) (ιt t)
    ιt (rfl {Γ} {A} a)             = mrfl Γ A a (ιC Γ) (ιT A) (ιt a)
    ιt (Jc {Γ} {A} {a} C {D} e₀ b) = mJc Γ A a C D e₀ b (ιC Γ) (ιT A) (ιt a) (ιT C) (ιT D) (ιt b)
    ιt (coe {Γ} {A} {B} e t)       = mcoe Γ A B e t (ιC Γ) (ιT A) (ιT B) (ιt t)
    ιt (_·_ {Γ} {a} {b} {c} s t)   = mcomp Γ a b c s t (ιC Γ) (ιO a) (ιO b) (ιO c) (ιt s) (ιt t)

    -- The inverse of ιC and its round trips, by recursion on contexts.

    ιC⁻ : (Γ : Con) → CMap N3 (Rτ₃ (𝒞 Γ)) ⟦ Γ ⟧C'
    secC : (Γ : Con) → Seq N3 (cm∘ N3 (ιC Γ) (ιC⁻ Γ)) (idm N3 (Rτ₃ (𝒞 Γ)))
    retC : (Γ : Con) → Seq N3 (cm∘ N3 (ιC⁻ Γ) (ιC Γ)) (idm N3 ⟦ Γ ⟧C')

    ιC⁻ ε       = yε
    ιC⁻ (Γ ▷ A) = y▷ Γ A (ιC Γ) (ιC⁻ Γ) (secC Γ) (retC Γ) (ιT A)
    ιC⁻ (Γ ▷o)  = y▷o Γ (ιC Γ) (ιC⁻ Γ) (secC Γ) (retC Γ)

    secC ε       = secε
    secC (Γ ▷ A) = sec▷ Γ A (ιC Γ) (ιC⁻ Γ) (secC Γ) (retC Γ) (ιT A)
    secC (Γ ▷o)  = sec▷o Γ (ιC Γ) (ιC⁻ Γ) (secC Γ) (retC Γ)

    retC ε       = retε
    retC (Γ ▷ A) = ret▷ Γ A (ιC Γ) (ιC⁻ Γ) (secC Γ) (retC Γ) (ιT A)
    retC (Γ ▷o)  = ret▷o Γ (ιC Γ) (ιC⁻ Γ) (secC Γ) (retC Γ)
