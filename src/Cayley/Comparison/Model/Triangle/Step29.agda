{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the triangle, abstraction over an object, and its inverse, mean the
-- same in the model as in the ternary relation.
--
-- FL₂ is the agreement at the triangle (Triangle.Statement).
--
-- The model's lamo and unlamo are lam and unlam at O [!]
-- (Model.ClausesObjects), as the semantic ones are lamˢ and unlamˢ at O!ˢ Γ;
-- so their clauses are Triangle.Step27's and Triangle.Step28's at FL₂ of O!ˢ
-- Γ (Triangle.Step14.flO!), as at the edge (Triangle.Step04).
--
--   fllamo     FL₂ for lamˢ {Γ} {O!ˢ Γ} t;
--   flunlamo   FL₂ for unlamˢ {Γ} {O!ˢ Γ} t.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step29 where

open import Agda.Builtin.Sigma
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Statement
open import Cayley.Comparison.Model.Triangle.Step14 using (module FL2Ob)
open import Cayley.Comparison.Model.Triangle.Step27 using (module FL2Lam)
open import Cayley.Comparison.Model.Triangle.Step28 using (module FL2LamU)

module FL2LamO {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open FL2Ob ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flO!)
  open FL2Lam ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (fllam)
  open FL2LamU ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (flunlam)

  fllamo : {Γ : Cx} {B : TyS (Γ ▷oˢ)} {t : TmS (Γ ▷oˢ) B} → FLC Γ → FLT B → FLTm t → FLTm (lamˢ {Γ} {O!ˢ Γ} {B} t)
  fllamo {Γ} {B} {t} C TB Ft = fllam {Γ} {O!ˢ Γ} {B} {t} C (flO! {Γ}) TB Ft

  flunlamo : {Γ : Cx} {B : TyS (Γ ▷oˢ)} {t : TmS Γ (Πoˢ B)} → FLC Γ → FLT B → FLTm t → FLTm (unlamˢ {Γ} {O!ˢ Γ} {B} t)
  flunlamo {Γ} {B} {t} C TB Ft = flunlam {Γ} {O!ˢ Γ} {B} {t} C (flO! {Γ}) TB Ft
