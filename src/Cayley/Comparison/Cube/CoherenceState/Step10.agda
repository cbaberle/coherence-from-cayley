{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Over an extended context, the canonical side is the canonical side below,
-- paired with the cells and the top cell that the closure reads.
--
-- This holds for any closure over the data of a triangle of graphs.  It does
-- not hold by computation, since the reading of an extended context uses
-- function extensionality; but every label is determined, uniquely up to
-- outer equality, by its relation to the closure's own labels.
--
-- The canonical side at a context closure is its self-reading
-- (Readings.Step02.Self): lower data and third face.
--
--   ≅uniq       x ≅ᶠ y and x ≅ᶠ y′ at one type give y ≡ᶠ y′ (coe-irrᶠ);
--   U.all       lower data, cells, third face and top label related to
--               the same labels (CR, VR, ≅ᶠ, ≅ᶠ) are equal, as one
--               point of Σ (BC (Γ ▷ A)) (YC (Γ ▷ A)) (staged J);
--   canExt      at a full closure S of Γ ▷ A, read by any closure C′ of
--               Γ ▷ A: the canonical side of S is the pair of the canonical
--               side of fst S, the cells of bdyS (its type part read off a
--               level-2 part sq along P), and its third face with the top
--               label that S reads (Readings.Step16.topQ):
--                 (canLow S , canY S)
--                   ≡ᶠ (pack (canLow (fst S)) (cellB (bdyS …)) ,
--                       (canY (fst S) , topQ …));
--   canExt‴     the same at a context Γ′ outer-equal to Γ ▷ A (_≡¹_), a
--               closure S′ outer-equal to a closure S₀ of Γ ▷ A, and a
--               context closure sc outer-equal to fst S₀: an instance passes
--               Γ′, C′, S′ in its own spelling (Step11).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step10 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coe-irrᶠ ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ ; ≅fst ; ≅snd ; coe≅)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.Readings.Step01 using (module Bd)
open import Cayley.Comparison.Cube.Readings.Step02 using (module Rd)
import Cayley.Comparison.Cube.Readings.Step16 as TS0
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0

-- a value is determined by its relation to a fixed label
≅uniq : {X Y : Set} {x : X} {y y' : Y} → x ≅ᶠ y → x ≅ᶠ y' → y ≡ᶠ y'
≅uniq {x = x} (hᶠ p e) (hᶠ p' e') = trᶠ (symᶠ e) (trᶠ (coe-irrᶠ p p' x) e')

-- outer paths of inner points are inner paths
≡ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡ reflᶠ = refl

-- outer equality of outer data (FL₂'s contexts), and transport along it
data _≡¹_ {A : SSet₁} (x : A) : A → SSet₁ where
  refl¹ : x ≡¹ x

sym¹ : {A : SSet₁} {x y : A} → x ≡¹ y → y ≡¹ x
sym¹ refl¹ = refl¹

tr¹ : {A : SSet₁} (P : A → Set) {x y : A} → x ≡¹ y → P x → P y
tr¹ P refl¹ u = u

trans¹ : {A : SSet₁} {x y z : A} → x ≡¹ y → y ≡¹ z → x ≡¹ z
trans¹ refl¹ q = q

ap¹ : {A : SSet} {B : SSet₁} (f : A → B) {x y : A} → x ≡ᵉ y → f x ≡¹ f y
ap¹ f reflᵉ = refl¹

module G {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open Bd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module IdR ; module IdD)
  open Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module Self ; module SelfT ; CRtr ; VRtr)
  open TS0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (bdyS ; topQ)
  open TT0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (BC ; YC ; pack ; cellB ; canLow ; canY)

  ----------------------------------------------------------------------
  -- Everything from its relations, in stages (each stage's equalities
  -- make the next stage's values comparable).

  module U {Γ : Cx} (A : TyS Γ) (s : C2s Γ) (q : D2 A s) {Xl Xt : Set} (lab : Xl) (tp : Xt) where

    tup : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) (γ₃ : c₃ Γ) (γ₁₂ : c₁₂ Γ γ₁ γ₂) (γ₂₃ : c₂₃ Γ γ₂ γ₃) (γ₁₃ : c₁₃ Γ γ₁ γ₃)
          (b₁ : t₁ A γ₁) (b₂ : t₂ A γ₂) (b₃ : t₃ A γ₃)
          (b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) (b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) (b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃)
          (y : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃) → tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃
        → Σ (BC (Γ ▷ˢ A)) (YC (Γ ▷ˢ A))
    tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t =
      (pack A (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) (b₂ , b₃ , b₂₃ , b₁ , b₁₂ , b₁₃) , (y , t))

    sY : {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
         {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
         {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
         {y y' : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
         {t : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {t' : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y' b₁ b₂ b₃ b₁₂ b₂₃ b₁₃}
       → y ≡ᶠ y' → tp ≅ᶠ t → tp ≅ᶠ t'
       → tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t ≡ᶠ tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y' t'
    sY {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} {b₁} {b₂} {b₃} {b₁₂} {b₂₃} {b₁₃} {y} reflᶠ T T' =
      apᶠ (tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y) (≅uniq T T')

    sBE : {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
          {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
          {b₁₂ b₁₂' : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ b₂₃' : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ b₁₃' : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
          {y y' : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
          {t : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {t' : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y' b₁ b₂ b₃ b₁₂' b₂₃' b₁₃'}
        → b₁₂ ≡ᶠ b₁₂' → b₂₃ ≡ᶠ b₂₃' → b₁₃ ≡ᶠ b₁₃'
        → lab ≅ᶠ y → lab ≅ᶠ y' → tp ≅ᶠ t → tp ≅ᶠ t'
        → tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t ≡ᶠ tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂' b₂₃' b₁₃' y' t'
    sBE reflᶠ reflᶠ reflᶠ X X' T T' = sY (≅uniq X X') T T'

    sB : {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ} {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
         {b₁ b₁' : t₁ A γ₁} {b₂ b₂' : t₂ A γ₂} {b₃ b₃' : t₃ A γ₃}
         {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
         {b₁₂' : t₁₂ A γ₁ γ₂ γ₁₂ b₁' b₂'} {b₂₃' : t₂₃ A γ₂ γ₃ γ₂₃ b₂' b₃'} {b₁₃' : t₁₃ A γ₁ γ₃ γ₁₃ b₁' b₃'}
         {y y' : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃}
         {t : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {t' : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'}
       → b₁ ≡ᶠ b₁' → b₂ ≡ᶠ b₂' → b₃ ≡ᶠ b₃'
       → ev01 {A = A} q ≅ᶠ b₁₂ → ev01 {A = A} q ≅ᶠ b₁₂' → ev12 {A = A} q ≅ᶠ b₂₃ → ev12 {A = A} q ≅ᶠ b₂₃'
       → ev02 {A = A} q ≅ᶠ b₁₃ → ev02 {A = A} q ≅ᶠ b₁₃'
       → lab ≅ᶠ y → lab ≅ᶠ y' → tp ≅ᶠ t → tp ≅ᶠ t'
       → tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t ≡ᶠ tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁' b₂' b₃' b₁₂' b₂₃' b₁₃' y' t'
    sB reflᶠ reflᶠ reflᶠ w₁₂ w₁₂' w₂₃ w₂₃' w₁₃ w₁₃' X X' T T' =
      sBE (≅uniq w₁₂ w₁₂') (≅uniq w₂₃ w₂₃') (≅uniq w₁₃ w₁₃') X X' T T'

    sE : {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} {γ₃ : c₃ Γ}
         {γ₁₂ γ₁₂' : c₁₂ Γ γ₁ γ₂} {γ₂₃ γ₂₃' : c₂₃ Γ γ₂ γ₃} {γ₁₃ γ₁₃' : c₁₃ Γ γ₁ γ₃}
         {b₁ b₁' : t₁ A γ₁} {b₂ b₂' : t₂ A γ₂} {b₃ b₃' : t₃ A γ₃}
         {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
         {b₁₂' : t₁₂ A γ₁ γ₂ γ₁₂' b₁' b₂'} {b₂₃' : t₂₃ A γ₂ γ₃ γ₂₃' b₂' b₃'} {b₁₃' : t₁₃ A γ₁ γ₃ γ₁₃' b₁' b₃'}
         {y : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃} {y' : cT Γ γ₁ γ₂ γ₃ γ₁₂' γ₂₃' γ₁₃'}
         {t : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {t' : tT A γ₁ γ₂ γ₃ γ₁₂' γ₂₃' γ₁₃' y' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'}
       → γ₁₂ ≡ᶠ γ₁₂' → γ₂₃ ≡ᶠ γ₂₃' → γ₁₃ ≡ᶠ γ₁₃'
       → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → VR A s q b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'
       → lab ≅ᶠ y → lab ≅ᶠ y' → tp ≅ᶠ t → tp ≅ᶠ t'
       → tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t ≡ᶠ tup γ₁ γ₂ γ₃ γ₁₂' γ₂₃' γ₁₃' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃' y' t'
    sE reflᶠ reflᶠ reflᶠ V V' X X' T T' =
      sB (≅uniq (u₁ V) (u₁ V')) (≅uniq (u₂ V) (u₂ V')) (≅uniq (u₃ V) (u₃ V'))
         (u₁₂ V) (u₁₂ V') (u₂₃ V) (u₂₃ V') (u₁₃ V) (u₁₃ V') X X' T T'

    sV : {γ₁ γ₁' : c₁ Γ} {γ₂ γ₂' : c₂ Γ} {γ₃ γ₃' : c₃ Γ}
         {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
         {γ₁₂' : c₁₂ Γ γ₁' γ₂'} {γ₂₃' : c₂₃ Γ γ₂' γ₃'} {γ₁₃' : c₁₃ Γ γ₁' γ₃'}
         {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
         {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
         {b₁' : t₁ A γ₁'} {b₂' : t₂ A γ₂'} {b₃' : t₃ A γ₃'}
         {b₁₂' : t₁₂ A γ₁' γ₂' γ₁₂' b₁' b₂'} {b₂₃' : t₂₃ A γ₂' γ₃' γ₂₃' b₂' b₃'} {b₁₃' : t₁₃ A γ₁' γ₃' γ₁₃' b₁' b₃'}
         {y : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃} {y' : cT Γ γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃'}
         {t : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {t' : tT A γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃' y' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'}
       → γ₁ ≡ᶠ γ₁' → γ₂ ≡ᶠ γ₂' → γ₃ ≡ᶠ γ₃'
       → el Γ s e01 ≅ᶠ γ₁₂ → el Γ s e01 ≅ᶠ γ₁₂' → el Γ s e12 ≅ᶠ γ₂₃ → el Γ s e12 ≅ᶠ γ₂₃'
       → el Γ s e02 ≅ᶠ γ₁₃ → el Γ s e02 ≅ᶠ γ₁₃'
       → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → VR A s q b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'
       → lab ≅ᶠ y → lab ≅ᶠ y' → tp ≅ᶠ t → tp ≅ᶠ t'
       → tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t ≡ᶠ tup γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃' y' t'
    sV reflᶠ reflᶠ reflᶠ r₁₂ r₁₂' r₂₃ r₂₃' r₁₃ r₁₃' V V' X X' T T' =
      sE (≅uniq r₁₂ r₁₂') (≅uniq r₂₃ r₂₃') (≅uniq r₁₃ r₁₃') V V' X X' T T'

    all : {γ₁ γ₁' : c₁ Γ} {γ₂ γ₂' : c₂ Γ} {γ₃ γ₃' : c₃ Γ}
          {γ₁₂ : c₁₂ Γ γ₁ γ₂} {γ₂₃ : c₂₃ Γ γ₂ γ₃} {γ₁₃ : c₁₃ Γ γ₁ γ₃}
          {γ₁₂' : c₁₂ Γ γ₁' γ₂'} {γ₂₃' : c₂₃ Γ γ₂' γ₃'} {γ₁₃' : c₁₃ Γ γ₁' γ₃'}
          {b₁ : t₁ A γ₁} {b₂ : t₂ A γ₂} {b₃ : t₃ A γ₃}
          {b₁₂ : t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂} {b₂₃ : t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃} {b₁₃ : t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃}
          {b₁' : t₁ A γ₁'} {b₂' : t₂ A γ₂'} {b₃' : t₃ A γ₃'}
          {b₁₂' : t₁₂ A γ₁' γ₂' γ₁₂' b₁' b₂'} {b₂₃' : t₂₃ A γ₂' γ₃' γ₂₃' b₂' b₃'} {b₁₃' : t₁₃ A γ₁' γ₃' γ₁₃' b₁' b₃'}
          {y : cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃} {y' : cT Γ γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃'}
          {t : tT A γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ y b₁ b₂ b₃ b₁₂ b₂₃ b₁₃} {t' : tT A γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃' y' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'}
        → CR Γ s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ → CR Γ s γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃'
        → VR A s q b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ → VR A s q b₁' b₂' b₃' b₁₂' b₂₃' b₁₃'
        → lab ≅ᶠ y → lab ≅ᶠ y' → tp ≅ᶠ t → tp ≅ᶠ t'
        → tup γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ b₁ b₂ b₃ b₁₂ b₂₃ b₁₃ y t ≡ᶠ tup γ₁' γ₂' γ₃' γ₁₂' γ₂₃' γ₁₃' b₁' b₂' b₃' b₁₂' b₂₃' b₁₃' y' t'
    all R R' V V' X X' T T' =
      sV (≅uniq (r₁ R) (r₁ R')) (≅uniq (r₂ R) (r₂ R')) (≅uniq (r₃ R) (r₃ R'))
         (r₁₂ R) (r₁₂ R') (r₂₃ R) (r₂₃ R') (r₁₃ R) (r₁₃ R') V V' X X' T T'

  ----------------------------------------------------------------------
  -- The canonical side at Γ ▷ A.

  canExt : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) (C' : FLC (Γ ▷ˢ A)) (S : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂)
           (sq : Σ (C2s Γ) (D2 A)) (Pc : fst sq ≡ᶠ LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S))
           (P : _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S) , fst (snd S)) sq)
         → _≡ᶠ_ {A = Σ (BC (Γ ▷ˢ A)) (YC (Γ ▷ˢ A))}
             (canLow {Γ ▷ˢ A} C' S , canY {Γ ▷ˢ A} C' S)
             (pack A (canLow C (fst S)) (cellB {A = A} (bdyS C T (fst S) (snd sq) Pc)) , (canY C (fst S) , topQ C T S reflᶠ sq Pc P))
  canExt {Γ} {A} C T C' S sq Pc P =
    U.all A (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S)) (fst (snd S))
          (LvlR.lab (sndᵉ (cM Γ)) σ₂ (fst S) σ₂) (snd (LvlR.lab (sndᵉ (cM (Γ ▷ˢ A))) σ₂ S σ₂))
          (Split.RΓ C T SC'.R°) SC.R° (Split.VA C T SC'.R°) (VRtr P ST.V°)
          (≅fst PX QX SC'.X°) SC.X° (≅snd PX QX SC'.X°) (coe≅ PT (snd (LvlR.lab (sndᵉ (cM (Γ ▷ˢ A))) σ₂ S σ₂)))
    where
      module SC' = Self {Γ ▷ˢ A} C' S
      module SC = Self {Γ} C (fst S)
      module ST = SelfT {Γ} {A} T {fst sq} (snd sq) (CRtr Pc SC.R°)
      RX = IdR.CR' {Γ ▷ˢ A} (LvlR.dec (sndᵉ (cM (Γ ▷ˢ A))) σ₂ S) SC'.R°
      PX = c2 C _ (Split.RΓ C T RX)
      QX = λ x γᵀ rx → t2 T _ x _ γᵀ (Split.RΓ C T RX) rx (Split.VA C T RX)
      PT = t2 T (IdR.s' {Γ} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S))) (LvlR.lab (sndᵉ (cM Γ)) σ₂ (fst S) σ₂)
              (IdD.q' {Γ} {A} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S)) (fst (snd S))) SC.gᵀ
              (IdR.CR' {Γ} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S)) SC.R°) SC.X°
              (IdD.VR' {Γ} {A} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S)) (fst (snd S)) (VRtr P ST.V°))

  -- the same at a context Γ′ outer-equal to Γ ▷ A (fixed by C′), a
  -- closure S′ outer-equal to a closure S₀ of Γ ▷ A, and a context
  -- closure sc outer-equal to fst S₀: an instance passes C′ and S′ in
  -- its own spelling and the facts about S₀ as they are
  canExt‴ : {Γ : Cx} {A : TyS Γ} (C : FLC Γ) (T : FLT A) {Γ' : Cx} (C' : FLC Γ') (e : Γ' ≡¹ (Γ ▷ˢ A)) (S' : CS ₑ3 (cM Γ') σ₂)
            (S₀ : CS ₑ3 (cM (Γ ▷ˢ A)) σ₂) (eS : tr¹ (λ G → CS ₑ3 (cM G) σ₂) e S' ≡ᶠ S₀)
            {sc : CS ₑ3 (cM Γ) σ₂} (ef : fst S₀ ≡ᶠ sc)
            (sq : Σ (C2s Γ) (D2 A)) (Pc : fst sq ≡ᶠ LvlR.dec (sndᵉ (cM Γ)) σ₂ sc)
            (P : _≡ᶠ_ {A = Σ (C2s Γ) (D2 A)} (LvlR.dec (sndᵉ (cM Γ)) σ₂ (fst S₀) , fst (snd S₀)) sq)
          → _≡ᶠ_ {A = Σ (BC Γ') (YC Γ')}
              (canLow {Γ'} C' S' , canY {Γ'} C' S')
              (tr¹ (λ G → Σ (BC G) (YC G)) (sym¹ e)
                   (pack A (canLow C sc) (cellB {A = A} (bdyS C T sc (snd sq) Pc)) , (canY C sc , topQ C T S₀ ef sq Pc P)))
  canExt‴ C T C' refl¹ S' .S' reflᶠ reflᶠ sq Pc P = canExt C T C' S' sq Pc P
