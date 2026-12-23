{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Functoriality paths and squares, given at points, can be transported along
-- paths in the source; all these operations are defined by path induction.
--
-- They are Degree4.StrictCubeAnySource's φT, pT, and πT (in the source) and
-- hT, hT2, hT3, and hT5 (on hexagons), at points.  The cube of a flag over
-- pointwise data is CubeT of Degree4.FlagCube (opaque; its squares are in
-- the orientation of hexagons:
--   σS  : r ∙ θ b ≡ q ∙ ap h p,  σS' : r' ∙ θ b' ≡ q' ∙ ap h p',
--   σP  : v ∙ p' ≡ p ∙ ap g u,   σQ  : w ∙ q' ≡ q ∙ ap h v,
--   σR  : w ∙ r' ≡ r ∙ ap j u),
-- and these transports produce its arguments for the transported data of a
-- flag (Degree4.PlainCube.RHSA, Degree4.TransportedCones.CubeCaseL).
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.PointwiseTransport where

open import Cayley.Foundations.Prelude

-- A square in the form of a hexagon at a point has a side `ap e A` for
-- the source path A; the transported square has the far side
-- transported along A instead.

φT' : {Y G : Set} (FY : Y → G) {y y' : Y} (A : y ≡ y') {W : G} → FY y' ≡ W → FY y ≡ W
φT' FY refl φ = φ

pT' : {Z X : Set} (mg : Z → X) {t t' : Z} (A : t ≡ t') {x : X} → x ≡ mg t' → x ≡ mg t
pT' mg refl p = p

πT' : {Y X Zt : Set} (mk : Y → X) (mg : Zt → X) {y₁ y₂ : Y} (A3 : y₁ ≡ y₂) {t₁ t₂ : Zt} (A5 : t₁ ≡ t₂)
      {x₂ : X} (A1 : mk y₁ ≡ x₂) (A2 : x₂ ≡ mg t₂) (A4 : mk y₂ ≡ mg t₁)
    → A1 ∙ A2 ≡ ap mk A3 ∙ (A4 ∙ ap mg A5) → A1 ∙ pT' mg A5 A2 ≡ φT' mk A3 A4 ∙ refl
πT' mk mg refl refl A1 A2 A4 π = π

hTp : {S T : Set} (e : S → T) {v v' : S} (A : v ≡ v') {m n k : T}
      (o : e v ≡ m) (i1 : m ≡ n) (rhs : e v' ≡ k) (t : k ≡ n)
    → o ∙ i1 ≡ ap e A ∙ (rhs ∙ t) → o ∙ i1 ≡ φT' e A rhs ∙ t
hTp e refl o i1 rhs t sq = sq

hT2p : {X T : Set} (eX : X → T) {v₁ v₂ v₃ : X} (A1 : v₁ ≡ v₂) (A2 : v₂ ≡ v₃) (A4 : v₁ ≡ v₃)
       (π : A1 ∙ A2 ≡ A4 ∙ refl) {m n k : T} (o : eX v₂ ≡ m) (i1 : m ≡ n) (rhs : eX v₃ ≡ k) (t : k ≡ n)
     → o ∙ i1 ≡ ap eX A2 ∙ (rhs ∙ t) → φT' eX A1 o ∙ i1 ≡ φT' eX A4 rhs ∙ t
hT2p eX refl .refl refl refl o i1 rhs t sq = sq

hT3p : {Y X T : Set} (eX : X → T) (mk : Y → X) (Q : Y → T) (ok : (u : Y) → eX (mk u) ≡ Q u)
       {y₁ y₂ : Y} (A3 : y₁ ≡ y₂) {v : X} (A4 : mk y₂ ≡ v) {n k : T} (i1 : Q y₂ ≡ n) (rhs : eX v ≡ k) (t : k ≡ n)
     → ok y₂ ∙ i1 ≡ ap eX A4 ∙ (rhs ∙ t)
     → ok y₁ ∙ φT' Q A3 i1 ≡ ap eX (φT' mk A3 A4) ∙ (rhs ∙ t)
hT3p eX mk Q ok refl A4 i1 rhs t sq = sq

hT5p : {Zt X T U : Set} (eX : X → T) (mg : Zt → X) (eZ : Zt → U) (G : U → T)
       (og : (u : Zt) → eX (mg u) ≡ G (eZ u)) {t₁ t₂ : Zt} (A5 : t₁ ≡ t₂) {x₂ : X} (A2 : x₂ ≡ mg t₂)
       {m : T} {w : U} (o : eX x₂ ≡ m) (i1 : m ≡ G w) (i2 : eZ t₂ ≡ w)
     → o ∙ i1 ≡ ap eX A2 ∙ (og t₂ ∙ ap G i2)
     → o ∙ i1 ≡ ap eX (pT' mg A5 A2) ∙ (og t₁ ∙ ap G (φT' eZ A5 i2))
hT5p eX mg eZ G og refl A2 o i1 i2 sq = sq
