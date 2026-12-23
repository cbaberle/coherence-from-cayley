{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary naturality relation for the triangle of the lower data, the
-- cone over a top simplex x, and the big model.
--
-- The triangle is ι_x ∘ ι⊤ = ι (on the nose), over the two (R1) towers and
-- ι_x (TopParts.Inclusion):
--
--   Tl, Tlm    the ternary letter relation r₁₃ ≡ r₁₂ ∙ r₂₃ over the ⊤
--              tower's (R1) letters, ι_x's and the big tower's, closed
--              under composition (every relation is equality there);
--   NT         NatTri at (ι⊤, ι_x, ι): N₁₂ is the ⊤ tower's R.N, N₁₃ the
--              big tower's (judgmentally: ι_x ∘ ι⊤ reduces to ι, and the
--              two towers' small models agree at fsuc objects).
--
-- Applying NatTri costs about 24 s and 6 GB, and applying a module that
-- contains the application costs far more: use this module's names
-- qualified, never through a module application of AtX.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Naturality.TopParts.Triangle (j : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X

module X0 = R2X j
open X0 using (module Sp ; module Gn)

------------------------------------------------------------------------
-- Composites, quotients and functionality for Tl (for Squares.IdentityTowers's
-- TlC, TlD and Squares.Composites's F1S).

singlC : {A : Set} (a : A) → isContr (Σ A (λ y → a ≡ y))
singlC a = (a , refl) , λ w → lem (fst w) (snd w)
  where
    lem : (y : _) (p : a ≡ y) → (a , refl) ≡ (y , p)
    lem y refl = refl

compC : {A : Set} {u₁ u₂ u₃ : A} (r₁₂ : u₁ ≡ u₂) (r₂₃ : u₂ ≡ u₃) → isContr (Σ (u₁ ≡ u₃) (λ r₁₃ → r₁₃ ≡ r₁₂ ∙ r₂₃))
compC r₁₂ r₂₃ = (r₁₂ ∙ r₂₃ , refl) , λ w → lem (fst w) (snd w)
  where
    lem : (r : _) (w : r ≡ r₁₂ ∙ r₂₃) → (r₁₂ ∙ r₂₃ , refl) ≡ (r , w)
    lem r refl = refl

quotC : {A : Set} {u₁ u₂ u₃ : A} (r₁₂ : u₁ ≡ u₂) (r₁₃ : u₁ ≡ u₃) → isContr (Σ (u₂ ≡ u₃) (λ r₂₃ → r₁₃ ≡ r₁₂ ∙ r₂₃))
quotC refl r₁₃ = (r₁₃ , refl) , λ w → lem (fst w) (snd w)
  where
    lem : (r : _) (w : r₁₃ ≡ r) → (r₁₃ , refl) ≡ (r , w)
    lem r refl = refl

module AtX (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
           (nI : X fzero → (a : Ob (suc X0.PH.M)) → Gn.Gr a fzero → ⊥) where

  open X0.AtX X F φ nI

  module AtTop' (x : X fzero) where

    open AtTop x

    ----------------------------------------------------------------------
    -- The triangle ι_x ∘ ι⊤ = ι.

    Tl : (a b : T⊤.Ms.∫Ob) → Tri (T⊤.R.S a b) (Sx (T⊤.R.ι a) (T⊤.R.ι b)) (Tb.R.S a b)
    Tl a b u₁ u₂ u₃ r₁₂ r₂₃ r₁₃ = r₁₃ ≡ r₁₂ ∙ r₂₃

    Tlm : (a b c : T⊤.Ms.∫Ob) {g₁ : T⊤.Ms.∫H b c} {g₂ : T⊤.Mb.∫H (T⊤.R.ι b) (T⊤.R.ι c)}
          {g₃ : Tb.Mb.∫H (ιx (T⊤.R.ι b)) (ιx (T⊤.R.ι c))}
          {f₁ : T⊤.Ms.∫H a b} {f₂ : T⊤.Mb.∫H (T⊤.R.ι a) (T⊤.R.ι b)} {f₃ : Tb.Mb.∫H (ιx (T⊤.R.ι a)) (ιx (T⊤.R.ι b))}
          {g₁₂ : T⊤.R.S b c g₁ g₂} {g₂₃ : Sx (T⊤.R.ι b) (T⊤.R.ι c) g₂ g₃} {g₁₃ : Tb.R.S b c g₁ g₃}
          {f₁₂ : T⊤.R.S a b f₁ f₂} {f₂₃ : Sx (T⊤.R.ι a) (T⊤.R.ι b) f₂ f₃} {f₁₃ : Tb.R.S a b f₁ f₃}
        → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
        → Tl a c (T⊤.Ms.∫m a b c g₁ f₁) (T⊤.Mb.∫m (T⊤.R.ι a) (T⊤.R.ι b) (T⊤.R.ι c) g₂ f₂)
                 (Tb.Mb.∫m (ιx (T⊤.R.ι a)) (ιx (T⊤.R.ι b)) (ιx (T⊤.R.ι c)) g₃ f₃)
                 (T⊤.R.Sm a b c g₁₂ f₁₂) (Smx (T⊤.R.ι a) (T⊤.R.ι b) (T⊤.R.ι c) g₂₃ f₂₃) (Tb.R.Sm a b c g₁₃ f₁₃)
    Tlm a b c {g₁₂ = refl} {g₂₃ = refl} {f₁₂ = refl} {f₂₃ = refl} refl refl = refl

    module NT = NatTri T⊤.R.ι ιx T⊤.Ms.∫H T⊤.Mb.∫H Tb.Mb.∫H T⊤.Ms.∫m T⊤.Mb.∫m Tb.Mb.∫m
                       T⊤.R.S T⊤.R.Sm Sx Smx Tb.R.S Tb.R.Sm Tl Tlm

    TlC : (a b : T⊤.Ms.∫Ob) (u₁ : T⊤.Ms.∫H a b) (u₂ : T⊤.Mb.∫H (T⊤.R.ι a) (T⊤.R.ι b))
          (u₃ : Tb.Mb.∫H (ιx (T⊤.R.ι a)) (ιx (T⊤.R.ι b))) (r₁₂ : T⊤.R.S a b u₁ u₂) (r₂₃ : Sx (T⊤.R.ι a) (T⊤.R.ι b) u₂ u₃)
        → isContr (Σ (Tb.R.S a b u₁ u₃) (Tl a b u₁ u₂ u₃ r₁₂ r₂₃))
    TlC a b u₁ u₂ u₃ r₁₂ r₂₃ = compC r₁₂ r₂₃

    TlD : (a b : T⊤.Ms.∫Ob) (u₁ : T⊤.Ms.∫H a b) (u₂ : T⊤.Mb.∫H (T⊤.R.ι a) (T⊤.R.ι b))
          (u₃ : Tb.Mb.∫H (ιx (T⊤.R.ι a)) (ιx (T⊤.R.ι b))) (r₁₂ : T⊤.R.S a b u₁ u₂) (r₁₃ : Tb.R.S a b u₁ u₃)
        → isContr (Σ (Sx (T⊤.R.ι a) (T⊤.R.ι b) u₂ u₃) (λ r₂₃ → Tl a b u₁ u₂ u₃ r₁₂ r₂₃ r₁₃))
    TlD a b u₁ u₂ u₃ r₁₂ r₁₃ = quotC r₁₂ r₁₃
