{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary naturality data of a composite of two maps move along a
-- homotopy of the second map, and so do the triangles of cells that they
-- relate.
--
--   S₂h, Sm₂h     the 2→3 package moved along h
--                 (Setup.PackageHomotopy.Bridge);
--   S₁₃h, Sm₁₃h   the 1→3 package moved along h ∘ ι₁;
--   Tlh, Tlmh     the triangle relation at the moved third vertex, and
--                 its closure (Tlm, transported along tr2-m);
--   bridgeT       NatTri's context triangles ⟦Γ⟧Cᵀ, for every outer Γ,
--                 carried to the moved data, over the bridged 2→3 and 1→3
--                 cells (Setup.PackageHomotopy.bridgeC); by homotopy
--                 induction, with the base case transported along bridgeC-β.
--
-- At h = λ _ → refl all moved data are the given ones on the nose; in the
-- cube, h ∘ ι₁ is refl on the nose (the apex L's images), so the moved 1→3
-- package and Tlh are the given ones there (Setup.Vertices).  The ternary
-- relation occurs here in a motive, so the module is used with its
-- parameters, never applied to concrete models.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.TriangleHomotopy where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Cube.Setup.PackageHomotopy using (hind ; tr2 ; tr2-m ; module Bridge)

-- Transport of a triangle along a path at its third vertex.
trTri3 : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set}
         (T : Tri R₁₂ R₂₃ R₁₃) {a₁ : A₁} {a₂ : A₂} {x y : A₃} (e : x ≡ y)
         {r₁₂ : R₁₂ a₁ a₂} {r₂₃ : R₂₃ a₂ x} {r₁₃ : R₁₃ a₁ x}
       → T a₁ a₂ x r₁₂ r₂₃ r₁₃ → T a₁ a₂ y r₁₂ (tr (R₂₃ a₂) e r₂₃) (tr (R₁₃ a₁) e r₁₃)
trTri3 T refl t = t

-- Transport of a triangle along paths of its two sides into the third vertex.
trTri23 : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set}
          (T : Tri R₁₂ R₂₃ R₁₃) {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {r₁₂ : R₁₂ a₁ a₂}
          {r₂₃ r₂₃' : R₂₃ a₂ a₃} {r₁₃ r₁₃' : R₁₃ a₁ a₃}
        → r₂₃ ≡ r₂₃' → r₁₃ ≡ r₁₃' → T a₁ a₂ a₃ r₁₂ r₂₃ r₁₃ → T a₁ a₂ a₃ r₁₂ r₂₃' r₁₃'
trTri23 T refl refl t = t

-- The type of NatTri's Tlm, for given parameters.
TlmTy : {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
        (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
        (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
        (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
        (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
        (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
             → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
        (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
        (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
             → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
        (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
        (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
              → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
        (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b)) → Set
TlmTy {Ob₁} ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl =
  (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
  {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
  {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
  {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
  → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
  → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
          (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)

module BridgeT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂)
         (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
         (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
         (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
         (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
         (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
              → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
         (ι₂ : Ob₂ → Ob₃)
         (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
         (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
              → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
         (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
         (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
               → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
         (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
         (Tlm : (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
                {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
                {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
              → Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
              → Tl a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
                      (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)) where

  open Syntax using (Con)

  ----------------------------------------------------------------------
  -- The moved packages.

  module _ {ι₂' : Ob₂ → Ob₃} (h : ι₂ ~ ι₂') where

    S₂h : (a b : Ob₂) → H₂ a b → H₃ (ι₂' a) (ι₂' b) → Set
    S₂h = Bridge.Sh H₂ H₃ m₂ m₃ {ι₂} S₂ Sm₂ {ι₂'} h

    Sm₂h : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂' b) (ι₂' c)} {f' : H₂ a b} {f : H₃ (ι₂' a) (ι₂' b)}
         → S₂h b c g' g → S₂h a b f' f → S₂h a c (m₂ a b c g' f') (m₃ (ι₂' a) (ι₂' b) (ι₂' c) g f)
    Sm₂h = Bridge.Smh H₂ H₃ m₂ m₃ {ι₂} S₂ Sm₂ {ι₂'} h

    S₁₃h : (a b : Ob₁) → H₁ a b → H₃ (ι₂' (ι₁ a)) (ι₂' (ι₁ b)) → Set
    S₁₃h = Bridge.Sh H₁ H₃ m₁ m₃ {λ a → ι₂ (ι₁ a)} S₁₃ Sm₁₃ {λ a → ι₂' (ι₁ a)} (λ a → h (ι₁ a))

    Sm₁₃h : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂' (ι₁ b)) (ι₂' (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂' (ι₁ a)) (ι₂' (ι₁ b))}
          → S₁₃h b c g' g → S₁₃h a b f' f → S₁₃h a c (m₁ a b c g' f') (m₃ (ι₂' (ι₁ a)) (ι₂' (ι₁ b)) (ι₂' (ι₁ c)) g f)
    Sm₁₃h = Bridge.Smh H₁ H₃ m₁ m₃ {λ a → ι₂ (ι₁ a)} S₁₃ Sm₁₃ {λ a → ι₂' (ι₁ a)} (λ a → h (ι₁ a))

    -- The triangle relation, at the moved third vertex.
    Tlh : (a b : Ob₁) → Tri (S₁ a b) (S₂h (ι₁ a) (ι₁ b)) (S₁₃h a b)
    Tlh a b u₁ u₂ u₃ = Tl a b u₁ u₂ (tr2 H₃ (sym (h (ι₁ a))) (sym (h (ι₁ b))) u₃)

    Tlmh : (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂' (ι₁ b)) (ι₂' (ι₁ c))}
           {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂' (ι₁ a)) (ι₂' (ι₁ b))}
           {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂h (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₁₃h b c g₁ g₃}
           {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂h (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₁₃h a b f₁ f₃}
         → Tlh b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → Tlh a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
         → Tlh a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂' (ι₁ a)) (ι₂' (ι₁ b)) (ι₂' (ι₁ c)) g₃ f₃)
                (Sm₁ a b c g₁₂ f₁₂) (Sm₂h (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₁₃h a b c g₁₃ f₁₃)
    Tlmh a b c {g₁} {g₂} {g₃} {f₁} {f₂} {f₃} {g₁₂} {g₂₃} {g₁₃} {f₁₂} {f₂₃} {f₁₃} tg tf =
      trTri3 (Tl a c) (sym (tr2-m H₃ m₃ (h (ι₁ a)) (h (ι₁ b)) (h (ι₁ c)) g₃ f₃))
             (Tlm a b c {g₁} {g₂} {tr2 H₃ (sym (h (ι₁ b))) (sym (h (ι₁ c))) g₃}
                  {f₁} {f₂} {tr2 H₃ (sym (h (ι₁ a))) (sym (h (ι₁ b))) f₃}
                  {g₁₂} {g₂₃} {g₁₃} {f₁₂} {f₂₃} {f₁₃} tg tf)

  ----------------------------------------------------------------------
  -- The context triangles, carried along h.

  module _ (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
           {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂}
           {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
           {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃} where

    -- The bridged sides.
    γ₂₃h : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') → NatI.⟦_⟧Cᴺ ι₂' H₂ H₃ m₂ m₃ (S₂h h) (Sm₂h h) Γ γ₂ γ₃
    γ₂₃h ι₂' h = Bridge.bridgeC H₂ H₃ m₂ m₃ {ι₂} S₂ Sm₂ ι₂' h Γ γ₂₃

    γ₁₃h : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') → NatI.⟦_⟧Cᴺ (λ a → ι₂' (ι₁ a)) H₁ H₃ m₁ m₃ (S₁₃h h) (Sm₁₃h h) Γ γ₁ γ₃
    γ₁₃h ι₂' h = Bridge.bridgeC H₁ H₃ m₁ m₃ {λ a → ι₂ (ι₁ a)} S₁₃ Sm₁₃ (λ a → ι₂' (ι₁ a)) (λ a → h (ι₁ a)) Γ γ₁₃

    CtxT : (ι₂' : Ob₂ → Ob₃) → ι₂ ~ ι₂' → Set
    CtxT ι₂' h =
        NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
      → NatTri.⟦_⟧Cᵀ ι₁ ι₂' H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ (S₂h h) (Sm₂h h) (S₁₃h h) (Sm₁₃h h) (Tlh h) (Tlmh h)
                     Γ γ₁ γ₂ γ₃ γ₁₂ (γ₂₃h ι₂' h) (γ₁₃h ι₂' h)

    bridgeT : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') → CtxT ι₂' h
    bridgeT = hind CtxT
      (trTri23 (NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)
               (sym (Bridge.bridgeC-β H₂ H₃ m₂ m₃ {ι₂} S₂ Sm₂ Γ γ₂₃))
               (sym (Bridge.bridgeC-β H₁ H₃ m₁ m₃ {λ a → ι₂ (ι₁ a)} S₁₃ Sm₁₃ Γ γ₁₃)))
