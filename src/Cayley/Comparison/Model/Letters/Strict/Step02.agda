{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The arrow data of a triangle when its edges are moved to the triangle's
-- own vertices, and a criterion for the ternary relation between the moved
-- data.
--
-- PkgS (over Pkg's Xf, Hf, mf):
--   LMap, trGm     a letter map over ι, and the letter map of a moved
--                  package (trH before and after);
--   trêP, trê      an edge witness S a b u (G u), moved with its package
--                  (trS), as a coercion; the identity at reflᵉ;
--   coeEP, coeE-coe, coeCP, coeC-coe
--                  Pkg.coeE and Pkg.coeC are coercions;
--   trSc-path      a moved relation trSc E S at a letter, from S at
--                  another letter and an ∫-path between the two.
-- Br (over HomT's parameters):
--   bridge         homT at object paths that are (outer-equal to) inns
--                  of outer paths, with TriO the tri3 of triO-inn (as the
--                  nerve's own triangle labels are, Letters.Base.base), and
--                  witnesses that are coercions of e₁, e₂, e₃, from Tl at
--                  the letters L₁, L₂ and other coercions of the same e's,
--                  given ∫-paths from (ι₁ x₀, ι₁ y₀, L₁) and
--                  (ι₂ (ι₁ x₀), ι₂ (ι₁ y₀), L₂) to the vertex letters.
--                  By J on all paths and outer K: no TriO is computed.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; coeᶠ)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions

------------------------------------------------------------------------
-- Packages.

module PkgS {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
            (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where

  open Pkg Xf Hf mf

  LMap : (i j : I) → (Xf i → Xf j) → Set
  LMap i j ι = {a b : Xf i} → Hf i a b → Hf j (ι a) (ι b)

  -- The letter map of a moved package.
  trGm : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) → LMap i j ι → LMap i' j' (trι e₀ e₁ ι)
  trGm e₀ e₁ ι G u = trH (symᵉ e₁) reflᶠ reflᶠ (G (trH e₀ reflᶠ reflᶠ u))

  -- An edge witness, moved with its package.
  trêP : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (G : LMap i j ι) (S : Rel i j ι)
         {a b : Xf i'} (u : Hf i' a b)
       → S (trᵉ Xf e₀ a) (trᵉ Xf e₀ b) (trH e₀ reflᶠ reflᶠ u) (G (trH e₀ reflᶠ reflᶠ u)) ≡ᶠ trS e₀ e₁ ι S a b u (trGm e₀ e₁ ι G u)
  trêP reflᵉ reflᵉ ι G S u = reflᶠ

  trê : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (G : LMap i j ι) (S : Rel i j ι)
        (ê : (a b : Xf i) (u : Hf i a b) → S a b u (G u)) (a b : Xf i') (u : Hf i' a b)
      → trS e₀ e₁ ι S a b u (trGm e₀ e₁ ι G u)
  trê e₀ e₁ ι G S ê a b u = coeᶠ (trêP e₀ e₁ ι G S u) (ê (trᵉ Xf e₀ a) (trᵉ Xf e₀ b) (trH e₀ reflᶠ reflᶠ u))

  -- coeE and coeC are coercions.
  coeEP : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι) (Sm : Clo i j ι S)
          {x₀ y₀ : Xf i'} {x₁ y₁ : Xf j'} {x₀' y₀' : Xf i} {x₁' y₁' : Xf j}
          (px₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (py₀ : trᵉ Xf e₀ y₀ ≡ᶠ y₀') (px₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') (py₁ : trᵉ Xf e₁ y₁ ≡ᶠ y₁')
          (p : ι x₀' ≡ x₁') (q : ι y₀' ≡ y₁')
          {u₀ : Hf i' x₀ y₀} {u₁ : Hf j' x₁ y₁} {u₀' : Hf i x₀' y₀'} {u₁' : Hf j x₁' y₁'}
        → trH e₀ px₀ py₀ u₀ ≡ᶠ u₀' → trH e₁ px₁ py₁ u₁ ≡ᶠ u₁'
        → NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀' u₁'
          ≡ᶠ NatI.homN (trι e₀ e₁ ι) (Hf i') (Hf j') (mf i') (mf j') (trS e₀ e₁ ι S) (trSm e₀ e₁ ι S Sm)
                       (trp e₀ e₁ ι px₀ px₁ p) (trp e₀ e₁ ι py₀ py₁ q) u₀ u₁
  coeEP reflᵉ reflᵉ ι S Sm reflᶠ reflᶠ reflᶠ reflᶠ p q reflᶠ reflᶠ = reflᶠ

  coeE-coe : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι) (Sm : Clo i j ι S)
             {x₀ y₀ : Xf i'} {x₁ y₁ : Xf j'} {x₀' y₀' : Xf i} {x₁' y₁' : Xf j}
             (px₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀') (py₀ : trᵉ Xf e₀ y₀ ≡ᶠ y₀') (px₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁') (py₁ : trᵉ Xf e₁ y₁ ≡ᶠ y₁')
             (p : ι x₀' ≡ x₁') (q : ι y₀' ≡ y₁')
             {u₀ : Hf i' x₀ y₀} {u₁ : Hf j' x₁ y₁} {u₀' : Hf i x₀' y₀'} {u₁' : Hf j x₁' y₁'}
             (pu₀ : trH e₀ px₀ py₀ u₀ ≡ᶠ u₀') (pu₁ : trH e₁ px₁ py₁ u₁ ≡ᶠ u₁')
             (h : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀' u₁')
           → coeE e₀ e₁ ι S Sm px₀ py₀ px₁ py₁ p q pu₀ pu₁ h ≡ᶠ coeᶠ (coeEP e₀ e₁ ι S Sm px₀ py₀ px₁ py₁ p q pu₀ pu₁) h
  coeE-coe reflᵉ reflᵉ ι S Sm reflᶠ reflᶠ reflᶠ reflᶠ p q reflᶠ reflᶠ h = reflᶠ

  coeCP : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) (Sm : Clo i j ι S)
          {x₀ y₀ : Xf i} {x₁ y₁ : Xf j} (p : ι x₀ ≡ x₁) (q : ι y₀ ≡ y₁) (u₀ : Hf i x₀ y₀) (u₁ : Hf j x₁ y₁)
        → NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀ u₁
          ≡ᶠ NatI.homN ι' (Hf i) (Hf j) (mf i) (mf j) (trSc E S) (trSmc E S Sm) (trpc E p) (trpc E q) u₀ u₁
  coeCP reflᶠ S Sm p q u₀ u₁ = reflᶠ

  coeC-coe : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) (Sm : Clo i j ι S)
             {x₀ y₀ : Xf i} {x₁ y₁ : Xf j} (p : ι x₀ ≡ x₁) (q : ι y₀ ≡ y₁) {u₀ : Hf i x₀ y₀} {u₁ : Hf j x₁ y₁}
             (h : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀ u₁)
           → coeC E S Sm p q h ≡ᶠ coeᶠ (coeCP E S Sm p q u₀ u₁) h
  coeC-coe reflᶠ S Sm p q h = reflᶠ

  -- A moved relation at a letter related to another by an ∫-path.
  trSc-path : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) {a b : Xf i} (u : Hf i a b)
              {u₂ : Hf j (ι a) (ι b)} {u₃ : Hf j (ι' a) (ι' b)}
            → _≡ᶠ_ {A = Σ (Xf j) (λ x → Σ (Xf j) (λ y → Hf j x y))} (ι a , (ι b , u₂)) (ι' a , (ι' b , u₃))
            → S a b u u₂ ≡ᶠ trSc E S a b u u₃
  trSc-path reflᶠ S u reflᶠ = reflᶠ

------------------------------------------------------------------------
-- The bridge from Tl to homT.

module Br {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open HomT ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  bridge : {x₀ y₀ : Ob₁} {u₀ : H₁ x₀ y₀} {L₁ : H₂ (ι₁ x₀) (ι₁ y₀)} {L₂ : H₃ (ι₂ (ι₁ x₀)) (ι₂ (ι₁ y₀))}
           {x₁ y₁ : Ob₂} {u₁ : H₂ x₁ y₁} {x₂ y₂ : Ob₃} {u₂ : H₃ x₂ y₂}
         → _≡ᶠ_ {A = Σ Ob₂ (λ x → Σ Ob₂ (λ y → H₂ x y))} (ι₁ x₀ , (ι₁ y₀ , L₁)) (x₁ , (y₁ , u₁))
         → _≡ᶠ_ {A = Σ Ob₃ (λ x → Σ Ob₃ (λ y → H₃ x y))} (ι₂ (ι₁ x₀) , (ι₂ (ι₁ y₀) , L₂)) (x₂ , (y₂ , u₂))
         → (R01 : ι₁ x₀ ≡ᶠ x₁) (R12 : ι₂ x₁ ≡ᶠ x₂) (R02 : ι₂ (ι₁ x₀) ≡ᶠ x₂)
           (Q01 : ι₁ y₀ ≡ᶠ y₁) (Q12 : ι₂ y₁ ≡ᶠ y₂) (Q02 : ι₂ (ι₁ y₀) ≡ᶠ y₂)
           {p01 : ι₁ x₀ ≡ x₁} {p12 : ι₂ x₁ ≡ x₂} {p02 : ι₂ (ι₁ x₀) ≡ x₂}
           {q01 : ι₁ y₀ ≡ y₁} {q12 : ι₂ y₁ ≡ y₂} {q02 : ι₂ (ι₁ y₀) ≡ y₂}
           (E01 : p01 ≡ᶠ inn R01) (E12 : p12 ≡ᶠ inn R12) (E02 : p02 ≡ᶠ inn R02)
           (F01 : q01 ≡ᶠ inn Q01) (F12 : q12 ≡ᶠ inn Q12) (F02 : q02 ≡ᶠ inn Q02)
           {A₁ A₂ A₃ : Set} (e₁ : A₁) (e₂ : A₂) (e₃ : A₃)
           (C₁ : A₁ ≡ᶠ N₁₂.homN p01 q01 u₀ u₁) (C₂ : A₂ ≡ᶠ N₂₃.homN p12 q12 u₁ u₂) (C₃ : A₃ ≡ᶠ N₁₃.homN p02 q02 u₀ u₂)
           (D₁ : A₁ ≡ᶠ S₁ x₀ y₀ u₀ L₁) (D₂ : A₂ ≡ᶠ S₂ (ι₁ x₀) (ι₁ y₀) L₁ L₂) (D₃ : A₃ ≡ᶠ S₁₃ x₀ y₀ u₀ L₂)
           {h01 : N₁₂.homN p01 q01 u₀ u₁} {h12 : N₂₃.homN p12 q12 u₁ u₂} {h02 : N₁₃.homN p02 q02 u₀ u₂}
         → coeᶠ C₁ e₁ ≡ᶠ h01 → coeᶠ C₂ e₂ ≡ᶠ h12 → coeᶠ C₃ e₃ ≡ᶠ h02
         → {s₁ : S₁ x₀ y₀ u₀ L₁} {s₂ : S₂ (ι₁ x₀) (ι₁ y₀) L₁ L₂} {s₃ : S₁₃ x₀ y₀ u₀ L₂}
         → coeᶠ D₁ e₁ ≡ᶠ s₁ → coeᶠ D₂ e₂ ≡ᶠ s₂ → coeᶠ D₃ e₃ ≡ᶠ s₃
         → Tl x₀ y₀ u₀ L₁ L₂ s₁ s₂ s₃
         → homT p01 p12 p02 (tri3 ι₁ ι₂ E01 E12 E02 (triO-inn ι₁ ι₂ R01 R12 R02))
                q01 q12 q02 (tri3 ι₁ ι₂ F01 F12 F02 (triO-inn ι₁ ι₂ Q01 Q12 Q02)) u₀ u₁ u₂ h01 h12 h02
  bridge reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         e₁ e₂ e₃ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ t = t
