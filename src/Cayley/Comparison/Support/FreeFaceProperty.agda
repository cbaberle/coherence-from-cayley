{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The free-face property, in every degree: the pairs of a pointwise cell
-- through a face and the cell of that face's own cone inside it form a
-- contractible type.
--
-- This is the core of hypothesis (H1), and what lets the comparison contract
-- a face of a simplex: given everything else below, there is exactly one
-- choice of the two cells together.
--
-- Fix F : H → Fam Q (Q : Ob → ⊤ → Set) with functoriality φ, the relational
-- model along F (Syntax.RelationalModel) and Ω at the strict target
-- (Evaluation.StrictLifts.OmegaF Q tt), as in CayleySide.PointwiseGeneric.
-- For a type A over X and a point δ of 𝒞C X (relational, with an Ω lift),
-- the lifts of the Cmp-points z of A [ 𝒞p X ]T, over a source lift l₁, form
--
--   Tot A δ z₁ l₁ = Σ (z : Cmp-points of A over z₁).
--                     Σ l₂. ⟦ 𝒞T A ⟧ᴿ (δ , z) l₁ l₂ × Ω𝒞T A (δ , z) l₂.
--
-- grHd: Tot A δ z₁ l₁ is contractible, for every A with a head
-- (Support.BodyHeads), every δ, z₁ and l₁.  By induction on the head:
--
--   hom    Support.FreeFaceGeneric.homTot, after cmpHom removes the coercion
--          of the base point in vhom;
--   Id     Support.FreeFaceGeneric.idTot, with the readings of the
--          translated identity type at a free path:
--          Evaluation.RelationalIdentityType.IdT-βᴿ (relational),
--          Support.FreeFaceIdentityType's IdT-βΩ (Ω), and
--          Evaluation.Generic.Ev.IdT-β (values);
--   sub    Support.FreeFaceGeneric.cmpSub along the coercion by N₀ σ, then
--          the head below at the point ⟦ 𝒞S σ ⟧ δ.
--
-- At level n of the tower (Level n), the body of the next cell is
-- 𝒞T B [ κ , u ], so that cell is a lift at δ = the reading of κ, over the
-- point z = the reading of u, which is the level-n cell at the shorter word:
-- the cell of the cone of the face's label.  The property is grHd at any δ,
-- with z free (ff); equivalently, with z read as a pointwise cell of level n
-- at the projected point ⟦ 𝒞p ⟧ δ (ffP).
--
-- The two sides of the cell are never read: 𝒞t s and 𝒞t t enter Tot only as
-- the fixed ends ŝ, t̂ of the translated identity types.
--
-- To contract a face one needs, in addition, that δ does not depend on z.
-- Above level 0 this follows from Support.CanonicalSubstitution; at level 0
-- it holds only for the data of the translated type, not for δ
-- (Support.LevelZero).
------------------------------------------------------------------------

module Cayley.Comparison.Support.FreeFaceProperty where

open import Cayley.Foundations.Prelude hiding (⟨_⟩)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; ×-equiv)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Evaluation.Generic using (module Ev)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.RelationalIdentityType using (module IdTᴿ)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; _▷W_)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.Support.BodyHeads
open import Cayley.Comparison.Support.FreeFaceGeneric
open import Cayley.Comparison.Support.FreeFaceIdentityType using (module IdTΩ)

------------------------------------------------------------------------
-- Generic equivalences.

≡ᶠ→≃ : {A B : Set} → A ≡ᶠ B → A ≃ B
≡ᶠ→≃ reflᶠ = ≃-refl

-- Coercion along an outer equality, with a transparent forward map.
coeE : {A B : Set} (P : A ≡ᶠ B) → A ≃ B
coeE P = (λ x → coeᶠ P x) , qinv→isEquiv (λ y → coeᶠ (symᶠ P) y) (l P) (r P)
  where
    l : {A B : Set} (P : A ≡ᶠ B) (x : A) → coeᶠ (symᶠ P) (coeᶠ P x) ≡ x
    l reflᶠ x = refl
    r : {A B : Set} (P : A ≡ᶠ B) (y : B) → coeᶠ P (coeᶠ (symᶠ P) y) ≡ y
    r reflᶠ y = refl

-- Regrouping the base of a total space.
assoc3 : {A : Set} {B C : A → Set} {D : (a : A) → B a → C a → Set}
       → Σ (Σ A (λ a → B a × C a)) (λ z → D (fst z) (fst (snd z)) (snd (snd z)))
       ≃ Σ A (λ a → Σ (B a) (λ b → Σ (C a) (λ c → D a b c)))
assoc3 = (λ { ((a , b , c) , d) → a , b , c , d })
       , qinv→isEquiv (λ { (a , b , c , d) → (a , b , c) , d }) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The graph lemma, by induction on heads.

module FF {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  module Ω = OmegaF Q tt
  open Ω using (ΩC ; ΩT ; Ωt ; ΩS ; Ω≈)
  open HomTot H m Q F φ using (HomLift ; homTot)

  -- The lifts of a Cmp-point z of A over z₁, at δ, over a source lift l₁.
  Lift : {X : Con} (A : Ty X) {δ₁ : I₁.⟦ 𝒞C X ⟧C} {δ₂ : I₂.⟦ 𝒞C X ⟧C} (δᵣ : ⟦ 𝒞C X ⟧Cᴿ δ₁ δ₂) (δω : ΩC (𝒞C X) δ₂)
         (z₁ : I₁.⟦ A [ 𝒞p X ]T ⟧T δ₁) (l₁ : I₁.⟦ 𝒞T A ⟧T (δ₁ , z₁))
       → Σ (I₂.⟦ A [ 𝒞p X ]T ⟧T δ₂) (λ z₂ → ⟦ A [ 𝒞p X ]T ⟧Tᴿ δᵣ z₁ z₂ × ΩT (A [ 𝒞p X ]T) δω z₂) → Set
  Lift A {δ₁} {δ₂} δᵣ δω z₁ l₁ z =
    Σ (I₂.⟦ 𝒞T A ⟧T (δ₂ , fst z)) (λ l₂ → ⟦ 𝒞T A ⟧Tᴿ (δᵣ , fst (snd z)) l₁ l₂ × ΩT (𝒞T A) (δω , snd (snd z)) l₂)

  -- Their total space.
  Tot : {X : Con} (A : Ty X) {δ₁ : I₁.⟦ 𝒞C X ⟧C} {δ₂ : I₂.⟦ 𝒞C X ⟧C} (δᵣ : ⟦ 𝒞C X ⟧Cᴿ δ₁ δ₂) (δω : ΩC (𝒞C X) δ₂)
        (z₁ : I₁.⟦ A [ 𝒞p X ]T ⟧T δ₁) (l₁ : I₁.⟦ 𝒞T A ⟧T (δ₁ , z₁)) → Set
  Tot {X} A {δ₁} {δ₂} δᵣ δω z₁ l₁ =
    IdTot.Tot (⟦ A [ 𝒞p X ]T ⟧Tᴿ δᵣ) (ΩT (A [ 𝒞p X ]T) δω)
              (λ a → I₁.⟦ 𝒞T A ⟧T (δ₁ , a)) (λ a → I₂.⟦ 𝒞T A ⟧T (δ₂ , a))
              (λ a₁ a₂ aᵣ → ⟦ 𝒞T A ⟧Tᴿ (δᵣ , aᵣ)) (λ a₂ ǎ → ΩT (𝒞T A) (δω , ǎ)) z₁ l₁

  Gr : {X : Con} → Ty X → Set
  Gr {X} A = {δ₁ : I₁.⟦ 𝒞C X ⟧C} {δ₂ : I₂.⟦ 𝒞C X ⟧C} (δᵣ : ⟦ 𝒞C X ⟧Cᴿ δ₁ δ₂) (δω : ΩC (𝒞C X) δ₂)
             (z₁ : I₁.⟦ A [ 𝒞p X ]T ⟧T δ₁) (l₁ : I₁.⟦ 𝒞T A ⟧T (δ₁ , z₁)) → isContr (Tot A δᵣ δω z₁ l₁)

  -- hom.
  grHom : {X : Con} (c d : Obj X) → Gr (hom c d)
  grHom {X} c d {δ₁} {δ₂} δᵣ δω z₁ l₁ =
    contr-≃ (assoc3 {D = λ z₂ zᵣ ž → Σ (I₂.⟦ 𝒞T (hom c d) ⟧T (δ₂ , z₂)) (λ l₂ →
                                        ⟦ 𝒞T (hom c d) ⟧Tᴿ (δᵣ , zᵣ) l₁ l₂ × ΩT (𝒞T (hom c d)) (δω , ž) l₂)})
            (cmpHom {Xᵣ = ⟦ 𝒞C X ⟧Cᴿ} {Xω = ΩC (𝒞C X)}
                    {Aᵣ = λ γ₁ γ₂ γᵣ → ⟦ hom c d [ 𝒞p X ]T ⟧Tᴿ γᵣ}
                    {Bᵣ = λ γ₁ γ₂ γᵣ → ⟦ hom (c [ 𝒞p X ]o) (d [ 𝒞p X ]o) ⟧Tᴿ γᵣ}
                    {Aω = λ γ ω → ΩT (hom c d [ 𝒞p X ]T) ω}
                    {Bω = λ γ ω → ΩT (hom (c [ 𝒞p X ]o) (d [ 𝒞p X ]o)) ω}
                    (I₁.⟦ hom[] {a = c} {d} {𝒞p X} ⟧≈) (I₂.⟦ hom[] {a = c} {d} {𝒞p X} ⟧≈)
                    (⟦ hom[] {a = c} {d} {𝒞p X} ⟧≈ᴿ) (Ω≈ (hom[] {a = c} {d} {𝒞p X}))
                    δᵣ δω z₁
                    (HomLift (⟦ 𝒞y X ⟧oᴿ δᵣ) (⟦ c [ 𝒞p X ]o ⟧oᴿ δᵣ) (⟦ d [ 𝒞p X ]o ⟧oᴿ δᵣ) _
                             (⟦ 𝒞w c ⟧tᴿ δᵣ) (⟦ 𝒞w d ⟧tᴿ δᵣ) l₁ (Ωt (𝒞w c) δω) (Ωt (𝒞w d) δω))
                    (homTot (⟦ 𝒞y X ⟧oᴿ δᵣ) (⟦ c [ 𝒞p X ]o ⟧oᴿ δᵣ) (⟦ d [ 𝒞p X ]o ⟧oᴿ δᵣ) _
                            (⟦ 𝒞w c ⟧tᴿ δᵣ) (⟦ 𝒞w d ⟧tᴿ δᵣ) l₁ (Ωt (𝒞w c) δω) (Ωt (𝒞w d) δω)))

  -- Id.
  grId : {X : Con} {A : Ty X} (s t : Tm X A) → Gr A → Gr (Id A s t)
  grId {X} {A} s t gA {δ₁} {δ₂} δᵣ δω z₁ l₁ =
    contr-≃ (Σ-fib (λ z → E (fst z) (fst (snd z)) (snd (snd z))))
            (IdTot.idTot R Pω T₁ T₂ Tᵣ Tω (gA δᵣ δω) z₁
                         (⟦ s [ 𝒞p X ]t ⟧tᴿ δᵣ) (⟦ t [ 𝒞p X ]t ⟧tᴿ δᵣ) (Ωt (s [ 𝒞p X ]t) δω) (Ωt (t [ 𝒞p X ]t) δω)
                         (⟦ 𝒞t s ⟧tᴿ δᵣ) (⟦ 𝒞t t ⟧tᴿ δᵣ) (Ωt (𝒞t s) δω) (Ωt (𝒞t t) δω)
                         (coeᶠ (Ev.IdT-β H m (𝒞T A) (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δ₁ z₁) l₁))
    where
      R  = ⟦ A [ 𝒞p X ]T ⟧Tᴿ δᵣ
      Pω = ΩT (A [ 𝒞p X ]T) δω
      T₁ = λ a → I₁.⟦ 𝒞T A ⟧T (δ₁ , a)
      T₂ = λ a → I₂.⟦ 𝒞T A ⟧T (δ₂ , a)
      Tᵣ = λ a₁ a₂ aᵣ → ⟦ 𝒞T A ⟧Tᴿ (δᵣ , aᵣ)
      Tω = λ a₂ ǎ → ΩT (𝒞T A) (δω , ǎ)

      E : (z₂ : I₂.⟦ Id A s t [ 𝒞p X ]T ⟧T δ₂) (zᵣ : ⟦ Id A s t [ 𝒞p X ]T ⟧Tᴿ δᵣ z₁ z₂)
          (ž : ΩT (Id A s t [ 𝒞p X ]T) δω z₂)
        → _ ≃ _
      E z₂ zᵣ ž =
          Σ-fib (λ l₂ → ×-equiv (≡ᶠ→≃ (IdTᴿ.IdT-βᴿ H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
                                                    (𝒞T A) (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δᵣ zᵣ l₁ l₂))
                                (≡ᶠ→≃ (IdTΩ.IdT-βΩ Q (𝒞T A) (s [ 𝒞p X ]t) (t [ 𝒞p X ]t) (𝒞t s) (𝒞t t) δω ž l₂)))
        ● Σ-base (coeE (Ev.IdT-β (RCo.Fam Ob Q) (RCo.famcomp Ob Q) (𝒞T A) (s [ 𝒞p X ]t) (t [ 𝒞p X ]t)
                                  (𝒞t s) (𝒞t t) δ₂ z₂)) _

  -- Substitution.
  grSub : {Γ Δ : Con} {C : Ty Γ} (σ : Sub Δ Γ) → Gr C → Gr (C [ σ ]T)
  grSub {Γ} {Δ} {C} σ gC {δ₁} {δ₂} δᵣ δω z₁ l₁ =
    contr-≃ (assoc3 {D = λ z₂ zᵣ ž → Σ (I₂.⟦ 𝒞T (C [ σ ]T) ⟧T (δ₂ , z₂)) (λ l₂ →
                                        ⟦ 𝒞T (C [ σ ]T) ⟧Tᴿ (δᵣ , zᵣ) l₁ l₂ × ΩT (𝒞T (C [ σ ]T)) (δω , ž) l₂)})
            (cmpSub {Xᵣ = ⟦ 𝒞C Δ ⟧Cᴿ} {Xω = ΩC (𝒞C Δ)}
                    {Aᵣ = λ γ₁ γ₂ γᵣ → ⟦ C [ σ ]T [ 𝒞p Δ ]T ⟧Tᴿ γᵣ}
                    {Bᵣ = λ γ₁ γ₂ γᵣ → ⟦ C [ 𝒞p Γ ]T [ 𝒞S σ ]T ⟧Tᴿ γᵣ}
                    {Aω = λ γ ω → ΩT (C [ σ ]T [ 𝒞p Δ ]T) ω}
                    {Bω = λ γ ω → ΩT (C [ 𝒞p Γ ]T [ 𝒞S σ ]T) ω}
                    (I₁.⟦ N₀ σ {C} ⟧≈) (I₂.⟦ N₀ σ {C} ⟧≈) (⟦ N₀ σ {C} ⟧≈ᴿ) (Ω≈ (N₀ σ {C}))
                    δᵣ δω z₁
                    (λ b₂ bᵣ b̌ → Σ (I₂.⟦ 𝒞T C ⟧T (I₂.⟦ 𝒞S σ ⟧S δ₂ , b₂)) (λ l₂ →
                                    ⟦ 𝒞T C ⟧Tᴿ (⟦ 𝒞S σ ⟧Sᴿ δᵣ , bᵣ) l₁ l₂ × ΩT (𝒞T C) (ΩS (𝒞S σ) δω , b̌) l₂))
                    (contr-≃ (≃-sym assoc3) (gC (⟦ 𝒞S σ ⟧Sᴿ δᵣ) (ΩS (𝒞S σ) δω) _ l₁)))

  grHd : {X : Con} {A : Ty X} → Hd A → Gr A
  grHd (hd-hom c d)            = grHom c d
  grHd (hd-Id {A = A} s t h)    = grId {A = A} s t (grHd h)
  grHd (hd-sub {C = C} σ h)     = grSub {C = C} σ (grHd h)

  ----------------------------------------------------------------------
  -- The tower: (FF) at every level.

  open Pointwise H m Q F φ using (PtTw ; CmpTw)

  module Level (n : ℕᵉ) where

    L : Lvl
    L = tower n

    -- (FF): Σ over the point z of the base (the cell of the cone of t at
    -- the shorter chain) of the cell is contractible, for every δ.
    ff : {δ₁ : I₁.⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧C} {δ₂ : I₂.⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧C}
         (δᵣ : ⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧Cᴿ δ₁ δ₂) (δω : ΩC (𝒞C (Lvl.Γ L ▷W Lvl.m L)) δ₂)
         (u₁ : I₁.⟦ Lvl.B L [ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ]T ⟧T δ₁) (π : I₁.⟦ 𝒞T (Lvl.B L) ⟧T (δ₁ , u₁))
       → isContr (Tot (Lvl.B L) δᵣ δω u₁ π)
    ff = grHd (bodyHd n)

    -- (FF) with the point read as a pointwise cell of level n at the
    -- projected point: the cell of the cone of t at the shorter chain.
    ffP : {δ₁ : I₁.⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧C} {δ₂ : I₂.⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧C}
          (δᵣ : ⟦ 𝒞C (Lvl.Γ L ▷W Lvl.m L) ⟧Cᴿ δ₁ δ₂) (δω : ΩC (𝒞C (Lvl.Γ L ▷W Lvl.m L)) δ₂)
          (u₁ : I₁.⟦ Lvl.B L [ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ]T ⟧T δ₁) (π : I₁.⟦ 𝒞T (Lvl.B L) ⟧T (δ₁ , u₁))
        → isContr (Σ (PtTw (NC.bodyTw n) (⟦ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ⟧Sᴿ δᵣ) (ΩS (𝒞p (Lvl.Γ L ▷W Lvl.m L)) δω) u₁)
                     (λ X → Lift (Lvl.B L) δᵣ δω u₁ π
                                 (inv (CmpTw (NC.bodyTw n) (⟦ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ⟧Sᴿ δᵣ)
                                             (ΩS (𝒞p (Lvl.Γ L ▷W Lvl.m L)) δω) u₁) X)))
    ffP δᵣ δω u₁ π =
      contr-≃ (Σ-base (≃-sym (CmpTw (NC.bodyTw n) (⟦ 𝒞p (Lvl.Γ L ▷W Lvl.m L) ⟧Sᴿ δᵣ)
                                    (ΩS (𝒞p (Lvl.Γ L ▷W Lvl.m L)) δω) u₁))
                      (Lift (Lvl.B L) δᵣ δω u₁ π))
              (ff δᵣ δω u₁ π)
