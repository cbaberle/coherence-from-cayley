{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- To carry triangles of cells from one choice of naturality data to another,
-- it is enough to compare the data pointwise at the three edges and at the
-- triangle relation.
--
--   hind, hind-β  homotopy induction for dependent functions, with a
--              computation rule (the based homotopy space is
--              contracted through sym κ₀ ∙ κ, so the rule is invl);
--   Edge       one edge (a letter map f with H's and m's):
--     edgeInd  induction on edge data (R : RelEq S S′, C : CloEq along
--              R): homotopy induction on the uncurried relation, then
--              on the uncurried closure; edgeInd-β its computation rule;
--     ePath    the path of packages (S , Sm) ≡ (S′ , Sm′) from (R , C),
--              ePath-β : ePath at the trivial data is refl;
--   FaceG      one face (three edges):
--     Side3, trSide3, TriAt   sides over three packages, carried along
--              three paths of packages; NatTri's context triangles;
--     triG, triG⁻  the context triangles carried along three paths of
--              packages and a path of sides, the edges' cells carried
--              by Pk.cellTr (both ways);
--     TE, CP   the pointwise data comparing a side D over (S , Sm) with
--              a side D′ over (S′ , Sm′) along (R , C) at each edge: the
--              relations (paths of types at the witnesses carried by
--              tr id along R) and the closures (D′'s closure at the
--              carried witnesses is D's carried along TE and the three
--              C's);
--     sideG    trSide3 (ePath …) D ≡ D′ from TE and CP: edgeInd at the
--              three edges, ePath-β, then homotopy induction on TE and
--              funext on the closure;
--     toG, fromG  NatTri's context triangles over D to those over D′,
--              over the cells carried along the three ePaths, and back.
--
-- So a concrete face needs only pointwise data: R and C at each edge (shared
-- by every face through the edge, since ePath depends on the edge data
-- alone), and TE, CP, which hold by cases on objects and by matching the
-- graph witnesses.  NatTri and NatI are referenced qualified, since applying
-- them to concrete models is slow.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk ; ifunext)

------------------------------------------------------------------------
-- Generic path lemmas.

invl : {A : Set ℓ} {x y : A} (p : x ≡ y) → sym p ∙ p ≡ refl
invl refl = refl

ap3 : {A₁ : Set ℓ} {A₂ : Set ℓ'} {A₃ : Set ℓ''} {B : Set ℓ'''} (F : A₁ → A₂ → A₃ → B)
      {x₁ y₁ : A₁} {x₂ y₂ : A₂} {x₃ y₃ : A₃} → x₁ ≡ y₁ → x₂ ≡ y₂ → x₃ ≡ y₃ → F x₁ x₂ x₃ ≡ F y₁ y₂ y₃
ap3 F refl refl refl = refl

tr3 : {X₁ X₂ X₃ : Set} (F : X₁ → X₂ → X₃ → Set) {x₁ y₁ : X₁} {x₂ y₂ : X₂} {x₃ y₃ : X₃}
    → x₁ ≡ y₁ → x₂ ≡ y₂ → x₃ ≡ y₃ → F x₁ x₂ x₃ → F y₁ y₂ y₃
tr3 F refl refl refl t = t

------------------------------------------------------------------------
-- Homotopy induction with a computation rule.

module _ {A : Set ℓ} {B : A → Set ℓ'} (f : (x : A) → B x) where

  private
    HTot : Set (ℓ ⊔ ℓ')
    HTot = Σ ((x : A) → B x) (λ g → f ~ g)

    J₀ : (g : (x : A) → B x) (e : f ≡ g) → _≡_ {A = HTot} (f , (λ _ → refl)) (g , happly e)
    J₀ g refl = refl

    κ : (g : (x : A) → B x) (h : f ~ g) → _≡_ {A = HTot} (f , (λ _ → refl)) (g , h)
    κ g h = tr (λ k → _≡_ {A = HTot} (f , (λ _ → refl)) (g , k)) (happly-funext h) (J₀ g (funext h))

    hp : (g : (x : A) → B x) (h : f ~ g) → _≡_ {A = HTot} (f , (λ _ → refl)) (g , h)
    hp g h = sym (κ f (λ _ → refl)) ∙ κ g h

  hind : (P : (g : (x : A) → B x) → f ~ g → Set ℓ'') → P f (λ _ → refl)
       → (g : (x : A) → B x) (h : f ~ g) → P g h
  hind P b g h = tr (λ gh → P (fst gh) (snd gh)) (hp g h) b

  hind-β : (P : (g : (x : A) → B x) → f ~ g → Set ℓ'') (b : P f (λ _ → refl))
         → hind P b f (λ _ → refl) ≡ b
  hind-β P b = ap (λ q → tr (λ gh → P (fst gh) (snd gh)) q b) (invl (κ f (λ _ → refl)))

------------------------------------------------------------------------
-- One edge: induction on edge data, and the path of packages.

module Edge {A B : Set} (HA : A → A → Set) (HB : B → B → Set)
            (mA : (a b c : A) → HA b c → HA a b → HA a c) (mB : (a b c : B) → HB b c → HB a b → HB a c)
            (f : A → B) where

  open Pk HA HB mA mB f using (Rel ; Clo ; Pkg ; RelEq ; CloEq)

  IxR : Set
  IxR = Σ A λ a → Σ A λ b → Σ (HA a b) λ _ → HB (f a) (f b)

  uncR : Rel → IxR → Set
  uncR S i = S (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i)))

  curR : (IxR → Set) → Rel
  curR T a b u u' = T (a , (b , (u , u')))

  IxC : Rel → Set
  IxC S = Σ A λ a → Σ A λ b → Σ A λ c → Σ (HA b c) λ g' → Σ (HB (f b) (f c)) λ g →
          Σ (HA a b) λ f' → Σ (HB (f a) (f b)) λ f₀ → Σ (S b c g' g) λ _ → S a b f' f₀

  BC : (S : Rel) → IxC S → Set
  BC S (a , b , c , g' , g , f' , f₀ , _) = S a c (mA a b c g' f') (mB (f a) (f b) (f c) g f₀)

  uncC : (S : Rel) → Clo S → (i : IxC S) → BC S i
  uncC S Sm (a , b , c , g' , g , f' , f₀ , s₁ , s₂) = Sm a b c {g'} {g} {f'} {f₀} s₁ s₂

  curC : (S : Rel) → ((i : IxC S) → BC S i) → Clo S
  curC S F a b c {g'} {g} {f'} {f₀} s₁ s₂ = F (a , b , c , g' , g , f' , f₀ , s₁ , s₂)

  reflR : (S : Rel) → RelEq S S
  reflR S a b u u' = refl

  reflC : (S : Rel) (Sm : Clo S) → CloEq S S (reflR S) Sm Sm
  reflC S Sm a b c s₁ s₂ = refl

  module _ (S : Rel) (Sm : Clo S)
           (Φ : (S' : Rel) (Sm' : Clo S') (R : RelEq S S') → CloEq S S' R Sm Sm' → Set ℓ)
           (b : Φ S Sm (reflR S) (reflC S Sm)) where

    private
      ΦC : (F : (i : IxC S) → BC S i) → uncC S Sm ~ F → Set ℓ
      ΦC F h = Φ S (curC S F) (reflR S)
                 (λ a b c {g'} {g} {f'} {f₀} s₁ s₂ → h (a , b , c , g' , g , f' , f₀ , s₁ , s₂))

      ΦR : (T : IxR → Set) → uncR S ~ T → Set ℓ
      ΦR T K = (Sm₁ : Clo (curR T)) (C₁ : CloEq S (curR T) (λ a b u u' → K (a , (b , (u , u')))) Sm Sm₁)
             → Φ (curR T) Sm₁ (λ a b u u' → K (a , (b , (u , u')))) C₁

      hC : (Sm₁ : Clo S) → CloEq S S (reflR S) Sm Sm₁ → uncC S Sm ~ uncC S Sm₁
      hC Sm₁ C₁ (a , b , c , g' , g , f' , f₀ , s₁ , s₂) = C₁ a b c {g'} {g} {f'} {f₀} s₁ s₂

      inner : (Sm₁ : Clo S) (C₁ : CloEq S S (reflR S) Sm Sm₁) → Φ S Sm₁ (reflR S) C₁
      inner Sm₁ C₁ = hind (uncC S Sm) ΦC b (uncC S Sm₁) (hC Sm₁ C₁)

    edgeInd : (S' : Rel) (Sm' : Clo S') (R : RelEq S S') (C : CloEq S S' R Sm Sm') → Φ S' Sm' R C
    edgeInd S' Sm' R C =
      hind (uncR S) ΦR inner (uncR S') (λ i → R (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i)))) Sm' C

    edgeInd-β : edgeInd S Sm (reflR S) (reflC S Sm) ≡ b
    edgeInd-β = ap (λ k → k Sm (reflC S Sm)) (hind-β (uncR S) ΦR inner) ∙ hind-β (uncC S Sm) ΦC b

  ePath : (S : Rel) (Sm : Clo S) (S' : Rel) (Sm' : Clo S') (R : RelEq S S') → CloEq S S' R Sm Sm'
        → _≡_ {A = Pkg} (S , Sm) (S' , Sm')
  ePath S Sm = edgeInd S Sm (λ S' Sm' _ _ → _≡_ {A = Pkg} (S , Sm) (S' , Sm')) refl

  ePath-β : (S : Rel) (Sm : Clo S) → ePath S Sm S Sm (reflR S) (reflC S Sm) ≡ refl
  ePath-β S Sm = edgeInd-β S Sm (λ S' Sm' _ _ → _≡_ {A = Pkg} (S , Sm) (S' , Sm')) refl

------------------------------------------------------------------------
-- One face: sides compared along the three edges' data.

module FaceG {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
             (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
             (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
             (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con)
  module E₁ = Edge H₁ H₂ m₁ m₂ ι₁
  module E₂ = Edge H₂ H₃ m₂ m₃ ι₂
  module E₃ = Edge H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))
  module Q₁ = Pk H₁ H₂ m₁ m₂ ι₁
  module Q₂ = Pk H₂ H₃ m₂ m₃ ι₂
  module Q₃ = Pk H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))

  TlT3 : Q₁.Rel → Q₂.Rel → Q₃.Rel → Set₁
  TlT3 S₁ S₂ S₃ = (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₃ a b)

  Side3 : Q₁.Pkg → Q₂.Pkg → Q₃.Pkg → Set₁
  Side3 P₁ P₂ P₃ = Σ (TlT3 (fst P₁) (fst P₂) (fst P₃))
                     (TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁) (snd P₁) (fst P₂) (snd P₂) (fst P₃) (snd P₃))

  trSide3 : {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
          → P₁ ≡ P₁' → P₂ ≡ P₂' → P₃ ≡ P₃' → Side3 P₁ P₂ P₃ → Side3 P₁' P₂' P₃'
  trSide3 refl refl refl D = D

  TriAt : (P₁ : Q₁.Pkg) (P₂ : Q₂.Pkg) (P₃ : Q₃.Pkg) (D : Side3 P₁ P₂ P₃) (Γ : Con)
          (γ₁ : Interp.⟦_⟧C H₁ m₁ Γ) (γ₂ : Interp.⟦_⟧C H₂ m₂ Γ) (γ₃ : Interp.⟦_⟧C H₃ m₃ Γ)
        → NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂
        → NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃
        → NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃ → Set
  TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ =
    NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ (fst P₁) (snd P₁) (fst P₂) (snd P₂) (fst P₃) (snd P₃) (fst D) (snd D)
                 Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃

  -- Context triangles along three paths of packages and a path of sides.
  triG : (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
         {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
       → trSide3 e₁ e₂ e₃ D ≡ D'
       → {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
         {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
         {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
       → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
       → TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ (Q₁.cellTr Γ e₁ γ₁₂) (Q₂.cellTr Γ e₂ γ₂₃) (Q₃.cellTr Γ e₃ γ₁₃)
  triG Γ refl refl refl refl t = t

  triG⁻ : (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
          {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
          (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
        → trSide3 e₁ e₂ e₃ D ≡ D'
        → {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
          {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
          {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
        → TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
        → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ (Q₁.cellTr Γ (sym e₁) γ₁₂) (Q₂.cellTr Γ (sym e₂) γ₂₃) (Q₃.cellTr Γ (sym e₃) γ₁₃)
  triG⁻ Γ refl refl refl refl t = t

  -- The same with the paths first (for concrete faces: no implicit
  -- arguments before Γ).
  toG : {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
        (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
      → trSide3 e₁ e₂ e₃ D ≡ D'
      → (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
        {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
        {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
        {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
      → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
      → TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ (Q₁.cellTr Γ e₁ γ₁₂) (Q₂.cellTr Γ e₂ γ₂₃) (Q₃.cellTr Γ e₃ γ₁₃)
  toG e₁ e₂ e₃ σ Γ = triG Γ e₁ e₂ e₃ σ

  fromG : {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg}
          (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃') {D : Side3 P₁ P₂ P₃} {D' : Side3 P₁' P₂' P₃'}
        → trSide3 e₁ e₂ e₃ D ≡ D'
        → (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
          {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') Γ γ₁ γ₂}
          {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') Γ γ₂ γ₃}
          {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') Γ γ₁ γ₃}
        → TriAt P₁' P₂' P₃' D' Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃
        → TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ (Q₁.cellTr Γ (sym e₁) γ₁₂) (Q₂.cellTr Γ (sym e₂) γ₂₃) (Q₃.cellTr Γ (sym e₃) γ₁₃)
  fromG e₁ e₂ e₃ σ Γ = triG⁻ Γ e₁ e₂ e₃ σ

  ----------------------------------------------------------------------
  -- The pointwise comparison of a side D with a side D′ along edge data.

  module Cmp (S₁ : Q₁.Rel) (Sm₁ : Q₁.Clo S₁) (S₂ : Q₂.Rel) (Sm₂ : Q₂.Clo S₂) (S₃ : Q₃.Rel) (Sm₃ : Q₃.Clo S₃)
             (D : Side3 (S₁ , Sm₁) (S₂ , Sm₂) (S₃ , Sm₃)) where

    TE : (S₁' : Q₁.Rel) (S₂' : Q₂.Rel) (S₃' : Q₃.Rel) → Q₁.RelEq S₁ S₁' → Q₂.RelEq S₂ S₂' → Q₃.RelEq S₃ S₃'
       → TlT3 S₁' S₂' S₃' → Set₁
    TE S₁' S₂' S₃' R₁ R₂ R₃ Tl' =
      (a b : Ob₁) (x₁ : H₁ a b) (x₂ : H₂ (ι₁ a) (ι₁ b)) (x₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)))
      (s₁₂ : S₁ a b x₁ x₂) (s₂₃ : S₂ (ι₁ a) (ι₁ b) x₂ x₃) (s₁₃ : S₃ a b x₁ x₃)
      → fst D a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃
        ≡ Tl' a b x₁ x₂ x₃ (tr id (R₁ a b x₁ x₂) s₁₂) (tr id (R₂ (ι₁ a) (ι₁ b) x₂ x₃) s₂₃) (tr id (R₃ a b x₁ x₃) s₁₃)

    CP : (S₁' : Q₁.Rel) (Sm₁' : Q₁.Clo S₁') (S₂' : Q₂.Rel) (Sm₂' : Q₂.Clo S₂') (S₃' : Q₃.Rel) (Sm₃' : Q₃.Clo S₃')
         (R₁ : Q₁.RelEq S₁ S₁') (C₁ : Q₁.CloEq S₁ S₁' R₁ Sm₁ Sm₁')
         (R₂ : Q₂.RelEq S₂ S₂') (C₂ : Q₂.CloEq S₂ S₂' R₂ Sm₂ Sm₂')
         (R₃ : Q₃.RelEq S₃ S₃') (C₃ : Q₃.CloEq S₃ S₃' R₃ Sm₃ Sm₃')
         (D' : Side3 (S₁' , Sm₁') (S₂' , Sm₂') (S₃' , Sm₃')) → TE S₁' S₂' S₃' R₁ R₂ R₃ (fst D') → Set
    CP S₁' Sm₁' S₂' Sm₂' S₃' Sm₃' R₁ C₁ R₂ C₂ R₃ C₃ D' te =
      (a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
      {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
      {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₃ b c g₁ g₃}
      {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₃ a b f₁ f₃}
      (hg : fst D b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃) (hf : fst D a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃)
      → tr3 (fst D' a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃))
            (C₁ a b c g₁₂ f₁₂) (C₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (C₃ a b c g₁₃ f₁₃)
            (tr id (te a c (m₁ a b c g₁ f₁) (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂ f₂) (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g₃ f₃)
                       (Sm₁ a b c g₁₂ f₁₂) (Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) g₂₃ f₂₃) (Sm₃ a b c g₁₃ f₁₃))
                   (snd D a b c hg hf))
        ≡ snd D' a b c (tr id (te b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃) hg) (tr id (te a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃) hf)

    -- Over the same packages: homotopy induction on TE, funext on the closure.
    IxT : Set
    IxT = Σ Ob₁ λ a → Σ Ob₁ λ b → Σ (H₁ a b) λ x₁ → Σ (H₂ (ι₁ a) (ι₁ b)) λ x₂ → Σ (H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))) λ x₃ →
          Σ (S₁ a b x₁ x₂) λ _ → Σ (S₂ (ι₁ a) (ι₁ b) x₂ x₃) λ _ → S₃ a b x₁ x₃

    uncT : TlT3 S₁ S₂ S₃ → IxT → Set
    uncT Tl (a , b , x₁ , x₂ , x₃ , s₁₂ , s₂₃ , s₁₃) = Tl a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃

    curT : (IxT → Set) → TlT3 S₁ S₂ S₃
    curT T a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ = T (a , b , x₁ , x₂ , x₃ , s₁₂ , s₂₃ , s₁₃)

    TlmT : TlT3 S₁ S₂ S₃ → Set
    TlmT = TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₃ Sm₃

    tlmExt : {Tl : TlT3 S₁ S₂ S₃} (Tlm Tlm' : TlmT Tl)
           → ((a b c : Ob₁) {g₁ : H₁ b c} {g₂ : H₂ (ι₁ b) (ι₁ c)} {g₃ : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))}
              {f₁ : H₁ a b} {f₂ : H₂ (ι₁ a) (ι₁ b)} {f₃ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
              {g₁₂ : S₁ b c g₁ g₂} {g₂₃ : S₂ (ι₁ b) (ι₁ c) g₂ g₃} {g₁₃ : S₃ b c g₁ g₃}
              {f₁₂ : S₁ a b f₁ f₂} {f₂₃ : S₂ (ι₁ a) (ι₁ b) f₂ f₃} {f₁₃ : S₃ a b f₁ f₃}
              (hg : Tl b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃) (hf : Tl a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃)
              → Tlm a b c hg hf ≡ Tlm' a b c hg hf)
           → Tlm ≡ Tlm'
    tlmExt Tlm Tlm' H =
      funext λ a → funext λ b → funext λ c →
      ifunext λ g₁ → ifunext λ g₂ → ifunext λ g₃ → ifunext λ f₁ → ifunext λ f₂ → ifunext λ f₃ →
      ifunext λ g₁₂ → ifunext λ g₂₃ → ifunext λ g₁₃ → ifunext λ f₁₂ → ifunext λ f₂₃ → ifunext λ f₁₃ →
      funext λ hg → funext λ hf →
      H a b c {g₁} {g₂} {g₃} {f₁} {f₂} {f₃} {g₁₂} {g₂₃} {g₁₃} {f₁₂} {f₂₃} {f₁₃} hg hf

    private
      R₁₀ = E₁.reflR S₁
      R₂₀ = E₂.reflR S₂
      R₃₀ = E₃.reflR S₃
      C₁₀ = E₁.reflC S₁ Sm₁
      C₂₀ = E₂.reflC S₂ Sm₂
      C₃₀ = E₃.reflC S₃ Sm₃

      ΨT : (T : IxT → Set) → uncT (fst D) ~ T → Set₁
      ΨT T K = (Tlm' : TlmT (curT T))
             → CP S₁ Sm₁ S₂ Sm₂ S₃ Sm₃ R₁₀ C₁₀ R₂₀ C₂₀ R₃₀ C₃₀ (curT T , Tlm')
                  (λ a b x₁ x₂ x₃ s₁₂ s₂₃ s₁₃ → K (a , b , x₁ , x₂ , x₃ , s₁₂ , s₂₃ , s₁₃))
             → D ≡ (curT T , Tlm')

      sideBase : (D' : Side3 (S₁ , Sm₁) (S₂ , Sm₂) (S₃ , Sm₃)) (te : TE S₁ S₂ S₃ R₁₀ R₂₀ R₃₀ (fst D'))
               → CP S₁ Sm₁ S₂ Sm₂ S₃ Sm₃ R₁₀ C₁₀ R₂₀ C₂₀ R₃₀ C₃₀ D' te → D ≡ D'
      sideBase (Tl' , Tlm') te cp =
        hind (uncT (fst D)) ΨT (λ Tlm'' cp' → ap (λ z → fst D , z) (tlmExt (snd D) Tlm'' cp'))
             (uncT Tl') (λ i → te (fst i) (fst (snd i)) (fst (snd (snd i))) (fst (snd (snd (snd i))))
                                  (fst (snd (snd (snd (snd i))))) (fst (snd (snd (snd (snd (snd i))))))
                                  (fst (snd (snd (snd (snd (snd (snd i)))))))
                                  (snd (snd (snd (snd (snd (snd (snd i))))))))
             Tlm' cp

      Φ₃ : (S₃' : Q₃.Rel) (Sm₃' : Q₃.Clo S₃') (R₃ : Q₃.RelEq S₃ S₃') → Q₃.CloEq S₃ S₃' R₃ Sm₃ Sm₃' → Set₁
      Φ₃ S₃' Sm₃' R₃ C₃ =
        (D' : Side3 (S₁ , Sm₁) (S₂ , Sm₂) (S₃' , Sm₃')) (te : TE S₁ S₂ S₃' R₁₀ R₂₀ R₃ (fst D'))
        → CP S₁ Sm₁ S₂ Sm₂ S₃' Sm₃' R₁₀ C₁₀ R₂₀ C₂₀ R₃ C₃ D' te
        → trSide3 (E₁.ePath S₁ Sm₁ S₁ Sm₁ R₁₀ C₁₀) (E₂.ePath S₂ Sm₂ S₂ Sm₂ R₂₀ C₂₀) (E₃.ePath S₃ Sm₃ S₃' Sm₃' R₃ C₃) D ≡ D'

      base₃ : Φ₃ S₃ Sm₃ R₃₀ C₃₀
      base₃ D' te cp =
          ap3 (λ e₁ e₂ e₃ → trSide3 e₁ e₂ e₃ D) (E₁.ePath-β S₁ Sm₁) (E₂.ePath-β S₂ Sm₂) (E₃.ePath-β S₃ Sm₃)
        ∙ sideBase D' te cp

      Φ₂ : (S₂' : Q₂.Rel) (Sm₂' : Q₂.Clo S₂') (R₂ : Q₂.RelEq S₂ S₂') → Q₂.CloEq S₂ S₂' R₂ Sm₂ Sm₂' → Set₁
      Φ₂ S₂' Sm₂' R₂ C₂ =
        (S₃' : Q₃.Rel) (Sm₃' : Q₃.Clo S₃') (R₃ : Q₃.RelEq S₃ S₃') (C₃ : Q₃.CloEq S₃ S₃' R₃ Sm₃ Sm₃')
        (D' : Side3 (S₁ , Sm₁) (S₂' , Sm₂') (S₃' , Sm₃')) (te : TE S₁ S₂' S₃' R₁₀ R₂ R₃ (fst D'))
        → CP S₁ Sm₁ S₂' Sm₂' S₃' Sm₃' R₁₀ C₁₀ R₂ C₂ R₃ C₃ D' te
        → trSide3 (E₁.ePath S₁ Sm₁ S₁ Sm₁ R₁₀ C₁₀) (E₂.ePath S₂ Sm₂ S₂' Sm₂' R₂ C₂) (E₃.ePath S₃ Sm₃ S₃' Sm₃' R₃ C₃) D ≡ D'

      base₂ : Φ₂ S₂ Sm₂ R₂₀ C₂₀
      base₂ = E₃.edgeInd S₃ Sm₃ Φ₃ base₃

      Φ₁ : (S₁' : Q₁.Rel) (Sm₁' : Q₁.Clo S₁') (R₁ : Q₁.RelEq S₁ S₁') → Q₁.CloEq S₁ S₁' R₁ Sm₁ Sm₁' → Set₁
      Φ₁ S₁' Sm₁' R₁ C₁ =
        (S₂' : Q₂.Rel) (Sm₂' : Q₂.Clo S₂') (R₂ : Q₂.RelEq S₂ S₂') (C₂ : Q₂.CloEq S₂ S₂' R₂ Sm₂ Sm₂')
        (S₃' : Q₃.Rel) (Sm₃' : Q₃.Clo S₃') (R₃ : Q₃.RelEq S₃ S₃') (C₃ : Q₃.CloEq S₃ S₃' R₃ Sm₃ Sm₃')
        (D' : Side3 (S₁' , Sm₁') (S₂' , Sm₂') (S₃' , Sm₃')) (te : TE S₁' S₂' S₃' R₁ R₂ R₃ (fst D'))
        → CP S₁' Sm₁' S₂' Sm₂' S₃' Sm₃' R₁ C₁ R₂ C₂ R₃ C₃ D' te
        → trSide3 (E₁.ePath S₁ Sm₁ S₁' Sm₁' R₁ C₁) (E₂.ePath S₂ Sm₂ S₂' Sm₂' R₂ C₂) (E₃.ePath S₃ Sm₃ S₃' Sm₃' R₃ C₃) D ≡ D'

      base₁ : Φ₁ S₁ Sm₁ R₁₀ C₁₀
      base₁ = E₂.edgeInd S₂ Sm₂ Φ₂ base₂

    -- The side along the three edge paths is D′.
    sideG : (S₁' : Q₁.Rel) (Sm₁' : Q₁.Clo S₁') (R₁ : Q₁.RelEq S₁ S₁') (C₁ : Q₁.CloEq S₁ S₁' R₁ Sm₁ Sm₁')
            (S₂' : Q₂.Rel) (Sm₂' : Q₂.Clo S₂') (R₂ : Q₂.RelEq S₂ S₂') (C₂ : Q₂.CloEq S₂ S₂' R₂ Sm₂ Sm₂')
            (S₃' : Q₃.Rel) (Sm₃' : Q₃.Clo S₃') (R₃ : Q₃.RelEq S₃ S₃') (C₃ : Q₃.CloEq S₃ S₃' R₃ Sm₃ Sm₃')
            (D' : Side3 (S₁' , Sm₁') (S₂' , Sm₂') (S₃' , Sm₃')) (te : TE S₁' S₂' S₃' R₁ R₂ R₃ (fst D'))
          → CP S₁' Sm₁' S₂' Sm₂' S₃' Sm₃' R₁ C₁ R₂ C₂ R₃ C₃ D' te
          → trSide3 (E₁.ePath S₁ Sm₁ S₁' Sm₁' R₁ C₁) (E₂.ePath S₂ Sm₂ S₂' Sm₂' R₂ C₂) (E₃.ePath S₃ Sm₃ S₃' Sm₃' R₃ C₃) D ≡ D'
    sideG = E₁.edgeInd S₁ Sm₁ Φ₁ base₁
