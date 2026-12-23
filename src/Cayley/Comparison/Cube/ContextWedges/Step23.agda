{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The path between two naturality packages depends only on the pointwise
-- values of its data, not on how those data are defined.
--
-- A package is a naturality relation on arrows with its closure under
-- composition.  Two faces that share an edge give the data of such a path by
-- separate definitions with identical clauses; this lemma identifies the two
-- paths.
--
--   EPt.RelPt R R'      pointwise inner paths between two relation
--                       witnesses R R' : RelEq S S';
--   EPt.CloPt hR C C'   the two closure witnesses agree along hR: at
--                       each index, C' after the move of Sm's value
--                       along hR is C followed by Sm' applied to the
--                       moves of the arguments (at hR = refl: C' is
--                       C ∙ refl);
--   EPt.ePathPt         ePath S Sm S' Sm' R C ≡ ePath S Sm S' Sm' R' C'
--                       from RelPt and CloPt: homotopy induction
--                       on the uncurried relation path, then funext on the
--                       closure.
--
-- The instances prove RelPt and CloPt by the same case split, with refl or
-- ⊥-elim in every case (Step24, Links.Step07).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step23 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk ; ifunext)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module Edge ; hind)

ap2 : {A₁ : Set ℓ} {A₂ : Set ℓ'} {B : Set ℓ''} (F : A₁ → A₂ → B)
      {x₁ y₁ : A₁} {x₂ y₂ : A₂} → x₁ ≡ y₁ → x₂ ≡ y₂ → F x₁ x₂ ≡ F y₁ y₂
ap2 F refl refl = refl

trR : {X Y : Set} {e e' : X ≡ Y} → e ≡ e' → (x : X) → tr id e x ≡ tr id e' x
trR h x = ap (λ q → tr id q x) h

module EPt {A B : Set} (HA : A → A → Set) (HB : B → B → Set)
           (mA : (a b c : A) → HA b c → HA a b → HA a c) (mB : (a b c : B) → HB b c → HB a b → HB a c)
           (f : A → B) where

  open Pk HA HB mA mB f using (Rel ; Clo ; RelEq ; CloEq)
  open Edge HA HB mA mB f using (ePath ; IxR ; uncR)

  RelPt : {S S' : Rel} → RelEq S S' → RelEq S S' → Set₁
  RelPt R R' = (a b : A) (u : HA a b) (u' : HB (f a) (f b)) → R a b u u' ≡ R' a b u u'

  CloPt : (S : Rel) (Sm : Clo S) (S' : Rel) (Sm' : Clo S') (R R' : RelEq S S') → RelPt R R'
        → CloEq S S' R Sm Sm' → CloEq S S' R' Sm Sm' → Set
  CloPt S Sm S' Sm' R R' hR C C' =
    (a b c : A) {g' : HA b c} {g : HB (f b) (f c)} {f' : HA a b} {f₀ : HB (f a) (f b)}
    (s₁ : S b c g' g) (s₂ : S a b f' f₀)
    → trR (hR a c (mA a b c g' f') (mB (f a) (f b) (f c) g f₀)) (Sm a b c {g'} {g} {f'} {f₀} s₁ s₂)
      ∙ C' a b c {g'} {g} {f'} {f₀} s₁ s₂
      ≡ C a b c {g'} {g} {f'} {f₀} s₁ s₂
      ∙ ap2 (λ x y → Sm' a b c {g'} {g} {f'} {f₀} x y) (trR (hR b c g' g) s₁) (trR (hR a b f' f₀) s₂)

  private
    cloExt : (S : Rel) (Sm : Clo S) (S' : Rel) (Sm' : Clo S') (R : RelEq S S') (C C' : CloEq S S' R Sm Sm')
           → ((a b c : A) {g' : HA b c} {g : HB (f b) (f c)} {f' : HA a b} {f₀ : HB (f a) (f b)}
              (s₁ : S b c g' g) (s₂ : S a b f' f₀) → C a b c {g'} {g} {f'} {f₀} s₁ s₂ ≡ C' a b c {g'} {g} {f'} {f₀} s₁ s₂)
           → C ≡ C'
    cloExt S Sm S' Sm' R C C' H =
      funext λ a → funext λ b → funext λ c →
      ifunext λ g' → ifunext λ g → ifunext λ f' → ifunext λ f₀ →
      funext λ s₁ → funext λ s₂ → H a b c {g'} {g} {f'} {f₀} s₁ s₂

  ePathPt : (S : Rel) (Sm : Clo S) (S' : Rel) (Sm' : Clo S')
            (R : RelEq S S') (C : CloEq S S' R Sm Sm') (R' : RelEq S S') (C' : CloEq S S' R' Sm Sm')
            (hR : RelPt R R') → CloPt S Sm S' Sm' R R' hR C C'
          → ePath S Sm S' Sm' R C ≡ ePath S Sm S' Sm' R' C'
  ePathPt S Sm S' Sm' R C R' C' hR hC =
    hind {A = IxR} {B = λ i → uncR S i ≡ uncR S' i} (λ i → R (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i))))
      (λ g h → (C₁ : CloEq S S' (λ a b u u' → g (a , (b , (u , u')))) Sm Sm')
             → CloPt S Sm S' Sm' R (λ a b u u' → g (a , (b , (u , u')))) (λ a b u u' → h (a , (b , (u , u')))) C C₁
             → ePath S Sm S' Sm' R C ≡ ePath S Sm S' Sm' (λ a b u u' → g (a , (b , (u , u')))) C₁)
      (λ C₁ hC₁ → ap (ePath S Sm S' Sm' R)
                     (cloExt S Sm S' Sm' R C C₁ (λ a b c {g'} {g} {f'} {f₀} s₁ s₂ →
                        sym (hC₁ a b c {g'} {g} {f'} {f₀} s₁ s₂ ∙ ∙-unitʳ (C a b c {g'} {g} {f'} {f₀} s₁ s₂)))))
      (λ i → R' (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i))))
      (λ i → hR (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i))))
      C' hC
