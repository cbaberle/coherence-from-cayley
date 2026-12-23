{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Moving a triangle of naturality relations along a homotopy of its second
-- map commutes with projecting its context to the level below.
--
-- The cube's (L, c, T′) triangle is Step05's, moved along the homotopy hc
-- between the two maps from c to T′ (Setup.Vertices.cellsB′).  So its level
-- step needs this fact, which holds at any naturality data and any homotopy
-- h : ι₂ ~ ι₂′.
--
--   bridgeT-fst  Setup.TriangleHomotopy.bridgeT commutes with the context
--             projection, over Tower.Step20.bridgeC-fst on both bridged
--             sides (homotopy induction; the base case by hind-β three
--             times and the J-lemma M on the bridgeC-β paths);
--   N         the same for bridgeT followed by a correction e▷ of its
--             1→3 side, given the corrections' 2-cell
--             ap fst e▷ ≡ bridgeC-fst ∙ e (Setup.Vertices.cellsB′'s form);
--   cohβ      that 2-cell when h ∘ ι₁ is λ _ → refl (cellsB′'s case:
--             hc is refl on the nose at the images of L).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenWedges.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax using (Con ; Ty ; _▷_)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Cube.Setup.PackageHomotopy using (hind ; hind-β ; module Bridge)
open import Cayley.Comparison.Cube.Setup.TriangleHomotopy using (trTri23 ; module BridgeT)
open import Cayley.Comparison.Cube.Tower.Step20 using (bridgeC-fst)
import Cayley.Comparison.Cube.GivenWedges.Step01 as KK4
open KK4 using (tr3)

------------------------------------------------------------------------
-- Generic lemmas.

ap₃ : {A B C D : Set} (f : A → B → C → D) {a a' : A} {b b' : B} {c c' : C}
    → a ≡ a' → b ≡ b' → c ≡ c' → f a b c ≡ f a' b' c'
ap₃ f refl refl refl = refl

post-ε : {X : Set} {x y z : X} (r : y ≡ z) (p : x ≡ z) → (p ∙ sym r) ∙ r ≡ p
post-ε refl p = ap (λ s → s ∙ refl) (∙-unitʳ p) ∙ ∙-unitʳ p

module _ {X Y W : Set} (F : X → Y → W → Set) where

  tr3-a : {x : X} {y y' : Y} {w w' : W} (b : y ≡ y') (c : w ≡ w') (t : F x y w)
        → tr3 F refl b refl (tr3 F refl refl c t) ≡ tr3 F refl b c t
  tr3-a refl refl t = refl

  tr3-b : {x : X} {y y' : Y} {w w' w'' : W} (b : y ≡ y') (c : w ≡ w') (e : w' ≡ w'') (t : F x y w)
        → tr3 F refl b (c ∙ e) t ≡ tr3 F refl refl e (tr3 F refl b c t)
  tr3-b refl refl e t = refl

  tr3-c : {x x' : X} {y y' y'' : Y} {w w' : W} (a : x ≡ x') (b : y ≡ y') (b' : y' ≡ y'') (c : w ≡ w') (t : F x y w)
        → tr3 F a (b ∙ b') c t ≡ tr3 F a b' c (tr3 F refl b refl t)
  tr3-c a refl b' c t = refl

-- a map of triangle families, natural in the edges
tr3-nat : {X Y Y' W : Set} (F : X → Y → W → Set) (G : X → Y' → W → Set) (g : Y → Y')
          (φ : {x : X} {y : Y} {w : W} → F x y w → G x (g y) w)
          {x x' : X} {y y' : Y} {w w' : W} (a : x ≡ x') (b : y ≡ y') (c : w ≡ w') (t : F x y w)
        → φ (tr3 F a b c t) ≡ tr3 G a (ap g b) c (φ t)
tr3-nat F G g φ refl refl refl t = refl

tr23-is : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set}
          (T : Tri R₁₂ R₂₃ R₁₃) {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {r₁₂ : R₁₂ a₁ a₂} {r₂₃ : R₂₃ a₂ a₃}
          {r₁₃ r₁₃' : R₁₃ a₁ a₃} (e : r₁₃ ≡ r₁₃') (t : T a₁ a₂ a₃ r₁₂ r₂₃ r₁₃)
        → tr3 (T a₁ a₂ a₃) refl refl e t ≡ trTri23 T refl e t
tr23-is T refl t = refl

------------------------------------------------------------------------
-- The bridge commutes with the context projection on triangles.

module BrFst {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂)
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

  module BT = BridgeT ι₁ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ ι₂ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  -- the triangle families, given and moved
  CT0 : (Γ : Con) → _
  CT0 Γ = NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ

  CT : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') (Γ : Con) → _
  CT ι₂' h Γ = NatTri.⟦_⟧Cᵀ ι₁ ι₂' H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ (BT.S₂h h) (BT.Sm₂h h) (BT.S₁₃h h) (BT.Sm₁₃h h) (BT.Tlh h) (BT.Tlmh h) Γ

  -- the bridged sides
  B₂₃ : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') (Γ : Con) {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
      → NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃ → NatI.⟦_⟧Cᴺ ι₂' H₂ H₃ m₂ m₃ (BT.S₂h h) (BT.Sm₂h h) Γ γ₂ γ₃
  B₂₃ ι₂' h Γ r = Bridge.bridgeC H₂ H₃ m₂ m₃ S₂ Sm₂ ι₂' h Γ r

  B₁₃ : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
      → NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃
      → NatI.⟦_⟧Cᴺ (λ a → ι₂' (ι₁ a)) H₁ H₃ m₁ m₃ (BT.S₁₃h h) (BT.Sm₁₃h h) Γ γ₁ γ₃
  B₁₃ ι₂' h Γ r = Bridge.bridgeC H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (λ a → ι₂' (ι₁ a)) (λ a → h (ι₁ a)) Γ r

  module AtΓ (Γ : Con) (A : Ty Γ)
             (γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)) (γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)) (γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A))
             (γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ (Γ ▷ A) γ₁ γ₂)
             (γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷ A) γ₂ γ₃)
             (γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (Γ ▷ A) γ₁ γ₃) where

    -- the bridged sides' projection steps (Tower.Step20.bridgeC-fst)
    b₂₃ : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') → fst (B₂₃ ι₂' h (Γ ▷ A) γ₂₃) ≡ B₂₃ ι₂' h Γ (fst γ₂₃)
    b₂₃ ι₂' h = bridgeC-fst H₂ H₃ m₂ m₃ S₂ Sm₂ ι₂' h Γ A γ₂₃

    b₁₃ : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') → fst (B₁₃ ι₂' h (Γ ▷ A) γ₁₃) ≡ B₁₃ ι₂' h Γ (fst γ₁₃)
    b₁₃ ι₂' h = bridgeC-fst H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (λ a → ι₂' (ι₁ a)) (λ a → h (ι₁ a)) Γ A γ₁₃

    -- the β-paths of the two sides, at Γ ▷ A and at Γ
    β₂₃▷ : B₂₃ ι₂ (λ _ → refl) (Γ ▷ A) γ₂₃ ≡ γ₂₃
    β₂₃▷ = Bridge.bridgeC-β H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷ A) γ₂₃

    β₂₃ : B₂₃ ι₂ (λ _ → refl) Γ (fst γ₂₃) ≡ fst γ₂₃
    β₂₃ = Bridge.bridgeC-β H₂ H₃ m₂ m₃ S₂ Sm₂ Γ (fst γ₂₃)

    β₁₃▷ : B₁₃ ι₂ (λ _ → refl) (Γ ▷ A) γ₁₃ ≡ γ₁₃
    β₁₃▷ = Bridge.bridgeC-β H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (Γ ▷ A) γ₁₃

    β₁₃ : B₁₃ ι₂ (λ _ → refl) Γ (fst γ₁₃) ≡ fst γ₁₃
    β₁₃ = Bridge.bridgeC-β H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ (fst γ₁₃)

    -- the statement, at every homotopy
    Q : (ι₂' : Ob₂ → Ob₃) → ι₂ ~ ι₂' → Set
    Q ι₂' h = (c : CT0 (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
            → tr3 (CT ι₂' h Γ (fst γ₁) (fst γ₂) (fst γ₃)) refl (b₂₃ ι₂' h) (b₁₃ ι₂' h)
                  (fst (BT.bridgeT (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} ι₂' h c))
              ≡ BT.bridgeT Γ {fst γ₁} {fst γ₂} {fst γ₃} {fst γ₁₂} {fst γ₂₃} {fst γ₁₃} ι₂' h (fst c)

    -- the base case: a J-lemma on the β-paths
    M : {x₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ (Γ ▷ A) γ₂ γ₃}
        {x₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (Γ ▷ A) γ₁ γ₃}
        {y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ (fst γ₂) (fst γ₃)}
        {y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ (fst γ₁) (fst γ₃)}
        (e₂₃ : x₂₃ ≡ γ₂₃) (e₁₃ : x₁₃ ≡ γ₁₃) (f₂₃ : y₂₃ ≡ fst γ₂₃) (f₁₃ : y₁₃ ≡ fst γ₁₃)
        (c : CT0 (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      → tr3 (CT0 Γ (fst γ₁) (fst γ₂) (fst γ₃)) refl (ap fst e₂₃ ∙ sym f₂₃) (ap fst e₁₃ ∙ sym f₁₃)
            (fst (trTri23 (CT0 (Γ ▷ A)) (sym e₂₃) (sym e₁₃) c))
        ≡ trTri23 (CT0 Γ) (sym f₂₃) (sym f₁₃) (fst c)
    M refl refl refl refl c = refl

    base : Q ι₂ (λ _ → refl)
    base c =
        ap₃ (λ x y z → tr3 (CT ι₂ (λ _ → refl) Γ (fst γ₁) (fst γ₂) (fst γ₃)) refl x y (fst (z c)))
            (hind-β {f = ι₂} (λ f'' h' → fst (Bridge.bridgeC H₂ H₃ m₂ m₃ S₂ Sm₂ f'' h' (Γ ▷ A) γ₂₃) ≡ Bridge.bridgeC H₂ H₃ m₂ m₃ S₂ Sm₂ f'' h' Γ (fst γ₂₃))
                    (ap fst β₂₃▷ ∙ sym β₂₃))
            (hind-β {f = λ a → ι₂ (ι₁ a)} (λ f'' h' → fst (Bridge.bridgeC H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ f'' h' (Γ ▷ A) γ₁₃) ≡ Bridge.bridgeC H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ f'' h' Γ (fst γ₁₃))
                    (ap fst β₁₃▷ ∙ sym β₁₃))
            (hind-β {f = ι₂} (BT.CtxT (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃}) (trTri23 (CT0 (Γ ▷ A)) (sym β₂₃▷) (sym β₁₃▷)))
      ∙ M β₂₃▷ β₁₃▷ β₂₃ β₁₃ c
      ∙ sym (happly (hind-β {f = ι₂} (BT.CtxT Γ {fst γ₁} {fst γ₂} {fst γ₃} {fst γ₁₂} {fst γ₂₃} {fst γ₁₃})
                            (trTri23 (CT0 Γ) (sym β₂₃) (sym β₁₃)))
                    (fst c))

    bridgeT-fst : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂') → Q ι₂' h
    bridgeT-fst = hind Q base

    -- with a correction of the 1→3 side, given the corrections' 2-cell
    fstT23 : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂')
             {x▷ : NatI.⟦_⟧Cᴺ (λ a → ι₂' (ι₁ a)) H₁ H₃ m₁ m₃ (BT.S₁₃h h) (BT.Sm₁₃h h) (Γ ▷ A) γ₁ γ₃}
             (e▷ : B₁₃ ι₂' h (Γ ▷ A) γ₁₃ ≡ x▷)
             (X : CT ι₂' h (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ (B₂₃ ι₂' h (Γ ▷ A) γ₂₃) (B₁₃ ι₂' h (Γ ▷ A) γ₁₃))
           → fst (trTri23 (CT ι₂' h (Γ ▷ A)) refl e▷ X)
             ≡ tr3 (CT ι₂' h Γ (fst γ₁) (fst γ₂) (fst γ₃)) refl refl (ap fst e▷) (fst X)
    fstT23 ι₂' h refl X = refl

    N : (ι₂' : Ob₂ → Ob₃) (h : ι₂ ~ ι₂')
        {x▷ : NatI.⟦_⟧Cᴺ (λ a → ι₂' (ι₁ a)) H₁ H₃ m₁ m₃ (BT.S₁₃h h) (BT.Sm₁₃h h) (Γ ▷ A) γ₁ γ₃}
        (e▷ : B₁₃ ι₂' h (Γ ▷ A) γ₁₃ ≡ x▷) (e : B₁₃ ι₂' h Γ (fst γ₁₃) ≡ fst x▷)
        (coh : ap fst e▷ ≡ b₁₃ ι₂' h ∙ e)
        (c : CT0 (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
      → tr3 (CT ι₂' h Γ (fst γ₁) (fst γ₂) (fst γ₃)) refl (b₂₃ ι₂' h) refl
            (fst (trTri23 (CT ι₂' h (Γ ▷ A)) refl e▷ (BT.bridgeT (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} ι₂' h c)))
        ≡ trTri23 (CT ι₂' h Γ) refl e (BT.bridgeT Γ {fst γ₁} {fst γ₂} {fst γ₃} {fst γ₁₂} {fst γ₂₃} {fst γ₁₃} ι₂' h (fst c))
    N ι₂' h e▷ e coh c =
        ap (tr3 F refl (b₂₃ ι₂' h) refl) (fstT23 ι₂' h e▷ X)
      ∙ tr3-a F (b₂₃ ι₂' h) (ap fst e▷) (fst X)
      ∙ ap (λ p → tr3 F refl (b₂₃ ι₂' h) p (fst X)) coh
      ∙ tr3-b F (b₂₃ ι₂' h) (b₁₃ ι₂' h) e (fst X)
      ∙ ap (tr3 F refl refl e) (bridgeT-fst ι₂' h c)
      ∙ tr23-is (CT ι₂' h Γ) e (BT.bridgeT Γ {fst γ₁} {fst γ₂} {fst γ₃} {fst γ₁₂} {fst γ₂₃} {fst γ₁₃} ι₂' h (fst c))
      where
        F : _
        F = CT ι₂' h Γ (fst γ₁) (fst γ₂) (fst γ₃)
        X : _
        X = BT.bridgeT (Γ ▷ A) {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} ι₂' h c

    -- the 2-cell at the trivial homotopy on the 1→3 side
    cohβ : ap fst β₁₃▷ ≡ bridgeC-fst H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ (λ a → ι₂ (ι₁ a)) (λ _ → refl) Γ A γ₁₃ ∙ β₁₃
    cohβ = sym ( ap (λ u → u ∙ β₁₃)
                    (hind-β {f = λ a → ι₂ (ι₁ a)} (λ f'' h' → fst (Bridge.bridgeC H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ f'' h' (Γ ▷ A) γ₁₃) ≡ Bridge.bridgeC H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ f'' h' Γ (fst γ₁₃))
                            (ap fst β₁₃▷ ∙ sym β₁₃))
               ∙ post-ε β₁₃ (ap fst β₁₃▷))
