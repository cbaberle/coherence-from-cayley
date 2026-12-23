{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At an identity tower, a value over the category of elements is a value of
-- the source graph together with its pointwise reading.
--
-- So there the five-sided relation 𝔅 (Elements.Relation) is the graph of an
-- equivalence.
--
-- For a tower t : Tw r A (Translation.CellShapes) and related points g
-- (Elements.Relation.𝔅C),
--
--   TwE t g : I∫ A ≃ Σ (a₁ : I₁ A). PtTw t a₁
--
-- the interpretation at ∫F is the source value with its pointwise
-- reading (CayleySide.PointwiseGeneric.Pointwise.PtTw), and
--
--   𝔅T A g a∫ a₁ a₂ aᵣ aω ≃ (TwE a∫ ≡ (a₁ , CmpTw t (a₂ , aᵣ , aω))):
--
-- a∫ is related to the Cayley side's quadruple exactly when it is the source
-- value with the pointwise reading of the relational value and its Ω
-- lift.  By induction on the tower:
--
--   hom   ∫H c∫ d∫ is Σ u₁. F u₁ ĉ ≡ d̂ on the nose, once the objects'
--         relations are refl (homE, homC);
--   Id    the path type of the level below, read through its
--         equivalence and the fundamental lemma at the two ends (IdE);
--         the relation PO5 is then the path type of the two witnesses,
--         which the characterisation below turns into the Σ-path
--         (IdCw);
--   conv  along the conversion, every model's equality matched on
--         reflᶠ (convE).
--
-- No translation is read: the ends are related by the fundamental lemma
-- (Elements.Relation.𝔅t) only.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.IdentityTowers where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ≡E ; apE)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; symᶠ ; hap)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Correctness.Syntax.RelationalModel using (RelF ; rx ; PathOver2)
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; PredF ; px)
open import Cayley.Comparison.Naturality.Elements.Graph using (POtrE)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (Cmp' ; PtIdG ; POfib ; CmpConvG ; module Pointwise)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.Elements.Generic
open import Cayley.Comparison.Naturality.Elements.Relation using (module Bridge)
open import Cayley.Comparison.Naturality.IdentityTowers using (conjE ; conjE-β)

------------------------------------------------------------------------
-- Generic lemmas.

-- Paths into a Σ-type, read as a path and a path over.
ΣPO : {A : Set} (P : A → Set) {u v : Σ A P} → (u ≡ v) ≃ Σ (fst u ≡ fst v) (λ p → PO P p (snd u) (snd v))
ΣPO P = Σ≡E ● Σ-fib (λ p → POtrE P p _ _)

-- Two paths with the same ends agree when their composite is refl.
loopE : {A : Set} (P : A → Set) {x y : Σ A P} (ρs ρu : x ≡ y)
      → (ρs ≡ ρu) ≃ (fst (ΣPO P) (sym ρs ∙ ρu) ≡ (refl , refl))
loopE P refl ρu = apE (ΣPO P) ● ((λ q → sym q) , qinv→isEquiv (λ q → sym q) symsym symsym)
  where
    symsym : {A : Set} {a b : A} (q : a ≡ b) → sym (sym q) ≡ q
    symsym refl = refl

-- At an identity type, from the level below.
module IdTw {A∫ A₁ A₂ : Set} {Aᵣ : A₁ → A₂ → Set} {Aω : A₂ → Set}
            (R : A∫ → (a₁ : A₁) (a₂ : A₂) → Aᵣ a₁ a₂ → Aω a₂ → Set)
            (Pt : A₁ → Set) (Cm : (a₁ : A₁) → Cmp' Aᵣ Aω a₁ ≃ Pt a₁) (e : A∫ ≃ Σ A₁ Pt)
            (c : (a∫ : A∫) (a₁ : A₁) (a₂ : A₂) (aᵣ : Aᵣ a₁ a₂) (aω : Aω a₂)
               → R a∫ a₁ a₂ aᵣ aω ≃ (fst e a∫ ≡ (a₁ , fst (Cm a₁) (a₂ , aᵣ , aω)))) where

  IdE : {s∫ u∫ : A∫} {s₁ u₁ : A₁} {s₂ u₂ : A₂} {sᵣ : Aᵣ s₁ s₂} {uᵣ : Aᵣ u₁ u₂} {sω : Aω s₂} {uω : Aω u₂}
        (rs : R s∫ s₁ s₂ sᵣ sω) (ru : R u∫ u₁ u₂ uᵣ uω)
      → (s∫ ≡ u∫) ≃ Σ (s₁ ≡ u₁) (λ p₁ → PO Pt p₁ (fst (Cm s₁) (s₂ , sᵣ , sω)) (fst (Cm u₁) (u₂ , uᵣ , uω)))
  IdE rs ru = apE e ● conjE (fst (c _ _ _ _ _) rs) (fst (c _ _ _ _ _) ru) ● ΣPO Pt

  IdCw : {s∫ u∫ : A∫} {s₁ u₁ : A₁} {s₂ u₂ : A₂} {sᵣ : Aᵣ s₁ s₂} {uᵣ : Aᵣ u₁ u₂} {sω : Aω s₂} {uω : Aω u₂}
        (rs : R s∫ s₁ s₂ sᵣ sω) (ru : R u∫ u₁ u₂ uᵣ uω)
        (p∫ : s∫ ≡ u∫) (p₁ : s₁ ≡ u₁) (p₂ : s₂ ≡ u₂) (pᵣ : PathOver2 Aᵣ p₁ p₂ sᵣ uᵣ) (pω : PO Aω p₂ sω uω)
      → PO5 R p∫ p₁ p₂ pᵣ pω rs ru
        ≃ (fst (IdE rs ru) p∫ ≡ (p₁ , fst (POfib Cm p₁) (fst (PtIdG Aᵣ Aω p₁) (p₂ , pᵣ , pω))))
  IdCw {s∫} {s₁ = s₁} {s₂ = s₂} {sᵣ = sᵣ} {sω = sω} rs ru refl refl refl refl refl =
      apE (c _ _ _ _ _)
    ● loopE Pt (fst (c _ _ _ _ _) rs) (fst (c _ _ _ _ _) ru)
    ● trE' (ap (fst (ΣPO Pt)) (sym (conjE-β (fst (c _ _ _ _ _) rs) (fst (c _ _ _ _ _) ru))))
    where
      trE' : {B : Set} {b b' : B} {z : B} → b ≡ b' → (b ≡ z) ≃ (b' ≡ z)
      trE' refl = ≃-refl

-- Along a conversion: every model's equality matched on reflᶠ.
module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

  convE : {F∫ G∫ : X∫ → Set} {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set}
          (P∫ : F∫ ≡ᶠ G∫) (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
          {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
          {ΩA : PredF Xω F₂} {ΩB : PredF Xω G₂} (Pω : ΩA ≡ᶠ px P₂ ΩB)
          {BA : RelB X𝔅 F∫ F₁ F₂ RA ΩA} {BB : RelB X𝔅 G∫ G₁ G₂ RB ΩB} (P𝔅 : BA ≡ᶠ rxB P∫ P₁ P₂ Pᵣ Pω BB)
          (x∫ : X∫) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (x𝔅 : X𝔅 x∫ x₁ x₂ xᵣ xω)
          (Pt : F₁ x₁ → Set) (Cm : (a₁ : F₁ x₁) → Cmp' (RA x₁ x₂ xᵣ) (ΩA x₂ xω) a₁ ≃ Pt a₁)
          (e : F∫ x∫ ≃ Σ (F₁ x₁) Pt)
          (c : (a∫ : F∫ x∫) (a₁ : F₁ x₁) (a₂ : F₂ x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) (aω : ΩA x₂ xω a₂)
             → BA x∫ x₁ x₂ xᵣ xω x𝔅 a∫ a₁ a₂ aᵣ aω ≃ (fst e a∫ ≡ (a₁ , fst (Cm a₁) (a₂ , aᵣ , aω))))
        → Σ (G∫ x∫ ≃ Σ (G₁ x₁) (λ b₁ → Pt (coeᶠ (hap (symᶠ P₁) x₁) b₁)))
            (λ e' → (b∫ : G∫ x∫) (b₁ : G₁ x₁) (b₂ : G₂ x₂) (bᵣ : RB x₁ x₂ xᵣ b₁ b₂) (bω : ΩB x₂ xω b₂)
                  → BB x∫ x₁ x₂ xᵣ xω x𝔅 b∫ b₁ b₂ bᵣ bω
                    ≃ (fst e' b∫ ≡ (b₁ , fst (CmpConvG {Xᵣ = Xᵣ} {Xω = Xω} P₁ P₂ {RA = RA} {RB = RB} Pᵣ {PA = ΩA} {PB = ΩB} Pω
                                                       x₁ x₂ xᵣ xω b₁
                                              ● Cm (coeᶠ (hap (symᶠ P₁) x₁) b₁))
                                         (b₂ , bᵣ , bω))))
  convE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ x∫ x₁ x₂ xᵣ xω x𝔅 Pt Cm e c = e , c

------------------------------------------------------------------------
-- At the bridge.

module BridgeTw {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
                (Q : Ob → ⊤ → Set)
                (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
                (φ : (a b c : Ob) (g : H b c) (f : H a b)
                   → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open Bridge H m Q F φ
  open Pointwise H m Q F φ using (PtHom ; PtHomE ; PtTw ; CmpTw)
  open Ω using (ΩC ; ΩT ; Ω≈)

  -- hom: the objects' relations at refl.
  homE : {c∫ d∫ : ∫Ob} {c₁ c₂ d₁ d₂ : Ob} {ĉ : Q c₂ tt} {d̂ : Q d₂ tt}
         (cᵣ : c₁ ≡ c₂) (cb : BO c∫ c₁ c₂ cᵣ ĉ) (dᵣ : d₁ ≡ d₂) (db : BO d∫ d₁ d₂ dᵣ d̂)
       → ∫H c∫ d∫ ≃ Σ (H c₁ d₁) (λ u₁ → PtHom cᵣ dᵣ u₁ ĉ d̂)
  homE refl refl refl refl = ≃-refl

  homC : {c∫ d∫ : ∫Ob} {c₁ c₂ d₁ d₂ : Ob} {ĉ : Q c₂ tt} {d̂ : Q d₂ tt}
         (cᵣ : c₁ ≡ c₂) (cb : BO c∫ c₁ c₂ cᵣ ĉ) (dᵣ : d₁ ≡ d₂) (db : BO d∫ d₁ d₂ dᵣ d̂)
         (u∫ : ∫H c∫ d∫) (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) (uᵣ : homR cᵣ dᵣ u₁ u₂) (ǔ : u₂ tt ĉ ≡ d̂)
       → homB cᵣ cb dᵣ db u∫ u₁ u₂ uᵣ ǔ ≃ (fst (homE cᵣ cb dᵣ db) u∫ ≡ (u₁ , fst (PtHomE cᵣ dᵣ u₁ ĉ d̂) (u₂ , uᵣ , ǔ)))
  homC refl refl refl refl u∫ u₁ u₂ uᵣ ǔ = ≃-refl

  -- The bridge at towers.
  TwE : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A)
        {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
        (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
      → Σ (I∫.⟦ A ⟧T γ∫ ≃ Σ (I₁.⟦ A ⟧T γ₁) (PtTw t γᵣ ω))
          (λ e → (a∫ : I∫.⟦ A ⟧T γ∫) (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂) (aω : ΩT A ω a₂)
               → 𝔅T A g a∫ a₁ a₂ aᵣ aω ≃ (fst e a∫ ≡ (a₁ , fst (CmpTw t γᵣ ω a₁) (a₂ , aᵣ , aω))))
  TwE (twHom c d _) {γᵣ = γᵣ} g =
    homE (⟦ c ⟧oᴿ γᵣ) (𝔅o c g) (⟦ d ⟧oᴿ γᵣ) (𝔅o d g) , homC (⟦ c ⟧oᴿ γᵣ) (𝔅o c g) (⟦ d ⟧oᴿ γᵣ) (𝔅o d g)
  TwE (twId {A} t s u) {γᵣ = γᵣ} {ω} g =
      IdTw.IdE (𝔅T A g) (PtTw t γᵣ ω) (CmpTw t γᵣ ω) (fst (TwE t g)) (snd (TwE t g)) (𝔅t s g) (𝔅t u g)
    , IdTw.IdCw (𝔅T A g) (PtTw t γᵣ ω) (CmpTw t γᵣ ω) (fst (TwE t g)) (snd (TwE t g)) (𝔅t s g) (𝔅t u g)
  TwE {Γ} (twConv {A} {A'} e t) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g =
    convE {X𝔅 = 𝔅C Γ} I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
          {ΩA = λ γ ω → ΩT A ω} {ΩB = λ γ ω → ΩT A' ω} (Ω≈ e)
          {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' g} (𝔅≈ e)
          γ∫ γ₁ γ₂ γᵣ ω g (PtTw t γᵣ ω) (CmpTw t γᵣ ω) (fst (TwE t g)) (snd (TwE t g))
