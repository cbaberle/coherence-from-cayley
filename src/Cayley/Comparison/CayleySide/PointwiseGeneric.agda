{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relational reading of an identity tower, along a map into a family
-- graph, is equivalent to its reading at points: paths between labels, and
-- paths over these.
--
-- This is the case of a single type of the language.
-- CayleySide.PointwiseCells applies it to the body of each cell, under the
-- products over words.
--
-- Fix F : H → Fam Q, Q : Ob → ⊤ → Set (a family graph with one base world,
-- as C≤[ X ] in CayleySide.TruncatedTypes), with functoriality φ.  Pair the
-- relational model along F (Syntax.RelationalModel) with the strict target's
-- Cayley lifts at the worlds Q – tt (Evaluation.StrictLifts.OmegaF Q tt), as
-- in Evaluation.EvaluationRelation's EvHomΩ:
--
--   Cmp A wᵣ ω a₁ = Σ a₂. ⟦ A ⟧Tᴿ wᵣ a₁ a₂ × ΩT A ω a₂
--
-- a relational value together with the Ω lift of its target component.  No
-- other model is needed: a term s gives the point pt s = (⟦ s ⟧, ⟦ s ⟧ᴿ, Ωt
-- s).  On identity towers over hom (Translation.CellShapes.Tw), Cmp is read
-- pointwise (PtTw, CmpTw : Cmp A ≃ PtTw t):
--
--   hom c d   Fᴿ u₁ tt ŵc ≡ ŵd: a path from the face of the label of c
--             to the label of d (PtHomE; forward map EvHomΩ's
--             happly (happly uᵣ tt) ŵc ∙ ǔ);
--   Id A s u  a path over p₁ in the pointwise reading of A, between the
--             readings of pt s and pt u (PtIdG, POfib);
--   conv      along the conversion (CmpConvG, by outer K).
--
-- The worlds are free, with paths to them: the fat form of the cones.
--
-- Φ-equiv: for a fixed target value a₂ with Ω lifts ǎ l over a type L of
-- lifts whose root world (the world of the tower's root object r) is an
-- equivalence L ≃ Q r tt, the pointwise reading of relational values,
-- aᵣ ↦ λ l → CmpTw (a₂ , aᵣ , ǎ l), is an equivalence
--
--   ⟦ A ⟧Tᴿ wᵣ a₁ a₂ ≃ ((l : L) → PtTw t wᵣ (ext l) a₁).
--
-- At hom it is function extensionality composed with the root
-- equivalence and the lift ǔ (Hom-Φ); at Id, happly ∘ ap of the level
-- below after homotopy induction on the target lift (Id-Φ); at a
-- conversion, the level below (Conv-Φ).  φ stays in the relational
-- values (it is inner data); the target values and their lifts are
-- absorbed by the Σ.
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.PointwiseGeneric where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base ; apE ; happlyE)
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; symᶠ ; hap)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (reflˢ)
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF ; rx ; PathOver2)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF ; PO ; PredF ; px)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)

------------------------------------------------------------------------
-- Generic lemmas.

-- Postcomposition with a path, with forward map _∙ q on the nose.
post∙' : {A : Set} {x y z : A} (q : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
post∙' q = (λ p → p ∙ q) , qinv→isEquiv (λ p → p ∙ sym q) (λ p → l p q) (λ p → r p q)
  where
    l : {x y z : _} (p : x ≡ y) (q : y ≡ z) → (p ∙ q) ∙ sym q ≡ p
    l refl refl = refl
    r : {x y z : _} (p : x ≡ z) (q : y ≡ z) → (p ∙ sym q) ∙ q ≡ p
    r refl refl = refl

-- Π over the unit type.
⊤-Π : {B : ⊤ → Set} → ((u : ⊤) → B u) ≃ B tt
⊤-Π = (λ φ → φ tt) , qinv→isEquiv (λ b _ → b) (λ _ → refl) (λ _ → refl)

-- Paths over, in a family of equivalent types.
POfib : {A : Set} {C D : A → Set} (e : (a : A) → C a ≃ D a) {a a' : A} (p : a ≡ a') {x : C a} {y : C a'}
      → PO C p x y ≃ PO D p (fst (e a) x) (fst (e a') y)
POfib e {a} refl = apE (e a)

-- The Σ of a relation and a predicate on its targets, and its identity
-- types.
module _ {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (P : A₂ → Set) where

  Cmp' : A₁ → Set
  Cmp' a₁ = Σ A₂ (λ a₂ → R a₁ a₂ × P a₂)

  private
    idfwd : {a₁ : A₁} {s₂ t₂ : A₂} {sᴿ : R a₁ s₂} {tᴿ : R a₁ t₂} {š : P s₂} {ť : P t₂}
          → Σ (s₂ ≡ t₂) (λ p₂ → PathOver2 R refl p₂ sᴿ tᴿ × PO P p₂ š ť)
          → _≡_ {A = Cmp' a₁} (s₂ , sᴿ , š) (t₂ , tᴿ , ť)
    idfwd (refl , refl , refl) = refl

    idbwd : {a₁ : A₁} {s₂ t₂ : A₂} {sᴿ : R a₁ s₂} {tᴿ : R a₁ t₂} {š : P s₂} {ť : P t₂}
          → _≡_ {A = Cmp' a₁} (s₂ , sᴿ , š) (t₂ , tᴿ , ť)
          → Σ (s₂ ≡ t₂) (λ p₂ → PathOver2 R refl p₂ sᴿ tᴿ × PO P p₂ š ť)
    idbwd refl = refl , refl , refl

    idη : {a₁ : A₁} {s₂ t₂ : A₂} {sᴿ : R a₁ s₂} {tᴿ : R a₁ t₂} {š : P s₂} {ť : P t₂}
          (z : Σ (s₂ ≡ t₂) (λ p₂ → PathOver2 R refl p₂ sᴿ tᴿ × PO P p₂ š ť)) → idbwd (idfwd z) ≡ z
    idη (refl , refl , refl) = refl

    idε : {a₁ : A₁} {s₂ t₂ : A₂} {sᴿ : R a₁ s₂} {tᴿ : R a₁ t₂} {š : P s₂} {ť : P t₂}
          (q : _≡_ {A = Cmp' a₁} (s₂ , sᴿ , š) (t₂ , tᴿ , ť)) → idfwd (idbwd q) ≡ q
    idε refl = refl

  -- The forward map at refl, on a relational path and a lift path.
  idfwd' : {a₁ : A₁} {s₂ : A₂} {sᴿ tᴿ : R a₁ s₂} {š ť : P s₂}
         → sᴿ ≡ tᴿ → š ≡ ť → _≡_ {A = Cmp' a₁} (s₂ , sᴿ , š) (s₂ , tᴿ , ť)
  idfwd' pᵣ p̌ = idfwd (refl , pᵣ , p̌)

  PtIdG : {s₁ t₁ : A₁} {s₂ t₂ : A₂} {sᴿ : R s₁ s₂} {tᴿ : R t₁ t₂} {š : P s₂} {ť : P t₂} (p₁ : s₁ ≡ t₁)
        → Σ (s₂ ≡ t₂) (λ p₂ → PathOver2 R p₁ p₂ sᴿ tᴿ × PO P p₂ š ť) ≃ PO Cmp' p₁ (s₂ , sᴿ , š) (t₂ , tᴿ , ť)
  PtIdG refl = idfwd , qinv→isEquiv idbwd idη idε

-- Along a conversion: the relation and the predicate move together
-- (outer K).
module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} where

  CmpConvG : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
             {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
             {PA : PredF Xω F₂} {PB : PredF Xω G₂} (PΩ : PA ≡ᶠ px P₂ PB)
             (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (b₁ : G₁ x₁)
           → Σ (G₂ x₂) (λ b₂ → RB x₁ x₂ xᵣ b₁ b₂ × PB x₂ xω b₂)
           ≃ Σ (F₂ x₂) (λ a₂ → RA x₁ x₂ xᵣ (coeᶠ (hap (symᶠ P₁) x₁) b₁) a₂ × PA x₂ xω a₂)
  CmpConvG reflᶠ reflᶠ reflᶠ reflᶠ x₁ x₂ xᵣ xω b₁ = ≃-refl

  -- Φ along a conversion is Φ below.
  Conv-Φ : {F₁ G₁ : X₁ → Set} {F₂ G₂ : X₂ → Set} (P₁ : F₁ ≡ᶠ G₁) (P₂ : F₂ ≡ᶠ G₂)
           {RA : RelF Xᵣ F₁ F₂} {RB : RelF Xᵣ G₁ G₂} (Pᵣ : RA ≡ᶠ rx P₁ P₂ RB)
           {PA : PredF Xω F₂} {PB : PredF Xω G₂} (PΩ : PA ≡ᶠ px P₂ PB)
           (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) (L : Set) (xω : L → Xω x₂)
           (Pt : L → F₁ x₁ → Set)
           (E : (l : L) (a₁ : F₁ x₁) → Σ (F₂ x₂) (λ a₂ → RA x₁ x₂ xᵣ a₁ a₂ × PA x₂ (xω l) a₂) ≃ Pt l a₁)
           (IH : (a₁ : F₁ x₁) (a₂ : F₂ x₂) (ǎ : (l : L) → PA x₂ (xω l) a₂)
               → isEquiv (λ (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) (l : L) → fst (E l a₁) (a₂ , aᵣ , ǎ l)))
           (b₁ : G₁ x₁) (b₂ : G₂ x₂) (ǐ : (l : L) → PB x₂ (xω l) b₂)
         → isEquiv (λ (bᵣ : RB x₁ x₂ xᵣ b₁ b₂) (l : L)
                      → fst (CmpConvG P₁ P₂ {RA} {RB} Pᵣ {PA} {PB} PΩ x₁ x₂ xᵣ (xω l) b₁ ● E l (coeᶠ (hap (symᶠ P₁) x₁) b₁))
                            (b₂ , bᵣ , ǐ l))
  Conv-Φ reflᶠ reflᶠ {RA} {RB} reflᶠ {PA} {PB} reflᶠ x₁ x₂ xᵣ L xω Pt E IH b₁ b₂ ǐ = IH b₁ b₂ ǐ

-- Φ at an identity type, from Φ at its type: after homotopy induction
-- on the target lift, it is happly ∘ ap of the level below.
module _ {L A₁ A₂ : Set} (R : A₁ → A₂ → Set) (P : L → A₂ → Set) (Pt : L → A₁ → Set)
         (E : (l : L) (a₁ : A₁) → Cmp' R (P l) a₁ ≃ Pt l a₁)
         (IH : (a₁ : A₁) (a₂ : A₂) (ǎ : (l : L) → P l a₂)
             → isEquiv (λ (aᵣ : R a₁ a₂) (l : L) → fst (E l a₁) (a₂ , aᵣ , ǎ l))) where

  private
    Φ₀ : {s₁ : A₁} {s₂ : A₂} (š : (l : L) → P l s₂) → R s₁ s₂ → (l : L) → Pt l s₁
    Φ₀ {s₁} {s₂} š aᵣ l = fst (E l s₁) (s₂ , aᵣ , š l)

    M : {s₁ : A₁} {s₂ : A₂} {sᴿ tᴿ : R s₁ s₂} (š ť : (l : L) → P l s₂) (p̌ : (l : L) → š l ≡ ť l)
      → sᴿ ≡ tᴿ → (l : L) → fst (E l s₁) (s₂ , sᴿ , š l) ≡ fst (E l s₁) (s₂ , tᴿ , ť l)
    M {s₁} {s₂} š ť p̌ pᵣ l = ap (fst (E l s₁)) (idfwd' R (P l) pᵣ (p̌ l))

    htpy : {s₁ : A₁} {s₂ : A₂} {sᴿ tᴿ : R s₁ s₂} (š : (l : L) → P l s₂) (pᵣ : sᴿ ≡ tᴿ)
         → happly (ap (Φ₀ š) pᵣ) ≡ M š š (λ _ → refl) pᵣ
    htpy š refl = refl

    atRefl : {s₁ : A₁} {s₂ : A₂} (sᴿ tᴿ : R s₁ s₂) (š ť : (l : L) → P l s₂) (Pš : š ≡ ť)
           → isEquiv (M {sᴿ = sᴿ} {tᴿ} š ť (happly Pš))
    atRefl {s₁} {s₂} sᴿ tᴿ š .š refl =
      ≃-htpy (apE (Φ₀ š , IH s₁ s₂ š) ● happlyE) (htpy š)

    atAny : {s₁ : A₁} {s₂ : A₂} (sᴿ tᴿ : R s₁ s₂) (š ť : (l : L) → P l s₂) (p̌ : (l : L) → š l ≡ ť l)
          → isEquiv (M {sᴿ = sᴿ} {tᴿ} š ť p̌)
    atAny sᴿ tᴿ š ť p̌ =
      tr (λ p̌' → isEquiv (M {sᴿ = sᴿ} {tᴿ} š ť p̌')) (happly-funext p̌) (atRefl sᴿ tᴿ š ť (funext p̌))

  Id-Φ : {s₁ t₁ : A₁} {s₂ t₂ : A₂} (sᴿ : R s₁ s₂) (tᴿ : R t₁ t₂) (š : (l : L) → P l s₂) (ť : (l : L) → P l t₂)
         (p₁ : s₁ ≡ t₁) (p₂ : s₂ ≡ t₂) (p̌ : (l : L) → PO (P l) p₂ (š l) (ť l))
       → isEquiv (λ (pᵣ : PathOver2 R p₁ p₂ sᴿ tᴿ) (l : L)
                    → fst (POfib (E l) p₁) (fst (PtIdG R (P l) p₁) (p₂ , pᵣ , p̌ l)))
  Id-Φ sᴿ tᴿ š ť refl refl p̌ = atAny sᴿ tᴿ š ť p̌

------------------------------------------------------------------------
-- The pointwise reading, along F into a family graph.

module Pointwise {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
                 (Q : Ob → ⊤ → Set)
                 (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
                 (φ : (a b c : Ob) (g : H b c) (f : H a b)
                    → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (Fᴿ)
  module Ω = OmegaF Q tt
  open Ω using (ΩC ; ΩT ; Ωo ; Ωt ; Ω≈)

  -- Pointwise application of a path of functions.
  H2 : {a b : Ob} {u v : RCo.Fam Ob Q a b} → u ≡ v → (ŵ : Q a tt) → u tt ŵ ≡ v tt ŵ
  H2 r ŵ = happly (happly r tt) ŵ

  -- A relational value with the Ω lift of its target component.
  Cmp : {Γ : Con} (A : Ty Γ) {w₁ : I₁.⟦ Γ ⟧C} {w₂ : I₂.⟦ Γ ⟧C} → ⟦ Γ ⟧Cᴿ w₁ w₂ → ΩC Γ w₂ → I₁.⟦ A ⟧T w₁ → Set
  Cmp A wᵣ ω = Cmp' (⟦ A ⟧Tᴿ wᵣ) (ΩT A ω)

  -- The point of a term.
  pt : {Γ : Con} {A : Ty Γ} (s : Tm Γ A) {w₁ : I₁.⟦ Γ ⟧C} {w₂ : I₂.⟦ Γ ⟧C} (wᵣ : ⟦ Γ ⟧Cᴿ w₁ w₂) (ω : ΩC Γ w₂)
     → Cmp A wᵣ ω (I₁.⟦ s ⟧t w₁)
  pt s {w₂ = w₂} wᵣ ω = I₂.⟦ s ⟧t w₂ , ⟦ s ⟧tᴿ wᵣ , Ωt s ω

  -- hom: a path from the face of a label to a label.
  PtHom : {c₁ c₂ d₁ d₂ : Ob} (pc : c₁ ≡ c₂) (pd : d₁ ≡ d₂) → H c₁ d₁ → Q c₂ tt → Q d₂ tt → Set
  PtHom pc pd u₁ ŵc ŵd = Fᴿ pc pd u₁ tt ŵc ≡ ŵd

  PtHomE : {c₁ c₂ d₁ d₂ : Ob} (pc : c₁ ≡ c₂) (pd : d₁ ≡ d₂) (u₁ : H c₁ d₁) (ŵc : Q c₂ tt) (ŵd : Q d₂ tt)
         → Σ (RCo.Fam Ob Q c₂ d₂) (λ u₂ → homR pc pd u₁ u₂ × (u₂ tt ŵc ≡ ŵd)) ≃ PtHom pc pd u₁ ŵc ŵd
  PtHomE {c} {_} {d} refl refl u₁ ŵc ŵd =
      (λ z → H2 (fst (snd z)) ŵc ∙ snd (snd z))
    , qinv→isEquiv (λ v → F c d u₁ , refl , v) hη (λ v → refl)
    where
      hη : (z : Σ (RCo.Fam Ob Q c d) (λ u₂ → (F c d u₁ ≡ u₂) × (u₂ tt ŵc ≡ ŵd)))
        → (F c d u₁ , refl , H2 (fst (snd z)) ŵc ∙ snd (snd z)) ≡ z
      hη (_ , refl , ǔ) = refl

  -- The pointwise reading of identity towers over hom.
  mutual
    PtTw : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A
         → {w₁ : I₁.⟦ Γ ⟧C} {w₂ : I₂.⟦ Γ ⟧C} → ⟦ Γ ⟧Cᴿ w₁ w₂ → ΩC Γ w₂ → I₁.⟦ A ⟧T w₁ → Set
    PtTw (twHom c d _)          wᵣ ω u₁ = PtHom (⟦ c ⟧oᴿ wᵣ) (⟦ d ⟧oᴿ wᵣ) u₁ (Ωo c ω) (Ωo d ω)
    PtTw (twId t s u)           wᵣ ω p₁ =
      PO (PtTw t wᵣ ω) p₁ (fst (CmpTw t wᵣ ω _) (pt s wᵣ ω)) (fst (CmpTw t wᵣ ω _) (pt u wᵣ ω))
    PtTw (twConv e t) {w₁}      wᵣ ω a₁ = PtTw t wᵣ ω (coeᶠ (hap (symᶠ I₁.⟦ e ⟧≈) w₁) a₁)

    CmpTw : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A)
            {w₁ : I₁.⟦ Γ ⟧C} {w₂ : I₂.⟦ Γ ⟧C} (wᵣ : ⟦ Γ ⟧Cᴿ w₁ w₂) (ω : ΩC Γ w₂) (a₁ : I₁.⟦ A ⟧T w₁)
          → Cmp A wᵣ ω a₁ ≃ PtTw t wᵣ ω a₁
    CmpTw (twHom c d _)                 wᵣ ω u₁ = PtHomE (⟦ c ⟧oᴿ wᵣ) (⟦ d ⟧oᴿ wᵣ) u₁ (Ωo c ω) (Ωo d ω)
    CmpTw (twId {A} t s u)              wᵣ ω p₁ =
      PtIdG (⟦ A ⟧Tᴿ wᵣ) (ΩT A ω) p₁ ● POfib (λ a₁ → CmpTw t wᵣ ω a₁) p₁
    CmpTw {Γ} (twConv {A} {A'} e t) {w₁} {w₂} wᵣ ω a₁ =
      CmpConvG {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xω = ΩC Γ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
               {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
               {PA = λ γ ω' → ΩT A ω'} {PB = λ γ ω' → ΩT A' ω'} (Ω≈ e) w₁ w₂ wᵣ ω a₁
      ● CmpTw t wᵣ ω (coeᶠ (hap (symᶠ I₁.⟦ e ⟧≈) w₁) a₁)

  ----------------------------------------------------------------------
  -- Relational values are their pointwise readings, over lifts with a
  -- root equivalence.

  Hom-Φ : {c₁ c₂ d₁ d₂ : Ob} (pc : c₁ ≡ c₂) (pd : d₁ ≡ d₂) (u₁ : H c₁ d₁) (u₂ : RCo.Fam Ob Q c₂ d₂)
          (L : Set) (ŵ : L → Q c₂ tt) (ŵE : isEquiv ŵ) (ŵd : L → Q d₂ tt) (ǔ : (l : L) → u₂ tt (ŵ l) ≡ ŵd l)
        → isEquiv (λ (uᵣ : homR pc pd u₁ u₂) (l : L) → fst (PtHomE pc pd u₁ (ŵ l) (ŵd l)) (u₂ , uᵣ , ǔ l))
  Hom-Φ {c} {_} {d} refl refl u₁ u₂ L ŵ ŵE ŵd ǔ =
    snd ( happlyE ● ⊤-Π ● happlyE
        ● Π-base (ŵ , ŵE) (λ ŵ' → F c d u₁ tt ŵ' ≡ u₂ tt ŵ')
        ● Π-fib (λ l → post∙' (ǔ l)))

  -- Opaque: ΦE's forward map is transparent, its
  -- inverse (through funext) stays stuck.
  abstract
    Φ-equiv : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A)
              {w₁ : I₁.⟦ Γ ⟧C} {w₂ : I₂.⟦ Γ ⟧C} (wᵣ : ⟦ Γ ⟧Cᴿ w₁ w₂)
              (L : Set) (ext : L → ΩC Γ w₂) (rE : isEquiv (λ l → Ωo r (ext l)))
              (a₁ : I₁.⟦ A ⟧T w₁) (a₂ : I₂.⟦ A ⟧T w₂) (ǎ : (l : L) → ΩT A (ext l) a₂)
            → isEquiv (λ (aᵣ : ⟦ A ⟧Tᴿ wᵣ a₁ a₂) (l : L) → fst (CmpTw t wᵣ (ext l) a₁) (a₂ , aᵣ , ǎ l))
    Φ-equiv (twHom c d reflˢ) wᵣ L ext rE u₁ u₂ ǔ =
      Hom-Φ (⟦ c ⟧oᴿ wᵣ) (⟦ d ⟧oᴿ wᵣ) u₁ u₂ L (λ l → Ωo c (ext l)) rE (λ l → Ωo d (ext l)) ǔ
    Φ-equiv (twId {A} t s u) wᵣ L ext rE p₁ p₂ p̌ =
      Id-Φ (⟦ A ⟧Tᴿ wᵣ) (λ l → ΩT A (ext l)) (λ l → PtTw t wᵣ (ext l)) (λ l → CmpTw t wᵣ (ext l))
           (Φ-equiv t wᵣ L ext rE)
           (⟦ s ⟧tᴿ wᵣ) (⟦ u ⟧tᴿ wᵣ) (λ l → Ωt s (ext l)) (λ l → Ωt u (ext l)) p₁ p₂ p̌
    Φ-equiv {Γ} (twConv {A} {A'} e t) {w₁} {w₂} wᵣ L ext rE b₁ b₂ ǐ =
      Conv-Φ {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xω = ΩC Γ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
             {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
             {PA = λ γ ω' → ΩT A ω'} {PB = λ γ ω' → ΩT A' ω'} (Ω≈ e) w₁ w₂ wᵣ L ext
             (λ l → PtTw t wᵣ (ext l)) (λ l → CmpTw t wᵣ (ext l)) (Φ-equiv t wᵣ L ext rE) b₁ b₂ ǐ

  -- The pointwise reading, as an equivalence.
  ΦE : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t : Tw r A)
       {w₁ : I₁.⟦ Γ ⟧C} {w₂ : I₂.⟦ Γ ⟧C} (wᵣ : ⟦ Γ ⟧Cᴿ w₁ w₂)
       (L : Set) (ext : L → ΩC Γ w₂) (rE : isEquiv (λ l → Ωo r (ext l)))
       (a₁ : I₁.⟦ A ⟧T w₁) (a₂ : I₂.⟦ A ⟧T w₂) (ǎ : (l : L) → ΩT A (ext l) a₂)
     → ⟦ A ⟧Tᴿ wᵣ a₁ a₂ ≃ ((l : L) → PtTw t wᵣ (ext l) a₁)
  ΦE t wᵣ L ext rE a₁ a₂ ǎ =
    (λ aᵣ l → fst (CmpTw t wᵣ (ext l) a₁) (a₂ , aᵣ , ǎ l)) , Φ-equiv t wᵣ L ext rE a₁ a₂ ǎ
