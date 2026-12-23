{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Every point of a cell context on the Cayley side, with its four readings,
-- has exactly one related point over the category of elements.
--
-- So a pointwise cell can be replaced by a cell of the language, read in the
-- category of elements.  The proof shows that the five-sided relation 𝔅
-- (Elements.Relation) is functional at each type that occurs in a cell:
--
--   FunT A       every quintuple's ∫ partner is unique:
--                isContr (Σ a∫. 𝔅T A g a∫ a₁ a₂ aᵣ aω);
--   funTw        at towers (Elements.IdentityTowers.TwE: a fibre of an
--                equivalence);
--   funΠo        at Πo B: the related objects (o₂ , ô , ob) and
--                (o₁ , oᵣ) are singletons, so the relation is a Π over
--                ∫-objects, and Σ commutes with it;
--   funΠh        at Π (hom c d) B: after the objects' relations are
--                refl, the related letters (u∫ , u𝔅) and (u₂ , uᵣ) are
--                singletons, and an ∫-letter is a source letter with a
--                lift;
--   funΠW        at the cell types ΠW m B over a tower;
--   ctx-contr    the cell contexts: for every point (γ₁, γ₂, γᵣ, ω) of the
--                Cayley side, isContr (Σ γ∫. 𝔅C (Γₖ k) γ∫ γ₁ γ₂ γᵣ ω).
--
-- So the bases of the Cayley side need no contractibility of their own: the
-- related ∫-point is unique at any source, target, and Ω point.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃ ; Σ-contr)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.Elements.Relation using (module Bridge)
open import Cayley.Comparison.Naturality.Elements.IdentityTowers using (module BridgeTw)

------------------------------------------------------------------------
-- Generic lemmas.

-- Π over a singleton, from the right and from the left.
Πsingl : {A : Set} {x : A} (P : (y : A) → x ≡ y → Set) → ((y : A) (p : x ≡ y) → P y p) ≃ P x refl
Πsingl {x = x} P = (λ f → f x refl) , qinv→isEquiv back (λ f → funext (λ y → funext (λ p → ηs f y p))) (λ _ → refl)
  where
    back : P x refl → (y : _) (p : x ≡ y) → P y p
    back d y refl = d
    ηs : (f : (y : _) (p : x ≡ y) → P y p) (y : _) (p : x ≡ y) → back (f x refl) y p ≡ f y p
    ηs f y refl = refl

Πsingl' : {A : Set} {x : A} (P : (y : A) → y ≡ x → Set) → ((y : A) (p : y ≡ x) → P y p) ≃ P x refl
Πsingl' {x = x} P = (λ f → f x refl) , qinv→isEquiv back (λ f → funext (λ y → funext (λ p → ηs f y p))) (λ _ → refl)
  where
    back : P x refl → (y : _) (p : y ≡ x) → P y p
    back d y refl = d
    ηs : (f : (y : _) (p : y ≡ x) → P y p) (y : _) (p : y ≡ x) → back (f x refl) y p ≡ f y p
    ηs f y refl = refl

-- Σ over a Π of relations.
ΣΠ : {I : Set} {A : I → Set} {R : (i : I) → A i → Set}
   → Σ ((i : I) → A i) (λ f → (i : I) → R i (f i)) ≃ ((i : I) → Σ (A i) (R i))
ΣΠ = (λ z i → fst z i , snd z i) , qinv→isEquiv (λ h → (λ i → fst (h i)) , (λ i → snd (h i))) (λ _ → refl) (λ _ → refl)

Πcontr : {I : Set} {A : I → Set} → ((i : I) → isContr (A i)) → isContr ((i : I) → A i)
Πcontr c = (λ i → fst (c i)) , (λ f → funext (λ i → snd (c i) (f i)))

-- A relation over a Π-type whose Π-clause is equivalent to a Π over the
-- same index of the pointwise relation is functional if the pointwise
-- one is.
funΠ : {I : Set} {A : I → Set} (Rel : ((i : I) → A i) → Set) (R : (i : I) → A i → Set)
     → ((f : (i : I) → A i) → Rel f ≃ ((i : I) → R i (f i)))
     → ((i : I) → isContr (Σ (A i) (R i))) → isContr (Σ ((i : I) → A i) Rel)
funΠ Rel R e c = contr-≃ (Σ-fib e ● ΣΠ) (Πcontr c)

------------------------------------------------------------------------
-- At the bridge.

module BridgeFun {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
                 (Q : Ob → ⊤ → Set)
                 (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
                 (φ : (a b c : Ob) (g : H b c) (f : H a b)
                    → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open Bridge H m Q F φ
  open BridgeTw H m Q F φ using (TwE)
  open Ω using (ΩC ; ΩT)

  -- The relation at A is functional in the ∫ component.
  FunT : {Γ : Con} → Ty Γ → Set
  FunT {Γ} A = {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
               (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
               (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂) (aω : ΩT A ω a₂)
             → isContr (Σ (I∫.⟦ A ⟧T γ∫) (λ a∫ → 𝔅T A g a∫ a₁ a₂ aᵣ aω))

  funTw : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → FunT A
  funTw t g a₁ a₂ aᵣ aω =
    contr-≃ (Σ-fib (λ a∫ → snd (TwE t g) a∫ a₁ a₂ aᵣ aω) ● Σ-base (fst (TwE t g)) (λ y → y ≡ _)) (singl-contr' _)
    where
      singl-contr' : {B : Set} (b : B) → isContr (Σ B (λ y → y ≡ b))
      singl-contr' b = (b , refl) , λ { (y , refl) → refl }

  -- Πo: the related objects are singletons.
  funΠo : {Γ : Con} (B : Ty (Γ ▷o)) → FunT B → FunT (Πo B)
  funΠo B fB {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g f₁ f₂ fᵣ fω =
    funΠ (λ f∫ → 𝔅T (Πo B) g f∫ f₁ f₂ fᵣ fω)
         (λ o∫ y → 𝔅T B {γ∫ , o∫} {γ₁ , fst o∫} {γ₂ , fst o∫} {γᵣ , refl} {ω , snd o∫} (g , refl)
                         y (f₁ (fst o∫)) (f₂ (fst o∫)) (fᵣ (fst o∫) (fst o∫) refl) (fω (fst o∫) (snd o∫)))
         (λ f∫ → Π-fib (λ o∫ → reorder o∫ f∫ ● singl₂ o∫ f∫ ● Πsingl' _))
         (λ o∫ → fB (g , refl) (f₁ (fst o∫)) (f₂ (fst o∫)) (fᵣ (fst o∫) (fst o∫) refl) (fω (fst o∫) (snd o∫)))
    where
      P : (f∫ : (o : ∫Ob) → I∫.⟦ B ⟧T (γ∫ , o)) (o∫ : ∫Ob) (o₁ o₂ : Ob) (oᵣ : o₁ ≡ o₂) (ô : Q o₂ tt) → BO o∫ o₁ o₂ oᵣ ô → Set
      P f∫ o∫ o₁ o₂ oᵣ ô ob = 𝔅T B {γ∫ , o∫} {γ₁ , o₁} {γ₂ , o₂} {γᵣ , oᵣ} {ω , ô} (g , ob)
                                  (f∫ o∫) (f₁ o₁) (f₂ o₂) (fᵣ o₁ o₂ oᵣ) (fω o₂ ô)

      reorder : (o∫ : ∫Ob) (f∫ : (o : ∫Ob) → I∫.⟦ B ⟧T (γ∫ , o))
              → ((o₁ o₂ : Ob) (oᵣ : o₁ ≡ o₂) (ô : Q o₂ tt) (ob : BO o∫ o₁ o₂ oᵣ ô) → P f∫ o∫ o₁ o₂ oᵣ ô ob)
                ≃ ((y : ∫Ob) (ob : o∫ ≡ y) (o₁ : Ob) (oᵣ : o₁ ≡ fst y) → P f∫ o∫ o₁ (fst y) oᵣ (snd y) ob)
      reorder o∫ f∫ = (λ k y ob o₁ oᵣ → k o₁ (fst y) oᵣ (snd y) ob)
                    , qinv→isEquiv (λ k o₁ o₂ oᵣ ô ob → k (o₂ , ô) ob o₁ oᵣ) (λ _ → refl) (λ _ → refl)

      singl₂ : (o∫ : ∫Ob) (f∫ : (o : ∫Ob) → I∫.⟦ B ⟧T (γ∫ , o))
             → ((y : ∫Ob) (ob : o∫ ≡ y) (o₁ : Ob) (oᵣ : o₁ ≡ fst y) → P f∫ o∫ o₁ (fst y) oᵣ (snd y) ob)
               ≃ ((o₁ : Ob) (oᵣ : o₁ ≡ fst o∫) → P f∫ o∫ o₁ (fst o∫) oᵣ (snd o∫) refl)
      singl₂ o∫ f∫ = Πsingl (λ y ob → (o₁ : Ob) (oᵣ : o₁ ≡ fst y) → P f∫ o∫ o₁ (fst y) oᵣ (snd y) ob)

  -- Π (hom c d): after the objects' relations are refl, the related
  -- letters are singletons.
  funΠh : {c∫ d∫ : ∫Ob} {c₁ c₂ d₁ d₂ : Ob} {ĉ : Q c₂ tt} {d̂ : Q d₂ tt}
          (cᵣ : c₁ ≡ c₂) (cb : BO c∫ c₁ c₂ cᵣ ĉ) (dᵣ : d₁ ≡ d₂) (db : BO d∫ d₁ d₂ dᵣ d̂)
          (G∫ : ∫H c∫ d∫ → Set) (G₁ : H c₁ d₁ → Set) (G₂ : Fam c₂ d₂ → Set)
          (Gᵣ : (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) → homR cᵣ dᵣ u₁ u₂ → G₁ u₁ → G₂ u₂ → Set)
          (Gω : (u₂ : Fam c₂ d₂) → u₂ tt ĉ ≡ d̂ → G₂ u₂ → Set)
          (GB : (u∫ : ∫H c∫ d∫) (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) (uᵣ : homR cᵣ dᵣ u₁ u₂) (ǔ : u₂ tt ĉ ≡ d̂)
              → homB cᵣ cb dᵣ db u∫ u₁ u₂ uᵣ ǔ
              → G∫ u∫ → (b₁ : G₁ u₁) (b₂ : G₂ u₂) → Gᵣ u₁ u₂ uᵣ b₁ b₂ → Gω u₂ ǔ b₂ → Set)
          (f₁ : (u₁ : H c₁ d₁) → G₁ u₁) (f₂ : (u₂ : Fam c₂ d₂) → G₂ u₂)
          (fᵣ : (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) (uᵣ : homR cᵣ dᵣ u₁ u₂) → Gᵣ u₁ u₂ uᵣ (f₁ u₁) (f₂ u₂))
          (fω : (u₂ : Fam c₂ d₂) (ǔ : u₂ tt ĉ ≡ d̂) → Gω u₂ ǔ (f₂ u₂))
          (hB : (u∫ : ∫H c∫ d∫) (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) (uᵣ : homR cᵣ dᵣ u₁ u₂) (ǔ : u₂ tt ĉ ≡ d̂)
                (u𝔅 : homB cᵣ cb dᵣ db u∫ u₁ u₂ uᵣ ǔ)
              → isContr (Σ (G∫ u∫) (λ y → GB u∫ u₁ u₂ uᵣ ǔ u𝔅 y (f₁ u₁) (f₂ u₂) (fᵣ u₁ u₂ uᵣ) (fω u₂ ǔ))))
        → isContr (Σ ((u∫ : ∫H c∫ d∫) → G∫ u∫)
                     (λ f∫ → (u∫ : ∫H c∫ d∫) (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) (uᵣ : homR cᵣ dᵣ u₁ u₂) (ǔ : u₂ tt ĉ ≡ d̂)
                             (u𝔅 : homB cᵣ cb dᵣ db u∫ u₁ u₂ uᵣ ǔ)
                           → GB u∫ u₁ u₂ uᵣ ǔ u𝔅 (f∫ u∫) (f₁ u₁) (f₂ u₂) (fᵣ u₁ u₂ uᵣ) (fω u₂ ǔ)))
  funΠh {c₂ = c} {d₂ = d} {ĉ} refl refl refl refl G∫ G₁ G₂ Gᵣ Gω GB f₁ f₂ fᵣ fω hB =
    funΠ _ (λ u∫ y → GB u∫ (fst u∫) (F c d (fst u∫)) refl (snd u∫) refl y (f₁ (fst u∫)) (f₂ (F c d (fst u∫)))
                         (fᵣ (fst u∫) (F c d (fst u∫)) refl) (fω (F c d (fst u∫)) (snd u∫)))
         (λ f∫ → reorder f∫ ● Π-fib (λ u₁ → Π-fib (λ u₂ → Π-fib (λ uᵣ → Π-fib (λ ǔ → Πsingl' _)))) ● Π-fib (λ u₁ → Πsingl _ ● Π-fib (λ ǔ → ≃-refl)) ● curry)
         (λ u∫ → hB u∫ (fst u∫) (F c d (fst u∫)) refl (snd u∫) refl)
    where
      Pt : ((u : ∫H (c , ĉ) (d , _)) → G∫ u) → (u∫ : ∫H (c , ĉ) (d , _)) (u₁ : H c d) (u₂ : Fam c d) (uᵣ : F c d u₁ ≡ u₂) (ǔ : u₂ tt ĉ ≡ _)
         → u∫ ≡ (u₁ , H2 uᵣ ĉ ∙ ǔ) → Set
      Pt f∫ u∫ u₁ u₂ uᵣ ǔ u𝔅 = GB u∫ u₁ u₂ uᵣ ǔ u𝔅 (f∫ u∫) (f₁ u₁) (f₂ u₂) (fᵣ u₁ u₂ uᵣ) (fω u₂ ǔ)

      reorder : (f∫ : (u : ∫H (c , ĉ) (d , _)) → G∫ u)
              → ((u∫ : ∫H (c , ĉ) (d , _)) (u₁ : H c d) (u₂ : Fam c d) (uᵣ : F c d u₁ ≡ u₂) (ǔ : u₂ tt ĉ ≡ _)
                 (u𝔅 : u∫ ≡ (u₁ , H2 uᵣ ĉ ∙ ǔ)) → Pt f∫ u∫ u₁ u₂ uᵣ ǔ u𝔅)
                ≃ ((u₁ : H c d) (u₂ : Fam c d) (uᵣ : F c d u₁ ≡ u₂) (ǔ : u₂ tt ĉ ≡ _)
                   (u∫ : ∫H (c , ĉ) (d , _)) (u𝔅 : u∫ ≡ (u₁ , H2 uᵣ ĉ ∙ ǔ)) → Pt f∫ u∫ u₁ u₂ uᵣ ǔ u𝔅)
      reorder f∫ = (λ k u₁ u₂ uᵣ ǔ u∫ u𝔅 → k u∫ u₁ u₂ uᵣ ǔ u𝔅)
                 , qinv→isEquiv (λ k u∫ u₁ u₂ uᵣ ǔ u𝔅 → k u₁ u₂ uᵣ ǔ u∫ u𝔅) (λ _ → refl) (λ _ → refl)

      curry : {R : ∫H (c , ĉ) (d , _) → Set}
            → ((u₁ : H c d) (ǔ : F c d u₁ tt ĉ ≡ _) → R (u₁ , ǔ)) ≃ ((u∫ : ∫H (c , ĉ) (d , _)) → R u∫)
      curry = (λ k u∫ → k (fst u∫) (snd u∫)) , qinv→isEquiv (λ k u₁ ǔ → k (u₁ , ǔ)) (λ _ → refl) (λ _ → refl)

  funΠhT : {Γ : Con} (c d : Obj Γ) (B : Ty (Γ ▷ hom c d)) → FunT B → FunT (Π (hom c d) B)
  funΠhT c d B fB {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g f₁ f₂ fᵣ fω =
    funΠh (⟦ c ⟧oᴿ γᵣ) (𝔅o c g) (⟦ d ⟧oᴿ γᵣ) (𝔅o d g)
          (λ u∫ → I∫.⟦ B ⟧T (γ∫ , u∫)) (λ u₁ → I₁.⟦ B ⟧T (γ₁ , u₁)) (λ u₂ → I₂.⟦ B ⟧T (γ₂ , u₂))
          (λ u₁ u₂ uᵣ b₁ b₂ → ⟦ B ⟧Tᴿ {γ₁ , u₁} {γ₂ , u₂} (γᵣ , uᵣ) b₁ b₂) (λ u₂ ǔ b₂ → ΩT B {γ₂ , u₂} (ω , ǔ) b₂)
          (λ u∫ u₁ u₂ uᵣ ǔ u𝔅 → 𝔅T B {γ∫ , u∫} {γ₁ , u₁} {γ₂ , u₂} {γᵣ , uᵣ} {ω , ǔ} (g , u𝔅))
          f₁ f₂ fᵣ fω
          (λ u∫ u₁ u₂ uᵣ ǔ u𝔅 → fB (g , u𝔅) (f₁ u₁) (f₂ u₂) (fᵣ u₁ u₂ uᵣ) (fω u₂ ǔ))

  -- At the cell types.
  funΠW : (n : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W n)) → FunT B → FunT (ΠW n B)
  funΠW zero B fB =
    funΠo (Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))))
      (funΠo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)))
        (funΠo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))
          (funΠhT (oso oz) oz (Π (hom (os (oso (oso oz))) (os (oso oz))) B)
            (funΠhT (os (oso (oso oz))) (os (oso oz)) B fB))))
  funΠW (suc n) B fB =
    funΠW n (Πo (Π (hom oz (oso (fstW n))) B)) (funΠo (Π (hom oz (oso (fstW n))) B) (funΠhT oz (oso (fstW n)) B fB))

  funA : (k : ℕᵉ) → FunT (Aₖ k)
  funA k = funΠW (Lvl.m (tower k)) (Lvl.B (tower k)) (funTw (NC.bodyTw k))

  -- Every stage-A point of a signature context has exactly one related
  -- ∫-point.
  ctx-contr : (k : ℕᵉ) (γ₁ : I₁.⟦ Γₖ k ⟧C) (γ₂ : I₂.⟦ Γₖ k ⟧C) (γᵣ : ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂) (ω : ΩC (Γₖ k) γ₂)
            → isContr (Σ (I∫.⟦ Γₖ k ⟧C) (λ γ∫ → 𝔅C (Γₖ k) γ∫ γ₁ γ₂ γᵣ ω))
  ctx-contr zero γ₁ γ₂ γᵣ ω = (tt , tt) , λ _ → refl
  ctx-contr (suc k) (γ₁ , c₁) (γ₂ , c₂) (γᵣ , cᵣ) (ω , č) =
    contr-≃ reassoc (Σ-contr (ctx-contr k γ₁ γ₂ γᵣ ω) (λ z → funA k (snd z) c₁ c₂ cᵣ č))
    where
      reassoc : Σ (Σ (I∫.⟦ Γₖ k ⟧C) (I∫.⟦ Aₖ k ⟧T)) (λ y → Σ (𝔅C (Γₖ k) (fst y) γ₁ γ₂ γᵣ ω) (λ g → 𝔅T (Aₖ k) g (snd y) c₁ c₂ cᵣ č))
              ≃ Σ (Σ (I∫.⟦ Γₖ k ⟧C) (λ γ∫ → 𝔅C (Γₖ k) γ∫ γ₁ γ₂ γᵣ ω))
                  (λ z → Σ (I∫.⟦ Aₖ k ⟧T (fst z)) (λ c∫ → 𝔅T (Aₖ k) (snd z) c∫ c₁ c₂ cᵣ č))
      reassoc = (λ { ((γ∫ , c∫) , (g , c𝔅)) → (γ∫ , g) , (c∫ , c𝔅) })
              , qinv→isEquiv (λ { ((γ∫ , g) , (c∫ , c𝔅)) → ((γ∫ , c∫) , (g , c𝔅)) }) (λ _ → refl) (λ _ → refl)
