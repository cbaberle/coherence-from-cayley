{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The pointwise associator square at a thin cone amounts to a path from one
-- functoriality path to a fixed path built from the other three.
--
-- This is the generic computation behind (H1) at the joint and at the paths
-- in every degree: the square has a free side.
--
-- Along any F : H → Fam Q with functoriality φ and any source associator
-- α₁, at a flag x →h a →f b →g c and the thin fat cone over a world ŵx
-- of the root (ŵa, ŵb, ŵc the faces, ǧ, f̌, ȟ refl):
--
--   sqThinE : sqThin ≃ (H2 (φ a b c g f) ŵa ≡ πstar)
--
-- with πstar built from the other three values of φ and α₁ only
-- (H2 φ₁⁻¹, then the other side moved along α₁: POfix).  By H2's
-- homomorphism lemmas (H2-∙, H2-ap₂l, H2-∙refl), PO-E (a path over α₁
-- is a path to the transport back), and ∙-move.  Also: H2ff (H2 of a
-- double funext), FCcontr (the fat cone over a contractible root world
-- is contractible, at the thin cone), and small Π/Σ lemmas.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Square where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (zero)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (PO)
open import Cayley.Correctness.Translation.Levels using (Aₖ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseSquare using (Sq)

------------------------------------------------------------------------
-- Paths.

POfix : {A : Set} (P : A → Set) {a a' : A} → a ≡ a' → P a' → P a
POfix P refl r = r

PO-E : {A : Set} (P : A → Set) {a a' : A} (α : a ≡ a') (s : P a) (r : P a')
     → PO P α s r ≃ (s ≡ POfix P α r)
PO-E P refl s r = ≃-refl

∙-move : {Y : Set} {y₀ y y' : Y} (e : y₀ ≡ y) (s : y ≡ y') (r : y₀ ≡ y')
       → (e ∙ s ≡ r) ≃ (s ≡ sym e ∙ r)
∙-move refl s r = ≃-refl

-- H2 of a double funext.
H2ff : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} {k k' : (a : A) (b : B a) → C a b}
       (π : (a : A) (b : B a) → k a b ≡ k' a b) (a : A) (b : B a)
     → happly (happly (funext (λ z → funext (π z))) a) b ≡ π a b
H2ff π a b = ap (λ r → happly (r a) b) (happly-funext (λ z → funext (π z)))
           ∙ happly (happly-funext (π a)) b

------------------------------------------------------------------------
-- Π and Σ.

Π-isContr : {A : Set} {B : A → Set} → ((a : A) → isContr (B a)) → isContr ((a : A) → B a)
Π-isContr c = (λ a → fst (c a)) , (λ k → funext (λ a → snd (c a) (k a)))

empty-isContr : {A : Set} {B : A → Set} → (A → ⊥) → isContr ((a : A) → B a)
empty-isContr e = (λ a → ⊥-elim (e a)) , (λ k → funext (λ a → ⊥-elim (e a)))

Π⊤ : {D : ⊤ → Set} → ((h : ⊤) → D h) ≃ D tt
Π⊤ = (λ k → k tt) , qinv→isEquiv (λ d h → d) (λ _ → refl) (λ _ → refl)

-- Paths to a fixed point.
singl-contr' : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
singl-contr' a = (a , refl) , (λ { (x , refl) → refl })

-- The thin fat cone over the world of a contractible root.
FCcontr : {Qa Qb Qc : Set} (g₂ : ⊤ → Qb → Qc) (f₂ : ⊤ → Qa → Qb) (h₂ : ⊤ → ⊤ → Qa)
        → isContr (Σ (Σ ⊤ (λ _ → Σ Qa (λ ŵa → Σ Qb (λ ŵb → Σ Qc (λ ŵc → (g₂ tt ŵb ≡ ŵc) × (f₂ tt ŵa ≡ ŵb))))))
                     (λ l → Σ ⊤ (λ ŵx → h₂ tt ŵx ≡ fst (snd l))))
FCcontr g₂ f₂ h₂ =
    ((tt , h₂ tt tt , f₂ tt (h₂ tt tt) , g₂ tt (f₂ tt (h₂ tt tt)) , refl , refl) , tt , refl)
  , (λ { ((_ , _ , _ , _ , ǧ , f̌) , _ , ȟ) → k ȟ f̌ ǧ })
  where
    k : {ŵa : _} {ŵb : _} {ŵc : _} (ȟ : h₂ tt tt ≡ ŵa) (f̌ : f₂ tt ŵa ≡ ŵb) (ǧ : g₂ tt ŵb ≡ ŵc)
      → _≡_ {A = Σ (Σ ⊤ (λ _ → Σ _ (λ ŵa → Σ _ (λ ŵb → Σ _ (λ ŵc → (g₂ tt ŵb ≡ ŵc) × (f₂ tt ŵa ≡ ŵb))))))
                     (λ l → Σ ⊤ (λ ŵx → h₂ tt ŵx ≡ fst (snd l)))}
          ((tt , h₂ tt tt , f₂ tt (h₂ tt tt) , g₂ tt (f₂ tt (h₂ tt tt)) , refl , refl) , tt , refl)
          ((tt , _ , _ , _ , ǧ , f̌) , tt , ȟ)
    k refl refl refl = refl

------------------------------------------------------------------------
-- The square at the thin fat cone.

module SqG {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (module I₁)
  open Pointwise H m Q F φ using (H2)
  open import Cayley.LowLevels.Level2.Base Ob using (ap₂)

  private
    n = RCo.famcomp Ob Q

  -- H2 is a homomorphism.
  H2-∙ : {a b : Ob} {u v w : RCo.Fam Ob Q a b} (r : u ≡ v) (s : v ≡ w) (ŵ : Q a tt)
       → H2 (r ∙ s) ŵ ≡ H2 r ŵ ∙ H2 s ŵ
  H2-∙ refl s ŵ = refl

  H2-∙refl : {a b : Ob} {u v : RCo.Fam Ob Q a b} (r : u ≡ v) (ŵ : Q a tt) → H2 (r ∙ refl) ŵ ≡ H2 r ŵ
  H2-∙refl refl ŵ = refl

  H2-ap₂l : {x a c : Ob} {G G' : RCo.Fam Ob Q a c} (r : G ≡ G') (Fh : RCo.Fam Ob Q x a) (ŵ : Q x tt)
          → H2 (ap₂ (n x a c) r (refl {x = Fh})) ŵ ≡ H2 r (Fh tt ŵ)
  H2-ap₂l refl Fh ŵ = refl

  module _ (α₁ : I₁.⟦ Aₖ zero ⟧T tt) (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a) (ŵx : Q x tt) where

    private
      ŵa₀ = F x a h tt ŵx
      ŵb₀ = F a b f tt ŵa₀
      ŵc₀ = F b c g tt ŵb₀
      P : H x c → Set
      P v = F x c v tt ŵx ≡ ŵc₀

    sqThin : Set
    sqThin = Sq H m Q F φ α₁ a b c g f x h ŵa₀ ŵb₀ ŵc₀ refl refl ŵx refl

    -- The fixed side, moved to the free side's end.
    Rside : P (m x b c g (m x a b f h))
    Rside = H2 (φ x b c g (m x a b f h) ∙ ap₂ (n x b c) (refl {x = F b c g}) (φ x a b f h ∙ refl)) ŵx ∙ refl

    πstar : F a c (m a b c g f) tt ŵa₀ ≡ ŵc₀
    πstar = sym (H2 (φ x a c (m a b c g f) h) ŵx) ∙ POfix P (α₁ a b c g f x h) Rside

    Lpath : H2 (φ x a c (m a b c g f) h ∙ ap₂ (n x a c) (φ a b c g f ∙ refl) (refl {x = F x a h})) ŵx ∙ refl
          ≡ H2 (φ x a c (m a b c g f) h) ŵx ∙ H2 (φ a b c g f) ŵa₀
    Lpath = ∙-unitʳ _
          ∙ H2-∙ (φ x a c (m a b c g f) h) (ap₂ (n x a c) (φ a b c g f ∙ refl) (refl {x = F x a h})) ŵx
          ∙ ap (λ s → H2 (φ x a c (m a b c g f) h) ŵx ∙ s)
               (H2-ap₂l (φ a b c g f ∙ refl) (F x a h) ŵx ∙ H2-∙refl (φ a b c g f) ŵa₀)

    sqThinE : sqThin ≃ (H2 (φ a b c g f) ŵa₀ ≡ πstar)
    sqThinE = trE' Lpath
            ● PO-E P (α₁ a b c g f x h) _ Rside
            ● ∙-move (H2 (φ x a c (m a b c g f) h) ŵx) (H2 (φ a b c g f) ŵa₀) (POfix P (α₁ a b c g f x h) Rside)
      where
        trE' : {s s' : P (m x a c (m a b c g f) h)} → s ≡ s'
             → PO P (α₁ a b c g f x h) s Rside ≃ PO P (α₁ a b c g f x h) s' Rside
        trE' refl = ≃-refl

    -- The fixed side, simplified: the transport along any α' equal to α₁
    -- is a whiskering, and the three H2 values are given paths.
    H2-ap₂r : {x' a' c' : Ob} (G : RCo.Fam Ob Q a' c') {Fh Fh' : RCo.Fam Ob Q x' a'} (r : Fh ≡ Fh') (ŵ : Q x' tt)
            → H2 (ap₂ (n x' a' c') (refl {x = G}) r) ŵ ≡ ap (G tt) (H2 r ŵ)
    H2-ap₂r G refl ŵ = refl

    POfix-ap : {v v' : H x c} (α' : v ≡ v') (r : P v') → POfix P α' r ≡ ap (λ v → F x c v tt ŵx) α' ∙ r
    POfix-ap refl r = refl

    Rpath : Rside ≡ H2 (φ x b c g (m x a b f h)) ŵx ∙ ap (F b c g tt) (H2 (φ x a b f h) ŵx)
    Rpath = ∙-unitʳ _
          ∙ H2-∙ (φ x b c g (m x a b f h)) (ap₂ (n x b c) (refl {x = F b c g}) (φ x a b f h ∙ refl)) ŵx
          ∙ ap (λ s → H2 (φ x b c g (m x a b f h)) ŵx ∙ s)
               (H2-ap₂r (F b c g) (φ x a b f h ∙ refl) ŵx ∙ ap (ap (F b c g tt)) (H2-∙refl (φ x a b f h) ŵx))

    πstar≡ : {e' : F x c (m x a c (m a b c g f) h) tt ŵx ≡ F a c (m a b c g f) tt ŵa₀}
             {r₃ : F x c (m x b c g (m x a b f h)) tt ŵx ≡ F b c g tt (F x b (m x a b f h) tt ŵx)}
             {r₄ : F x b (m x a b f h) tt ŵx ≡ ŵb₀}
             {α' : m x a c (m a b c g f) h ≡ m x b c g (m x a b f h)}
           → H2 (φ x a c (m a b c g f) h) ŵx ≡ e' → H2 (φ x b c g (m x a b f h)) ŵx ≡ r₃
           → H2 (φ x a b f h) ŵx ≡ r₄ → α₁ a b c g f x h ≡ α'
           → πstar ≡ sym e' ∙ (ap (λ v → F x c v tt ŵx) α' ∙ (r₃ ∙ ap (F b c g tt) r₄))
    πstar≡ refl refl refl refl =
        ap (λ R → sym (H2 (φ x a c (m a b c g f) h) ŵx) ∙ POfix P (α₁ a b c g f x h) R) Rpath
      ∙ ap (λ s → sym (H2 (φ x a c (m a b c g f) h) ŵx) ∙ s) (POfix-ap (α₁ a b c g f x h) _)

-- Post-composition with a path.
post∙E : {A : Set} {x y z : A} → y ≡ z → (x ≡ y) ≃ (x ≡ z)
post∙E refl = ≃-refl
