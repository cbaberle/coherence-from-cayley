{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A cone over the vertices and edges of a simplex, in the Cayley side's
-- form, is the explicit cone of Assembly.Degrees01.
--
-- In the Cayley side's form it is the top data of
-- Assembly.PeelingInstance.TopModel 1 m: labels t over Gr 1 m, and paths p
-- from the faces of an edge label to the labels of its faces.  In the
-- explicit form it has vertex labels v and, for each edge θ, a label with
-- paths from its faces to v.
--
--   cEm : Σ (Ftop) φtop
--           ≃ Σ (v : Th 1 (m+1) → X₀).
--               (θ : Th 2 (m+1)) →
--                 Σ (s : X₁). (σ : Th 1 2) → f₁ s σ ≡ v (θ ⊙ σ)
--
-- At m = ⌈ n ⌉ the right-hand side is StepS.CS' S₁ L n h on the nose
-- (L = Joint.Peeling.eL's image: X₀ = X (fsuc fzero), X₁ = X fzero, f₁ the
-- edge faces by thinnings).  In the joint's split, after the labels and
-- paths of the cone over Gr 2 m are split by dimension (Assembly.Labels at
-- M = 1), this is the part below the triangles.
------------------------------------------------------------------------

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; <-trans ; fzero ; fsuc ; Δ₊-comp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo

module Cayley.Comparison.Assembly.Joint.LowerCone (m : ℕ) (hm : suc zero < m) (X : Ob (suc zero) → Set)
  (F : (a b : Ob (suc zero)) → SL.Δ≤ (suc zero) a b → RCo.Fam (Ob (suc zero)) (λ a _ → X a) a b)
  (φ : (a b c : Ob (suc zero)) (g : SL.Δ≤ (suc zero) b c) (f : SL.Δ≤ (suc zero) a b)
     → F a c (SL.Δ≤-comp (suc zero) a b c g f) ≡ RCo.famcomp (Ob (suc zero)) (λ a _ → X a) a b c (F b c g) (F a b f)) where

open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-fib ; Π-base ; pre∙ ; ×-equiv)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_ ; ΔE-comp)
open import Cayley.Comparison.Assembly.ConeGraphs (suc zero) m using (Gr ; Gr-comp)
open import Cayley.Comparison.Assembly.PeelingInstance using (module TopModel)
open import Cayley.Comparison.Assembly.Peeling using (ΠΣ)
open import Cayley.Comparison.Assembly.Joint.Peeling using (thE)

open TopModel (suc zero) m hm X F φ using (Ftop ; φtop)

-- The vertices of [m] are below its edges.
h0 : zero < m
h0 = <-trans z<s hm

-- The edge faces of an edge label, by thinnings.
f₁ : X fzero → Th 1 2 → X (fsuc fzero)
f₁ e σ = F fzero (fsuc fzero) (fst (thE z<s) σ) tt e

-- S₁'s cone over [m].
ConeS₁ : Set
ConeS₁ = Σ (Th 1 (suc m) → X (fsuc fzero)) (λ v →
           (θ : Th 2 (suc m)) → Σ (X fzero) (λ s → (σ : Th 1 2) → f₁ s σ ≡ v (θ ⊙ σ)))

private
  symE : {A : Set} {x y : A} → (x ≡ y) ≃ (y ≡ x)
  symE = sym , qinv→isEquiv sym ss ss
    where
      ss : {A : Set} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
      ss refl = refl

  n<0 : {n : ℕ} → n < zero → ⊥
  n<0 ()

  Bφ : (Th 2 (suc m) → X fzero) × (Th 1 (suc m) → X (fsuc fzero)) → Set
  Bφ EV = (θ : Th 2 (suc m)) (σ : Th 1 2) → f₁ (fst EV θ) σ ≡ snd EV (θ ⊙ σ)

-- The labels: edges and vertices, by thinnings.
eT : Ftop ≃ ((Th 2 (suc m) → X fzero) × (Th 1 (suc m) → X (fsuc fzero)))
eT = ( (λ t → t fzero , t (fsuc fzero))
     , qinv→isEquiv (λ w → asm (fst w) (snd w))
         (λ t → funext (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc ())) }))
         (λ _ → refl))
   ● ×-equiv (Π-base (thE hm) (λ _ → X fzero)) (Π-base (thE h0) (λ _ → X (fsuc fzero)))
  where
    asm : (Gr fzero (fsuc fzero) → X fzero) → (Gr fzero (fsuc (fsuc fzero)) → X (fsuc fzero)) → Ftop
    asm a c fzero            = a
    asm a c (fsuc fzero)     = c
    asm a c (fsuc (fsuc ()))

-- The paths: one per edge θ and face σ of it, reversed.
eφ : (t : Ftop) → φtop t ≃ Bφ (fst eT t)
eφ t =
    ( (λ w → w fzero (fsuc fzero))
    , qinv→isEquiv asm
        (λ w → funext (λ b → funext (λ c → lem w b c)))
        (λ _ → refl))
  ● Π-base (thE z<s) (λ g → (f : Gr fzero (fsuc fzero)) → t (fsuc fzero) (Δ₊-comp f g) ≡ F fzero (fsuc fzero) g tt (t fzero f))
  ● Π-fib (λ σ → Π-base (thE hm)
                   (λ f → t (fsuc fzero) (Δ₊-comp f (fst (thE z<s) σ)) ≡ f₁ (t fzero f) σ))
  ● Π-fib (λ σ → Π-fib (λ θ → pre∙ (ap (t (fsuc fzero)) (ΔE-comp θ hm σ z<s)) ● symE))
  ● ((λ w θ σ → w σ θ) , qinv→isEquiv (λ w σ θ → w θ σ) (λ _ → refl) (λ _ → refl))
  where
    P : (b c : Ob (suc zero)) → SL.Δ≤ (suc zero) b c → Set
    P b c g = (f : Gr fzero (fsuc b)) → t c (Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ F b c g tt (t b f)

    asm : ((g : SL.Δ≤ (suc zero) fzero (fsuc fzero)) → P fzero (fsuc fzero) g) → φtop t
    asm q fzero            fzero            g = ⊥-elim (<-irrefl (snd (snd g)))
    asm q fzero            (fsuc fzero)     g = q g
    asm q fzero            (fsuc (fsuc ())) g
    asm q (fsuc fzero)     c                g = ⊥-elim (n<0 (snd (snd g)))
    asm q (fsuc (fsuc ())) c                g

    lem : (w : φtop t) (b c : Ob (suc zero)) → asm (w fzero (fsuc fzero)) b c ≡ w b c
    lem w fzero            fzero            = funext (λ g → ⊥-elim (<-irrefl (snd (snd g))))
    lem w fzero            (fsuc fzero)     = refl
    lem w fzero            (fsuc (fsuc ()))
    lem w (fsuc fzero)     c                = funext (λ g → ⊥-elim (n<0 (snd (snd g))))
    lem w (fsuc (fsuc ())) c

-- A cone over Gr 1 m is S₁'s cone over [m].
cEm : Σ Ftop φtop ≃ ConeS₁
cEm =
    Σ-fib eφ
  ● Σ-base eT Bφ
  ● ( (λ { ((E , V) , w) → V , E , w })
    , qinv→isEquiv (λ { (V , E , w) → (E , V) , w }) (λ _ → refl) (λ _ → refl))
  ● Σ-fib (λ V → ΠΣ)
