{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- SST≤ 2, in the Cayley side's form, is the explicit data of degrees at most
-- 1 with a type of triangles and a map from it to the explicit cones.
--
--   peel₂ : CayleySide.Main zero .Dataᴾ γδ ≃ Data₂
--         = Σ (L : Data₁). Σ X₂. (X₂ → StepS.CS' S₁ L 2 ≤r),
--
-- so that the tower runs through Assembly.Degrees01's T₂ and continues with
-- the Cayley side from degree 2 on (C' of StepP 3 at j = zero is this C').
-- The Cayley side's cells at level zero are the unit, so this is the level-0
-- data only:
--
--   splitE of Assembly.LevelZeroSplit at M = 1 (cells ⊤): the triangles
--        against the lower data, and the Π over the triangles swapped
--        outward (forward maps restrict);
--   eL   the data of degree 1 over Δ≤ 1 are Data₁ (the edge faces by
--        thinnings through DependentSide.Thinnings.ΔE; the functoriality
--        witnesses are contractible, Δ≤ 1 has no composable pairs);
--   cE   a cone over Gr 1 2 (labels t, paths p) is S₁'s cone over [2]:
--        vertex labels v, and for each edge θ a label with paths from its
--        faces to v (DependentSide.Thinnings.ΔE-comp for composites, paths
--        reversed).
--
-- Every forward map computes.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Peeling where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-fib ; Π-base ; pre∙ ; ×-equiv)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.CayleySide.TruncatedData using (<-irrefl ; deg-bound)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_ ; ΔE ; ΔE-comp)
open import Cayley.Comparison.LowDegrees.Degree2 using (postE)
open import Cayley.Correctness.Translation.Words using () renaming (zero to zeroᵂ)
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
open import Cayley.Comparison.Assembly.ConeGraphs 1 2 using (Gr ; Gr-comp)
open import Cayley.Comparison.Assembly.Peeling using (Σ⊤ ; ΠΣ)
open import Cayley.Comparison.DependentSide.Tower using (zero ; suc)
open import Cayley.Comparison.Assembly.Interface using (StepP ; module StepS ; ≤r)
open import Cayley.Comparison.Assembly.Degrees01 using (Data₁ ; S₁ ; Data₂)

module A0 = CayleySide zeroᵂ
module Sp = LevelZeroSplit 1

------------------------------------------------------------------------
-- Faces as thinnings.

thE : {m n : ℕ} → m < n → Th (suc m) (suc n) ≃ Δ₊ m n
thE h = ( (λ σ → σ , h)
        , qinv→isEquiv fst (λ _ → refl) (λ w → ×-path refl (<-isProp h (snd w))))
      ● ΔE

private
  symE : {A : Set} {x y : A} → (x ≡ y) ≃ (y ≡ x)
  symE = sym , qinv→isEquiv sym ss ss
    where
      ss : {A : Set} {x y : A} (p : x ≡ y) → sym (sym p) ≡ p
      ss refl = refl

  n<0 : {n : ℕ} → n < zero → ⊥
  n<0 ()

  -- No composable pair in degrees ≤ 1.
  no2 : {k m n : ℕ} → k < m → m < n → n < suc (suc zero) → ⊥
  no2 {n = zero}           p ()      r
  no2 {n = suc zero}       () z<s    r
  no2 {n = suc zero}       p (s<s ()) r
  no2 {n = suc (suc n)}    p q       (s<s (s<s ()))

  contr⊤ : {A : Set} → isContr A → A ≃ ⊤
  contr⊤ (a , p) = (λ _ → tt) , qinv→isEquiv (λ _ → a) p (λ _ → refl)

------------------------------------------------------------------------
-- The data of degree ≤ 1 over Δ≤ 1 are Data₁.

module _ (Xs : Sp.ObS → Set) where

  eF₁ : Sp.SmallF Xs ≃ (Xs fzero → Th 1 2 → Xs (fsuc fzero))
  eF₁ = (λ Fs t σ → Fs fzero (fsuc fzero) (fst (thE z<s) σ) tt t)
      , qinv→isEquiv asm (λ Fs → funext (λ a → funext (λ b → funext (lem Fs a b)))) (λ f → funext (λ t → funext (λ σ → ap (f t) (inv-η (thE z<s) σ))))
    where
      asm : (Xs fzero → Th 1 2 → Xs (fsuc fzero)) → Sp.SmallF Xs
      asm f fzero               fzero               h     = ⊥-elim (<-irrefl (snd (snd h)))
      asm f fzero               (fsuc fzero)        h u t = f t (inv (thE z<s) h)
      asm f fzero               (fsuc (fsuc ()))    h
      asm f (fsuc fzero)        b                   h     = ⊥-elim (n<0 (snd (snd h)))
      asm f (fsuc (fsuc ()))    b                   h

      lem : (Fs : Sp.SmallF Xs) (a b : Sp.ObS) (h : Sp.S.Δ≤ a b)
          → asm (λ t σ → Fs fzero (fsuc fzero) (fst (thE z<s) σ) tt t) a b h ≡ Fs a b h
      lem Fs fzero            fzero            h = ⊥-elim (<-irrefl (snd (snd h)))
      lem Fs fzero            (fsuc fzero)     h = funext (λ u → funext (λ t → ap (λ k → Fs fzero (fsuc fzero) k tt t) (inv-ε (thE z<s) h)))
      lem Fs fzero            (fsuc (fsuc ())) h
      lem Fs (fsuc fzero)     b                h = ⊥-elim (n<0 (snd (snd h)))
      lem Fs (fsuc (fsuc ())) b                h

  φ₁-contr : (Fs : Sp.SmallF Xs) → isContr (Sp.Smallφ Xs Fs)
  φ₁-contr Fs = (λ a b c g f → ⊥-elim (bad a b c g f))
              , (λ ψ → funext (λ a → funext (λ b → funext (λ c → funext (λ g → funext (λ f → ⊥-elim (bad a b c g f)))))))
    where
      bad : (a b c : Sp.ObS) → Sp.S.Δ≤ b c → Sp.S.Δ≤ a b → ⊥
      bad a b c g f = no2 (snd (snd g)) (snd (snd f)) (deg-bound 1 a)

eX₁ : (Sp.ObS → Set) ≃ Σ Set (λ _ → Set)
eX₁ = (λ X → X (fsuc fzero) , X fzero)
    , qinv→isEquiv (λ p → ext (fst p) (snd p)) (λ X → funext (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc ())) })) (λ _ → refl)
  where
    ext : Set → Set → Sp.ObS → Set
    ext X₀ X₁ fzero            = X₁
    ext X₀ X₁ (fsuc fzero)     = X₀
    ext X₀ X₁ (fsuc (fsuc ()))

module SO = Sp.Over (λ _ _ _ → ⊤) (λ _ _ _ _ _ _ → ⊤)

eL : SO.Low ≃ Data₁
eL =
    Σ-fib (λ Xs → Σ-fib (λ Fs → contr⊤ (Σ-contr-fib' (φ₁-contr Xs Fs))) ● Σ⊤ ● eF₁ Xs)
  ● Σ-base eX₁ (λ p → snd p → Th 1 2 → fst p)
  ● ( (λ { ((X₀ , X₁) , f) → X₀ , X₁ , f })
    , qinv→isEquiv (λ { (X₀ , X₁ , f) → (X₀ , X₁) , f }) (λ _ → refl) (λ _ → refl))
  where
    Σ-contr-fib' : {A : Set} → isContr A → isContr (Σ A (λ _ → ⊤))
    Σ-contr-fib' (a , p) = (a , tt) , (λ { (a' , tt) → ap (λ v → v , tt) (p a') })

------------------------------------------------------------------------
-- A cone over Gr 1 2 is S₁'s cone over [2].

module _ (L : SO.Low) where

  private
    Xs : Sp.ObS → Set
    Xs = fst L

    Fs : Sp.SmallF Xs
    Fs = fst (snd L)

    -- The edge faces of an edge label, by thinnings.
    f₁ : Xs fzero → Th 1 2 → Xs (fsuc fzero)
    f₁ e σ = Fs fzero (fsuc fzero) (fst (thE z<s) σ) tt e

    Bφ : (Th 2 3 → Xs fzero) × (Th 1 3 → Xs (fsuc fzero)) → Set
    Bφ EV = (θ : Th 2 3) (σ : Th 1 2) → f₁ (fst EV θ) σ ≡ snd EV (θ ⊙ σ)

  -- The labels: edges and vertices, by thinnings.
  eT : Sp.Ftop Xs ≃ ((Th 2 3 → Xs fzero) × (Th 1 3 → Xs (fsuc fzero)))
  eT = ( (λ t → t fzero , t (fsuc fzero))
       , qinv→isEquiv (λ w → asm (fst w) (snd w))
           (λ t → funext (λ { fzero → refl ; (fsuc fzero) → refl ; (fsuc (fsuc ())) }))
           (λ _ → refl))
     ● ×-equiv (Π-base (thE (s<s z<s)) (λ _ → Xs fzero)) (Π-base (thE z<s) (λ _ → Xs (fsuc fzero)))
    where
      asm : (Δ₊ 1 2 → Xs fzero) → (Δ₊ 0 2 → Xs (fsuc fzero)) → Sp.Ftop Xs
      asm a c fzero            = a
      asm a c (fsuc fzero)     = c
      asm a c (fsuc (fsuc ()))

  -- The paths: one per edge θ and face σ of it, reversed.
  eφ : (t : Sp.Ftop Xs) → Sp.φtop Xs Fs t ≃ Bφ (fst eT t)
  eφ t =
      ( (λ w → w fzero (fsuc fzero))
      , qinv→isEquiv asm
          (λ w → funext (λ b → funext (λ c → lem w b c)))
          (λ _ → refl))
    ● Π-base (thE z<s) (λ g → (f : Δ₊ 1 2) → t (fsuc fzero) (Δ₊-comp f g) ≡ Fs fzero (fsuc fzero) g tt (t fzero f))
    ● Π-fib (λ σ → Π-base (thE (s<s z<s))
                     (λ f → t (fsuc fzero) (Δ₊-comp f (fst (thE z<s) σ)) ≡ f₁ (t fzero f) σ))
    ● Π-fib (λ σ → Π-fib (λ θ → pre∙ (ap (t (fsuc fzero)) (ΔE-comp θ (s<s z<s) σ z<s)) ● symE))
    ● ((λ w θ σ → w σ θ) , qinv→isEquiv (λ w σ θ → w θ σ) (λ _ → refl) (λ _ → refl))
    where
      P : (b c : Sp.ObS) → Sp.S.Δ≤ b c → Set
      P b c g = (f : Gr fzero (fsuc b)) → t c (Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ Fs b c g tt (t b f)

      asm : ((g : Sp.S.Δ≤ fzero (fsuc fzero)) → P fzero (fsuc fzero) g) → Sp.φtop Xs Fs t
      asm q fzero            fzero            g = ⊥-elim (<-irrefl (snd (snd g)))
      asm q fzero            (fsuc fzero)     g = q g
      asm q fzero            (fsuc (fsuc ())) g
      asm q (fsuc fzero)     c                g = ⊥-elim (n<0 (snd (snd g)))
      asm q (fsuc (fsuc ())) c                g

      lem : (w : Sp.φtop Xs Fs t) (b c : Sp.ObS) → asm (w fzero (fsuc fzero)) b c ≡ w b c
      lem w fzero            fzero            = funext (λ g → ⊥-elim (<-irrefl (snd (snd g))))
      lem w fzero            (fsuc fzero)     = refl
      lem w fzero            (fsuc (fsuc ()))
      lem w (fsuc fzero)     c                = funext (λ g → ⊥-elim (n<0 (snd (snd g))))
      lem w (fsuc (fsuc ())) c

  cE : SO.ConeL L ≃ StepS.CS' S₁ (fst eL L) (suc (suc zero)) ≤r
  cE =
      Σ-fib (λ t → Σ⊤ ● eφ t)
    ● Σ-base eT Bφ
    ● ( (λ { ((E , V) , w) → V , E , w })
      , qinv→isEquiv (λ { (V , E , w) → (E , V) , w }) (λ _ → refl) (λ _ → refl))
    ● Σ-fib (λ V → ΠΣ)

------------------------------------------------------------------------
-- The joint.

peel₂ : A0.Dataᴾ A0.γδ ≃ Data₂
peel₂ =
    Σ-fib (λ X → Σ-fib (λ F → Σ-fib (λ φ →
      (λ _ → tt , (λ _ → tt)) , qinv→isEquiv (λ _ → tt) (λ _ → refl) (λ _ → refl))))
  ● SO.splitE
  ● Σ-fib (λ L → Σ-fib (λ X₂ → postE (cE L)))
  ● Σ-base eL (λ L₁ → Σ Set (λ X₂ → X₂ → StepS.CS' S₁ L₁ (suc (suc zero)) ≤r))

-- StepP 2 of the tower through Assembly.Degrees01's T₂ (whose Cᵀ is Data₁ and
-- CSᵀ is S₁'s cones), with the Cayley side's degree-2 data as C'.
P₂A : StepP (suc (suc zero)) Data₁ (StepS.CS' S₁)
P₂A = record { C' = A0.Dataᴾ A0.γδ ; peel = peel₂ }
