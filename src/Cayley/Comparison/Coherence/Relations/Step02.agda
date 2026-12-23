{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A relation along faces with contractible total spaces determines a
-- relation on triangles of faces that has unique fillers.
--
-- Relations.Level takes two relations, Inv along a face and Tri on
-- triangles.  This module shows that Tri costs nothing: given Inv, its
-- contractibility ic, and R1, one transports the third edge from the strict
-- horn, and says that a triangle is an equality with the result.
-- NextLevel.Step06 uses it.
--
--   Horn.Refl.canG   the third edge of a horn, transported from a given one:
--                    the horns form a contractible type;
--   AtLev.Tri        the relation on triangles, with the exact type that
--                    Relations.Level.Lev asks for;
--   AtLev.fill       its unique fillers.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _⊙ᵉ_ ; _≡ᶠ_ ; apᶠ ; coeᶠ)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r)
open import Cayley.Comparison.Coherence.Relations.Step01 using (Σ-contr)

singl : {X : Set} (x : X) → isContr (Σ X (λ y → x ≡ y))
singl x = (x , refl) , λ { (y , refl) → refl }

module Horn {V Z : Set} (I : V → Set) (cI : isContr (Σ V I)) (K : Z → Set) (cK : isContr (Σ Z K))
            (J : V → Z → Set) where

  HSp : Set
  HSp = Σ (Σ V I) (λ _ → Σ Z K)

  cH : isContr HSp
  cH = Σ-contr cI (λ _ → cK)

  module Refl {v₀ : V} (r₁ : I v₀) {z₀ : Z} (r₃ : K z₀) (rJ : J v₀ z₀) where

    h₀ : HSp
    h₀ = (v₀ , r₁) , (z₀ , r₃)

    -- The generic family
    canG : {v : V} {z : Z} → I v → K z → J v z
    canG {v} {z} i d = tr (λ h → J (fst (fst h)) (fst (snd h))) (sym (snd cH h₀) ∙ snd cH ((v , i) , (z , d))) rJ

------------------------------------------------------------------------
-- The generic family at Relations.Level.Lev's parameter types.

module AtLev (k : ℕᵉ)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  (Rᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn) → restr (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr υ hl hm (restr θ hm hn c))
  (Inv : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm → Set)
  (ic : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
      → isContr (Σ (CS m hm) (Inv θ hm hn c)))
  (R1 : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → Inv θ hm hn c (restr θ hm hn c))
  where

  module H {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
           (c : CS n hn) =
    Horn.Refl (Inv θ hm hn c) (ic θ hm hn c) (Inv (θ ⊙ᵉ υ) hl hn c) (ic (θ ⊙ᵉ υ) hl hn c) (Inv υ hl hm)
              (R1 θ hm hn c) (coeᶠ (apᶠ (Inv (θ ⊙ᵉ υ) hl hn c) (Rᶠ θ υ hl hm hn c)) (R1 (θ ⊙ᵉ υ) hl hn c))
              (R1 υ hl hm (restr θ hm hn c))

  Tri : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        {c : CS n hn} {c' : CS m hm} {c'' : CS l hl}
      → Inv θ hm hn c c' → Inv υ hl hm c' c'' → Inv (θ ⊙ᵉ υ) hl hn c c'' → Set
  Tri θ υ hl hm hn {c} i j d = H.canG θ υ hl hm hn c i d ≡ j

  fill : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') {z : CS k ≤r} (d : Inv (ψ ⊙ᵉ σ) ≤r hn c z)
       → isContr (Σ (Inv σ ≤r hm c' z) (λ j → Tri ψ σ ≤r hm hn i j d))
  fill ψ σ hm hn {c} i d = singl (H.canG ψ σ ≤r hm hn c i d)
