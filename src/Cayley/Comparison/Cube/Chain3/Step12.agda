{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The base 3-cell of β's level step, for any two equivalences joined by a
-- square.
--
-- It relates the triangle laws of the two equivalences, one for each level,
-- to the compatibility of their units and counits with the square.
--
-- The equivalences e₁ and e₀ are variables, and so are the squares, in
-- Tower.Step23.EtaCoh's form (pA, pB, nat, m, coh), with pS, sB, apS
-- for TopParts.Relocation.TowerRel.CohR (apS a parameter, with its value at
-- refl, so that the instance can be TowerRel.apfst-pB itself).  The
-- conjugations vanish at refl on the nose (_∙ʳ_, cr, R).  At the towers
-- nat, m, sB reduce to refl, so an instance is a substitution.
--
--   εη      Chain3.Step01.εη's body at any e (the same text);
--   σ, ψS   small points against the projections (ψS refl = cr);
--   CohR    TowerRel.CohR's form;
--   R       the level-0 junction (X at refl; through Rm, which sees ε
--           only as a path);
--   Cell π  ap (ap pS) (εη e₁ π) ∙ ψS (ηᵒ e₁ π) ∙ ap (conj) (ηᵒ-coh π)
--             ≡ CohR (e₁ π) ∙ R (sB …) (sB …) (nat …) (nat π) (m …)
--                               (εη e₀ (pA π)).
--
-- Proof (staged J; each stage's goal is the next stage's statement on
-- the nose):
--   mid     the opaque atoms generalised, their β-laws contracted, ap of
--           ηᵒ-coh turned into ap fst of its base (apConj) and replaced by
--           Chain3.Step11's composite (τc);
--   core₁   level 1: J on η and τ (apS at refl by its law);
--   core₀   level 0: J on nat π and sB (their near ends generalised);
--   core₀'  J on m, its far end g₀ (f₀ A) and ε₀ (f₀ A) generalised (R
--           has reduced to Rm, which mentions ε only as a path): nat and
--           m together form a loop at level 0, and this is where it opens;
--   core₀'' the level-0 η enters only through ap f₀ and its ap-∘
--           junction, both free; one refl clause.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ap-∙ ; τ)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ ; ε'ᵒ-β)
open import Cayley.Comparison.Cube.Tower.Step23 using (ηᵒ ; ηᵒ-β ; module EtaCoh ; ∙-assoc' ; cancel')
import Cayley.Comparison.Cube.Chain3.Step11 as W2

------------------------------------------------------------------------
-- Generic.

infixr 30 _∙ʳ_

-- Composition, unital on the right on the nose.
_∙ʳ_ : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
p ∙ʳ refl = p

-- A conjugation of refl, refl at refl.
cr : {A : Set} {a b : A} (s : a ≡ b) → refl ≡ s ∙ (refl ∙ʳ sym s)
cr refl = refl

∙-invʳ : {A : Set} {x y : A} (p : x ≡ y) → p ∙ sym p ≡ refl
∙-invʳ refl = refl

-- Chain3.Step01.εη's body, at any e (the same text; ptS inline).
εη : {P S : Set} {T : S → Set} (e : P ≃ Σ S T) (π : P)
   → ap fst (ε'ᵒ e (fst e π)) ≡ ap (λ v → fst (fst e v)) (ηᵒ e π)
εη e π =
    ap (ap fst) (ε'ᵒ-β e (fst e π))
  ∙ ap (ap fst) (sym (τ e π))
  ∙ sym (ap-∘ (fst e) fst (inv-η e π))
  ∙ ap (ap (λ v → fst (fst e v))) (sym (ηᵒ-β e π))

-- εη's body over its atoms (η, inv-η, ηᵒ-β, ε′ᵒ, ε′, ε′ᵒ-β, τ).
εηA : {P S : Set} {T : S → Set} (f : P → Σ S T) {a π : P} (y n : a ≡ π) (b : y ≡ n)
      (x z : f a ≡ f π) (c : x ≡ z) (t : ap f n ≡ z)
    → ap fst x ≡ ap (λ v → fst (f v)) y
εηA f y n b x z c t = ap (ap fst) c ∙ ap (ap fst) (sym t) ∙ sym (ap-∘ f fst n) ∙ ap (ap (λ v → fst (f v))) (sym b)

-- ap of a composite under a conjugation, one dimension up.
apConj : {X Y S : Set} (f : X → Y) (s : Y → S) {x y : X} {c d : S} (σx : c ≡ s (f x)) (σy : d ≡ s (f y))
         {p q : x ≡ y} (H : p ≡ q)
       → ap (λ r → σx ∙ (ap (λ v → s (f v)) r ∙ʳ sym σy)) H
         ≡ ap (λ r → σx ∙ (r ∙ʳ sym σy)) (ap-∘ f s p ∙ ap (ap s) (ap (ap f) H) ∙ sym (ap-∘ f s q))
apConj f s σx σy {p = p} refl = ap (ap (λ r → σx ∙ (r ∙ʳ sym σy))) (sym (∙-invʳ (ap-∘ f s p)))

------------------------------------------------------------------------
-- Two levels, the equivalences abstract, the squares general.

module Gen {S₀ : Set} {T₀ : S₀ → Set} {P₀ : Set} {S₁ : Set} {T₁ : S₁ → Set} {P₁ : Set}
           (e₁ : P₁ ≃ Σ S₁ T₁) (e₀ : P₀ ≃ Σ S₀ T₀)
           (pA : P₁ → P₀) (pB : Σ S₁ T₁ → Σ S₀ T₀)
           (nat : (π : P₁) → pB (fst e₁ π) ≡ fst e₀ (pA π))
           (m : (μ : Σ S₁ T₁) → pA (inv e₁ μ) ≡ inv e₀ (pB μ))
           (coh : (μ : Σ S₁ T₁) → ap pB (ε'ᵒ e₁ μ) ≡ nat (inv e₁ μ) ∙ ap (fst e₀) (m μ) ∙ ε'ᵒ e₀ (pB μ))
           (pS : S₁ → S₀) (sB : (μ : Σ S₁ T₁) → pS (fst μ) ≡ fst (pB μ))
           (apS : {u v : Σ S₁ T₁} (P : u ≡ v) → ap pS (ap fst P) ≡ sB u ∙ (ap fst (ap pB P) ∙ʳ sym (sB v)))
           (apS-refl : (u : Σ S₁ T₁) → apS (refl {x = u}) ≡ cr (sB u)) where

  open EtaCoh e₁ e₀ pA pB nat m coh using (ηᵒ-coh ; natL ; natε)
  open W2.TauCompat e₁ e₀ pA pB nat m coh using (τc)

  -- Small points commute with the projections, up to σ.
  σ : (v : P₁) → pS (fst (fst e₁ v)) ≡ fst (fst e₀ (pA v))
  σ v = sB (fst e₁ v) ∙ ap fst (nat v)

  ψS : {x y : P₁} (p : x ≡ y)
     → ap pS (ap (λ v → fst (fst e₁ v)) p) ≡ σ x ∙ (ap (λ v → fst (fst e₀ v)) (ap pA p) ∙ʳ sym (σ y))
  ψS {x} refl = cr (σ x)

  -- TopParts.Relocation.TowerRel.CohR's form.
  CohR : (μ : Σ S₁ T₁)
       → ap pS (ap fst (ε'ᵒ e₁ μ))
         ≡ sB (fst e₁ (inv e₁ μ)) ∙ (ap fst (nat (inv e₁ μ) ∙ ap (fst e₀) (m μ) ∙ ε'ᵒ e₀ (pB μ)) ∙ʳ sym (sB μ))
  CohR μ = apS (ε'ᵒ e₁ μ) ∙ ap (λ r → sB (fst e₁ (inv e₁ μ)) ∙ (ap fst r ∙ʳ sym (sB μ))) (coh μ)

  -- The level-0 junction, through M alone.
  Rm : {A₁ V A : P₀} (M : A₁ ≡ V) (x₀ : fst e₀ V ≡ fst e₀ A) (Y : V ≡ A)
     → ap fst x₀ ≡ ap (λ v → fst (fst e₀ v)) Y
     → ap fst (ap (fst e₀) M ∙ x₀) ≡ ap (λ v → fst (fst e₀ v)) (M ∙ Y)
  Rm refl x₀ Y X = X

  -- The level-0 junction: X itself when the squares are refl.
  R : {C₁ C₂ : S₀} {B₁ B : Σ S₀ T₀} {A₁ A : P₀}
      (s₁ : C₁ ≡ fst B₁) (s₂ : C₂ ≡ fst B) (n₁ : B₁ ≡ fst e₀ A₁) (n₂ : B ≡ fst e₀ A) (M : A₁ ≡ inv e₀ B)
      {Y : inv e₀ (fst e₀ A) ≡ A}
    → ap fst (ε'ᵒ e₀ (fst e₀ A)) ≡ ap (λ v → fst (fst e₀ v)) Y
    → s₁ ∙ (ap fst (n₁ ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ B) ∙ʳ sym s₂)
      ≡ (s₁ ∙ ap fst n₁) ∙ (ap (λ v → fst (fst e₀ v)) (M ∙ ap (inv e₀) n₂ ∙ Y) ∙ʳ sym (s₂ ∙ ap fst n₂))
  R refl refl refl refl M {Y} X = Rm M (ε'ᵒ e₀ _) Y X

  -- The base 3-cell's statement.
  CellT : P₁ → Set
  CellT π =
      ap (ap pS) (εη e₁ π) ∙ ψS (ηᵒ e₁ π)
    ∙ ap (λ r → σ (inv e₁ (fst e₁ π)) ∙ (ap (λ v → fst (fst e₀ v)) r ∙ʳ sym (σ π))) (ηᵒ-coh π)
    ≡ CohR (fst e₁ π)
    ∙ R (sB (fst e₁ (inv e₁ (fst e₁ π)))) (sB (fst e₁ π)) (nat (inv e₁ (fst e₁ π))) (nat π) (m (fst e₁ π)) (εη e₀ (pA π))

  ----------------------------------------------------------------------
  -- The proof.

  -- Chain3.Step11.TauCompat.L over its atoms.
  Lg : {a π : P₁} (y₁ : a ≡ π) {x₁ : fst e₁ a ≡ fst e₁ π} (T₁ : ap (fst e₁) y₁ ≡ x₁)
       (M : pA a ≡ inv e₀ (pB (fst e₁ π)))
       (K : ap pB x₁ ≡ nat a ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π)))
       (y₀ : inv e₀ (fst e₀ (pA π)) ≡ pA π) (T₀ : ap (fst e₀) y₀ ≡ ε'ᵒ e₀ (fst e₀ (pA π)))
     → ap (fst e₀) (ap pA y₁) ≡ ap (fst e₀) (M ∙ ap (inv e₀) (nat π) ∙ y₀)
  Lg {a} {π} y₁ T₁ M K y₀ T₀ =
      natL y₁
    ∙ ap (λ r → sym (nat a) ∙ ap pB r ∙ nat π) T₁
    ∙ ap (λ r → sym (nat a) ∙ r ∙ nat π) K
    ∙ ap (λ r → sym (nat a) ∙ r) (∙-assoc' (nat a) (ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π))) (nat π))
    ∙ cancel' (nat a) ((ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π))) ∙ nat π)
    ∙ ∙-assoc' (ap (fst e₀) M) (ε'ᵒ e₀ (pB (fst e₁ π))) (nat π)
    ∙ ap (λ r → ap (fst e₀) M ∙ r) (natε (nat π))
    ∙ ap (λ r → ap (fst e₀) M ∙ ap (fst e₀) (ap (inv e₀) (nat π)) ∙ r) (sym T₀)
    ∙ ap (λ r → ap (fst e₀) M ∙ r) (sym (ap-∙ (fst e₀) (ap (inv e₀) (nat π)) y₀))
    ∙ sym (ap-∙ (fst e₀) M (ap (inv e₀) (nat π) ∙ y₀))

  -- Lg at y₁ = refl, over a free level-0 square N.
  L0 : {A : P₀} {B : Σ S₀ T₀} (N : B ≡ fst e₀ A) (M : A ≡ inv e₀ B) (K : refl ≡ N ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ B)
       (y₀ : inv e₀ (fst e₀ A) ≡ A) (T₀ : ap (fst e₀) y₀ ≡ ε'ᵒ e₀ (fst e₀ A))
     → refl ≡ ap (fst e₀) (M ∙ ap (inv e₀) N ∙ y₀)
  L0 N M K y₀ T₀ =
      sym (∙-invˡ N)
    ∙ ap (λ r → sym N ∙ r ∙ N) K
    ∙ ap (λ r → sym N ∙ r) (∙-assoc' N (ap (fst e₀) M ∙ ε'ᵒ e₀ _) N)
    ∙ cancel' N ((ap (fst e₀) M ∙ ε'ᵒ e₀ _) ∙ N)
    ∙ ∙-assoc' (ap (fst e₀) M) (ε'ᵒ e₀ _) N
    ∙ ap (λ r → ap (fst e₀) M ∙ r) (natε N)
    ∙ ap (λ r → ap (fst e₀) M ∙ ap (fst e₀) (ap (inv e₀) N) ∙ r) (sym T₀)
    ∙ ap (λ r → ap (fst e₀) M ∙ r) (sym (ap-∙ (fst e₀) (ap (inv e₀) N) y₀))
    ∙ sym (ap-∙ (fst e₀) M (ap (inv e₀) N ∙ y₀))

  -- L0 at N = refl, over a free ε-path.
  L0' : {A V : P₀} (M : A ≡ V) (x₀ : fst e₀ V ≡ fst e₀ A) (K : refl ≡ ap (fst e₀) M ∙ x₀)
        (y₀ : V ≡ A) (T₀ : ap (fst e₀) y₀ ≡ x₀)
      → refl ≡ ap (fst e₀) (M ∙ y₀)
  L0' M x₀ K y₀ T₀ =
      ap (λ r → r ∙ refl) K
    ∙ ∙-assoc' (ap (fst e₀) M) x₀ refl
    ∙ ap (λ r → ap (fst e₀) M ∙ r) (∙-unitʳ x₀)
    ∙ ap (λ r → ap (fst e₀) M ∙ r) (sym T₀)
    ∙ sym (ap-∙ (fst e₀) M y₀)

  -- The last stage: the level-0 η enters only through ap f₀ and its
  -- ap-∘ junction, both free.
  core₀'' : {a : Σ S₀ T₀} {x₀ F0 : a ≡ a} {Z : fst a ≡ fst a}
            (K : refl ≡ x₀) (t₀ : F0 ≡ x₀) (W : ap fst F0 ≡ Z)
          → ap (λ r → r) (ap (ap fst) (ap (λ r → r ∙ refl) K ∙ ap (λ r → r) (∙-unitʳ x₀) ∙ ap (λ r → r) (sym (t₀ ∙ refl)) ∙ refl) ∙ W)
            ≡ ap (λ r → ap fst r) K ∙ ap (ap fst) (sym t₀) ∙ W ∙ refl
  core₀'' refl refl refl = refl

  -- M free (its far end generalised).
  core₀' : {A V : P₀} (M : A ≡ V) (x₀ : fst e₀ V ≡ fst e₀ A) (K : refl ≡ ap (fst e₀) M ∙ x₀)
           (y₀ : V ≡ A) (t₀ : ap (fst e₀) y₀ ≡ x₀)
         → ap (λ r → r) (ap (ap fst) (L0' M x₀ K y₀ (t₀ ∙ refl)) ∙ sym (ap-∘ (fst e₀) fst (M ∙ y₀)))
           ≡ ap (λ r → ap fst r) K ∙ Rm M x₀ y₀ (εηA (fst e₀) y₀ y₀ refl x₀ x₀ refl t₀)
  core₀' refl x₀ K y₀ t₀ = core₀'' K t₀ (sym (ap-∘ (fst e₀) fst y₀))

  -- The level-0 squares free.
  core₀ : {A : P₀} {B : Σ S₀ T₀} {C : S₀} (N : B ≡ fst e₀ A) (s : C ≡ fst B)
          (M : A ≡ inv e₀ B) (K : refl ≡ N ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ B)
          (y₀ : inv e₀ (fst e₀ A) ≡ A) (t₀ : ap (fst e₀) y₀ ≡ ε'ᵒ e₀ (fst e₀ A))
        → cr (s ∙ ap fst N)
          ∙ ap (λ r → (s ∙ ap fst N) ∙ (r ∙ʳ sym (s ∙ ap fst N)))
               (ap (ap fst) (L0 N M K y₀ (t₀ ∙ refl)) ∙ sym (ap-∘ (fst e₀) fst (M ∙ ap (inv e₀) N ∙ y₀)))
          ≡ (cr s ∙ ap (λ r → s ∙ (ap fst r ∙ʳ sym s)) K)
          ∙ R s s N N M (εηA (fst e₀) y₀ y₀ refl (ε'ᵒ e₀ (fst e₀ A)) _ refl t₀)
  core₀ refl refl M K y₀ t₀ = core₀' M (ε'ᵒ e₀ _) K y₀ t₀

  -- Level 1: J on η and τ.
  core₁ : {a π : P₁} (y₁ : a ≡ π) {x₁ : fst e₁ a ≡ fst e₁ π} (t₁ : ap (fst e₁) y₁ ≡ x₁)
          (M : pA a ≡ inv e₀ (pB (fst e₁ π)))
          (K : ap pB x₁ ≡ nat a ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π)))
          (y₀ : inv e₀ (fst e₀ (pA π)) ≡ pA π) (t₀ : ap (fst e₀) y₀ ≡ ε'ᵒ e₀ (fst e₀ (pA π)))
        → ap (ap pS) (εηA (fst e₁) y₁ y₁ refl x₁ x₁ refl t₁) ∙ ψS y₁
          ∙ ap (λ r → σ a ∙ (r ∙ʳ sym (σ π)))
               (ap-∘ (fst e₀) fst (ap pA y₁) ∙ ap (ap fst) (Lg y₁ (t₁ ∙ refl) M K y₀ (t₀ ∙ refl))
                ∙ sym (ap-∘ (fst e₀) fst (M ∙ ap (inv e₀) (nat π) ∙ y₀)))
          ≡ (apS x₁ ∙ ap (λ r → sB (fst e₁ a) ∙ (ap fst r ∙ʳ sym (sB (fst e₁ π)))) K)
          ∙ R (sB (fst e₁ a)) (sB (fst e₁ π)) (nat a) (nat π) M (εηA (fst e₀) y₀ y₀ refl (ε'ᵒ e₀ (fst e₀ (pA π))) _ refl t₀)
  core₁ {π = π} refl refl M K y₀ t₀ =
      core₀ (nat π) (sB (fst e₁ π)) M K y₀ t₀
    ∙ ap (λ Z → (Z ∙ ap (λ r → sB (fst e₁ π) ∙ (ap fst r ∙ʳ sym (sB (fst e₁ π)))) K)
              ∙ R (sB (fst e₁ π)) (sB (fst e₁ π)) (nat π) (nat π) M (εηA (fst e₀) y₀ y₀ refl _ _ refl t₀))
         (sym (apS-refl (fst e₁ π)))

  -- Over the atoms: the β-laws contracted, ηᵒ-coh replaced by its base.
  mid : {a π : P₁}
        (y₁ : a ≡ π) {n₁ : a ≡ π} (b₁ : y₁ ≡ n₁)
        {x₁ z₁ : fst e₁ a ≡ fst e₁ π} (c₁ : x₁ ≡ z₁) (t₁ : ap (fst e₁) n₁ ≡ z₁)
        (y₀ : inv e₀ (fst e₀ (pA π)) ≡ pA π) {n₀ : inv e₀ (fst e₀ (pA π)) ≡ pA π} (b₀ : y₀ ≡ n₀)
        {z₀ : fst e₀ (inv e₀ (fst e₀ (pA π))) ≡ fst e₀ (pA π)} (c₀ : ε'ᵒ e₀ (fst e₀ (pA π)) ≡ z₀)
        (t₀ : ap (fst e₀) n₀ ≡ z₀)
        (M : pA a ≡ inv e₀ (pB (fst e₁ π)))
        (K : ap pB x₁ ≡ nat a ∙ ap (fst e₀) M ∙ ε'ᵒ e₀ (pB (fst e₁ π)))
        (h : ap pA y₁ ≡ M ∙ ap (inv e₀) (nat π) ∙ y₀)
        (hτ : ap (ap (fst e₀)) h ≡ Lg y₁ (ap (ap (fst e₁)) b₁ ∙ t₁ ∙ sym c₁) M K y₀ (ap (ap (fst e₀)) b₀ ∙ t₀ ∙ sym c₀))
      → ap (ap pS) (εηA (fst e₁) y₁ n₁ b₁ x₁ z₁ c₁ t₁) ∙ ψS y₁
        ∙ ap (λ r → σ a ∙ (ap (λ v → fst (fst e₀ v)) r ∙ʳ sym (σ π))) h
        ≡ (apS x₁ ∙ ap (λ r → sB (fst e₁ a) ∙ (ap fst r ∙ʳ sym (sB (fst e₁ π)))) K)
        ∙ R (sB (fst e₁ a)) (sB (fst e₁ π)) (nat a) (nat π) M (εηA (fst e₀) y₀ n₀ b₀ (ε'ᵒ e₀ (fst e₀ (pA π))) z₀ c₀ t₀)
  mid {a} {π} y₁ refl refl t₁ y₀ refl refl t₀ M K h hτ =
      ap (λ X → ap (ap pS) (εηA (fst e₁) y₁ y₁ refl _ _ refl t₁) ∙ ψS y₁ ∙ X)
         ( apConj (fst e₀) fst (σ a) (σ π) h
         ∙ ap (λ V → ap (λ r → σ a ∙ (r ∙ʳ sym (σ π)))
                        (ap-∘ (fst e₀) fst (ap pA y₁) ∙ ap (ap fst) V ∙ sym (ap-∘ (fst e₀) fst (M ∙ ap (inv e₀) (nat π) ∙ y₀))))
              hτ)
    ∙ core₁ y₁ t₁ M K y₀ t₀

  -- The base 3-cell.
  Cell : (π : P₁) → CellT π
  Cell π = mid (ηᵒ e₁ π) (ηᵒ-β e₁ π) (ε'ᵒ-β e₁ (fst e₁ π)) (τ e₁ π)
               (ηᵒ e₀ (pA π)) (ηᵒ-β e₀ (pA π)) (ε'ᵒ-β e₀ (fst e₀ (pA π))) (τ e₀ (pA π))
               (m (fst e₁ π)) (coh (fst e₁ π)) (ηᵒ-coh π) (τc π)
