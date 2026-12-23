{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translations of a composite of paths and of the image of a path are
-- the composite and the image of the paths over them.
--
--   𝒞∙ᴿ-β : ⟦ 𝒞t (q ∙ᴿ r) ⟧t γ ≅ᶠ compᵒ T̂ ⟦q⟧ q̂ ⟦w⟧ ⟦r⟧ ⟦𝒞t w⟧ r̂
--
-- with q̂ and r̂ the translations of q and r read as paths over q and r
-- (IdT-β in Evaluation.Generic).  compᵒ, the composite of paths over paths,
-- is a double J (DJ in Evaluation.OuterFunext) on the second path and its
-- translation, with base the first translation; it is opaque, so that its
-- instances are compared argument by argument (compᵒ-def unfolds it, compᵒ≅
-- is its congruence).
--
-- The proof chains the lemmas of Evaluation.Chaining along q ∙ᴿ r = coe E (J
-- C d [ pairV w r ]t): coeGᵏ, subGᵛ, then the translated J at the translated
-- pair (JcompA, by JGᵏ at explicit arguments, the motive by MotEq, the base
-- by base≅), and the pair's components related to ⟦w⟧, ⟦r⟧, ⟦𝒞t w⟧, ⟦𝒞t r⟧
-- through pairᵛ.  Terms are spelled as ∙ᴿ spells them, never through
-- abbreviations.
--
-- The same for ap:
--
--   𝒞apᴸ-β : ⟦ 𝒞t (apᴸ F q) ⟧t γ ≅ᶠ apᵒ T̂X T̂C F₀ F̂ ⟦y⟧ ⟦q⟧ ⟦𝒞t y⟧ q̂
--
-- with F̂ the translation of F (as a function of the point and its
-- translation) and apᵒ the image of a path over a path, a double J with
-- base refl.
--
-- Semantic congruences: Id≅ᶠ (identity types), trJ≅ (transport), DJ≅
-- (the double J in all its arguments), refl≅.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step03 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ ; _∙J_ ; apJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericConstructors
open import Cayley.Correctness.Evaluation.OuterFunext
open import Cayley.Correctness.Evaluation.GenericJ
open import Cayley.Correctness.Evaluation.Chaining

------------------------------------------------------------------------
-- Semantic congruences.

Id≅ᶠ : {A A' : Set} → A ≡ᶠ A' → {x y : A} {x' y' : A'} → x ≅ᶠ x' → y ≅ᶠ y' → (x ≡ y) ≡ᶠ (x' ≡ y')
Id≅ᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

trJ≅ : {A : Set} {T T' : A → Set} → T ≡ᶠ T' → {a b : A} {p p' : a ≡ b} → p ≡ᶠ p'
     → {x : T a} {x' : T' a} → x ≅ᶠ x' → trJ T p x ≅ᶠ trJ T' p' x'
trJ≅ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

DJ≅ : {A : Set} {a : A} {T : A → Set} {â : T a}
      {M M' : (z : A) (q : a ≡ z) (t : T z) → â ≡ trJ T (symJ q) t → Set}
      {d : M a refl â refl} {d' : M' a refl â refl} {z z' : A} {q : a ≡ z} {q' : a ≡ z'}
      {t : T z} {t' : T z'} {q̂ : â ≡ trJ T (symJ q) t} {q̂' : â ≡ trJ T (symJ q') t'}
    → M ≡ᶠ M' → d ≅ᶠ d' → z ≡ᶠ z' → q ≅ᶠ q' → t ≅ᶠ t' → q̂ ≅ᶠ q̂'
    → DJ T â M d z q t q̂ ≅ᶠ DJ T â M' d' z' q' t' q̂'
DJ≅ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- The composite of paths over paths, by double J on the second.
opaque
  compᵒ : {A : Set} (T : A → Set) {u v : A} (q : u ≡ v) {û : T u} {v̂ : T v} (q̂ : û ≡ trJ T (symJ q) v̂)
          (z : A) (r : v ≡ z) (t : T z) (r̂ : v̂ ≡ trJ T (symJ r) t) → û ≡ trJ T (symJ (q ∙J r)) t
  compᵒ T q {û} {v̂} q̂ = DJ T v̂ (λ z r t r̂ → û ≡ trJ T (symJ (q ∙J r)) t) q̂

opaque
  unfolding compᵒ
  compᵒ-def : {A : Set} (T : A → Set) {u v : A} (q : u ≡ v) {û : T u} {v̂ : T v} (q̂ : û ≡ trJ T (symJ q) v̂)
              (z : A) (r : v ≡ z) (t : T z) (r̂ : v̂ ≡ trJ T (symJ r) t)
            → DJ T v̂ (λ z r t r̂ → û ≡ trJ T (symJ (q ∙J r)) t) q̂ z r t r̂ ≡ᶠ compᵒ T q q̂ z r t r̂
  compᵒ-def T q q̂ z r t r̂ = reflᶠ

compᵒ≅ : {A : Set} (T : A → Set) {u v : A} (q : u ≡ v) {û : T u} {v̂ : T v} (q̂ : û ≡ trJ T (symJ q) v̂)
         {z z' : A} {r : v ≡ z} {r' : v ≡ z'} {t : T z} {t' : T z'}
         {r̂ : v̂ ≡ trJ T (symJ r) t} {r̂' : v̂ ≡ trJ T (symJ r') t'}
       → z ≡ᶠ z' → r ≅ᶠ r' → t ≅ᶠ t' → r̂ ≅ᶠ r̂' → compᵒ T q q̂ z r t r̂ ≅ᶠ compᵒ T q q̂ z' r' t' r̂'
compᵒ≅ T q q̂ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- The image of a path over a path under a function over a function, by
-- double J.
opaque
  apᵒ : {A B : Set} (TA : A → Set) (TB : B → Set) (f : A → B) (f̂ : (z : A) → TA z → TB (f z))
        {x : A} {x̂ : TA x} (y : A) (q : x ≡ y) (ŷ : TA y) (q̂ : x̂ ≡ trJ TA (symJ q) ŷ)
      → f̂ x x̂ ≡ trJ TB (symJ (apJ f q)) (f̂ y ŷ)
  apᵒ TA TB f f̂ {x} {x̂} = DJ TA x̂ (λ z q t q̂ → f̂ x x̂ ≡ trJ TB (symJ (apJ f q)) (f̂ z t)) refl

opaque
  unfolding apᵒ
  apᵒ-def : {A B : Set} (TA : A → Set) (TB : B → Set) (f : A → B) (f̂ : (z : A) → TA z → TB (f z))
            {x : A} {x̂ : TA x} (y : A) (q : x ≡ y) (ŷ : TA y) (q̂ : x̂ ≡ trJ TA (symJ q) ŷ)
          → DJ TA x̂ (λ z q t q̂ → f̂ x x̂ ≡ trJ TB (symJ (apJ f q)) (f̂ z t)) refl y q ŷ q̂ ≡ᶠ apᵒ TA TB f f̂ y q ŷ q̂
  apᵒ-def TA TB f f̂ y q ŷ q̂ = reflᶠ

apᵒ≅ : {A B : Set} (TA : A → Set) (TB : B → Set) (f : A → B) (f̂ : (z : A) → TA z → TB (f z)) {x : A} {x̂ : TA x}
       {y y' : A} {q : x ≡ y} {q' : x ≡ y'} {ŷ : TA y} {ŷ' : TA y'}
       {q̂ : x̂ ≡ trJ TA (symJ q) ŷ} {q̂' : x̂ ≡ trJ TA (symJ q') ŷ'}
     → y ≡ᶠ y' → q ≅ᶠ q' → ŷ ≅ᶠ ŷ' → q̂ ≅ᶠ q̂' → apᵒ TA TB f f̂ y q ŷ q̂ ≅ᶠ apᵒ TA TB f f̂ y' q' ŷ' q̂'
apᵒ≅ TA TB f f̂ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

refl≅ : {A B : Set} {a : A} {b : B} → a ≅ᶠ b → refl {x = a} ≅ᶠ refl {x = b}
refl≅ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open EvG H m
  open Ev H m using (IdT-β)
  open Chain H m

  module CompB {Γ : Con} {C : Ty Γ} (u v : Tm Γ C) (q : Tm Γ (Id C u v)) where

    T̂ : (γ : ⟦ 𝒞C Γ ⟧C) → ⟦ C ⟧T (⟦ 𝒞p Γ ⟧S γ) → Set
    T̂ γ z = ⟦ 𝒞T C ⟧T (γ , z)

    q̂₀ : (γ : ⟦ 𝒞C Γ ⟧C) → ⟦ 𝒞t u ⟧t γ ≡ trJ (T̂ γ) (symJ (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t v ⟧t γ)
    q̂₀ γ = coeᶠ (IdT-β (𝒞T C) (u [ 𝒞p Γ ]t) (v [ 𝒞p Γ ]t) (𝒞t u) (𝒞t v) γ (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t q ⟧t γ)

    module M (γ : ⟦ 𝒞C Γ ⟧C) = JGB H m (PathFrom u v) refl≈ (coe (sym≈ (PathFrom-at wk∘reflV)) q) (𝒞p Γ) (𝒞T C) (𝒞t v) (𝒞T (PathFrom u v))
                                     (nat (reflV v)) (N₀ (reflV v)) (𝒞T (PathFrom u v [ reflV v ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (PathFrom-at wk∘reflV)) q)) γ

    NM : (γ : ⟦ 𝒞C Γ ⟧C) (z : ⟦ C ⟧T (⟦ 𝒞p Γ ⟧S γ)) (r : ⟦ v ⟧t (⟦ 𝒞p Γ ⟧S γ) ≡ z) (t : T̂ γ z)
       → ⟦ 𝒞t v ⟧t γ ≡ trJ (T̂ γ) (symJ r) t → Set
    NM γ z r t r̂ = ⟦ 𝒞t u ⟧t γ ≡ trJ (T̂ γ) (symJ (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ) ∙J r)) t

    opaque
      unfolding JGB.Mot JGB.pt

      MotEq : (γ : ⟦ 𝒞C Γ ⟧C) (z : ⟦ C ⟧T (⟦ 𝒞p Γ ⟧S γ)) (r : ⟦ v ⟧t (⟦ 𝒞p Γ ⟧S γ) ≡ z) (t : T̂ γ z)
              (r̂ : ⟦ 𝒞t v ⟧t γ ≡ trJ (T̂ γ) (symJ r) t)
            → M.Mot γ z r t r̂ ≡ᶠ NM γ z r t r̂
      MotEq γ z r t r̂ =
        (Id≅ᶠ reflᶠ
                  (subGᵏ (𝒞t {Γ ▷ C ▷ IdV C v} (u [ wk ∘ wk ]t)) reflᵗ (M.pt γ z r t r̂) λ x e → stop x e _)
                  (trJ≅ (funextᶠ λ x → reflᶠ) reflᶠ
                        (coeGᵏ (𝒞t {Γ ▷ C ▷ IdV C v} (coe [∘] (vz [ wk ]t))) reflᵗ (M.pt γ z r t r̂) λ x e →
                           subGᵏ x (≡→≅ᵗ e) (M.pt γ z r t r̂) λ x' e' → vzGᵏ x' (≡→≅ᵗ e') _)))

    base≅ : (γ : ⟦ 𝒞C Γ ⟧C)
          → JGK.base₀ (PathFrom u v) refl≈ (coe (sym≈ (PathFrom-at wk∘reflV)) q) (𝒞p Γ) (𝒞T C) (𝒞t v) (𝒞T (PathFrom u v)) (nat (reflV v)) (N₀ (reflV v))
                      (𝒞T (PathFrom u v [ reflV v ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (PathFrom-at wk∘reflV)) q)) γ
            ≅ᶠ q̂₀ γ
    base≅ γ = ≅ᶠ-tr (JGK.base₀≅ (PathFrom u v) refl≈ (coe (sym≈ (PathFrom-at wk∘reflV)) q) (𝒞p Γ) (𝒞T C) (𝒞t v) (𝒞T (PathFrom u v)) (nat (reflV v)) (N₀ (reflV v))
                                (𝒞T (PathFrom u v [ reflV v ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (PathFrom-at wk∘reflV)) q)) γ)
                    (≅ᶠ-tr (coeGᵏ (𝒞t (coe (sym≈ (PathFrom-at wk∘reflV)) q)) reflᵗ γ λ x e → stop x e γ) (≅ᶠ-sym (coe≅ᶠ _ _)))

    -- The translated J of the composite, at any point.
    JcompA : (x : Tm (𝒞C (Γ ▷ C ▷ IdV C v)) (𝒞T (PathFrom u v) [ ⟨ (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q)) [ 𝒞p (Γ ▷ C ▷ IdV C v) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q))
           → (P : ⟦ 𝒞C (Γ ▷ C ▷ IdV C v) ⟧C)
           → ⟦ x ⟧t P
             ≅ᶠ compᵒ (T̂ (fst (fst (fst (fst P))))) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S (fst (fst (fst (fst P)))))) (q̂₀ (fst (fst (fst (fst P)))))
                      (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P)))
                      (coeᶠ (IdVT-β (𝒞T C) (v [ 𝒞p Γ ]t) (𝒞t v) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P))))
                                    (snd (fst (fst P))) (snd (fst P)))
                            (snd P))
    JcompA x e P =
      ≅ᶠ-tr (JGᵏ {C = PathFrom u v} {eD = refl≈} {d = (coe (sym≈ (PathFrom-at wk∘reflV)) q)} {p = 𝒞p Γ} {T = 𝒞T C} {â = 𝒞t v} {C' = 𝒞T (PathFrom u v)}
                 {natR = nat (reflV v)} {eN = N₀ (reflV v)} {TD = 𝒞T (PathFrom u v [ reflV v ]T)} {ÊD = 𝒞≈ refl≈} {d̂ = 𝒞t (coe (sym≈ (PathFrom-at wk∘reflV)) q)}
                 x (≡→≅ᵗ e) P)
            (≅ᶠ-tr (DJ≅ (funextᶠ λ z → funextᶠ λ r → funextᶠ λ t → funextᶠ λ r̂ → MotEq (fst (fst (fst (fst P)))) z r t r̂)
                        (base≅ (fst (fst (fst (fst P))))) reflᶠ (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ))
                   (≡→≅ᶠ (compᵒ-def _ _ _ _ _ _ _)))

    -- The same, with the point's components related to given values.
    JcompB : (x : Tm (𝒞C (Γ ▷ C ▷ IdV C v)) (𝒞T (PathFrom u v) [ ⟨ (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q)) [ 𝒞p (Γ ▷ C ▷ IdV C v) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q))
           → (P : ⟦ 𝒞C (Γ ▷ C ▷ IdV C v) ⟧C)
           → {z' : ⟦ C ⟧T (⟦ 𝒞p Γ ⟧S (fst (fst (fst (fst P)))))} {r' : ⟦ v ⟧t (⟦ 𝒞p Γ ⟧S (fst (fst (fst (fst P))))) ≡ z'}
             {t' : T̂ (fst (fst (fst (fst P)))) z'}
             {r̂' : ⟦ 𝒞t v ⟧t (fst (fst (fst (fst P)))) ≡ trJ (T̂ (fst (fst (fst (fst P))))) (symJ r') t'}
           → snd (fst (fst (fst P))) ≡ᶠ z' → snd (fst P) ≅ᶠ r' → snd (fst (fst P)) ≅ᶠ t' → snd P ≅ᶠ r̂'
           → ⟦ x ⟧t P
             ≅ᶠ compᵒ (T̂ (fst (fst (fst (fst P))))) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S (fst (fst (fst (fst P)))))) (q̂₀ (fst (fst (fst (fst P)))))
                      z' r' t' r̂'
    JcompB x e P zh rh th r̂h =
      ≅ᶠ-tr (JcompA x e P)
            (compᵒ≅ _ _ _ zh rh th
                    (≅ᶠ-tr (coe≅ᶠ (IdVT-β (𝒞T C) (v [ 𝒞p Γ ]t) (𝒞t v) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P))))
                                          (snd (fst (fst P))) (snd (fst P)))
                                  (snd P))
                           r̂h))

    module Pieces {w : Tm Γ C} (r : Tm Γ (Id C v w)) (γ : ⟦ 𝒞C Γ ⟧C) where
      P₀ : ⟦ 𝒞C (Γ ▷ C ▷ IdV C v) ⟧C
      P₀ = ⟦ 𝒞S (pairV w r) ⟧S γ

      zEq : snd (fst (fst (fst P₀))) ≡ᶠ ⟦ w ⟧t (⟦ 𝒞p Γ ⟧S γ)
      zEq = reflᶠ

      tEq : snd (fst (fst P₀)) ≅ᶠ ⟦ 𝒞t w ⟧t γ
      tEq = ≅ᶠ-tr (SPairG-β₂ (𝒞T C) (𝒞S id) (N₀ id) (coe (sym≈ [id]) w [ 𝒞p Γ ]t) (𝒞t (coe (sym≈ [id]) w)) γ)
                  (coeGᵏ (𝒞t (coe (sym≈ [id]) w)) reflᵗ γ λ y e'' → stop y e'' γ)

      Goal : (x : Tm (𝒞C (Γ ▷ C ▷ IdV C v)) (𝒞T (PathFrom u v) [ ⟨ (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q)) [ 𝒞p (Γ ▷ C ▷ IdV C v) ]t ⟩ ]T))
           → ⟦ 𝒞C (Γ ▷ C ▷ IdV C v) ⟧C → SSet₁
      Goal x P = ⟦ x ⟧t P
                 ≅ᶠ compᵒ (T̂ γ) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) (q̂₀ γ) (⟦ w ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t w ⟧t γ)
                          (coeᶠ (IdT-β (𝒞T C) (v [ 𝒞p Γ ]t) (w [ 𝒞p Γ ]t) (𝒞t v) (𝒞t w) γ (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t r ⟧t γ))

      fin : (x : Tm (𝒞C (Γ ▷ C ▷ IdV C v)) (𝒞T (PathFrom u v) [ ⟨ (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q)) [ 𝒞p (Γ ▷ C ▷ IdV C v) ]t ⟩ ]T)) → x ≡ˢ 𝒞t (J (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) q))
          → (ρ' : Sub (𝒞C Γ) (𝒞C (Γ ▷ C ▷ IdV C v))) → ρ' ≡ˢ 𝒞S (pairV w r) → Goal x (⟦ ρ' ⟧S γ)
      fin x e ρ' eρ =
        pairᵛ ρ' eρ γ (Goal x) λ ρ₁ eρ₁ u₁ eu₁ û₁ eû₁ a ha â hâ → inner ρ₁ eρ₁ u₁ eu₁ û₁ eû₁ a ha â hâ
        where
          inner : (ρ₁ : Sub (𝒞C Γ) (𝒞C (Γ ▷ C))) → ρ₁ ≡ˢ 𝒞S (id , coe (sym≈ [id]) w)
                → (u₁ : Tm (𝒞C Γ) _) → u₁ ≡ˢ coe IdV-at r [ 𝒞p Γ ]t
                → (û₁ : Tm (𝒞C Γ) _) → û₁ ≡ˢ 𝒞t (coe IdV-at r)
                → (a : ⟦ IdV C v [ 𝒞p (Γ ▷ C) ]T ⟧T (⟦ ρ₁ ⟧S γ)) → a ≅ᶠ ⟦ u₁ ⟧t γ
                → (â : ⟦ 𝒞T (IdV C v) ⟧T (⟦ ρ₁ ⟧S γ , a)) → â ≅ᶠ ⟦ û₁ ⟧t γ
                → Goal x ((⟦ ρ₁ ⟧S γ , a) , â)
          inner .(𝒞S (id , coe (sym≈ [id]) w)) reflˢ .(coe IdV-at r [ 𝒞p Γ ]t) reflˢ û₁ eû₁ a ha â hâ =
            JcompB x e ((⟦ 𝒞S (id , coe (sym≈ [id]) w) ⟧S γ , a) , â) zEq
                   (≅ᶠ-tr ha (coe≅ᶠ (hap ⟦ IdV-at {a = v} {b = w} ⟧≈ (⟦ 𝒞p Γ ⟧S γ)) (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ))))
                   tEq
                   (≅ᶠ-tr hâ (coeGᵏ û₁ (≡→≅ᵗ eû₁) γ λ y e'' →
                       ≅ᶠ-tr (stop y e'' γ)
                             (≅ᶠ-sym (coe≅ᶠ (IdT-β (𝒞T C) (v [ 𝒞p Γ ]t) (w [ 𝒞p Γ ]t) (𝒞t v) (𝒞t w) γ (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ)))
                                            (⟦ 𝒞t r ⟧t γ)))))

    -- The translated composite: the composite over the paths.  Stated for
    -- a term x syntactically equal to 𝒞t (q ∙ᴿ r), so that the
    -- interpretations compared across modules stay neutral.
    𝒞∙ᴿ-β : {w : Tm Γ C} (r : Tm Γ (Id C v w)) {U : Ty (𝒞C Γ)} (x : Tm (𝒞C Γ) U) → x ≅ᵗ 𝒞t (q ∙ᴿ r)
          → (γ : ⟦ 𝒞C Γ ⟧C)
          → ⟦ x ⟧t γ
            ≅ᶠ compᵒ (T̂ γ) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) (q̂₀ γ) (⟦ w ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t w ⟧t γ)
                     (coeᶠ (IdT-β (𝒞T C) (v [ 𝒞p Γ ]t) (w [ 𝒞p Γ ]t) (𝒞t v) (𝒞t w) γ (⟦ r ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t r ⟧t γ))
    𝒞∙ᴿ-β {w} r x e γ =
      coeGᵏ x e γ λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) γ λ x' e' ρ' eρ → Pieces.fin r γ x' e' ρ' eρ

  module ApB {Γ : Con} {X C : Ty Γ} (F : Tm (Γ ▷ X) (C [ wk ]T)) (x : Tm Γ X) where

    T̂X : (γ : ⟦ 𝒞C Γ ⟧C) → ⟦ X ⟧T (⟦ 𝒞p Γ ⟧S γ) → Set
    T̂X γ z = ⟦ 𝒞T X ⟧T (γ , z)

    T̂C : (γ : ⟦ 𝒞C Γ ⟧C) → ⟦ C ⟧T (⟦ 𝒞p Γ ⟧S γ) → Set
    T̂C γ z = ⟦ 𝒞T C ⟧T (γ , z)

    F₀ : (γ : ⟦ 𝒞C Γ ⟧C) → ⟦ X ⟧T (⟦ 𝒞p Γ ⟧S γ) → ⟦ C ⟧T (⟦ 𝒞p Γ ⟧S γ)
    F₀ γ z = ⟦ F ⟧t (⟦ 𝒞p Γ ⟧S γ , z)

    F̂ : (γ : ⟦ 𝒞C Γ ⟧C) (z : ⟦ X ⟧T (⟦ 𝒞p Γ ⟧S γ)) → T̂X γ z → T̂C γ (F₀ γ z)
    F̂ γ z ẑ = ⟦ 𝒞t F ⟧t ((γ , z) , ẑ)

    module M (γ : ⟦ 𝒞C Γ ⟧C) =
      JGB H m (ApM F x) refl≈ (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))) (𝒞p Γ) (𝒞T X) (𝒞t x) (𝒞T (ApM F x))
          (nat (reflV x)) (N₀ (reflV x)) (𝒞T (ApM F x [ reflV x ]T)) (𝒞≈ refl≈)
          (𝒞t (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) γ

    NM : (γ : ⟦ 𝒞C Γ ⟧C) (z : ⟦ X ⟧T (⟦ 𝒞p Γ ⟧S γ)) (r : ⟦ x ⟧t (⟦ 𝒞p Γ ⟧S γ) ≡ z) (t : T̂X γ z)
       → ⟦ 𝒞t x ⟧t γ ≡ trJ (T̂X γ) (symJ r) t → Set
    NM γ z r t r̂ = F̂ γ (⟦ x ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t x ⟧t γ) ≡ trJ (T̂C γ) (symJ (apJ (F₀ γ) r)) (F̂ γ z t)

    opaque
      unfolding JGB.Mot JGB.pt

      MotEq : (γ : ⟦ 𝒞C Γ ⟧C) (z : ⟦ X ⟧T (⟦ 𝒞p Γ ⟧S γ)) (r : ⟦ x ⟧t (⟦ 𝒞p Γ ⟧S γ) ≡ z) (t : T̂X γ z)
              (r̂ : ⟦ 𝒞t x ⟧t γ ≡ trJ (T̂X γ) (symJ r) t)
            → M.Mot γ z r t r̂ ≡ᶠ NM γ z r t r̂
      MotEq γ z r t r̂ =
        Id≅ᶠ reflᶠ
             (coeGᵏ (𝒞t {Γ ▷ X ▷ IdV X x} (coe (sym≈ [∘]) (F ⟨ x ⟩C [ wk ∘ wk ]t))) reflᵗ (M.pt γ z r t r̂) λ x₁ e₁ →
                subGᵏ x₁ (≡→≅ᵗ e₁) (M.pt γ z r t r̂) λ x₂ e₂ → ≅ᶠ-tr (stop x₂ e₂ _) (≡→≅ᶠ reflᶠ))
             (trJ≅ (funextᶠ λ y → reflᶠ) reflᶠ
                   (subGᵏ (𝒞t {Γ ▷ X ▷ IdV X x} (F [ wk ]t)) reflᵗ (M.pt γ z r t r̂) λ x₁ e₁ → stop x₁ e₁ _))

    opaque
      unfolding lazyᶠ
      Fxᵛ : (γ : ⟦ 𝒞C Γ ⟧C) (y : Tm (𝒞C Γ) (𝒞T C [ ⟨ F ⟨ x ⟩C [ 𝒞p Γ ]t ⟩ ]T)) → y ≡ˢ 𝒞t (F ⟨ x ⟩C)
          → ⟦ y ⟧t γ ≅ᶠ F̂ γ (⟦ x ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t x ⟧t γ)
      Fxᵛ γ .(𝒞t (F ⟨ x ⟩C)) reflˢ = hᶠ reflᶠ reflᶠ

    base≅ : (γ : ⟦ 𝒞C Γ ⟧C) → JGK.base₀ (ApM F x) refl≈ (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))) (𝒞p Γ) (𝒞T X) (𝒞t x) (𝒞T (ApM F x)) (nat (reflV x)) (N₀ (reflV x)) (𝒞T (ApM F x [ reflV x ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) γ ≅ᶠ refl {x = F̂ γ (⟦ x ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t x ⟧t γ)}
    base≅ γ = ≅ᶠ-tr (JGK.base₀≅ (ApM F x) refl≈ (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))) (𝒞p Γ) (𝒞T X) (𝒞t x) (𝒞T (ApM F x)) (nat (reflV x)) (N₀ (reflV x)) (𝒞T (ApM F x [ reflV x ]T)) (𝒞≈ refl≈) (𝒞t (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) γ)
                    (coeGᵏ (𝒞t (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) reflᵗ γ λ x₁ e₁ → rflGᵏ x₁ (≡→≅ᵗ e₁) γ λ y e → refl≅ (Fxᵛ γ y e))

    -- The translated J of ap, at any point.
    JapA : (x₀ : Tm (𝒞C (Γ ▷ X ▷ IdV X x)) (𝒞T (ApM F x) [ ⟨ (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) [ 𝒞p (Γ ▷ X ▷ IdV X x) ]t ⟩ ]T)) → x₀ ≡ˢ 𝒞t (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))))
         → (P : ⟦ 𝒞C (Γ ▷ X ▷ IdV X x) ⟧C)
         → ⟦ x₀ ⟧t P
           ≅ᶠ apᵒ (T̂X (fst (fst (fst (fst P))))) (T̂C (fst (fst (fst (fst P))))) (F₀ (fst (fst (fst (fst P))))) (F̂ (fst (fst (fst (fst P)))))
                  (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P)))
                  (coeᶠ (IdVT-β (𝒞T X) (x [ 𝒞p Γ ]t) (𝒞t x) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P)))
                        (snd P))
    JapA x₀ e P =
      ≅ᶠ-tr (JGᵏ {C = ApM F x} {eD = refl≈} {d = (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))} {p = 𝒞p Γ} {T = 𝒞T X} {â = 𝒞t x} {C' = 𝒞T (ApM F x)}
                 {natR = nat (reflV x)} {eN = N₀ (reflV x)} {TD = 𝒞T (ApM F x [ reflV x ]T)} {ÊD = 𝒞≈ refl≈} {d̂ = 𝒞t (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))}
                 x₀ (≡→≅ᵗ e) P)
            (≅ᶠ-tr (DJ≅ (funextᶠ λ z → funextᶠ λ r → funextᶠ λ t → funextᶠ λ r̂ → MotEq (fst (fst (fst (fst P)))) z r t r̂)
                        (base≅ (fst (fst (fst (fst P))))) reflᶠ (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ))
                   (≡→≅ᶠ (apᵒ-def _ _ _ _ _ _ _ _)))

    -- The same, with the point's components related to given values.
    JapB : (x₀ : Tm (𝒞C (Γ ▷ X ▷ IdV X x)) (𝒞T (ApM F x) [ ⟨ (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) [ 𝒞p (Γ ▷ X ▷ IdV X x) ]t ⟩ ]T)) → x₀ ≡ˢ 𝒞t (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))))
         → (P : ⟦ 𝒞C (Γ ▷ X ▷ IdV X x) ⟧C)
         → {z' : ⟦ X ⟧T (⟦ 𝒞p Γ ⟧S (fst (fst (fst (fst P)))))} {r' : ⟦ x ⟧t (⟦ 𝒞p Γ ⟧S (fst (fst (fst (fst P))))) ≡ z'} {t' : T̂X (fst (fst (fst (fst P)))) z'}
           {r̂' : ⟦ 𝒞t x ⟧t (fst (fst (fst (fst P)))) ≡ trJ (T̂X (fst (fst (fst (fst P))))) (symJ r') t'}
         → snd (fst (fst (fst P))) ≡ᶠ z' → snd (fst P) ≅ᶠ r' → snd (fst (fst P)) ≅ᶠ t' → snd P ≅ᶠ r̂'
         → ⟦ x₀ ⟧t P ≅ᶠ apᵒ (T̂X (fst (fst (fst (fst P))))) (T̂C (fst (fst (fst (fst P))))) (F₀ (fst (fst (fst (fst P))))) (F̂ (fst (fst (fst (fst P))))) z' r' t' r̂'
    JapB x₀ e P zh rh th r̂h =
      ≅ᶠ-tr (JapA x₀ e P)
            (apᵒ≅ _ _ _ _ zh rh th
                  (≅ᶠ-tr (coe≅ᶠ (IdVT-β (𝒞T X) (x [ 𝒞p Γ ]t) (𝒞t x) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P)))
                                (snd P))
                         r̂h))

    module Pieces {y : Tm Γ X} (q : Tm Γ (Id X x y)) (γ : ⟦ 𝒞C Γ ⟧C) where

      Goal : Tm (𝒞C (Γ ▷ X ▷ IdV X x)) (𝒞T (ApM F x) [ ⟨ (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) [ 𝒞p (Γ ▷ X ▷ IdV X x) ]t ⟩ ]T) → ⟦ 𝒞C (Γ ▷ X ▷ IdV X x) ⟧C → SSet₁
      Goal x₀ P = ⟦ x₀ ⟧t P
                  ≅ᶠ apᵒ (T̂X γ) (T̂C γ) (F₀ γ) (F̂ γ) (⟦ y ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t y ⟧t γ)
                        (coeᶠ (IdT-β (𝒞T X) (x [ 𝒞p Γ ]t) (y [ 𝒞p Γ ]t) (𝒞t x) (𝒞t y) γ (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t q ⟧t γ))

      fin : (x₀ : Tm (𝒞C (Γ ▷ X ▷ IdV X x)) (𝒞T (ApM F x) [ ⟨ (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C)))) [ 𝒞p (Γ ▷ X ▷ IdV X x) ]t ⟩ ]T)) → x₀ ≡ˢ 𝒞t (J (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))))
          → (ρ' : Sub (𝒞C Γ) (𝒞C (Γ ▷ X ▷ IdV X x))) → ρ' ≡ˢ 𝒞S (pairV y q) → Goal x₀ (⟦ ρ' ⟧S γ)
      fin x₀ e ρ' eρ =
        pairᵛ ρ' eρ γ (Goal x₀) λ ρ₁ eρ₁ u₁ eu₁ û₁ eû₁ a ha â hâ → inner ρ₁ eρ₁ u₁ eu₁ û₁ eû₁ a ha â hâ
        where
          inner : (ρ₁ : Sub (𝒞C Γ) (𝒞C (Γ ▷ X))) → ρ₁ ≡ˢ 𝒞S (id , coe (sym≈ [id]) y)
                → (u₁ : Tm (𝒞C Γ) _) → u₁ ≡ˢ coe IdV-at q [ 𝒞p Γ ]t
                → (û₁ : Tm (𝒞C Γ) _) → û₁ ≡ˢ 𝒞t (coe IdV-at q)
                → (a : ⟦ IdV X x [ 𝒞p (Γ ▷ X) ]T ⟧T (⟦ ρ₁ ⟧S γ)) → a ≅ᶠ ⟦ u₁ ⟧t γ
                → (â : ⟦ 𝒞T (IdV X x) ⟧T (⟦ ρ₁ ⟧S γ , a)) → â ≅ᶠ ⟦ û₁ ⟧t γ
                → Goal x₀ ((⟦ ρ₁ ⟧S γ , a) , â)
          inner .(𝒞S (id , coe (sym≈ [id]) y)) reflˢ .(coe IdV-at q [ 𝒞p Γ ]t) reflˢ û₁ eû₁ a ha â hâ =
            JapB x₀ e ((⟦ 𝒞S (id , coe (sym≈ [id]) y) ⟧S γ , a) , â) reflᶠ
                 (≅ᶠ-tr ha (coe≅ᶠ (hap ⟦ IdV-at {a = x} {b = y} ⟧≈ (⟦ 𝒞p Γ ⟧S γ)) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ))))
                 (≅ᶠ-tr (SPairG-β₂ (𝒞T X) (𝒞S id) (N₀ id) (coe (sym≈ [id]) y [ 𝒞p Γ ]t) (𝒞t (coe (sym≈ [id]) y)) γ)
                        (coeGᵏ (𝒞t (coe (sym≈ [id]) y)) reflᵗ γ λ w₁ e₁ → stop w₁ e₁ γ))
                 (≅ᶠ-tr hâ (coeGᵏ û₁ (≡→≅ᵗ eû₁) γ λ w₁ e₁ →
                     ≅ᶠ-tr (stop w₁ e₁ γ)
                           (≅ᶠ-sym (coe≅ᶠ (IdT-β (𝒞T X) (x [ 𝒞p Γ ]t) (y [ 𝒞p Γ ]t) (𝒞t x) (𝒞t y) γ (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)))
                                          (⟦ 𝒞t q ⟧t γ)))))

    -- The translated ap: the image of the translated path under the
    -- translated function.
    𝒞apᴸ-β : {y : Tm Γ X} (q : Tm Γ (Id X x y)) {U : Ty (𝒞C Γ)} (x₀ : Tm (𝒞C Γ) U) → x₀ ≅ᵗ 𝒞t (apᴸ F q)
           → (γ : ⟦ 𝒞C Γ ⟧C)
           → ⟦ x₀ ⟧t γ
             ≅ᶠ apᵒ (T̂X γ) (T̂C γ) (F₀ γ) (F̂ γ) (⟦ y ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ)) (⟦ 𝒞t y ⟧t γ)
                        (coeᶠ (IdT-β (𝒞T X) (x [ 𝒞p Γ ]t) (y [ 𝒞p Γ ]t) (𝒞t x) (𝒞t y) γ (⟦ q ⟧t (⟦ 𝒞p Γ ⟧S γ))) (⟦ 𝒞t q ⟧t γ))
    𝒞apᴸ-β q x₀ e γ =
      coeGᵏ x₀ e γ λ x₁ e₁ → subGᵛ x₁ (≡→≅ᵗ e₁) γ λ x' e' ρ' eρ → Pieces.fin q γ x' e' ρ' eρ
