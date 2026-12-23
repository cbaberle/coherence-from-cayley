{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The canonical worlds and lifts of K₄'s word, translated: each component of
-- the translated canonical substitution, in explicit form.
--
-- At the point δ₂ (Pt5, the translated word of K₄ over a prefix ξ),
-- ⟦ 𝒞S κ₃ ⟧ δ₂ has 34 components.  K3 gives the step layer's eight (x, its
-- world k, h, its lift refl at h · k, each with its translation: x̂, k̂, ĥ,
-- and refl at the translated h · k, Tmhk), the descents to the composition
-- κ₀ ∘ τ₀, τ₀'s components, and τ₀'s point as the clean tuple Q* (QEq).  B3
-- gives the base case's components at any point Q (at Q*: the lifts refl at
-- f · (h · k) and g · (f · (h · k)), the worlds h · k, f · (h · k),
-- g · (f · (h · k)) and their translations Tmhk, Tmfh, Tmgfh, the letters
-- and their translations, the objects and their worlds), and the composition
-- with the base object.
--
-- K3 and B3 also give the components by position (fst counted from the end:
-- Kpre, Kp2 to Kp7, Bb, Bp2 to Bp21), and ωEq assembles from them the outer
-- projection of a point of the context translated twice, as the explicit
-- point of K5.K4; K5.Step08 applies it at κ₃.
--
-- Comparing two facts at the closed point evaluates the coercions along the
-- translated substitution's naturality, so every composition happens in K3
-- and B3, which are generic in the substitution: their hypotheses are the
-- η-equations of its syntactic projections (π₁, π₂, π₁o, π₂o, uncoe; split
-- into an outer Σ so that the default clauses typecheck) and the shapes of
-- its leaves, each intermediate substitution a parameter one projection from
-- the last.  At the point the facts are applied directly, every hypothesis
-- by reflexivity.  Contexts are spelled as κ₃'s weak-head form spells them,
-- with the level's fields evaluated (ε ▷ ΠW (suc zero) bodyα, not Next.Ξ L₃
-- or Lvl.Γ L₃ ▷ …).
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step06 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open SC using (hvar ; kvar)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ)
open import Cayley.Correctness.Evaluation.Generic
import Cayley.Correctness.K5.K4 as K4E

------------------------------------------------------------------------
-- Syntactic projections.

record Σˢ (A : SSet) (B : A → SSet) : SSet where
  constructor _,ˢ_
  field fstˢ : A
        sndˢ : B fstˢ
open Σˢ

split : {Δ Γ : Con} {A : Ty Γ} → Sub Δ (Γ ▷ A) → Σˢ (Sub Δ Γ) (λ σ → Tm Δ (A [ σ ]T))
split (σ , t) = σ ,ˢ t
split τ₀ = (wk ∘ τ₀) ,ˢ coe [∘] (vz [ τ₀ ]t)

π₁ : {Δ Γ : Con} {A : Ty Γ} → Sub Δ (Γ ▷ A) → Sub Δ Γ
π₁ τ₀ = fstˢ (split τ₀)

π₂ : {Δ Γ : Con} {A : Ty Γ} (τ₀ : Sub Δ (Γ ▷ A)) → Tm Δ (A [ π₁ τ₀ ]T)
π₂ τ₀ = sndˢ (split τ₀)

splitO : {Δ Γ : Con} → Sub Δ (Γ ▷o) → Σˢ (Sub Δ Γ) (λ _ → Obj Δ)
splitO (σ ,o o) = σ ,ˢ o
splitO τ₀ = (wko ∘ τ₀) ,ˢ (oz [ τ₀ ]o)

π₁o : {Δ Γ : Con} → Sub Δ (Γ ▷o) → Sub Δ Γ
π₁o τ₀ = fstˢ (splitO τ₀)

π₂o : {Δ Γ : Con} → Sub Δ (Γ ▷o) → Obj Δ
π₂o τ₀ = sndˢ (splitO τ₀)

splitC : {Γ : Con} {B : Ty Γ} → Tm Γ B → Σˢ (Ty Γ) (λ A → Σˢ (A ≈ B) (λ _ → Tm Γ A))
splitC (coe {A = A} e t) = A ,ˢ (e ,ˢ t)
splitC {B = B} u = B ,ˢ (refl≈ ,ˢ u)

uncoeT : {Γ : Con} {B : Ty Γ} → Tm Γ B → Ty Γ
uncoeT u = fstˢ (splitC u)

uncoeE : {Γ : Con} {B : Ty Γ} (u : Tm Γ B) → uncoeT u ≈ B
uncoeE u = fstˢ (sndˢ (splitC u))

uncoe : {Γ : Con} {B : Ty Γ} (u : Tm Γ B) → Tm Γ (uncoeT u)
uncoe u = sndˢ (sndˢ (splitC u))

-- The context below the last extension.
Pre : Con → Con
Pre (Γ ▷ A) = Γ
Pre (Γ ▷o) = Γ
Pre ε = ε

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  ----------------------------------------------------------------------
  -- Chains (continuation style, generic only).

  peelK : {X : Con} {A B : Ty X} {e : A ≈ B} {t : Tm X A} (u : Tm X B) → u ≡ˢ coe e t → (γ : ⟦ X ⟧C)
        → {Z : Set} {z : Z} → ((t' : Tm X A) → t' ≡ˢ t → ⟦ t' ⟧t γ ≅ᶠ z) → ⟦ u ⟧t γ ≅ᶠ z
  peelK {e = e} {t} .(coe e t) reflˢ γ k = ≅ᶠ-tr (coe≅ᶠ (hap ⟦ e ⟧≈ γ) (⟦ t ⟧t γ)) (k t reflˢ)

  stopK : {X : Con} {A : Ty X} {t : Tm X A} (u : Tm X A) → u ≡ˢ t → (γ : ⟦ X ⟧C) → ⟦ u ⟧t γ ≅ᶠ ⟦ t ⟧t γ
  stopK .(_) reflˢ γ = hᶠ reflᶠ reflᶠ

  refl≅ : {A B : Set} {a : A} {b : B} → a ≅ᶠ b → refl {x = a} ≅ᶠ refl {x = b}
  refl≅ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  rflK : {X : Con} {A : Ty X} {a : Tm X A} (u : Tm X (Id A a a)) → u ≡ˢ rfl a → (γ : ⟦ X ⟧C)
       → {W : Set} {w : W} → ((a' : Tm X A) → a' ≡ˢ a → ⟦ a' ⟧t γ ≅ᶠ w) → ⟦ u ⟧t γ ≅ᶠ refl {x = w}
  rflK {a = a} .(rfl a) reflˢ γ k = refl≅ (k a reflˢ)

  -- The components of a translated pair.
  pairSndK : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} (τ : Sub Δ (Γ ▷ A)) → τ ≡ˢ (σ , t)
           → (P : ⟦ 𝒞C Δ ⟧C) → {Z : Set} {z : Z}
           → ((x : Tm (𝒞C Δ) (𝒞T (A [ σ ]T) [ ⟨ t [ 𝒞p Δ ]t ⟩ ]T)) → x ≡ˢ 𝒞t t → ⟦ x ⟧t P ≅ᶠ z)
           → snd (⟦ 𝒞S τ ⟧S P) ≅ᶠ z
  pairSndK {Γ} {Δ} {A} {σ} {t} .(σ , t) reflˢ P k =
    ≅ᶠ-tr (coe≅ᶠ (hap ⟦ tr≈ [∘] ([≈s] {A = 𝒞T A} (lift⟨⟩ (N₀ σ {A = A}) {u = t [ 𝒞p Δ ]t} {u' = coe (N₀ σ {A = A}) (t [ 𝒞p Δ ]t)}
                                                            (≅sym (≅coe {e = N₀ σ {A = A}} {t = t [ 𝒞p Δ ]t})))) ⟧≈ P)
                 (⟦ 𝒞t t ⟧t P))
          (k (𝒞t t) reflˢ)

  pairFstSndK : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} (τ : Sub Δ (Γ ▷ A)) → τ ≡ˢ (σ , t)
              → (P : ⟦ 𝒞C Δ ⟧C) → {Z : Set} {z : Z}
              → ((x : Tm Δ (A [ σ ]T)) → x ≡ˢ t → ⟦ x ⟧t (⟦ 𝒞p Δ ⟧S P) ≅ᶠ z)
              → snd (fst (⟦ 𝒞S τ ⟧S P)) ≅ᶠ z
  pairFstSndK {Γ} {Δ} {A} {σ} {t} .(σ , t) reflˢ P k =
    ≅ᶠ-tr (coe≅ᶠ (hap ⟦ N₀ σ {A = A} ⟧≈ P) (⟦ t [ 𝒞p Δ ]t ⟧t P)) (k t reflˢ)

  -- The components of a translated object pair (σ ,o o).
  substhV : {X : Con} {a a' b b' : Obj X} (p : a ≡ˢ a') (q : b ≡ˢ b') (w : Tm X (hom a b)) (γ : ⟦ X ⟧C)
          → ⟦ substh p q w ⟧t γ ≅ᶠ ⟦ w ⟧t γ
  substhV reflˢ reflˢ w γ = hᶠ reflᶠ reflᶠ

  pairoW : {Γ Δ : Con} {σ : Sub Δ Γ} {o : Obj Δ} (τ₀ : Sub Δ (Γ ▷o)) → τ₀ ≡ˢ (σ ,o o)
         → (P : ⟦ 𝒞C Δ ⟧C) → snd (⟦ 𝒞S τ₀ ⟧S P) ≅ᶠ ⟦ 𝒞w o ⟧t P
  pairoW {Γ} {Δ} {σ} {o} .(σ ,o o) reflˢ P =
    ≅ᶠ-tr (coe≅ᶠ (hap ⟦ sym≈ (hom[] {a = oso (𝒞y Γ)} {b = oz} {σ = 𝒞S σ ,o (o [ 𝒞p Δ ]o)}) ⟧≈ P)
                 (⟦ substh (symˢ (yL σ)) reflˢ (𝒞w o) ⟧t P))
          (substhV (symˢ (yL σ)) reflˢ (𝒞w o) P)

  pairoO : {Γ Δ : Con} {σ : Sub Δ Γ} {o : Obj Δ} (τ₀ : Sub Δ (Γ ▷o)) → τ₀ ≡ˢ (σ ,o o)
         → (P : ⟦ 𝒞C Δ ⟧C) → snd (fst (⟦ 𝒞S τ₀ ⟧S P)) ≡ᶠ ⟦ o [ 𝒞p Δ ]o ⟧o P
  pairoO .(_ ,o _) reflˢ P = reflᶠ

  trS : {ℓ : Level} {A : SSet} (B : A → SSet ℓ) {x y : A} → x ≡ˢ y → B x → B y
  trS B reflˢ b = b

  S-pair : {Γ Δ : Con} {A : Ty Γ} (τ₀ : Sub Δ (Γ ▷ A)) → τ₀ ≡ˢ (π₁ τ₀ , π₂ τ₀) → (P : ⟦ 𝒞C Δ ⟧C)
         → snd (⟦ 𝒞S τ₀ ⟧S P) ≅ᶠ ⟦ 𝒞t (π₂ τ₀) ⟧t P
  S-pair τ₀ k P = trS (λ v → snd (⟦ 𝒞S v ⟧S P) ≅ᶠ ⟦ 𝒞t (π₂ τ₀) ⟧t P) (symˢ k)
                      (pairSndK (π₁ τ₀ , π₂ τ₀) reflˢ P λ x₁ e₁ → stopK x₁ e₁ P)

  S-pairI : {Γ Δ : Con} {A : Ty Γ} (τ₀ : Sub Δ (Γ ▷ A)) → τ₀ ≡ˢ (π₁ τ₀ , π₂ τ₀) → (P : ⟦ 𝒞C Δ ⟧C)
          → snd (fst (⟦ 𝒞S τ₀ ⟧S P)) ≅ᶠ ⟦ π₂ τ₀ ⟧t (⟦ 𝒞p Δ ⟧S P)
  S-pairI {Δ = Δ} τ₀ k P = trS (λ v → snd (fst (⟦ 𝒞S v ⟧S P)) ≅ᶠ ⟦ π₂ τ₀ ⟧t (⟦ 𝒞p Δ ⟧S P)) (symˢ k)
                               (pairFstSndK (π₁ τ₀ , π₂ τ₀) reflˢ P λ x₁ e₁ → stopK x₁ e₁ (⟦ 𝒞p Δ ⟧S P))

  S-fst : {Γ Δ : Con} {A : Ty Γ} (τ₀ : Sub Δ (Γ ▷ A)) → τ₀ ≡ˢ (π₁ τ₀ , π₂ τ₀) → (P : ⟦ 𝒞C Δ ⟧C)
        → fst (fst (⟦ 𝒞S τ₀ ⟧S P)) ≡ᶠ ⟦ 𝒞S (π₁ τ₀) ⟧S P
  S-fst τ₀ k P = trS (λ v → fst (fst (⟦ 𝒞S v ⟧S P)) ≡ᶠ ⟦ 𝒞S (π₁ τ₀) ⟧S P) (symˢ k) reflᶠ

  S-coe : {Γ : Con} {B : Ty Γ} (u : Tm Γ B) → u ≡ˢ coe (uncoeE u) (uncoe u) → (P : ⟦ 𝒞C Γ ⟧C)
        → ⟦ 𝒞t u ⟧t P ≅ᶠ ⟦ 𝒞t (uncoe u) ⟧t P
  S-coe u k P = trS (λ v → ⟦ 𝒞t v ⟧t P ≅ᶠ ⟦ 𝒞t (uncoe u) ⟧t P) (symˢ k)
                    (peelK (𝒞t (coe (uncoeE u) (uncoe u))) reflˢ P λ x₁ e₁ → stopK x₁ e₁ P)

  S-coeI : {Γ : Con} {B : Ty Γ} (u : Tm Γ B) → u ≡ˢ coe (uncoeE u) (uncoe u) → (γ : ⟦ Γ ⟧C)
         → ⟦ u ⟧t γ ≅ᶠ ⟦ uncoe u ⟧t γ
  S-coeI u k γ = trS (λ v → ⟦ v ⟧t γ ≅ᶠ ⟦ uncoe u ⟧t γ) (symˢ k) (coe≅ᶠ (hap ⟦ uncoeE u ⟧≈ γ) (⟦ uncoe u ⟧t γ))

  S-rfl : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {U : Ty Γ} (u : Tm Γ U) → u ≅ᵗ rfl a → (P : ⟦ 𝒞C Γ ⟧C)
        → ⟦ 𝒞t u ⟧t P ≅ᶠ refl {x = ⟦ 𝒞t a ⟧t P}
  S-rfl {a = a} .(rfl a) reflᵗ P = peelK (𝒞t (rfl a)) reflˢ P λ x₁ e₁ → rflK x₁ e₁ P λ x₂ e₂ → stopK x₂ e₂ P

  -- A key on a leaf's shape, heterogeneous in the type.
  S-key : {Γ : Con} {U U' : Ty Γ} (u : Tm Γ U) {v : Tm Γ U'} → u ≅ᵗ v → (P : ⟦ 𝒞C Γ ⟧C) → ⟦ 𝒞t u ⟧t P ≅ᶠ ⟦ 𝒞t v ⟧t P
  S-key u reflᵗ P = hᶠ reflᶠ reflᶠ

  S-keyI : {Γ : Con} {U U' : Ty Γ} (u : Tm Γ U) {v : Tm Γ U'} → u ≅ᵗ v → (γ : ⟦ Γ ⟧C) → ⟦ u ⟧t γ ≅ᶠ ⟦ v ⟧t γ
  S-keyI u reflᵗ γ = hᶠ reflᶠ reflᶠ

  S-keyW : {Γ : Con} {o o' : Obj Γ} → o ≡ˢ o' → (P : ⟦ 𝒞C Γ ⟧C) → ⟦ 𝒞w o ⟧t P ≅ᶠ ⟦ 𝒞w o' ⟧t P
  S-keyW reflˢ P = hᶠ reflᶠ reflᶠ

  S-keyO : {Γ : Con} {o o' : Obj Γ} → o ≡ˢ o' → (P : ⟦ 𝒞C Γ ⟧C) → ⟦ o [ 𝒞p Γ ]o ⟧o P ≡ᶠ ⟦ o' [ 𝒞p Γ ]o ⟧o P
  S-keyO reflˢ P = reflᶠ

  -- An object pair (σ ,o o), translated.
  S-pairo : {Γ Δ : Con} (τ₀ : Sub Δ (Γ ▷o)) → τ₀ ≡ˢ (π₁o τ₀ ,o π₂o τ₀) → (P : ⟦ 𝒞C Δ ⟧C)
          → snd (⟦ 𝒞S τ₀ ⟧S P) ≅ᶠ ⟦ 𝒞w (π₂o τ₀) ⟧t P
  S-pairo τ₀ k P = trS (λ v → snd (⟦ 𝒞S v ⟧S P) ≅ᶠ ⟦ 𝒞w (π₂o τ₀) ⟧t P) (symˢ k) (pairoW (π₁o τ₀ ,o π₂o τ₀) reflˢ P)

  S-pairoO : {Γ Δ : Con} (τ₀ : Sub Δ (Γ ▷o)) → τ₀ ≡ˢ (π₁o τ₀ ,o π₂o τ₀) → (P : ⟦ 𝒞C Δ ⟧C)
           → snd (fst (⟦ 𝒞S τ₀ ⟧S P)) ≡ᶠ ⟦ π₂o τ₀ [ 𝒞p Δ ]o ⟧o P
  S-pairoO τ₀ k P = trS (λ v → snd (fst (⟦ 𝒞S v ⟧S P)) ≡ᶠ ⟦ π₂o τ₀ [ 𝒞p _ ]o ⟧o P) (symˢ k) reflᶠ

  S-pairoFst : {Γ Δ : Con} (τ₀ : Sub Δ (Γ ▷o)) → τ₀ ≡ˢ (π₁o τ₀ ,o π₂o τ₀) → (P : ⟦ 𝒞C Δ ⟧C)
             → fst (fst (⟦ 𝒞S τ₀ ⟧S P)) ≡ᶠ ⟦ 𝒞S (π₁o τ₀) ⟧S P
  S-pairoFst τ₀ k P = trS (λ v → fst (fst (⟦ 𝒞S v ⟧S P)) ≡ᶠ ⟦ 𝒞S (π₁o τ₀) ⟧S P) (symˢ k) reflᶠ

  -- A composition, translated.
  S-comp : {Γ Δ Θ : Con} {σ : Sub Δ Γ} {ρ : Sub Θ Δ} (τ₀ : Sub Θ Γ) → τ₀ ≡ˢ σ ∘ ρ → (P : ⟦ 𝒞C Θ ⟧C)
         → ⟦ 𝒞S τ₀ ⟧S P ≡ᶠ ⟦ 𝒞S σ ⟧S (⟦ 𝒞S ρ ⟧S P)
  S-comp {σ = σ} {ρ} τ₀ k P = trS (λ v → ⟦ 𝒞S v ⟧S P ≡ᶠ ⟦ 𝒞S σ ⟧S (⟦ 𝒞S ρ ⟧S P)) (symˢ k) reflᶠ

  -- Interpretations of syntactically equal substitutions.
  eqS : {Γ Δ : Con} {σ σ' : Sub Δ Γ} → σ ≡ˢ σ' → (P : ⟦ 𝒞C Δ ⟧C) → ⟦ 𝒞S σ ⟧S P ≡ᶠ ⟦ 𝒞S σ' ⟧S P
  eqS reflˢ P = reflᶠ

  -- Pairs of points.
  pairᶠ : {A : Set} {B : A → Set} {x x' : A} {y : B x} {y' : B x'} → x ≡ᶠ x' → y ≅ᶠ y' → _≡ᶠ_ {A = Σ A B} (x , y) (x' , y')
  pairᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

  ≡→≅ᶠ' : {A : Set} {x y : A} → x ≡ᶠ y → x ≅ᶠ y
  ≡→≅ᶠ' reflᶠ = hᶠ reflᶠ reflᶠ

  -- Dependent application, outer.
  ap≅ : {X : Set} {B : X → Set} (f : (x : X) → B x) {x y : X} → x ≡ᶠ y → f x ≅ᶠ f y
  ap≅ f reflᶠ = hᶠ reflᶠ reflᶠ

  -- Projections of an outer equality of pairs (no λ: an argument λ P → fst
  -- (fst P) to apᶠ costs 12 s at the twice-translated contexts).
  fstᶠ : {A : Set} {B : A → Set} {x y : Σ A B} → x ≡ᶠ y → fst x ≡ᶠ fst y
  fstᶠ reflᶠ = reflᶠ

  ----------------------------------------------------------------------
  -- The outer projection of a point D of the twice-translated level-4
  -- context, ⟦ 𝒞S (𝒞p (ε ▷W 1)) ⟧ D, is the level-4 point of D's outer
  -- components (K5.K4.Pt.δ): at a variable point the coercions of the
  -- translated lifts compute, so the components are D's, by position (fst
  -- counted from the end; E = fst⁸ D is the base word's part).

  opaque
    unfolding lazyᶠ
    ω₀Eq : (α₀ : ⟦ Check.Assocᴸ ⟧T tt) (y₀ a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
           (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂)
           (E : ⟦ 𝒞C (𝒞C (ε ▷W zero)) ⟧C)
           (hb : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))))))))))) ≡ᶠ ((tt , α₀) , y₀))
           (ha : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))))))) ≡ᶠ a) (hâ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))))))))))) ≅ᶠ â)
           (hb' : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))) ≡ᶠ b) (hb̂ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))))))) ≅ᶠ b̂)
           (hc : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))) ≡ᶠ c) (hĉ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))) ≅ᶠ ĉ)
           (hg : snd (fst (fst (fst (fst (fst (fst (fst E))))))) ≅ᶠ g) (hĝ : snd (fst (fst (fst (fst (fst (fst E)))))) ≅ᶠ ĝ)
           (hf : snd (fst (fst (fst E))) ≅ᶠ f) (hf̂ : snd (fst (fst E)) ≅ᶠ f̂)
         → ⟦ 𝒞S (𝒞p (ε ▷W zero)) ⟧S E ≡ᶠ ((((((((((((tt , α₀) , y₀) , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂)
    ω₀Eq α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ E hb ha hâ hb' hb̂ hc hĉ hg hĝ hf hf̂ =
      pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ (pairᶠ hb (≡→≅ᶠ' ha)) hâ) (≡→≅ᶠ' hb')) hb̂) (≡→≅ᶠ' hc)) hĉ) hg) hĝ) hf) hf̂

  ωEq : (α₀ : ⟦ Check.Assocᴸ ⟧T tt) (y₀ a : Ob) (â : H y₀ a) (b : Ob) (b̂ : H y₀ b) (c : Ob) (ĉ : H y₀ c)
        (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂)
        (x : Ob) (x̂ : H y₀ x) (h : H x a) (ĥ : h ⊙ x̂ ≡ â)
        (D : ⟦ 𝒞C (𝒞C (ε ▷W suc zero)) ⟧C) (E : ⟦ 𝒞C (𝒞C (ε ▷W zero)) ⟧C) (e8 : fst (fst (fst (fst (fst (fst (fst (fst D))))))) ≡ᶠ E)
        (hb : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))))))))))) ≡ᶠ ((tt , α₀) , y₀))
        (ha : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))))))) ≡ᶠ a) (hâ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))))))))))) ≅ᶠ â)
        (hb' : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))))))) ≡ᶠ b) (hb̂ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))))))) ≅ᶠ b̂)
        (hc : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E))))))))))) ≡ᶠ c) (hĉ : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst E)))))))))) ≅ᶠ ĉ)
        (hg : snd (fst (fst (fst (fst (fst (fst (fst E))))))) ≅ᶠ g) (hĝ : snd (fst (fst (fst (fst (fst (fst E)))))) ≅ᶠ ĝ)
        (hf : snd (fst (fst (fst E))) ≅ᶠ f) (hf̂ : snd (fst (fst E)) ≅ᶠ f̂)
        (hx : snd (fst (fst (fst (fst (fst (fst (fst D))))))) ≡ᶠ x) (hx̂ : snd (fst (fst (fst (fst (fst (fst D)))))) ≅ᶠ x̂)
        (hh : snd (fst (fst (fst D))) ≅ᶠ h) (hĥ : snd (fst (fst D)) ≅ᶠ ĥ)
      → ⟦ 𝒞S (𝒞p (ε ▷W suc zero)) ⟧S D ≡ᶠ K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
  ωEq α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ D E e8 hb ha hâ hb' hb̂ hc hĉ hg hĝ hf hf̂ hx hx̂ hh hĥ =
    ωEq' (trᶠ (apᶠ ⟦ 𝒞S (𝒞p (ε ▷W zero)) ⟧S e8) (ω₀Eq α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ E hb ha hâ hb' hb̂ hc hĉ hg hĝ hf hf̂))
    where
      opaque
        unfolding lazyᶠ
        ωEq' : ⟦ 𝒞S (𝒞p (ε ▷W zero)) ⟧S (fst (fst (fst (fst (fst (fst (fst (fst D)))))))) ≡ᶠ ((((((((((((tt , α₀) , y₀) , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂)
             → ⟦ 𝒞S (𝒞p (ε ▷W suc zero)) ⟧S D ≡ᶠ K4E.Pt.δ H m α₀ y₀ a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ
        ωEq' e₀ = pairᶠ (pairᶠ (pairᶠ (pairᶠ e₀ (≡→≅ᶠ' hx)) hx̂) hh) hĥ

  ----------------------------------------------------------------------
  -- The level-5 point.

  module Pt5 (ξ : ⟦ 𝒞C ((ε ▷ ΠW (suc zero) bodyα)) ⟧C)
             (a : Ob) (â : H (snd (fst (fst ξ))) a) (b : Ob) (b̂ : H (snd (fst (fst ξ))) b) (c : Ob) (ĉ : H (snd (fst (fst ξ))) c)
             (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂)
             (x : Ob) (x̂ : H (snd (fst (fst ξ))) x) (h : H x a) (ĥ : h ⊙ x̂ ≡ â)
             (z : Ob) (ẑ : H (snd (fst (fst ξ))) z) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) where

    δ₂ : ⟦ 𝒞C ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ⟧C
    δ₂ = (((((((((((((((((ξ , a) , â) , b) , b̂) , c) , ĉ) , g) , ĝ) , f) , f̂) , x) , x̂) , h) , ĥ) , z) , ẑ) , k) , k̂

    α₀ : ⟦ Check.Assocᴸ ⟧T tt
    α₀ = snd (fst (fst (fst ξ)))
    y₀ : Ob
    y₀ = snd (fst (fst ξ))

    Pp : ⟦ (ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero) ⟧C
    Pp = ⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ⟧S δ₂

    -- The letters h, k and their composite at the point.
    opaque
      unfolding lazyᶠ
      Lĥ : ⟦ 𝒞t (hvar {ε ▷ ΠW (suc zero) bodyα} zero) ⟧t δ₂ ≅ᶠ ĥ
      Lĥ = hᶠ reflᶠ reflᶠ
      Lk̂ : ⟦ 𝒞t (kvar {ε ▷ ΠW (suc zero) bodyα} zero) ⟧t δ₂ ≅ᶠ k̂
      Lk̂ = hᶠ reflᶠ reflᶠ
      Lh : ⟦ hvar {ε ▷ ΠW (suc zero) bodyα} zero ⟧t Pp ≅ᶠ h
      Lh = hᶠ reflᶠ reflᶠ
      Lk : ⟦ kvar {ε ▷ ΠW (suc zero) bodyα} zero ⟧t Pp ≅ᶠ k
      Lk = hᶠ reflᶠ reflᶠ
      Ihk : ⟦ hvar {ε ▷ ΠW (suc zero) bodyα} zero · kvar zero ⟧t Pp ≅ᶠ (h ⊙ k)
      Ihk = hᶠ reflᶠ reflᶠ
      Lx̂ : ⟦ 𝒞w {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} (os (oso (os oz))) ⟧t δ₂ ≅ᶠ x̂
      Lx̂ = hᶠ reflᶠ reflᶠ
      Lx : ⟦ os (oso (os oz)) [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ]o ⟧o δ₂ ≡ᶠ x
      Lx = reflᶠ
      Lẑ : ⟦ 𝒞w {(ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)} (os oz) ⟧t δ₂ ≅ᶠ ẑ
      Lẑ = hᶠ reflᶠ reflᶠ
      Lz : ⟦ os oz [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ]o ⟧o δ₂ ≡ᶠ z
      Lz = reflᶠ
      Chk : ⟦ 𝒞t (hvar {ε ▷ ΠW (suc zero) bodyα} zero · kvar zero) ⟧t δ₂ ≅ᶠ ((α₀ z x a h k y₀ ẑ ∙J apJ (h ⊙_) k̂) ∙J ĥ)
      Chk = ≅ᶠ-tr (compT-β (hvar {ε ▷ ΠW (suc zero) bodyα} zero) (kvar {ε ▷ ΠW (suc zero) bodyα} zero)
                           (𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero))) (𝒞y ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero))) (𝒞b ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)))
                           (𝒞w (os oz)) (𝒞w (os (oso (os oz)))) (𝒞w (os (oso (os (oso (fstW zero))))))
                           (𝒞t (hvar {ε ▷ ΠW (suc zero) bodyα} zero)) (𝒞t (kvar {ε ▷ ΠW (suc zero) bodyα} zero)) δ₂)
                  (tmpl≅ α₀ y₀ z x a ẑ x̂ â reflᶠ reflᶠ {T̂' = k̂} {Ŝ' = ĥ} (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))

    -- The translated composites at the canonical lifts.
    Tmhk : (h ⊙ k) ⊙ ẑ ≡ â
    Tmhk = (α₀ z x a h k y₀ ẑ ∙J apJ (h ⊙_) k̂) ∙J ĥ
    Tmfh : (f ⊙ (h ⊙ k)) ⊙ ẑ ≡ b̂
    Tmfh = (α₀ z a b f (h ⊙ k) y₀ ẑ ∙J apJ (f ⊙_) Tmhk) ∙J f̂
    Tmgfh : (g ⊙ (f ⊙ (h ⊙ k))) ⊙ ẑ ≡ ĉ
    Tmgfh = (α₀ z b c g (f ⊙ (h ⊙ k)) y₀ ẑ ∙J apJ (g ⊙_) Tmfh) ∙J ĝ

    -- The point of the shorter word that τ₀ sends δ₂ to, in clean form.
    Q* : ⟦ 𝒞C ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧C
    Q* = ((((⟦ 𝒞S (SC.wW {ε ▷ ΠW (suc zero) bodyα} zero) ⟧S δ₂ , z) , ẑ) , h ⊙ k) , ((α₀ z x a h k y₀ ẑ ∙J apJ (h ⊙_) k̂) ∙J ĥ))

    ----------------------------------------------------------------------
    -- The step layer of κ₃, for any substitution of its shape; each
    -- intermediate substitution is a parameter, one projection from the last.

    module K3 (T : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (𝒞C (ε ▷W suc zero)))
              (k1 : T ≡ˢ (π₁ T , π₂ T)) (k2 : π₂ T ≡ˢ coe (uncoeE (π₂ T)) (uncoe (π₂ T)))
              (k3 : uncoe (π₂ T) ≅ᵗ rfl (hvar {ε ▷ ΠW (suc zero) bodyα} zero · kvar {ε ▷ ΠW (suc zero) bodyα} zero))
              (τ1 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (Pre (𝒞C (ε ▷W suc zero)))) (e1 : π₁ T ≡ˢ τ1)
              (k4 : τ1 ≡ˢ (π₁ τ1 , π₂ τ1)) (k5 : π₂ τ1 ≡ˢ coe (uncoeE (π₂ τ1)) (uncoe (π₂ τ1)))
              (k6 : uncoe (π₂ τ1) ≅ᵗ hvar {ε ▷ ΠW (suc zero) bodyα} zero)
              (τ2 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (Pre (Pre (𝒞C (ε ▷W suc zero))))) (e2 : π₁ τ1 ≡ˢ τ2)
              (k7 : τ2 ≡ˢ (π₁ τ2 , π₂ τ2)) (k8 : π₂ τ2 ≡ˢ coe (uncoeE (π₂ τ2)) (uncoe (π₂ τ2)))
              (k9 : uncoe (π₂ τ2) ≅ᵗ kvar {ε ▷ ΠW (suc zero) bodyα} zero)
              (τ3 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (Pre (Pre (Pre (𝒞C (ε ▷W suc zero)))))) (e3 : π₁ τ2 ≡ˢ τ3)
              (k10 : τ3 ≡ˢ (π₁o τ3 ,o π₂o τ3)) (k11 : π₂o τ3 ≡ˢ os (oso (os oz)))
              (K0 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (𝒞C (ε ▷W zero))) (T0 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero))
              (k12 : π₁o τ3 ≡ˢ K0 ∘ T0)
              (t1 : T0 ≡ˢ (π₁ T0 , π₂ T0)) (t2 : π₂ T0 ≡ˢ coe (uncoeE (π₂ T0)) (uncoe (π₂ T0)))
              (t3 : uncoe (π₂ T0) ≅ᵗ (hvar {ε ▷ ΠW (suc zero) bodyα} zero · kvar {ε ▷ ΠW (suc zero) bodyα} zero))
              (u1 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc (suc zero)) (Pre ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero))) (f1 : π₁ T0 ≡ˢ u1)
              (t4 : u1 ≡ˢ (π₁o u1 ,o π₂o u1)) (t5 : π₂o u1 ≡ˢ os oz)
              (t6 : π₁o u1 ≡ˢ SC.wW {ε ▷ ΠW (suc zero) bodyα} zero) where

      ĥ^ : snd (⟦ 𝒞S T ⟧S δ₂) ≅ᶠ refl {x = Tmhk}
      ĥ^ = ≅ᶠ-tr (S-pair T k1 δ₂) (≅ᶠ-tr (S-coe (π₂ T) k2 δ₂) (≅ᶠ-tr (S-rfl (uncoe (π₂ T)) k3 δ₂) (refl≅ Chk)))

      D1 : fst (fst (⟦ 𝒞S T ⟧S δ₂)) ≡ᶠ ⟦ 𝒞S τ1 ⟧S δ₂
      D1 = trᶠ (S-fst T k1 δ₂) (eqS e1 δ₂)

      h^ : snd (⟦ 𝒞S τ1 ⟧S δ₂) ≅ᶠ ĥ
      h^ = ≅ᶠ-tr (S-pair τ1 k4 δ₂) (≅ᶠ-tr (S-coe (π₂ τ1) k5 δ₂) (≅ᶠ-tr (S-key (uncoe (π₂ τ1)) k6 δ₂) Lĥ))

      hc : snd (fst (⟦ 𝒞S τ1 ⟧S δ₂)) ≅ᶠ h
      hc = ≅ᶠ-tr (S-pairI τ1 k4 δ₂) (≅ᶠ-tr (S-coeI (π₂ τ1) k5 Pp) (≅ᶠ-tr (S-keyI (uncoe (π₂ τ1)) k6 Pp) Lh))

      D2 : fst (fst (⟦ 𝒞S τ1 ⟧S δ₂)) ≡ᶠ ⟦ 𝒞S τ2 ⟧S δ₂
      D2 = trᶠ (S-fst τ1 k4 δ₂) (eqS e2 δ₂)

      x̂^ : snd (⟦ 𝒞S τ2 ⟧S δ₂) ≅ᶠ k̂
      x̂^ = ≅ᶠ-tr (S-pair τ2 k7 δ₂) (≅ᶠ-tr (S-coe (π₂ τ2) k8 δ₂) (≅ᶠ-tr (S-key (uncoe (π₂ τ2)) k9 δ₂) Lk̂))

      x̂c : snd (fst (⟦ 𝒞S τ2 ⟧S δ₂)) ≅ᶠ k
      x̂c = ≅ᶠ-tr (S-pairI τ2 k7 δ₂) (≅ᶠ-tr (S-coeI (π₂ τ2) k8 Pp) (≅ᶠ-tr (S-keyI (uncoe (π₂ τ2)) k9 Pp) Lk))

      D3 : fst (fst (⟦ 𝒞S τ2 ⟧S δ₂)) ≡ᶠ ⟦ 𝒞S τ3 ⟧S δ₂
      D3 = trᶠ (S-fst τ2 k7 δ₂) (eqS e3 δ₂)

      x^ : snd (⟦ 𝒞S τ3 ⟧S δ₂) ≅ᶠ x̂
      x^ = ≅ᶠ-tr (S-pairo τ3 k10 δ₂) (≅ᶠ-tr (S-keyW k11 δ₂) Lx̂)

      xc : snd (fst (⟦ 𝒞S τ3 ⟧S δ₂)) ≡ᶠ x
      xc = trᶠ (S-pairoO τ3 k10 δ₂) (trᶠ (S-keyO k11 δ₂) Lx)

      D4 : fst (fst (⟦ 𝒞S τ3 ⟧S δ₂)) ≡ᶠ ⟦ 𝒞S K0 ⟧S (⟦ 𝒞S T0 ⟧S δ₂)
      D4 = trᶠ (S-pairoFst τ3 k10 δ₂) (S-comp (π₁o τ3) k12 δ₂)

      -- τ₀'s components, and its point in clean form.
      τĥ : snd (⟦ 𝒞S T0 ⟧S δ₂) ≅ᶠ Tmhk
      τĥ = ≅ᶠ-tr (S-pair T0 t1 δ₂) (≅ᶠ-tr (S-coe (π₂ T0) t2 δ₂) (≅ᶠ-tr (S-key (uncoe (π₂ T0)) t3 δ₂) Chk))

      τh : snd (fst (⟦ 𝒞S T0 ⟧S δ₂)) ≅ᶠ (h ⊙ k)
      τh = ≅ᶠ-tr (S-pairI T0 t1 δ₂) (≅ᶠ-tr (S-coeI (π₂ T0) t2 Pp) (≅ᶠ-tr (S-keyI (uncoe (π₂ T0)) t3 Pp) Ihk))

      τẑ : snd (⟦ 𝒞S u1 ⟧S δ₂) ≅ᶠ ẑ
      τẑ = ≅ᶠ-tr (S-pairo u1 t4 δ₂) (≅ᶠ-tr (S-keyW t5 δ₂) Lẑ)

      τz : snd (fst (⟦ 𝒞S u1 ⟧S δ₂)) ≡ᶠ z
      τz = trᶠ (S-pairoO u1 t4 δ₂) (trᶠ (S-keyO t5 δ₂) Lz)

      τpre : fst (fst (⟦ 𝒞S u1 ⟧S δ₂)) ≡ᶠ ⟦ 𝒞S (SC.wW {ε ▷ ΠW (suc zero) bodyα} zero) ⟧S δ₂
      τpre = trᶠ (S-pairoFst u1 t4 δ₂) (eqS t6 δ₂)

      QEq : ⟦ 𝒞S T0 ⟧S δ₂ ≡ᶠ Q*
      QEq = pairᶠ (pairᶠ (trᶠ (S-fst T0 t1 δ₂) (trᶠ (eqS f1 δ₂) (pairᶠ (pairᶠ τpre (≡→≅ᶠ' τz)) τẑ))) τh) τĥ

      -- The components of ⟦ 𝒞S T ⟧ δ₂ by position (fst counted from the end),
      -- and its base word's part as the base case's point at Q*.
      Kpre : fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S T ⟧S δ₂))))))))) ≡ᶠ ⟦ 𝒞S K0 ⟧S Q*
      Kpre = trᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ D1)))))) (trᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ D2)))) (trᶠ (fstᶠ (fstᶠ D3)) (trᶠ D4 (apᶠ ⟦ 𝒞S K0 ⟧S QEq))))
      Kp2 : snd (fst (fst ((⟦ 𝒞S T ⟧S δ₂)))) ≅ᶠ ĥ
      Kp2 = ≅ᶠ-tr (ap≅ snd D1) h^
      Kp3 : snd (fst (fst (fst ((⟦ 𝒞S T ⟧S δ₂))))) ≅ᶠ h
      Kp3 = ≅ᶠ-tr (ap≅ snd (fstᶠ D1)) hc
      Kp4 : snd (fst (fst (fst (fst ((⟦ 𝒞S T ⟧S δ₂)))))) ≅ᶠ k̂
      Kp4 = ≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ D1))) (≅ᶠ-tr (ap≅ snd D2) x̂^)
      Kp5 : snd (fst (fst (fst (fst (fst ((⟦ 𝒞S T ⟧S δ₂))))))) ≅ᶠ k
      Kp5 = ≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ (fstᶠ D1)))) (≅ᶠ-tr (ap≅ snd (fstᶠ D2)) x̂c)
      Kp6 : snd (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S T ⟧S δ₂)))))))) ≅ᶠ x̂
      Kp6 = ≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ D1))))) (≅ᶠ-tr (ap≅ snd (fstᶠ (fstᶠ D2))) (≅ᶠ-tr (ap≅ snd D3) x^))
      Kp7 : snd (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S T ⟧S δ₂))))))))) ≡ᶠ x
      Kp7 = trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ (fstᶠ (fstᶠ (fstᶠ (fstᶠ D1))))))) (trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ (fstᶠ (fstᶠ D2))))) (trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ D3))) xc))

    Qp : ⟦ ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧C
    Qp = ⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q*

    -- The base case's letters, objects and composites at Q*.
    opaque
      unfolding lazyᶠ
      LfQ : ⟦ 𝒞t (SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Q* ≅ᶠ f̂
      LfQ = hᶠ reflᶠ reflᶠ
      LgQ : ⟦ 𝒞t (SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Q* ≅ᶠ ĝ
      LgQ = hᶠ reflᶠ reflᶠ
      LhQ : ⟦ 𝒞t (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Q* ≅ᶠ Tmhk
      LhQ = hᶠ reflᶠ reflᶠ
      lfQ : ⟦ (SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Qp ≅ᶠ f
      lfQ = hᶠ reflᶠ reflᶠ
      lgQ : ⟦ (SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Qp ≅ᶠ g
      lgQ = hᶠ reflᶠ reflᶠ
      IgfhQ : ⟦ (SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) ⟧t Qp ≅ᶠ (g ⊙ (f ⊙ (h ⊙ k)))
      IgfhQ = hᶠ reflᶠ reflᶠ
      LaQ : ⟦ 𝒞w (SC.Base.a {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Q* ≅ᶠ â
      LaQ = hᶠ reflᶠ reflᶠ
      LbQ : ⟦ 𝒞w (SC.Base.b {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Q* ≅ᶠ b̂
      LbQ = hᶠ reflᶠ reflᶠ
      LcQ : ⟦ 𝒞w (SC.Base.c {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ⟧t Q* ≅ᶠ ĉ
      LcQ = hᶠ reflᶠ reflᶠ
      laQ : ⟦ (SC.Base.a {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ]o ⟧o Q* ≡ᶠ a
      laQ = reflᶠ
      lbQ : ⟦ (SC.Base.b {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ]o ⟧o Q* ≡ᶠ b
      lbQ = reflᶠ
      lcQ : ⟦ (SC.Base.c {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ]o ⟧o Q* ≡ᶠ c
      lcQ = reflᶠ
      LzQ : ⟦ 𝒞w {((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)} (fstW (suc zero)) ⟧t Q* ≅ᶠ ẑ
      LzQ = hᶠ reflᶠ reflᶠ
      lzQ : ⟦ fstW {ε ▷ ΠW (suc zero) bodyα} (suc zero) [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ]o ⟧o Q* ≡ᶠ z
      lzQ = reflᶠ
      CfhQ : ⟦ 𝒞t ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) ⟧t Q* ≅ᶠ Tmfh
      CfhQ = ≅ᶠ-tr (compT-β (SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) (𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)) (𝒞y ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)) (𝒞b ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)) (𝒞w (SC.Base.x {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞w (SC.Base.a {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞w (SC.Base.b {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞t (SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞t (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) Q*)
                   (tmpl≅ α₀ y₀ z a b ẑ â b̂ reflᶠ reflᶠ {T̂' = Tmhk} {Ŝ' = f̂} (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))
      CgfhQ : ⟦ 𝒞t ((SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))) ⟧t Q* ≅ᶠ Tmgfh
      CgfhQ = ≅ᶠ-tr (compT-β (SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)) (𝒞y ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)) (𝒞b ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)) (𝒞w (SC.Base.x {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞w (SC.Base.b {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞w (SC.Base.c {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞t (SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)) (𝒞t ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))) Q*)
                    (tmpl≅ α₀ y₀ z b c ẑ b̂ ĉ reflᶠ reflᶠ {T̂' = Tmfh} {Ŝ' = ĝ} CfhQ (hᶠ reflᶠ reflᶠ))

    -- The base case of κ₃ at a point Q, for any substitution of its shape;
    -- each intermediate substitution is a parameter, one projection from the
    -- last, so that no parameter's type nests the projections.
    module B3 (Q : ⟦ 𝒞C ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧C)
              (σ0 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (𝒞C (ε ▷W zero)))
              (p0 : σ0 ≡ˢ (π₁ σ0 , π₂ σ0))
              (c0 : π₂ σ0 ≡ˢ coe (uncoeE (π₂ σ0)) (uncoe (π₂ σ0)))
              (l0 : uncoe (π₂ σ0) ≅ᵗ rfl ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)))
              (σ1 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (𝒞C (ε ▷W zero))))
              (e1 : π₁ σ0 ≡ˢ σ1)
              (p1 : σ1 ≡ˢ (π₁ σ1 , π₂ σ1))
              (c1 : π₂ σ1 ≡ˢ coe (uncoeE (π₂ σ1)) (uncoe (π₂ σ1)))
              (l1 : uncoe (π₂ σ1) ≅ᵗ (SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))
              (σ2 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (𝒞C (ε ▷W zero)))))
              (e2 : π₁ σ1 ≡ˢ σ2)
              (p2 : σ2 ≡ˢ (π₁ σ2 , π₂ σ2))
              (c2 : π₂ σ2 ≡ˢ coe (uncoeE (π₂ σ2)) (uncoe (π₂ σ2)))
              (l2 : uncoe (π₂ σ2) ≅ᵗ rfl ((SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))))
              (σ3 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (𝒞C (ε ▷W zero))))))
              (e3 : π₁ σ2 ≡ˢ σ3)
              (p3 : σ3 ≡ˢ (π₁ σ3 , π₂ σ3))
              (c3 : π₂ σ3 ≡ˢ coe (uncoeE (π₂ σ3)) (uncoe (π₂ σ3)))
              (l3 : uncoe (π₂ σ3) ≅ᵗ (SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))
              (σ4 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero)))))))
              (e4 : π₁ σ3 ≡ˢ σ4)
              (p4 : σ4 ≡ˢ (π₁ σ4 , π₂ σ4))
              (c4 : π₂ σ4 ≡ˢ coe (uncoeE (π₂ σ4)) (uncoe (π₂ σ4)))
              (l4 : uncoe (π₂ σ4) ≅ᵗ ((SC.Base.g {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))))
              (σ5 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero))))))))
              (e5 : π₁ σ4 ≡ˢ σ5)
              (o5 : σ5 ≡ˢ (π₁o σ5 ,o π₂o σ5))
              (q5 : π₂o σ5 ≡ˢ (SC.Base.c {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))
              (σ6 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero)))))))))
              (e6 : π₁o σ5 ≡ˢ σ6)
              (p6 : σ6 ≡ˢ (π₁ σ6 , π₂ σ6))
              (c6 : π₂ σ6 ≡ˢ coe (uncoeE (π₂ σ6)) (uncoe (π₂ σ6)))
              (l6 : uncoe (π₂ σ6) ≅ᵗ ((SC.Base.f {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ) · (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ)))
              (σ7 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero))))))))))
              (e7 : π₁ σ6 ≡ˢ σ7)
              (o7 : σ7 ≡ˢ (π₁o σ7 ,o π₂o σ7))
              (q7 : π₂o σ7 ≡ˢ (SC.Base.b {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))
              (σ8 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero)))))))))))
              (e8 : π₁o σ7 ≡ˢ σ8)
              (p8 : σ8 ≡ˢ (π₁ σ8 , π₂ σ8))
              (c8 : π₂ σ8 ≡ˢ coe (uncoeE (π₂ σ8)) (uncoe (π₂ σ8)))
              (l8 : uncoe (π₂ σ8) ≅ᵗ (SC.Base.h {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))
              (σ9 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (Pre (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero))))))))))))
              (e9 : π₁ σ8 ≡ˢ σ9)
              (o9 : σ9 ≡ˢ (π₁o σ9 ,o π₂o σ9))
              (q9 : π₂o σ9 ≡ˢ (SC.Base.a {ε} {ε ▷ ΠW (suc zero) bodyα} id reflˢ))
              (σ10 : Sub ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) (Pre (Pre (Pre (Pre (Pre (Pre (Pre (Pre (Pre (Pre (𝒞C (ε ▷W zero)))))))))))))
              (e10 : π₁o σ9 ≡ˢ σ10)
              (r10 : σ10 ≡ˢ id ∘ (SC.wkW {ε ▷ ΠW (suc zero) bodyα} (suc zero) ,o fstW (suc zero))) where

      H0 : snd (⟦ 𝒞S σ0 ⟧S Q) ≅ᶠ _
      H0 = ≅ᶠ-tr (S-pair σ0 p0 Q) (≅ᶠ-tr (S-coe (π₂ σ0) c0 Q) (S-rfl (uncoe (π₂ σ0)) l0 Q))
      E0 : fst (fst (⟦ 𝒞S σ0 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ0) ⟧S Q
      E0 = S-fst σ0 p0 Q
      H1 : snd (⟦ 𝒞S σ1 ⟧S Q) ≅ᶠ _
      H1 = ≅ᶠ-tr (S-pair σ1 p1 Q) (≅ᶠ-tr (S-coe (π₂ σ1) c1 Q) (S-key (uncoe (π₂ σ1)) l1 Q))
      I1 : snd (fst (⟦ 𝒞S σ1 ⟧S Q)) ≅ᶠ _
      I1 = ≅ᶠ-tr (S-pairI σ1 p1 Q) (≅ᶠ-tr (S-coeI (π₂ σ1) c1 (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q)) (S-keyI (uncoe (π₂ σ1)) l1 (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q)))
      E1 : fst (fst (⟦ 𝒞S σ1 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ1) ⟧S Q
      E1 = S-fst σ1 p1 Q
      H2 : snd (⟦ 𝒞S σ2 ⟧S Q) ≅ᶠ _
      H2 = ≅ᶠ-tr (S-pair σ2 p2 Q) (≅ᶠ-tr (S-coe (π₂ σ2) c2 Q) (S-rfl (uncoe (π₂ σ2)) l2 Q))
      E2 : fst (fst (⟦ 𝒞S σ2 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ2) ⟧S Q
      E2 = S-fst σ2 p2 Q
      H3 : snd (⟦ 𝒞S σ3 ⟧S Q) ≅ᶠ _
      H3 = ≅ᶠ-tr (S-pair σ3 p3 Q) (≅ᶠ-tr (S-coe (π₂ σ3) c3 Q) (S-key (uncoe (π₂ σ3)) l3 Q))
      I3 : snd (fst (⟦ 𝒞S σ3 ⟧S Q)) ≅ᶠ _
      I3 = ≅ᶠ-tr (S-pairI σ3 p3 Q) (≅ᶠ-tr (S-coeI (π₂ σ3) c3 (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q)) (S-keyI (uncoe (π₂ σ3)) l3 (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q)))
      E3 : fst (fst (⟦ 𝒞S σ3 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ3) ⟧S Q
      E3 = S-fst σ3 p3 Q
      H4 : snd (⟦ 𝒞S σ4 ⟧S Q) ≅ᶠ _
      H4 = ≅ᶠ-tr (S-pair σ4 p4 Q) (≅ᶠ-tr (S-coe (π₂ σ4) c4 Q) (S-key (uncoe (π₂ σ4)) l4 Q))
      I4 : snd (fst (⟦ 𝒞S σ4 ⟧S Q)) ≅ᶠ _
      I4 = ≅ᶠ-tr (S-pairI σ4 p4 Q) (≅ᶠ-tr (S-coeI (π₂ σ4) c4 (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q)) (S-keyI (uncoe (π₂ σ4)) l4 (⟦ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ⟧S Q)))
      E4 : fst (fst (⟦ 𝒞S σ4 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ4) ⟧S Q
      E4 = S-fst σ4 p4 Q
      H5 : snd (⟦ 𝒞S σ5 ⟧S Q) ≅ᶠ _
      H5 = ≅ᶠ-tr (S-pairo σ5 o5 Q) (S-keyW q5 Q)
      I5 : snd (fst (⟦ 𝒞S σ5 ⟧S Q)) ≡ᶠ _
      I5 = trᶠ (S-pairoO σ5 o5 Q) (S-keyO q5 Q)
      E5 : fst (fst (⟦ 𝒞S σ5 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁o σ5) ⟧S Q
      E5 = S-pairoFst σ5 o5 Q
      H6 : snd (⟦ 𝒞S σ6 ⟧S Q) ≅ᶠ _
      H6 = ≅ᶠ-tr (S-pair σ6 p6 Q) (≅ᶠ-tr (S-coe (π₂ σ6) c6 Q) (S-key (uncoe (π₂ σ6)) l6 Q))
      E6 : fst (fst (⟦ 𝒞S σ6 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ6) ⟧S Q
      E6 = S-fst σ6 p6 Q
      H7 : snd (⟦ 𝒞S σ7 ⟧S Q) ≅ᶠ _
      H7 = ≅ᶠ-tr (S-pairo σ7 o7 Q) (S-keyW q7 Q)
      I7 : snd (fst (⟦ 𝒞S σ7 ⟧S Q)) ≡ᶠ _
      I7 = trᶠ (S-pairoO σ7 o7 Q) (S-keyO q7 Q)
      E7 : fst (fst (⟦ 𝒞S σ7 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁o σ7) ⟧S Q
      E7 = S-pairoFst σ7 o7 Q
      H8 : snd (⟦ 𝒞S σ8 ⟧S Q) ≅ᶠ _
      H8 = ≅ᶠ-tr (S-pair σ8 p8 Q) (≅ᶠ-tr (S-coe (π₂ σ8) c8 Q) (S-key (uncoe (π₂ σ8)) l8 Q))
      E8 : fst (fst (⟦ 𝒞S σ8 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁ σ8) ⟧S Q
      E8 = S-fst σ8 p8 Q
      H9 : snd (⟦ 𝒞S σ9 ⟧S Q) ≅ᶠ _
      H9 = ≅ᶠ-tr (S-pairo σ9 o9 Q) (S-keyW q9 Q)
      I9 : snd (fst (⟦ 𝒞S σ9 ⟧S Q)) ≡ᶠ _
      I9 = trᶠ (S-pairoO σ9 o9 Q) (S-keyO q9 Q)
      E9 : fst (fst (⟦ 𝒞S σ9 ⟧S Q)) ≡ᶠ ⟦ 𝒞S (π₁o σ9) ⟧S Q
      E9 = S-pairoFst σ9 o9 Q
      E10' : ⟦ 𝒞S σ10 ⟧S Q ≡ᶠ _
      E10' = S-comp σ10 r10 Q

      -- The components of ⟦ 𝒞S σ0 ⟧ Q by position (fst counted from the end).
      G1 : fst (fst (⟦ 𝒞S σ0 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ1 ⟧S Q
      G1 = trᶠ E0 (eqS e1 Q)
      G2 : fst (fst (⟦ 𝒞S σ1 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ2 ⟧S Q
      G2 = trᶠ E1 (eqS e2 Q)
      G3 : fst (fst (⟦ 𝒞S σ2 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ3 ⟧S Q
      G3 = trᶠ E2 (eqS e3 Q)
      G4 : fst (fst (⟦ 𝒞S σ3 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ4 ⟧S Q
      G4 = trᶠ E3 (eqS e4 Q)
      G5 : fst (fst (⟦ 𝒞S σ4 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ5 ⟧S Q
      G5 = trᶠ E4 (eqS e5 Q)
      G6 : fst (fst (⟦ 𝒞S σ5 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ6 ⟧S Q
      G6 = trᶠ E5 (eqS e6 Q)
      G7 : fst (fst (⟦ 𝒞S σ6 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ7 ⟧S Q
      G7 = trᶠ E6 (eqS e7 Q)
      G8 : fst (fst (⟦ 𝒞S σ7 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ8 ⟧S Q
      G8 = trᶠ E7 (eqS e8 Q)
      G9 : fst (fst (⟦ 𝒞S σ8 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ9 ⟧S Q
      G9 = trᶠ E8 (eqS e9 Q)
      G10 : fst (fst (⟦ 𝒞S σ9 ⟧S Q)) ≡ᶠ ⟦ 𝒞S σ10 ⟧S Q
      G10 = trᶠ E9 (eqS e10 Q)
      F1 : fst (fst ((⟦ 𝒞S σ0 ⟧S Q))) ≡ᶠ ⟦ 𝒞S σ1 ⟧S Q
      F1 = G1
      F2 : fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))) ≡ᶠ ⟦ 𝒞S σ2 ⟧S Q
      F2 = trᶠ (fstᶠ (fstᶠ F1)) G2
      F3 : fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))) ≡ᶠ ⟦ 𝒞S σ3 ⟧S Q
      F3 = trᶠ (fstᶠ (fstᶠ F2)) G3
      F4 : fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))) ≡ᶠ ⟦ 𝒞S σ4 ⟧S Q
      F4 = trᶠ (fstᶠ (fstᶠ F3)) G4
      F5 : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))) ≡ᶠ ⟦ 𝒞S σ5 ⟧S Q
      F5 = trᶠ (fstᶠ (fstᶠ F4)) G5
      F6 : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))) ≡ᶠ ⟦ 𝒞S σ6 ⟧S Q
      F6 = trᶠ (fstᶠ (fstᶠ F5)) G6
      F7 : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))) ≡ᶠ ⟦ 𝒞S σ7 ⟧S Q
      F7 = trᶠ (fstᶠ (fstᶠ F6)) G7
      F8 : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))) ≡ᶠ ⟦ 𝒞S σ8 ⟧S Q
      F8 = trᶠ (fstᶠ (fstᶠ F7)) G8
      F9 : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))))) ≡ᶠ ⟦ 𝒞S σ9 ⟧S Q
      F9 = trᶠ (fstᶠ (fstᶠ F8)) G9
      F10 : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))))))) ≡ᶠ ⟦ 𝒞S σ10 ⟧S Q
      F10 = trᶠ (fstᶠ (fstᶠ F9)) G10
      Bp2 : snd (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))) ≅ᶠ _
      Bp2 = ≅ᶠ-tr (ap≅ snd F1) H1
      Bp3 : snd (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))) ≅ᶠ _
      Bp3 = ≅ᶠ-tr (ap≅ snd (fstᶠ F1)) I1
      Bp4 : snd (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))) ≅ᶠ _
      Bp4 = ≅ᶠ-tr (ap≅ snd F2) H2
      Bp6 : snd (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))) ≅ᶠ _
      Bp6 = ≅ᶠ-tr (ap≅ snd F3) H3
      Bp7 : snd (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))) ≅ᶠ _
      Bp7 = ≅ᶠ-tr (ap≅ snd (fstᶠ F3)) I3
      Bp8 : snd (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))))) ≅ᶠ _
      Bp8 = ≅ᶠ-tr (ap≅ snd F4) H4
      Bp9 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))) ≅ᶠ _
      Bp9 = ≅ᶠ-tr (ap≅ snd (fstᶠ F4)) I4
      Bp10 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))))))) ≅ᶠ _
      Bp10 = ≅ᶠ-tr (ap≅ snd F5) H5
      Bp11 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))) ≡ᶠ _
      Bp11 = trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ F5))) I5
      Bp12 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))))))))) ≅ᶠ _
      Bp12 = ≅ᶠ-tr (ap≅ snd F6) H6
      Bp14 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))))))))))) ≅ᶠ _
      Bp14 = ≅ᶠ-tr (ap≅ snd F7) H7
      Bp15 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))) ≡ᶠ _
      Bp15 = trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ F7))) I7
      Bp16 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))))))))))))) ≅ᶠ _
      Bp16 = ≅ᶠ-tr (ap≅ snd F8) H8
      Bp18 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q)))))))))))))))))))) ≅ᶠ _
      Bp18 = ≅ᶠ-tr (ap≅ snd F9) H9
      Bp19 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))))))) ≡ᶠ _
      Bp19 = trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ F9))) I9
      Bpre : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))))))) ≡ᶠ _
      Bpre = trᶠ F10 E10'
      Bb : fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst ((⟦ 𝒞S σ0 ⟧S Q))))))))))))))))))))))))) ≡ᶠ _
      Bb = fstᶠ (fstᶠ (fstᶠ (fstᶠ Bpre)))
      Bp20 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (⟦ 𝒞S σ0 ⟧S Q))))))))))))))))))))) ≅ᶠ ⟦ 𝒞w {((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero)} (fstW (suc zero)) ⟧t Q
      Bp20 = ≅ᶠ-tr (ap≅ snd Bpre) (pairoW (SC.wkW {ε ▷ ΠW (suc zero) bodyα} (suc zero) ,o fstW (suc zero)) reflˢ Q)
      Bp21 : snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (⟦ 𝒞S σ0 ⟧S Q)))))))))))))))))))))) ≡ᶠ ⟦ fstW {ε ▷ ΠW (suc zero) bodyα} (suc zero) [ 𝒞p ((ε ▷ ΠW (suc zero) bodyα) ▷W suc zero) ]o ⟧o Q
      Bp21 = trᶠ (≅→≡ᶠ (ap≅ snd (fstᶠ Bpre))) (pairoO (SC.wkW {ε ▷ ΠW (suc zero) bodyα} (suc zero) ,o fstW (suc zero)) reflˢ Q)
