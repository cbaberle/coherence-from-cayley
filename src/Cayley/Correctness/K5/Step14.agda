{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- At reflexive lifts, the pulled-back telescope of a word of length one goes
-- to the section of the chain of singletons, and the J-extension to its base
-- case.
--
-- The map ζ of JCell (Translation.CellExtension) is the base ψ₀ followed by
-- three layers, each a world and a translated letter's lift read off the
-- translated point.  Where that point is the translated word with refl lifts
-- (δR), each layer is the centre of its based path space (sing, outer, by
-- K), so
--
--   ζsec : evS ζ P ≡ᶠ ⟦ sec 1 Ψ₀ τ₀ w₀ ⟧S (evS ψ₀ P).
--
-- The layer lemma (Layer) is generic in the translated point; the three
-- instances get their points from the opaque image (img) and ZStep.Q2.
--
-- The J-extension at ζ is then its base case at ψ₀ (JEβ, interpreted):
--
--   βd : ⟦ body d ⟧t P ≅ᶠ ⟦ d ⟧t (evS ψ₀ P).
--
-- Conversion discipline: spellings change only under opaque boxes (evS, img)
-- or by syntactic reflˢ (coeK, subK, subE, fstE, hapS, fst2K, fst4K, bodyK);
-- layer results and the β-law are left to inference; and the last junctions
-- are made inside a generic lemma (βgen).
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step14 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.TelescopeToChain
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.GenericApplication
open import Cayley.Correctness.Evaluation.CellExtension

------------------------------------------------------------------------
-- Generic outer lemmas.

apd≅ : {X : Set} {B : X → Set} (F : (x : X) → B x) {x y : X} → x ≡ᶠ y → F x ≅ᶠ F y
apd≅ F reflᶠ = hᶠ reflᶠ reflᶠ

refl≅ : {A B : Set} {u : A} {v : B} → u ≅ᶠ v → refl {x = u} ≅ᶠ refl {x = v}
refl≅ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A point of a based path space whose path is refl (heterogeneously) is
-- the centre: the singleton, outer, at refl.
sing' : {X : Set} {A : X → Set} (a : (x : X) → A x) {x : X} {c : A x} → c ≡ᶠ a x
      → {p : a x ≡ c} → p ≅ᶠ refl {x = a x}
      → _≡ᶠ_ {A = Σ (Σ X A) (λ γ → a (fst γ) ≡ snd γ)} ((x , c) , p) ((x , a x) , refl)
sing' a {x} reflᶠ ep = apᶠ (λ p → ((x , a x) , p)) (≅→≡ᶠ ep)

sing : {X : Set} {A : X → Set} (a : (x : X) → A x) {x x' : X} → x ≡ᶠ x'
     → {c : A x} {p : a x ≡ c} {W : Set} {w : W}
     → c ≅ᶠ w → a x ≅ᶠ w → p ≅ᶠ refl {x = w}
     → _≡ᶠ_ {A = Σ (Σ X A) (λ γ → a (fst γ) ≡ snd γ)} ((x , c) , p) ((x' , a x') , refl)
sing a reflᶠ ec ea ep = sing' a (≅→≡ᶠ (≅ᶠ-tr ec (≅ᶠ-sym ea))) (≅ᶠ-tr ep (≅ᶠ-sym (refl≅ ea)))

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  -- A coercion, read off the term's definition by unification.
  coeK : {X : Con} {A B : Ty X} (u : Tm X B) {e : A ≈ B} {t : Tm X A} → u ≡ˢ coe e t
       → (P : ⟦ X ⟧C) → ⟦ u ⟧t P ≅ᶠ ⟦ t ⟧t P
  coeK .(coe e t) {e} {t} reflˢ P = coe≅ᶠ (hap ⟦ e ⟧≈ P) (⟦ t ⟧t P)

  -- The lift of a translated letter, at a point.
  liftOf≅ : {Γ' Z : Con} {a b : Obj Γ'} (Sf : Sub Z (𝒞C (Γ' ▷ hom a b))) (P : ⟦ Z ⟧C)
          → ⟦ liftOf Sf ⟧t P ≅ᶠ snd (⟦ Sf ⟧S P)
  liftOf≅ Sf P = coeK (liftOf Sf) reflˢ P

  -- Syntactic convertibility up to coercion, interpreted.
  int≅ : {X : Con} {A B : Ty X} {s : Tm X A} {t : Tm X B} → s ≅ t → (P : ⟦ X ⟧C) → ⟦ s ⟧t P ≅ᶠ ⟦ t ⟧t P
  int≅ {s = s} (e ,≅ p) P = ≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ (hap ⟦ e ⟧≈ P) (⟦ s ⟧t P))) (≡→≅ᶠ (apᶠ (λ h → h P) ⟦ p ⟧≈t))

  -- A substitution, read off its definition by unification.
  subK : {X Y : Con} (s₁ s₂ : Sub X Y) → s₁ ≡ˢ s₂ → (P : ⟦ X ⟧C) → ⟦ s₁ ⟧S P ≡ᶠ ⟦ s₂ ⟧S P
  subK s₁ .s₁ reflˢ P = reflᶠ

  -- A substitution's value, boxed: comparing two spellings of its
  -- (implicit) codomain then compares the spellings, not the values,
  -- whose coerced components would otherwise be unfolded.
  opaque
    evS : {X Y : Con} → Sub X Y → ⟦ X ⟧C → ⟦ Y ⟧C
    evS s₁ P = ⟦ s₁ ⟧S P

  opaque
    unfolding evS
    evSβ : {X Y : Con} (s₁ : Sub X Y) (P : ⟦ X ⟧C) → evS s₁ P ≡ᶠ ⟦ s₁ ⟧S P
    evSβ s₁ P = reflᶠ

  subE : {X Y : Con} (s₁ s₂ : Sub X Y) → s₁ ≡ˢ s₂ → (P : ⟦ X ⟧C) → evS s₁ P ≡ᶠ evS s₂ P
  subE s₁ .s₁ reflˢ P = reflᶠ

  -- A coerced substitution instance, read off the term's definition: its
  -- value at P is the substituted term's at the boxed point.
  bodyK : {X E : Con} {D' : Ty E} {B' : Ty X} (u : Tm X B') (je : Tm E D') (s₁ : Sub X E) {e : D' [ s₁ ]T ≈ B'}
        → u ≡ˢ coe e (je [ s₁ ]t) → (P : ⟦ X ⟧C) → ⟦ u ⟧t P ≅ᶠ ⟦ je ⟧t (evS s₁ P)
  bodyK .(coe e (je [ s₁ ]t)) je s₁ {e} reflˢ P =
    ≅ᶠ-tr (coe≅ᶠ (hap ⟦ e ⟧≈ P) (⟦ je ⟧t (⟦ s₁ ⟧S P))) (apd≅ ⟦ je ⟧t (symᶠ (evSβ s₁ P)))

  -- The β-law of an extension, at a point where the boxed substitution
  -- is the section: generic in the extension, so that the junctions
  -- below compare variables.
  βgen : {X E Ψ : Con} {D' : Ty E} {B' : Ty X} (u : Tm X B') (je : Tm E D') (s₁ : Sub X E) {e : D' [ s₁ ]T ≈ B'}
       → u ≡ˢ coe e (je [ s₁ ]t)
       → (sc : Sub Ψ E) (dd : Tm Ψ (D' [ sc ]T)) → je [ sc ]t ≅ dd
       → (P : ⟦ X ⟧C) (ψ : ⟦ Ψ ⟧C) → evS s₁ P ≡ᶠ ⟦ sc ⟧S ψ → ⟦ u ⟧t P ≅ᶠ ⟦ dd ⟧t ψ
  βgen u je s₁ eu sc dd jb P ψ ez =
    ≅ᶠ-tr (bodyK u je s₁ eu P) (≅ᶠ-tr (apd≅ ⟦ je ⟧t ez) (int≅ jb ψ))

  fstE : {X Y : Con} {A : Ty Y} (s₁ : Sub X (Y ▷ A)) (s₂ : Sub X Y) (t : Tm X (A [ s₂ ]T))
       → s₁ ≡ˢ (s₂ , t) → (P : ⟦ X ⟧C) → fst (evS s₁ P) ≡ᶠ evS s₂ P
  fstE .(s₂ , t) s₂ t reflˢ P = trᶠ (apᶠ fst (evSβ (s₂ , t) P)) (symᶠ (evSβ s₂ P))

  idR : {X Y : Con} (s₁ : Sub X Y) (P : ⟦ X ⟧C) → ⟦ s₁ ∘ id ⟧S P ≡ᶠ ⟦ s₁ ⟧S P
  idR s₁ P = reflᶠ

  -- A conversion of substitutions, at a point, with both sides read off
  -- by unification.
  hapS : {X Y : Con} {s₁ s₂ : Sub X Y} (e : s₁ ≈s s₂) (t₁ t₂ : Sub X Y) → t₁ ≡ˢ s₁ → t₂ ≡ˢ s₂
       → (P : ⟦ X ⟧C) → ⟦ t₁ ⟧S P ≡ᶠ ⟦ t₂ ⟧S P
  hapS e t₁ t₂ reflˢ reflˢ P = apᶠ (λ k → k P) ⟦ e ⟧≈s

  -- Projections of a substitution's value, through any point it equals.
  fst2K : {X Δ : Con} {A : Ty Δ} {B : Ty (Δ ▷ A)} (s₁ : Sub X (Δ ▷ A ▷ B)) (t : Sub X Δ)
        → t ≡ˢ wk ∘ (wk ∘ s₁) → (P : ⟦ X ⟧C) (Q : ⟦ Δ ▷ A ▷ B ⟧C) → ⟦ s₁ ⟧S P ≡ᶠ Q
        → ⟦ t ⟧S P ≡ᶠ fst (fst Q)
  fst2K s₁ .(wk ∘ (wk ∘ s₁)) reflˢ P .(⟦ s₁ ⟧S P) reflᶠ = reflᶠ

  fst4K : {X Δ : Con} {A : Ty (Δ ▷o)} {B : Ty (Δ ▷o ▷ A)} {C : Ty (Δ ▷o ▷ A ▷ B)} (s₁ : Sub X (Δ ▷o ▷ A ▷ B ▷ C))
          (t : Sub X Δ) → t ≡ˢ (wko ∘ wk) ∘ (wk ∘ (wk ∘ s₁)) → (P : ⟦ X ⟧C) (Q : ⟦ Δ ▷o ▷ A ▷ B ▷ C ⟧C)
        → ⟦ s₁ ⟧S P ≡ᶠ Q → ⟦ t ⟧S P ≡ᶠ fst (fst (fst (fst Q)))
  fst4K s₁ .((wko ∘ wk) ∘ (wk ∘ (wk ∘ s₁))) reflˢ P .(⟦ s₁ ⟧S P) reflᶠ = reflᶠ

  ------------------------------------------------------------------------
  -- One layer of ζ: a world and a translated letter's lift, read off the
  -- translated point Sf.  Where that point is q, with the letter's
  -- source composite and target world both w and the lift refl, the
  -- layer is the centre of its based path space.  Generic in Sf, so that
  -- nothing below unfolds an interpreted pulled-back telescope.

  module Layer {Γ' Z Ψ : Con} {a b : Obj Γ'} (Sf : Sub Z (𝒞C (Γ' ▷ hom a b)))
               {A : Ty Ψ} {a' : Tm Ψ A} (ψc : Sub Z (Ψ ▷ A))
               (eT : hom (𝒞y Γ' [ wk ∘ (wk ∘ Sf) ]o) (b [ 𝒞p Γ' ]o [ wk ∘ (wk ∘ Sf) ]o) ≈ A [ wk ∘ ψc ]T)
               (pS : coe (tr≈ ([]≈ hom[]) hom[]) (coe [∘] (vz [ wk ∘ Sf ]t)) · coe hom[] (𝒞w a [ wk ∘ (wk ∘ Sf) ]t)
                     ≅ a' [ wk ∘ ψc ]t)
               (pT : coe hom[] (𝒞w b [ wk ∘ (wk ∘ Sf) ]t) ≅ vz [ ψc ]t)
               (c₂ : Tm Z (IdV A a' [ ψc ]T))
               (ec₂ : c₂ ≡ˢ coe (singC (wk ∘ (wk ∘ Sf)) (coe [∘] (vz [ wk ∘ Sf ]t)) ψc eT pS pT) (liftOf Sf)) where

    src₀ : Tm (𝒞C (Γ' ▷ hom a b)) (hom (𝒞y Γ' [ wk ∘ wk ]o) (b [ 𝒞p Γ' ]o [ wk ∘ wk ]o))
    src₀ = coe (tr≈ ([]≈ hom[]) hom[]) (coe [∘] (vz [ wk ]t)) · coe hom[] (𝒞w a [ wk ∘ wk ]t)

    tgt₀ : Tm (𝒞C (Γ' ▷ hom a b)) (hom (𝒞y Γ' [ wk ∘ wk ]o) (b [ 𝒞p Γ' ]o [ wk ∘ wk ]o))
    tgt₀ = coe hom[] (𝒞w b [ wk ∘ wk ]t)

    srcE : coe (tr≈ ([]≈ hom[]) hom[]) (coe [∘] (vz [ wk ∘ Sf ]t)) · coe hom[] (𝒞w a [ wk ∘ (wk ∘ Sf) ]t)
           ≅ src₀ [ Sf ]t
    srcE = ≅sym (≅·[] ≅∙ ≅· (≅coe ≅∙ ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅sym (≅coe ≅∙ ≅coe))
                           (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ∘∘ ≅∙ ≅sym ≅coe))

    tgtE : coe hom[] (𝒞w b [ wk ∘ (wk ∘ Sf) ]t) ≅ tgt₀ [ Sf ]t
    tgtE = ≅coe ≅∙ ≅[≈s] (sym≈s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅[] ≅coe)

    pair : Sub Z (Ψ ▷ A ▷ IdV A a')
    pair = ψc , c₂

    module At (P : ⟦ Z ⟧C) {x' : ⟦ Ψ ⟧C} (ex : fst (evS ψc P) ≡ᶠ x')
              (q : ⟦ 𝒞C (Γ' ▷ hom a b) ⟧C) (eq : ⟦ Sf ⟧S P ≡ᶠ q) {W : Set} {w : W}
              (hS : ⟦ src₀ ⟧t q ≅ᶠ w) (hT : ⟦ tgt₀ ⟧t q ≅ᶠ w) (hl : snd q ≅ᶠ refl {x = w}) where

      ec : snd (⟦ ψc ⟧S P) ≅ᶠ w
      ec = ≅ᶠ-tr (int≅ (≅sym pT) P) (≅ᶠ-tr (int≅ tgtE P) (≅ᶠ-tr (apd≅ ⟦ tgt₀ ⟧t eq) hT))

      ea : ⟦ a' ⟧t (fst (⟦ ψc ⟧S P)) ≅ᶠ w
      ea = ≅ᶠ-tr (int≅ (≅sym pS) P) (≅ᶠ-tr (int≅ srcE P) (≅ᶠ-tr (apd≅ ⟦ src₀ ⟧t eq) hS))

      ep : ⟦ c₂ ⟧t P ≅ᶠ refl {x = w}
      ep = ≅ᶠ-tr (coeK c₂ ec₂ P) (≅ᶠ-tr (liftOf≅ Sf P) (≅ᶠ-tr (snd≅ eq) hl))

      result : evS pair P ≡ᶠ ⟦ reflV a' ⟧S x'
      result = trᶠ (evSβ pair P) (sing ⟦ a' ⟧t (trᶠ (apᶠ fst (symᶠ (evSβ ψc P))) ex) ec ea ep)

  -- The translated word with refl lifts.
  δR : {Γ : Con} (pt₀ : ⟦ 𝒞C Γ ⟧C) (a b c x : Ob) (g : H b c) (f : H a b) (h : H x a) (x̂ : H (⟦ 𝒞y Γ ⟧o pt₀) x)
     → ⟦ 𝒞C (Γ ▷W suc zero) ⟧C
  δR pt₀ a b c x g f h x̂ =
    (((((((((((((pt₀ , a) , h ⊙ x̂) , b) , f ⊙ (h ⊙ x̂)) , c) , g ⊙ (f ⊙ (h ⊙ x̂))) , g) , refl) , f) , refl) , x) , x̂) , h) , refl

  module ZS {Γ : Con} (B : Ty (Γ ▷W suc zero)) (b : PB Γ) (f : Tm (Y b) (ΠW (suc zero) B [ 𝒞p Γ ]T [ ρ b ]T)) where

    open JCell (suc zero) B b f using (Ψ₀ ; τ₀ ; w₀ ; ψ₀ ; C1 ; C2 ; ζ ; D ; body)
    open JExt (y' b) using (module Step ; module Base ; sec ; JE ; JEβ)

    module Zs = ZStep b zero Ψ₀ τ₀ w₀ ψ₀ id C1 C2
    module Zb = ZBase b (Step.Ψ' zero Ψ₀ τ₀ w₀) (Step.τ' zero Ψ₀ τ₀ w₀) (Step.w' zero Ψ₀ τ₀ w₀) Zs.ψ' Zs.χ' Zs.C1' Zs.C2'

    -- The chain's types and centres, spelled once.
    Ψ' : Con
    Ψ' = Step.Ψ' zero Ψ₀ τ₀ w₀
    Aₛ : Ty Ψ₀
    Aₛ = Step.A zero Ψ₀ τ₀ w₀
    aₛ : Tm Ψ₀ Aₛ
    aₛ = Step.a zero Ψ₀ τ₀ w₀
    B₁ : Ty Ψ'
    B₁ = Base.B₁ Ψ' (Step.τ' zero Ψ₀ τ₀ w₀) (Step.w' zero Ψ₀ τ₀ w₀)
    a₁ : Tm Ψ' B₁
    a₁ = Base.a₁ Ψ' (Step.τ' zero Ψ₀ τ₀ w₀) (Step.w' zero Ψ₀ τ₀ w₀)
    Ψ₁ : Con
    Ψ₁ = Ψ' ▷ B₁ ▷ IdV B₁ a₁
    C₁ : Ty Ψ₁
    C₁ = Base.C₁ Ψ' (Step.τ' zero Ψ₀ τ₀ w₀) (Step.w' zero Ψ₀ τ₀ w₀)
    a₂ : Tm Ψ₁ C₁
    a₂ = Base.a₂ Ψ' (Step.τ' zero Ψ₀ τ₀ w₀) (Step.w' zero Ψ₀ τ₀ w₀)

    module LS = Layer {Γ' = Γ ▷W zero ▷o} {Ψ = Ψ₀} {a = oz} {b = oso (fstW zero)} Zs.Sf {A = Aₛ} {a' = aₛ}
                      Zs.ψc Zs.eT Zs.pS Zs.pT Zs.c₂ reflˢ
    module LF = Layer {Γ' = Γ ▷o ▷o ▷o ▷ hom (oso oz) oz} {Ψ = Ψ₀ ▷ Aₛ ▷ IdV Aₛ aₛ} {a = os (oso (oso oz))} {b = os (oso oz)} Zb.Sf
                      {A = B₁} {a' = a₁} Zb.ψb Zb.eTf Zb.pSf Zb.pTf Zb.f̂c reflˢ
    module LG = Layer {Γ' = Γ ▷o ▷o ▷o} {Ψ = Ψ₀ ▷ Aₛ ▷ IdV Aₛ aₛ ▷ B₁ ▷ IdV B₁ a₁} {a = oso oz} {b = oz} Zb.Sff {A = C₁} {a' = a₂}
                      Zb.ψg Zb.eTg Zb.pSg Zb.pTg Zb.ĝc reflˢ

    module At (P : ⟦ Y (PBW (suc zero) b) ⟧C) (pt₀ : ⟦ 𝒞C Γ ⟧C) (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a)
              (x̂ : H (⟦ 𝒞y Γ ⟧o pt₀) x) (e : img H m (PBW (suc zero) b) P ≡ᶠ δR pt₀ a b' c x g f' h x̂) where

      eqS : ⟦ Zs.Sf ⟧S P ≡ᶠ δR pt₀ a b' c x g f' h x̂
      eqS = trᶠ (subK Zs.Sf (ρ (PBW (suc zero) b) ∘ id) reflˢ P)
                (trᶠ (idR (ρ (PBW (suc zero) b)) P) (trᶠ (symᶠ (imgβ H m (PBW (suc zero) b) P)) e))

      -- (Layer results are left to inference: against a stated type, Agda
      -- would compare the target before the point P is known, and unfold
      -- the coerced lifts.)
      rS : _
      rS = LS.At.result P {x' = evS ψ₀ P} (fstE Zs.ψc ψ₀ Zs.c₁ reflˢ P) (δR pt₀ a b' c x g f' h x̂) eqS {w = h ⊙ x̂}
             (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ)

      -- The translated point, through the opaque image.
      eqI : ⟦ Zs.Sf ⟧S P ≡ᶠ img H m (PBW (suc zero) b) P
      eqI = trᶠ (subK Zs.Sf (ρ (PBW (suc zero) b) ∘ id) reflˢ P)
                (trᶠ (idR (ρ (PBW (suc zero) b)) P) (symᶠ (imgβ H m (PBW (suc zero) b) P)))

      pr4 : ⟦ 𝒞C (Γ ▷W suc zero) ⟧C → ⟦ 𝒞C (Γ ▷W zero) ⟧C
      pr4 Q = fst (fst (fst (fst Q)))

      -- The shorter word's translated point, and its first letter's.
      S0 S4 : Sub (Y (PBW (suc zero) b)) (𝒞C (Γ ▷W zero))
      S0 = ρ (PBW zero b) ∘ Zs.χ'
      S4 = (wko ∘ wk) ∘ (wk ∘ (wk ∘ Zs.Sf))

      qF1 : ⟦ Zb.Sf ⟧S P ≡ᶠ ⟦ S0 ⟧S P
      qF1 = subK Zb.Sf S0 reflˢ P

      qF2 : ⟦ S4 ⟧S P ≡ᶠ ⟦ S0 ⟧S P
      qF2 = hapS Zs.Q2 S4 S0 reflˢ reflˢ P

      qF3 : ⟦ S4 ⟧S P ≡ᶠ pr4 (img H m (PBW (suc zero) b) P)
      qF3 = fst4K Zs.Sf S4 reflˢ P (img H m (PBW (suc zero) b) P) eqI

      qF4 : pr4 (img H m (PBW (suc zero) b) P) ≡ᶠ pr4 (δR pt₀ a b' c x g f' h x̂)
      qF4 = apᶠ pr4 e

      eqF : ⟦ Zb.Sf ⟧S P ≡ᶠ pr4 (δR pt₀ a b' c x g f' h x̂)
      eqF = trᶠ qF1 (trᶠ (symᶠ qF2) (trᶠ qF3 qF4))

      eqG : ⟦ Zb.Sff ⟧S P ≡ᶠ fst (fst (pr4 (δR pt₀ a b' c x g f' h x̂)))
      eqG = fst2K Zb.Sf Zb.Sff reflˢ P (pr4 (δR pt₀ a b' c x g f' h x̂)) eqF

      rF : _
      rF = LF.At.result P (trᶠ (fstE Zb.ψb LS.pair Zb.b̂c reflˢ P) rS)
             (pr4 (δR pt₀ a b' c x g f' h x̂)) eqF {w = f' ⊙ (h ⊙ x̂)}
             (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ)

      rG : _
      rG = LG.At.result P (trᶠ (fstE Zb.ψg LF.pair Zb.ĉc reflˢ P) rF)
             (fst (fst (pr4 (δR pt₀ a b' c x g f' h x̂)))) eqG {w = g ⊙ (f' ⊙ (h ⊙ x̂))}
             (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ) (≡→≅ᶠ reflᶠ)

      zζ : _
      zζ = subE ζ LG.pair reflˢ P

      zsec : _
      zsec = subK (sec (suc zero) Ψ₀ τ₀ w₀) ((reflV a₂ ∘ reflV a₁) ∘ reflV aₛ) reflˢ (evS ψ₀ P)

      -- ζ at the refl point is the section at the base.
      ζsec : evS ζ P ≡ᶠ ⟦ sec (suc zero) Ψ₀ τ₀ w₀ ⟧S (evS ψ₀ P)
      ζsec = trᶠ zζ (trᶠ rG (symᶠ zsec))

      ------------------------------------------------------------------
      -- The J-extension at ζ is its base case at ψ₀.

      module _ (d : Tm Ψ₀ (D [ sec (suc zero) Ψ₀ τ₀ w₀ ]T)) where

        βd : _
        βd = βgen (body d) (JE (suc zero) Ψ₀ τ₀ w₀ D d) ζ reflˢ (sec (suc zero) Ψ₀ τ₀ w₀) d
                  (JEβ (suc zero) Ψ₀ τ₀ w₀ D d) P (evS ψ₀ P) ζsec

        -- The same, with the body's value boxed
        -- (Evaluation.CellExtension.evT), for the junction with part (i).
        βdT : _
        βdT = ≅ᶠ-tr (evT≅ H m (body d) P) βd
