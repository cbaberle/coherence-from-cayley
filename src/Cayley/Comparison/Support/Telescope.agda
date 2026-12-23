{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The translated word, pulled back along a substitution, commutes with a
-- change of base, and so does λ-abstraction over it.
--
-- A morphism of pullback data b₁ → b₀ is σ' : Y b₁ → Y b₀ with
-- R : ρ b₀ ∘ σ' ≈s ρ b₁ (the source side follows from the data's nσ).
-- Then, layer by layer as PBW,
--
--   σPW      the lift of σ' to the telescopes, each binder σ ↑ ∘ cc d
--            (σ ↑o at objects), as λ-substitution produces it;
--   RPW      ρ (PBW m b₀) ∘ σPW ≈s ρ (PBW m b₁);
--   ωN       ω m b₀ ∘ σPW ≈s liftW m σ' ∘ ω m b₁ (the originals);
--   lamPBN   (lamPB m b₀ t) [ σ' ] ≅ lamPB m b₁ (t [ σPW ]),
--
-- with lam≅ (λ over a converted domain), lamo≅, and lamPB≅.
------------------------------------------------------------------------

module Cayley.Comparison.Support.Telescope where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ ; oConv ; ≅substh ; ≈sV)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (lwk)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.TelescopeToChain using (ω ; fω ; ωo ; ωl ; module Orig ; module OrigStep)
open import Cayley.Correctness.Translation.Application using (↑o∘↑o ; ↑oC)
open import Cayley.Correctness.Translation.ApplicationNaturality using (module LN)
open import Cayley.Correctness.Translation.Composition using (∘,≅ ; ∘,o)
open import Cayley.Comparison.Support.SingletonChain using (letL)

------------------------------------------------------------------------
-- Generic lemmas.

lwk' : {Γ Δ : Con} {A : Ty Γ} {L : Sub Δ Γ} {A' : Ty Δ} {e : A' ≈ A [ L ]T}
     → wk ∘ (L ↑ ∘ cc e) ≈s L ∘ wk
lwk' = ∘C refl≈s (sym≈s ∘id) ∙s lwk ∙s ∘C refl≈s ∘id

-- A lift after a converted lift.
upN : {Γ Δ Θ : Con} {A : Ty Γ} {L₀ : Sub Δ Γ} {X : Sub Θ Δ} {L₁ : Sub Θ Γ}
      {d : A [ L₁ ]T ≈ A [ L₀ ]T [ X ]T} → L₀ ∘ X ≈s L₁ → _↑ {A = A} L₀ ∘ (X ↑ ∘ cc d) ≈s L₁ ↑
upN e = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s lwk' ∙s sym≈s ∘∘ ∙s ∘C e refl≈s ∙s sym≈s wk∘↑)
            (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ letL ≅∙ ≅sym ≅vz↑)

-- λ over a converted domain.
lam≅ : {Γ : Con} {A A' : Ty Γ} {B : Ty (Γ ▷ A)} {B' : Ty (Γ ▷ A')} (d : A' ≈ A)
       {t : Tm (Γ ▷ A) B} {t' : Tm (Γ ▷ A') B'} → t [ cc d ]t ≅ t' → lam t ≅ lam t'
lam≅ {B = B} {B'} d {t} {t'} p =
  ΠC (sym≈ d) E ,≅ tr≈t (sym≈t lam-unlam)
                         (lamC (≅→≈t (≈t→≅ (unlam-ΠC (sym≈ d) E e') ≅∙ ≅coe ≅∙ ≅[] (≈t→≅ unlam-lam)
                                       ≅∙ ≅[≈s] cc≈ ≅∙ p)))
  where
    E : B ≈ B' [ cc (sym≈ d) ]T
    E = tr≈ (sym≈ [id]) (tr≈ ([≈s] (sym≈s cc-inv)) (tr≈ (sym≈ [∘]) ([]≈ (tyeq p))))
    e' : B [ cc (sym≈ (sym≈ d)) ]T ≈ B'
    e' = tr≈ ([≈s] cc≈) (tyeq p)

lam≅' : {Γ : Con} {A : Ty Γ} {B B' : Ty (Γ ▷ A)} {t : Tm (Γ ▷ A) B} {t' : Tm (Γ ▷ A) B'}
      → t ≅ t' → lam t ≅ lam t'
lam≅' p = lam≅ refl≈ (≅[≈s] cc-id ≅∙ ≅[id] ≅∙ p)

lamo≅ : {Γ : Con} {B B' : Ty (Γ ▷o)} {t : Tm (Γ ▷o) B} {t' : Tm (Γ ▷o) B'} → t ≅ t' → lamo t ≅ lamo t'
lamo≅ p = ΠoC (tyeq p) ,≅ tr≈t (sym≈t lamo-unlamo)
                                (lamoC (tr≈t (unlamo-ΠoC (tyeq p)) (tr≈t (coeC unlamo-lamo) (tmeq p))))

-- Substitution under one binder.
lamoN : {Γ Δ : Con} {B : Ty (Γ ▷o)} {u : Tm (Γ ▷o) B} {X : Sub Δ Γ} → (lamo u) [ X ]t ≅ lamo (u [ X ↑o ]t)
lamoN = ≈t→≅ lamo[] ≅∙ ≅coe

lamN : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {u : Tm (Γ ▷ A) B} {X : Sub Δ Γ} {A' : Ty Δ}
       (d : A' ≈ A [ X ]T) → (lam u) [ X ]t ≅ lam (u [ X ↑ ∘ cc d ]t)
lamN d = ≈t→≅ lam[] ≅∙ ≅coe ≅∙ lam≅ d ≅[∘]

------------------------------------------------------------------------
-- Layers.

module _ {Γ : Con} where

  -- An object layer.
  module LO (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁) where

    dO : hom (oso (y' b₁)) oz ≈ hom (oso (y' b₀)) oz [ σ' ↑o ]T
    dO = tr≈ (homˢ (apˢ oso (symˢ (oConv R (𝒞y Γ)))) reflˢ) (sym≈ hom[])

    σP : Sub (Y (PBo b₁)) (Y (PBo b₀))
    σP = (σ' ↑o) ↑ ∘ cc dO

    RP : ρ (PBo b₀) ∘ σP ≈s ρ (PBo b₁)
    RP = ∘,≅ (∘,o eP reflˢ) (≅[] (≅coe ≅∙ ≅substh _ _ ≅∙ ≅coe) ≅∙ letL ≅∙ ≅sym (≅coe ≅∙ ≅substh _ _ ≅∙ ≅coe))
      where
        eP : ((ρ b₀ ∘ wko) ∘ wk) ∘ σP ≈s (ρ b₁ ∘ wko) ∘ wk
        eP = ∘∘ ∙s ∘C refl≈s lwk' ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘) ∙s sym≈s ∘∘
             ∙s ∘C R refl≈s ∙s sym≈s ∘∘

    -- The originals of the layer.
    ωoL : {Y₀' Y₁' : Con} (ω₀ : Sub (Y b₀) Y₀') (ω₁ : Sub (Y b₁) Y₁') (L : Sub Y₁' Y₀')
        → ω₀ ∘ σ' ≈s L ∘ ω₁ → ωo b₀ ω₀ ∘ σP ≈s (L ↑o) ∘ ωo b₁ ω₁
    ωoL ω₀ ω₁ L e =
      ∘∘ ∙s ∘C refl≈s lwk' ∙s sym≈s ∘∘ ∙s ∘C (↑o∘↑o ∙s ↑oC e ∙s sym≈s ↑o∘↑o) refl≈s ∙s ∘∘

  -- A letter layer.
  module LL (A : Ty Γ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁) where

    NS : (σ b₀ ∘ p' b₀) ∘ σ' ≈s σ b₁ ∘ p' b₁
    NS = ∘C (sym≈s (nσ b₀)) refl≈s ∙s ∘∘ ∙s ∘C refl≈s R ∙s nσ b₁

    dA : A [ σ b₁ ]T [ p' b₁ ]T ≈ A [ σ b₀ ]T [ p' b₀ ]T [ σ' ]T
    dA = tr≈ [∘] (tr≈ ([≈s] (sym≈s NS)) (tr≈ (sym≈ [∘]) ([]≈ (sym≈ [∘]))))

    module N = LN (ρ b₀) (Nb b₀ A) σ' dA (ρ b₁) (Nb b₁ A) R

    dL : 𝒞T A [ ρ b₁ ↑ ∘ cc (Nb b₁ A) ]T ≈ 𝒞T A [ ρ b₀ ↑ ∘ cc (Nb b₀ A) ]T [ σ' ↑ ∘ cc dA ]T
    dL = sym≈ (tr≈ [∘] ([≈s] N.nxt))

    σP : Sub (Y (PBl A b₁)) (Y (PBl A b₀))
    σP = (σ' ↑ ∘ cc dA) ↑ ∘ cc dL

    RP : ρ (PBl A b₀) ∘ σP ≈s ρ (PBl A b₁)
    RP = upN N.nxt

    ωlL : {Y₀' Y₁' : Con} {A₀ : Ty Y₀'} {A₁ : Ty Y₁'} (ω₀ : Sub (Y b₀) Y₀') (ω₁ : Sub (Y b₁) Y₁') (L : Sub Y₁' Y₀')
          (e₀ : A [ σ b₀ ]T [ p' b₀ ]T ≈ A₀ [ ω₀ ]T) (e₁ : A [ σ b₁ ]T [ p' b₁ ]T ≈ A₁ [ ω₁ ]T) (eL : A₁ ≈ A₀ [ L ]T)
        → ω₀ ∘ σ' ≈s L ∘ ω₁ → ωl A b₀ ω₀ e₀ ∘ σP ≈s (L ↑ ∘ cc eL) ∘ ωl A b₁ ω₁ e₁
    ωlL {A₀ = A₀} ω₀ ω₁ L e₀ e₁ eL e =
      ∘∘ ∙s ∘C refl≈s lwk' ∙s sym≈s ∘∘
      ∙s ∘C (M₀.nxt ∙s ∘C refl≈s cc≈ ∙s sym≈s M₁.nxt) refl≈s ∙s ∘∘
      where
        e'' : A [ σ b₁ ]T [ p' b₁ ]T ≈ A₀ [ L ∘ ω₁ ]T
        e'' = tr≈ e₁ (tr≈ ([]≈ eL) [∘])
        module M₀ = LN ω₀ e₀ σ' dA (L ∘ ω₁) e'' e
        module M₁ = LN L eL ω₁ e₁ (L ∘ ω₁) e'' refl≈s

  -- One object layer and one letter layer of the λ-closure.
  layO : (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
         {X : Ty (Y (PBo b₀))} (u : Tm (Y (PBo b₀)) X)
       → (lamo (lam u)) [ σ' ]t ≅ lamo (lam (u [ LO.σP b₀ b₁ σ' R ]t))
  layO b₀ b₁ σ' R u = lamoN ≅∙ lamo≅ (lamN (LO.dO b₀ b₁ σ' R))

  layL : (A : Ty Γ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
         {X : Ty (Y (PBl A b₀))} (u : Tm (Y (PBl A b₀)) X)
       → (lam (lam u)) [ σ' ]t ≅ lam (lam (u [ LL.σP A b₀ b₁ σ' R ]t))
  layL A b₀ b₁ σ' R u = lamN (LL.dA A b₀ b₁ σ' R) ≅∙ lam≅' (lamN (LL.dL A b₀ b₁ σ' R))

------------------------------------------------------------------------
-- Along a word.

module _ {Γ : Con} where

  fA : Ty ((Γ ▷o ▷o) ▷o ▷ hom (oso oz) oz)
  fA = hom (os (oso (oso oz))) (os (oso oz))

  sA : (m : ℕᵉ) → Ty (Γ ▷W m ▷o)
  sA m = hom oz (oso (fstW m))

  -- The base layers, named once.
  module PW0 (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁) where
      s₁ = LO.σP b₀ b₁ σ' R
      r₁ = LO.RP b₀ b₁ σ' R
      s₂ = LO.σP (PBo b₀) (PBo b₁) s₁ r₁
      r₂ = LO.RP (PBo b₀) (PBo b₁) s₁ r₁
      s₃ = LO.σP (PBo (PBo b₀)) (PBo (PBo b₁)) s₂ r₂
      r₃ = LO.RP (PBo (PBo b₀)) (PBo (PBo b₁)) s₂ r₂
      s₄ = LL.σP (hom (oso oz) oz) (PBo (PBo (PBo b₀))) (PBo (PBo (PBo b₁))) s₃ r₃
      r₄ = LL.RP (hom (oso oz) oz) (PBo (PBo (PBo b₀))) (PBo (PBo (PBo b₁))) s₃ r₃
      s₅ = LL.σP fA (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₀)))) (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₁)))) s₄ r₄
      r₅ = LL.RP fA (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₀)))) (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₁)))) s₄ r₄

  σPW : (m : ℕᵉ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁) → Sub (Y (PBW m b₁)) (Y (PBW m b₀))
  RPW : (m : ℕᵉ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
      → ρ (PBW m b₀) ∘ σPW m b₀ b₁ σ' R ≈s ρ (PBW m b₁)
  sOW : (m : ℕᵉ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
      → Sub (Y (PBo (PBW m b₁))) (Y (PBo (PBW m b₀)))
  rOW : (m : ℕᵉ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
      → ρ (PBo (PBW m b₀)) ∘ sOW m b₀ b₁ σ' R ≈s ρ (PBo (PBW m b₁))

  σPW zero b₀ b₁ σ' R = PW0.s₅ b₀ b₁ σ' R
  σPW (suc m) b₀ b₁ σ' R = LL.σP (sA m) (PBo (PBW m b₀)) (PBo (PBW m b₁)) (sOW m b₀ b₁ σ' R) (rOW m b₀ b₁ σ' R)

  RPW zero b₀ b₁ σ' R = PW0.r₅ b₀ b₁ σ' R
  RPW (suc m) b₀ b₁ σ' R = LL.RP (sA m) (PBo (PBW m b₀)) (PBo (PBW m b₁)) (sOW m b₀ b₁ σ' R) (rOW m b₀ b₁ σ' R)

  -- The object layer of a step, named once.
  sOW m b₀ b₁ σ' R = LO.σP (PBW m b₀) (PBW m b₁) (σPW m b₀ b₁ σ' R) (RPW m b₀ b₁ σ' R)
  rOW m b₀ b₁ σ' R = LO.RP (PBW m b₀) (PBW m b₁) (σPW m b₀ b₁ σ' R) (RPW m b₀ b₁ σ' R)

  -- The originals.
  ωN : (m : ℕᵉ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
     → ω m b₀ ∘ σPW m b₀ b₁ σ' R ≈s liftW m σ' ∘ ω m b₁
  ωN zero b₀ b₁ σ' R =
    LL.ωlL fA (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₀)))) (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₁)))) s₄ r₄
           (Orig.ω₄ b₀) (Orig.ω₄ b₁) ((σ' ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (Orig.ef b₀) (Orig.ef b₁) (sym≈ hom[])
           (LL.ωlL (hom (oso oz) oz) (PBo (PBo (PBo b₀))) (PBo (PBo (PBo b₁))) s₃ r₃
                   (Orig.ω₃ b₀) (Orig.ω₃ b₁) (σ' ↑o ↑o ↑o) (Orig.eg b₀) (Orig.eg b₁) (sym≈ hom[])
                   (LO.ωoL (PBo (PBo b₀)) (PBo (PBo b₁)) s₂ r₂ _ _ (σ' ↑o ↑o)
                           (LO.ωoL (PBo b₀) (PBo b₁) s₁ r₁ _ _ (σ' ↑o)
                                   (LO.ωoL b₀ b₁ σ' R id id σ' (id∘ ∙s sym≈s ∘id)))))
    where open PW0 b₀ b₁ σ' R
  ωN (suc m) b₀ b₁ σ' R =
    LL.ωlL (sA m) (PBo (PBW m b₀)) (PBo (PBW m b₁)) (sOW m b₀ b₁ σ' R) (rOW m b₀ b₁ σ' R)
           (ωo (PBW m b₀) (ω m b₀)) (ωo (PBW m b₁) (ω m b₁)) (liftW m σ' ↑o)
           (OrigStep.eh b₀ m (ω m b₀) (fω m b₀)) (OrigStep.eh b₁ m (ω m b₁) (fω m b₁)) (eW m σ')
           (LO.ωoL (PBW m b₀) (PBW m b₁) (σPW m b₀ b₁ σ' R) (RPW m b₀ b₁ σ' R) (ω m b₀) (ω m b₁) (liftW m σ')
                   (ωN m b₀ b₁ σ' R))

  -- λ-closure along the telescope.
  lamPB≅ : (m : ℕᵉ) (b : PB Γ) {X X' : Ty (Y (PBW m b))} {t : Tm (Y (PBW m b)) X} {t' : Tm (Y (PBW m b)) X'}
         → t ≅ t' → lamPB m b t ≅ lamPB m b t'
  lamPB≅ zero b p =
    lamo≅ (lam≅' (lamo≅ (lam≅' (lamo≅ (lam≅' (lam≅' (lam≅' (lam≅' (lam≅' p)))))))))
  lamPB≅ (suc m) b p = lamPB≅ m b (lamo≅ (lam≅' (lam≅' (lam≅' p))))

  lamPBN : (m : ℕᵉ) (b₀ b₁ : PB Γ) (σ' : Sub (Y b₁) (Y b₀)) (R : ρ b₀ ∘ σ' ≈s ρ b₁)
           {X : Ty (Y (PBW m b₀))} (t : Tm (Y (PBW m b₀)) X)
         → (lamPB m b₀ t) [ σ' ]t ≅ lamPB m b₁ (t [ σPW m b₀ b₁ σ' R ]t)
  lamPBN zero b₀ b₁ σ' R t =
    layO b₀ b₁ σ' R (lamo (lam (lamo (lam (lam (lam (lam (lam t))))))))
    ≅∙ lamo≅ (lam≅' (layO (PBo b₀) (PBo b₁) s₁ r₁ (lamo (lam (lam (lam (lam (lam t))))))
    ≅∙ lamo≅ (lam≅' (layO (PBo (PBo b₀)) (PBo (PBo b₁)) s₂ r₂ (lam (lam (lam (lam t))))
    ≅∙ lamo≅ (lam≅' (layL (hom (oso oz) oz) (PBo (PBo (PBo b₀))) (PBo (PBo (PBo b₁))) s₃ r₃ (lam (lam t))
    ≅∙ lam≅' (lam≅' (layL fA (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₀)))) (PBl (hom (oso oz) oz) (PBo (PBo (PBo b₁))))
                          s₄ r₄ t))))))))
    where open PW0 b₀ b₁ σ' R
  lamPBN (suc m) b₀ b₁ σ' R t =
    lamPBN m b₀ b₁ σ' R (lamo (lam (lam (lam t))))
    ≅∙ lamPB≅ m b₁ (layO (PBW m b₀) (PBW m b₁) (σPW m b₀ b₁ σ' R) (RPW m b₀ b₁ σ' R) (lam (lam t))
                    ≅∙ lamo≅ (lam≅' (layL (sA m) (PBo (PBW m b₀)) (PBo (PBW m b₁)) (sOW m b₀ b₁ σ' R) (rOW m b₀ b₁ σ' R) t)))
