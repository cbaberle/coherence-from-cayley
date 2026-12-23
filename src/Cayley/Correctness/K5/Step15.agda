{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The J-extension of a cell at a word of length one, with reflexive lifts,
-- is its base case.
--
-- JCell.ĉ applied to the translated word with refl lifts (cast along eWc of
-- Evaluation.CellExtension) is heterogeneously equal to the base case d at
-- ψ₀ of the telescope's corresponding point P₇:
--
--   total : castv eWc (⟦ ĉ d ⟧t P₀) a (h ⊙ x̂) … h refl
--           ≅ᶠ ⟦ d ⟧t (evS ψ₀ P₇).
--
-- The layers of Evaluation.CellExtension, through λ over the telescope
-- (Lam), meet the β-law of K5.Step14 (βdT) at the body's boxed value; the
-- telescope point's image is the translated word by the chain's last layer
-- (imgP7).  The telescope function is passed opaque (evt), so that no
-- comparison reduces the body.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step15 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.Evaluation.CellExtension
open import Cayley.Correctness.K5.Step14

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Interp H m
  open Ev H m

  -- A coercion's value is its source's, boxed opaque (evt).
  coeKt : {X : Con} {A B : Ty X} (u : Tm X B) {e : A ≈ B} {t : Tm X A} → u ≡ˢ coe e t
        → (P : ⟦ X ⟧C) → ⟦ u ⟧t P ≅ᶠ evt H m t P
  coeKt .(coe e t) {e} {t} reflˢ P =
    ≅ᶠ-tr (coe≅ᶠ (hap ⟦ e ⟧≈ P) (⟦ t ⟧t P)) (≅ᶠ-sym (≡→≅ᶠ (evtβ H m t P)))

  -- A telescope point along a syntactic equation of its datum: the two
  -- interpreted telescopes are not compared (a comparison that does not
  -- finish in minutes even at a generic cell), only the two data, as
  -- syntax.
  castY : {Γ' : Con} (b₁ b₂ : PB Γ') → b₁ ≡ˢ b₂ → ⟦ Y b₁ ⟧C → ⟦ Y b₂ ⟧C
  castY b₁ .b₁ reflˢ P = P

  imgC : {Γ' : Con} (b₁ b₂ : PB Γ') (e : b₁ ≡ˢ b₂) (P : ⟦ Y b₁ ⟧C) → img H m b₂ (castY b₁ b₂ e P) ≡ᶠ img H m b₁ P
  imgC b₁ .b₁ reflˢ P = reflᶠ

  -- The world of a point read through a coerced variable, by a syntactic
  -- convertibility (as JCell.C2): generic in the terms, so that the
  -- instance meets no second spelling of them.
  worldK : {Ψ' Γ' : Con} {A₀ : Ty Ψ'} {A : Ty (𝒞C Γ')} (b' : PB Γ') (ψ : Sub (Y b') Ψ') (w : Tm Ψ' A₀) (t : Tm (𝒞C Γ') A)
         → (w [ ψ ]t) ≅ (t [ ρ b' ]t [ id ]t)
         → (P : ⟦ Y b' ⟧C) (q : ⟦ 𝒞C Γ' ⟧C) → ⟦ ρ b' ⟧S P ≡ᶠ q
         → ⟦ w ⟧t (evS H m ψ P) ≅ᶠ ⟦ t ⟧t q
  worldK b' ψ w t C P q e =
    ≅ᶠ-tr (apd≅ ⟦ w ⟧t (evSβ H m ψ P)) (≅ᶠ-tr (int≅ H m C P) (apd≅ ⟦ t ⟧t e))

  -- A pair from its components.
  pairE : {X : Set} {F : X → Set} (u : Σ X F) {x : X} {y : F x} → fst u ≡ᶠ x → snd u ≅ᶠ y → u ≡ᶠ (x , y)
  pairE (u₁ , u₂) reflᶠ e = apᶠ (u₁ ,_) (≅→≡ᶠ e)

  -- The components of a point of Ψ₀, by name.
  module Q {Γ : Con} (B : Ty (Γ ▷W suc zero)) (b : PB Γ) (f : Tm (Y b) (ΠW (suc zero) B [ 𝒞p Γ ]T [ ρ b ]T)) where
    q₀ : ⟦ JCell.Ψ₀ (suc zero) B b f ⟧C → ⟦ Y b ⟧C
    q₀ q = fst (fst (fst (fst (fst (fst (fst (fst q)))))))
    qa qb qc qx : ⟦ JCell.Ψ₀ (suc zero) B b f ⟧C → Ob
    qa q = snd (fst (fst (fst (fst (fst (fst (fst q)))))))
    qb q = snd (fst (fst (fst (fst (fst (fst q))))))
    qc q = snd (fst (fst (fst (fst (fst q)))))
    qx q = snd (fst (fst q))
    qg : (q : ⟦ JCell.Ψ₀ (suc zero) B b f ⟧C) → ⟦_⟧T {Γ = Y b ▷o ▷o ▷o} (hom (oso oz) oz) (fst (fst (fst (fst (fst q)))))
    qg q = snd (fst (fst (fst (fst q))))
    qf : (q : ⟦ JCell.Ψ₀ (suc zero) B b f ⟧C) → ⟦_⟧T {Γ = Y b ▷o ▷o ▷o ▷ hom (oso oz) oz} (hom (os (oso (oso oz))) (os (oso oz))) (fst (fst (fst (fst q))))
    qf q = snd (fst (fst (fst q)))
    qh : (q : ⟦ JCell.Ψ₀ (suc zero) B b f ⟧C) → ⟦_⟧T {Γ = Y b ▷W zero ▷o} (hom oz (oso (fstW zero))) (fst (fst q))
    qh q = snd (fst q)

    -- ψ₀ at a telescope point: its components are the point's (the
    -- letters coerced).
    module At (P : ⟦ Y (PBW (suc zero) b) ⟧C) where
      E : ⟦ JCell.Ψ₀ (suc zero) B b f ⟧C
      E = evS H m (JCell.ψ₀ (suc zero) B b f) P

      r0 : q₀ E ≡ᶠ fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst P)))))))))))))
      r0 = apᶠ q₀ (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)
      ra : qa E ≡ᶠ snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst P)))))))))))))
      ra = apᶠ qa (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)
      rb : qb E ≡ᶠ snd (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst (fst P)))))))))))
      rb = apᶠ qb (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)
      rc : qc E ≡ᶠ snd (fst (fst (fst (fst (fst (fst (fst (fst (fst P)))))))))
      rc = apᶠ qc (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)
      rx : qx E ≡ᶠ snd (fst (fst (fst P)))
      rx = apᶠ qx (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)
      rg : qg E ≅ᶠ snd (fst (fst (fst (fst (fst (fst (fst P)))))))
      rg = ≅ᶠ-tr (apd≅ qg (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)) (coe≅ᶠ _ _)
      rf : qf E ≅ᶠ snd (fst (fst (fst (fst (fst P)))))
      rf = ≅ᶠ-tr (apd≅ qf (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)) (coe≅ᶠ _ _)
      rh : qh E ≅ᶠ snd (fst P)
      rh = ≅ᶠ-tr (apd≅ qh (evSβ H m (JCell.ψ₀ (suc zero) B b f) P)) (coe≅ᶠ _ _)

  module Asm {Γ : Con} (B : Ty (Γ ▷W suc zero)) (b : PB Γ) (f : Tm (Y b) (ΠW (suc zero) B [ 𝒞p Γ ]T [ ρ b ]T)) where

    open JCell (suc zero) B b f using (Ψ₀ ; τ₀ ; w₀ ; ψ₀ ; D ; body ; ĉ)
    open JExt (y' b) using (sec)

    module Z = ZS H m B b f

    module WithD (d : Tm Ψ₀ (D [ sec (suc zero) Ψ₀ τ₀ w₀ ]T)) where

      module At (P₀ : ⟦ Y b ⟧C) (a b' c x : Ob) (g : H b' c) (f' : H a b') (h : H x a)
                (x̂ : H (⟦ 𝒞y Γ ⟧o (⟦ ρ b ⟧S P₀)) x) where

        vG : _
        vG = coeKt (ĉ d) reflˢ P₀

        -- The chain at the refl word (Evaluation.CellExtension.ChainR), its
        -- exports applied in full.
        P7R : _
        P7R = ChainR.P7R H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂

        rimg : _
        rimg = ChainR.rimg H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂

        -- Part (i), through λ over the telescope.
        res : _
        res = ChainR.rres H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂ (body d) reflᶠ

        -- The telescope's point, as a point over JCell's datum.
        P7 : ⟦ Y (PBW (suc zero) b) ⟧C
        P7 = castY (PBl (JC1.Ah H m B b f) (PBo (PBl (JC1.Af H m B b f) (PBl (JC1.Ag H m B b f) (PBo (PBo (PBo b))))))) (PBW (suc zero) b) reflˢ P7R

        -- Its image is the translated word with refl lifts.
        e7 : img H m (PBW (suc zero) b) P7 ≡ᶠ δR H m (⟦ ρ b ⟧S P₀) a b' c x g f' h x̂
        e7 = trᶠ (imgC (PBl (JC1.Ah H m B b f) (PBo (PBl (JC1.Af H m B b f) (PBl (JC1.Ag H m B b f) (PBo (PBo (PBo b))))))) (PBW (suc zero) b) reflˢ P7R) (symᶠ rimg)

        -- The same two facts there.
        βz : _
        βz = Z.At.βdT P7 (⟦ ρ b ⟧S P₀) a b' c x g f' h x̂ e7 d

        -- The β-law at refl lifts.
        total : _
        total = ≅ᶠ-tr res βz

        -- The same, with d's value boxed (for K5.Step16's bridge).  βgen
        -- spells d's type over JExt.ext, not JCell.E₀; ⟦_⟧S carries the
        -- spelling into every component, so the box is taken in βgen's.
        totalT : _
        totalT = ≅ᶠ-tr total (≅ᶠ-sym (evT≅ H m {Γ' = Ψ₀} {A = _[_]T {JExt.ext (y' b) (suc zero) Ψ₀ τ₀ w₀} D (sec (suc zero) Ψ₀ τ₀ w₀)} d (evS H m ψ₀ P7)))

        ------------------------------------------------------------------
        -- The components of ψ₀ at the telescope's point: the word's.
        module QA = Q.At B b f P7

        ψ-base : Q.q₀ B b f QA.E ≡ᶠ P₀
        ψ-base = trᶠ QA.r0 (ChainR.P7R-base H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-a : Q.qa B b f QA.E ≡ᶠ a
        ψ-a = trᶠ QA.ra (ChainR.P7R-a H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-b : Q.qb B b f QA.E ≡ᶠ b'
        ψ-b = trᶠ QA.rb (ChainR.P7R-b H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-c : Q.qc B b f QA.E ≡ᶠ c
        ψ-c = trᶠ QA.rc (ChainR.P7R-c H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-x : Q.qx B b f QA.E ≡ᶠ x
        ψ-x = trᶠ QA.rx (ChainR.P7R-x H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-g : Q.qg B b f QA.E ≅ᶠ g
        ψ-g = ≅ᶠ-tr QA.rg (ChainR.P7R-g H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-f : Q.qf B b f QA.E ≅ᶠ f'
        ψ-f = ≅ᶠ-tr QA.rf (ChainR.P7R-f H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)
        ψ-h : Q.qh B b f QA.E ≅ᶠ h
        ψ-h = ≅ᶠ-tr QA.rh (ChainR.P7R-h H m B b f P₀ (symᶠ (imgβ H m b P₀)) (≡→≅ᶠ reflᶠ) (⟦ ĉ d ⟧t P₀) (evt H m (lamPB (suc zero) b (body d)) P₀) vG a b' c x g f' h x̂)

        -- The world: through C2, the image, and δR.
        ψ-w₀ : _
        ψ-w₀ = worldK (PBW (suc zero) b) (JCell.ψ₀ (suc zero) B b f) (JCell.w₀ (suc zero) B b f) _ (JCell.C2 (suc zero) B b f)
                      P7 (δR H m (⟦ ρ b ⟧S P₀) a b' c x g f' h x̂) (trᶠ (symᶠ (imgβ H m (PBW (suc zero) b) P7)) e7)
        ψ-w : snd QA.E ≅ᶠ x̂
        ψ-w = ≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ _ _)) (≅ᶠ-tr ψ-w₀ (≡→≅ᶠ reflᶠ))

        -- The point itself: the word, with the world at its own type (y' b's
        -- substitution is stuck at a variable context).
        ψ-eq : (x̂ₜ : ⟦_⟧T {Γ = Y b ▷W suc zero} (hom (JExt.yW (y' b) (suc zero)) (fstW (suc zero))) (((((((P₀ , a) , b') , c) , g) , f') , x) , h))
             → x̂ ≅ᶠ x̂ₜ → QA.E ≡ᶠ ((((((((P₀ , a) , b') , c) , g) , f') , x) , h) , x̂ₜ)
        ψ-eq x̂ₜ ex =
          pairE QA.E
            (pairE (fst QA.E)
              (pairE (fst (fst QA.E))
                (pairE (fst (fst (fst QA.E)))
                  (pairE (fst (fst (fst (fst QA.E))))
                    (pairE (fst (fst (fst (fst (fst QA.E)))))
                      (pairE (fst (fst (fst (fst (fst (fst QA.E))))))
                        (pairE (fst (fst (fst (fst (fst (fst (fst QA.E)))))))
                          ψ-base (≡→≅ᶠ ψ-a))
                        (≡→≅ᶠ ψ-b))
                      (≡→≅ᶠ ψ-c))
                    ψ-g)
                  ψ-f)
                (≡→≅ᶠ ψ-x))
              ψ-h)
            (≅ᶠ-tr ψ-w ex)
