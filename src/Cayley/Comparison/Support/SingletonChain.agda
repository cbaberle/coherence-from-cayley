{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The chain of singletons over a word, its section, and the J-extension
-- along it commute with a change of base.
--
-- A base change is a substitution σ₀ : Y₁ → Y₀ of base contexts with
-- y [ σ₀ ]o ≡ˢ y₁.  Over it, a morphism of chain data at word length m
-- is σ : Ψ₁ → Ψ with τ ∘ σ ≈s liftW m σ₀ ∘ τ₁ and w [ σ ] ≅ w₁.  Then:
--
--   Lay      one singleton layer (a letter ℓ composed with a world), with
--            the morphism of based path spaces
--            Translation.ConversionLemmas.JNM.κ over σ;
--   σE       the morphism of chains, layer by layer (as JExt.ext);
--   wkEN     the chain's projection commutes with it;
--   secN     so does the section;
--   JEN      the J-extension commutes with it, up to conversion of the
--            motive and the base case (JN at every layer).
--
-- No translation is involved.
------------------------------------------------------------------------

module Cayley.Comparison.Support.SingletonChain where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ ; oConv ; ≅·ˢ ; module JNM)
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW ; lvz)
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.JExtensionBase using (Lwk ; wkWL ; fL)

-- A variable under a lift with a converted domain.
letL : {Γ Δ : Con} {A : Ty Γ} {L : Sub Δ Γ} {A' : Ty Δ} {e : A' ≈ A [ L ]T}
     → vz [ L ↑ ∘ cc e ]t ≅ vz {A = A'}
letL = ≅[≈s] (sym≈s ∘id) ≅∙ lvz ≅∙ ≅[id]

module BC {Y₀ Y₁ : Con} (y : Obj Y₀) (y₁ : Obj Y₁) (σ₀ : Sub Y₁ Y₀) (ey : y [ σ₀ ]o ≡ˢ y₁) where

  module J  = JExt y
  module J₁ = JExt y₁

  ----------------------------------------------------------------------
  -- Objects along a morphism.

  module Ob (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
            (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁) where

    eo : (x : Obj (Y₀ ▷W m)) {x₁ : Obj (Y₁ ▷W m)} → x [ liftW m σ₀ ]o ≡ˢ x₁ → x [ τ ]o [ σ ]o ≡ˢ x₁ [ τ₁ ]o
    eo x ex = oConv eτ x ∙ˢ apˢ (_[ τ₁ ]o) ex

    eyo : J.yW m [ τ ]o [ σ ]o ≡ˢ J₁.yW m [ τ₁ ]o
    eyo = eo (J.yW m) (oConv (wkWL m σ₀) y ∙ˢ apˢ (_[ wkW m ]o) ey)

  ----------------------------------------------------------------------
  -- One singleton layer: a letter composed with a world.

  module Lay (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
             (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁)
             {s t : Obj (Y₀ ▷W m)} {s₁ t₁ : Obj (Y₁ ▷W m)}
             (es : s [ liftW m σ₀ ]o ≡ˢ s₁) (et : t [ liftW m σ₀ ]o ≡ˢ t₁)
             (ℓ : Tm (Y₀ ▷W m) (hom s t)) (ℓ₁ : Tm (Y₁ ▷W m) (hom s₁ t₁)) (eℓ : ℓ [ liftW m σ₀ ]t ≅ ℓ₁)
             (w : Tm Ψ (hom (J.yW m [ τ ]o) (s [ τ ]o))) (w₁ : Tm Ψ₁ (hom (J₁.yW m [ τ₁ ]o) (s₁ [ τ₁ ]o)))
             (ew : w [ σ ]t ≅ w₁) where

    open Ob m σ τ τ₁ eτ

    B : Ty Ψ
    B = hom (J.yW m [ τ ]o) (t [ τ ]o)

    B₁ : Ty Ψ₁
    B₁ = hom (J₁.yW m [ τ₁ ]o) (t₁ [ τ₁ ]o)

    a : Tm Ψ B
    a = coe hom[] (ℓ [ τ ]t) · w

    a₁ : Tm Ψ₁ B₁
    a₁ = coe hom[] (ℓ₁ [ τ₁ ]t) · w₁

    eB : B₁ ≈ B [ σ ]T
    eB = tr≈ (homˢ (symˢ eyo) (symˢ (eo t et))) (sym≈ hom[])

    pa : a₁ ≅ a [ σ ]t
    pa = ≅sym (≅·[] ≅∙ ≅·ˢ eyo (eo s es) (eo t et)
                          (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] eτ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] eℓ ≅∙ ≅sym ≅coe)
                          (≅coe ≅∙ ew))

    ea : coe eB a₁ ≈t a [ σ ]t
    ea = ≅→≈t (≅coe ≅∙ pa)

    module N = JNM σ a a₁ eB ea

    κ : Sub (Ψ₁ ▷ B₁ ▷ IdV B₁ a₁) (Ψ ▷ B ▷ IdV B a)
    κ = N.κ

    ww : (wk ∘ wk) ∘ κ ≈s σ ∘ (wk ∘ wk)
    ww = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,

    wv : JExt.wvar y {P = J.yW m [ τ ]o} {Q = t [ τ ]o} {B = IdV B a} [ κ ]t
         ≅ JExt.wvar y₁ {P = J₁.yW m [ τ₁ ]o} {Q = t₁ [ τ₁ ]o} {B = IdV B₁ a₁}
    wv = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe

    -- The base map after the layer.
    eτw : (τ ∘ (wk ∘ wk)) ∘ κ ≈s liftW m σ₀ ∘ (τ₁ ∘ (wk ∘ wk))
    eτw = ∘∘ ∙s ∘C refl≈s ww ∙s sym≈s ∘∘ ∙s ∘C eτ refl≈s ∙s ∘∘

  ----------------------------------------------------------------------
  -- The letters of the word, under the lifted base map.

  ef₀ : J.f₀ [ liftW zero σ₀ ]t ≅ J₁.f₀
  ef₀ = ≅[] ≅coe ≅∙ letL ≅∙ ≅sym ≅coe

  eg₀ : J.g₀ [ liftW zero σ₀ ]t ≅ J₁.g₀
  eg₀ = ≅[] ≅coe ≅∙ ≅[] (≅[] ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘C refl≈s (sym≈s ∘id) ∙s lwk' ∙s ∘C refl≈s ∘id)
        ≅∙ ≅sym ≅[∘] ≅∙ ≅[] letL ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)
    where
      lwk' = Cayley.Correctness.Translation.CanonicalSubstitution.lwk

  ehW : (m : ℕᵉ) → J.hW m [ liftW (suc m) σ₀ ]t ≅ J₁.hW m
  ehW m = ≅[] ≅coe ≅∙ letL ≅∙ ≅sym ≅coe

  ----------------------------------------------------------------------
  -- The base layers and the step layer.

  module L0 {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W zero)) (τ₁ : Sub Ψ₁ (Y₁ ▷W zero))
            (eτ : τ ∘ σ ≈s liftW zero σ₀ ∘ τ₁) (w : Tm Ψ (J.World zero τ)) (w₁ : Tm Ψ₁ (J₁.World zero τ₁))
            (ew : w [ σ ]t ≅ w₁) where

    module L1 = Lay zero σ τ τ₁ eτ reflˢ reflˢ J.f₀ J₁.f₀ ef₀ w w₁ ew
    module L2 = Lay zero L1.κ (τ ∘ (wk ∘ wk)) (τ₁ ∘ (wk ∘ wk)) L1.eτw reflˢ reflˢ J.g₀ J₁.g₀ eg₀
                    (JExt.wvar y) (JExt.wvar y₁) L1.wv

  module LS (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W suc m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W suc m))
            (eτ : τ ∘ σ ≈s liftW (suc m) σ₀ ∘ τ₁) (w : Tm Ψ (J.World (suc m) τ)) (w₁ : Tm Ψ₁ (J₁.World (suc m) τ₁))
            (ew : w [ σ ]t ≅ w₁) where

    module L = Lay (suc m) σ τ τ₁ eτ reflˢ (apˢ (λ z → os (oso z)) (fL m σ₀)) (J.hW m) (J₁.hW m) (ehW m) w w₁ ew

    eτ' : J.Step.τ' m Ψ τ w ∘ L.κ ≈s liftW m σ₀ ∘ J₁.Step.τ' m Ψ₁ τ₁ w₁
    eτ' = ∘∘ ∙s ∘C refl≈s L.ww ∙s sym≈s ∘∘ ∙s ∘C E refl≈s ∙s ∘∘
      where
        E : ((wko ∘ wk) ∘ τ) ∘ σ ≈s liftW m σ₀ ∘ ((wko ∘ wk) ∘ τ₁)
        E = ∘∘ ∙s ∘C refl≈s eτ ∙s sym≈s ∘∘ ∙s ∘C (Lwk m σ₀) refl≈s ∙s ∘∘

  ----------------------------------------------------------------------
  -- The morphism of chains.

  σE : (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
       (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁) (w : Tm Ψ (J.World m τ)) (w₁ : Tm Ψ₁ (J₁.World m τ₁))
       (ew : w [ σ ]t ≅ w₁) → Sub (J₁.ext m Ψ₁ τ₁ w₁) (J.ext m Ψ τ w)
  σE zero σ τ τ₁ eτ w w₁ ew = L0.L2.κ σ τ τ₁ eτ w w₁ ew
  σE (suc m) {Ψ} {Ψ₁} σ τ τ₁ eτ w w₁ ew =
    σE m (LS.L.κ m σ τ τ₁ eτ w w₁ ew) (J.Step.τ' m Ψ τ w) (J₁.Step.τ' m Ψ₁ τ₁ w₁) (LS.eτ' m σ τ τ₁ eτ w w₁ ew)
       (JExt.wvar y) (JExt.wvar y₁) (LS.L.wv m σ τ τ₁ eτ w w₁ ew)

  -- The projection.
  wkEN : (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
         (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁) (w : Tm Ψ (J.World m τ)) (w₁ : Tm Ψ₁ (J₁.World m τ₁))
         (ew : w [ σ ]t ≅ w₁)
       → J.wkE m Ψ τ w ∘ σE m σ τ τ₁ eτ w w₁ ew ≈s σ ∘ J₁.wkE m Ψ₁ τ₁ w₁
  wkEN zero σ τ τ₁ eτ w w₁ ew =
    ∘∘ ∙s ∘C refl≈s M.L2.ww ∙s sym≈s ∘∘ ∙s ∘C M.L1.ww refl≈s ∙s ∘∘
    where
      module M = L0 σ τ τ₁ eτ w w₁ ew
  wkEN (suc m) {Ψ} {Ψ₁} σ τ τ₁ eτ w w₁ ew =
    ∘∘ ∙s ∘C refl≈s (wkEN m (M.L.κ) (J.Step.τ' m Ψ τ w) (J₁.Step.τ' m Ψ₁ τ₁ w₁) M.eτ'
                           (JExt.wvar y) (JExt.wvar y₁) M.L.wv)
    ∙s sym≈s ∘∘ ∙s ∘C M.L.ww refl≈s ∙s ∘∘
    where
      module M = LS m σ τ τ₁ eτ w w₁ ew

  -- The section.
  secN : (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
         (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁) (w : Tm Ψ (J.World m τ)) (w₁ : Tm Ψ₁ (J₁.World m τ₁))
         (ew : w [ σ ]t ≅ w₁)
       → σE m σ τ τ₁ eτ w w₁ ew ∘ J₁.sec m Ψ₁ τ₁ w₁ ≈s J.sec m Ψ τ w ∘ σ
  secN zero σ τ τ₁ eτ w w₁ ew =
    sym≈s ∘∘ ∙s ∘C M.L2.N.κR refl≈s ∙s ∘∘ ∙s ∘C refl≈s M.L1.N.κR ∙s sym≈s ∘∘
    where
      module M = L0 σ τ τ₁ eτ w w₁ ew
  secN (suc m) {Ψ} {Ψ₁} σ τ τ₁ eτ w w₁ ew =
    sym≈s ∘∘ ∙s ∘C (secN m (M.L.κ) (J.Step.τ' m Ψ τ w) (J₁.Step.τ' m Ψ₁ τ₁ w₁) M.eτ'
                         (JExt.wvar y) (JExt.wvar y₁) M.L.wv) refl≈s
    ∙s ∘∘ ∙s ∘C refl≈s M.L.N.κR ∙s sym≈s ∘∘
    where
      module M = LS m σ τ τ₁ eτ w w₁ ew

  -- Motives along the morphism, restricted to a section.
  eSec : {X X₁ Z Z₁ : Con} {D : Ty X} {D₁ : Ty X₁} {ρ : Sub X₁ X} (eD : D₁ ≈ D [ ρ ]T)
         {s : Sub Z X} {s₁ : Sub Z₁ X₁} {π : Sub Z₁ Z} → ρ ∘ s₁ ≈s s ∘ π
       → D₁ [ s₁ ]T ≈ D [ s ]T [ π ]T
  eSec eD e = tr≈ ([]≈ eD) (tr≈ [∘] (tr≈ ([≈s] e) (sym≈ [∘])))

  -- The J-extension.
  JEN : (m : ℕᵉ) {Ψ Ψ₁ : Con} (σ : Sub Ψ₁ Ψ) (τ : Sub Ψ (Y₀ ▷W m)) (τ₁ : Sub Ψ₁ (Y₁ ▷W m))
        (eτ : τ ∘ σ ≈s liftW m σ₀ ∘ τ₁) (w : Tm Ψ (J.World m τ)) (w₁ : Tm Ψ₁ (J₁.World m τ₁))
        (ew : w [ σ ]t ≅ w₁)
        (D : Ty (J.ext m Ψ τ w)) (d : Tm Ψ (D [ J.sec m Ψ τ w ]T))
        (D₁ : Ty (J₁.ext m Ψ₁ τ₁ w₁)) (eD : D₁ ≈ D [ σE m σ τ τ₁ eτ w w₁ ew ]T)
        (d₁ : Tm Ψ₁ (D₁ [ J₁.sec m Ψ₁ τ₁ w₁ ]T)) (ed : d₁ ≅ d [ σ ]t)
      → J₁.JE m Ψ₁ τ₁ w₁ D₁ d₁ ≅ J.JE m Ψ τ w D d [ σE m σ τ τ₁ eτ w w₁ ew ]t
  JEN zero σ τ τ₁ eτ w w₁ ew D d D₁ eD d₁ ed =
    ≅sym ≅coe ≅∙ ≈t→≅ (JN M.L2.eB M.L2.ea M.L2.N.Xc M.L2.N.Yc eD eC₁ (≅→≈t (≅coe ≅∙ I1)))
    where
      module M = L0 σ τ τ₁ eτ w w₁ ew
      eC₁ : D₁ [ reflV M.L2.a₁ ]T ≈ D [ reflV M.L2.a ]T [ M.L1.κ ]T
      eC₁ = eSec eD M.L2.N.κR
      I1 : Jc (D₁ [ reflV M.L2.a₁ ]T) (sym≈ [∘]) d₁ ≅ Jc (D [ reflV M.L2.a ]T) (sym≈ [∘]) d [ M.L1.κ ]t
      I1 = ≅sym ≅coe ≅∙ ≈t→≅ (JN M.L1.eB M.L1.ea M.L1.N.Xc M.L1.N.Yc eC₁
                                (eSec eD (secN zero σ τ τ₁ eτ w w₁ ew)) (≅→≈t (≅coe ≅∙ ed)))
  JEN (suc m) {Ψ} {Ψ₁} σ τ τ₁ eτ w w₁ ew D d D₁ eD d₁ ed =
    JEN m (M.L.κ) (J.Step.τ' m Ψ τ w) (J₁.Step.τ' m Ψ₁ τ₁ w₁) M.eτ' (JExt.wvar y) (JExt.wvar y₁) M.L.wv
        D (Jc (D [ J.sec m (J.Step.Ψ' m Ψ τ w) (J.Step.τ' m Ψ τ w) (J.Step.w' m Ψ τ w) ]T) (sym≈ [∘]) d)
        D₁ eD (Jc (D₁ [ J₁.sec m (J₁.Step.Ψ' m Ψ₁ τ₁ w₁) (J₁.Step.τ' m Ψ₁ τ₁ w₁) (J₁.Step.w' m Ψ₁ τ₁ w₁) ]T) (sym≈ [∘]) d₁)
        (≅sym ≅coe ≅∙ ≈t→≅ (JN M.L.eB M.L.ea M.L.N.Xc M.L.N.Yc
                              (eSec eD (secN m (M.L.κ) (J.Step.τ' m Ψ τ w) (J₁.Step.τ' m Ψ₁ τ₁ w₁) M.eτ'
                                             (JExt.wvar y) (JExt.wvar y₁) M.L.wv))
                              (eSec eD (secN (suc m) σ τ τ₁ eτ w w₁ ew)) (≅→≈t (≅coe ≅∙ ed))))
    where
      module M = LS m σ τ τ₁ eτ w w₁ ew
