{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Composition of paths and the action of a function on a path, as derived in
-- the language, commute with substitution up to conversion of all their
-- data.
--
--   JK.K1   along Translation.ConversionLemmas.JNM's morphism κ of based
--           path spaces over σ, a point pairV b' q' goes to pairV b q after
--           σ;
--   ∙ᴿN     p' ∙ᴿ r' ≅ (p ∙ᴿ r) [ σ ]t, when the data of the primed side
--           are those of the other after σ (up to conversion);
--   apᴸN    apᴸ F' q' ≅ (apᴸ F q) [ σ ]t, likewise, with F' the function
--           F after σ lifted along the conversion of its domain.
--
-- Both are Translation.ConversionLemmas.JNM.Jκ (J along κ, from
-- Syntax.Base's JN) at the motive's conversion, with K1 for the point.  σ =
-- id gives the congruences.
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.Paths where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (≈sV ; module JNM ; vzL ; wkL)

------------------------------------------------------------------------
-- The point of a based path space, along JNM's κ.

module JK {X X' : Con} (ρ : Sub X' X) {A : Ty X} (a : Tm X A) {A' : Ty X'} (a' : Tm X' A')
          (eA : A' ≈ A [ ρ ]T) (ea : coe eA a' ≈t a [ ρ ]t) where

  open JNM ρ a a' eA ea public

  ww : (wk ∘ wk) ∘ κ ≈s ρ ∘ (wk ∘ wk)
  ww = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,

  vwκ : (vz [ wk ]t) [ κ ]t ≅ vz {A = A'} [ wk {A = IdV A' a'} ]t
  vwκ = ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe

  module _ {b : Tm X A} {q : Tm X (Id A a b)} {b' : Tm X' A'} {q' : Tm X' (Id A' a' b')}
           (eb : b' ≅ b [ ρ ]t) (eq : q' ≅ q [ ρ ]t) where

    K0 : κ₁ ∘ pairV b' q' ≈s (id , coe (sym≈ [id]) b) ∘ ρ
    K0 = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) ∙s ∘id
              ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
             (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe ≅∙ eb
              ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))

    K1 : κ ∘ pairV b' q' ≈s pairV b q ∘ ρ
    K1 = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s K0 ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
             (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe ≅∙ eq
              ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))

------------------------------------------------------------------------
-- Composition.

module _ {Γ Δ : Con} (σ : Sub Δ Γ) {C : Ty Γ} {u v w : Tm Γ C} (p : Tm Γ (Id C u v)) (r : Tm Γ (Id C v w))
         {C' : Ty Δ} {u' v' w' : Tm Δ C'} (p' : Tm Δ (Id C' u' v')) (r' : Tm Δ (Id C' v' w'))
         (eC : C' ≈ C [ σ ]T) (eu : u' ≅ u [ σ ]t) (ev : coe eC v' ≈t v [ σ ]t) (ew : w' ≅ w [ σ ]t)
         (ep : p' ≅ p [ σ ]t) (er : r' ≅ r [ σ ]t) where

  private
    module K = JK σ v v' eC ev

    eT : C [ wk ∘ wk ]T [ K.κ ]T ≈ C' [ wk ∘ wk ]T
    eT = tr≈ [∘] (tr≈ ([≈s] K.ww) (tr≈ (sym≈ [∘]) ([]≈ (sym≈ eC))))

    eM : PathFrom u' v' ≈ PathFrom u v [ K.κ ]T
    eM = sym≈ (tr≈ Id[] (IdC eT (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] K.ww ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym eu)))
                                (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ K.vwκ ≅∙ ≅sym ≅coe))))

  ∙ᴿN : p' ∙ᴿ r' ≅ (p ∙ᴿ r) [ σ ]t
  ∙ᴿN = ≅coe ≅∙ ≅[] (K.Jκ eM (≅coe ≅∙ ep ≅∙ ≅[] (≅sym ≅coe))) ≅∙ ≅[∘] ≅∙ ≅[≈s] (K.K1 ew er)
        ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅coe)

------------------------------------------------------------------------
-- ap.

module _ {Γ Δ : Con} (σ : Sub Δ Γ) {X C : Ty Γ} (F : Tm (Γ ▷ X) (C [ wk ]T)) {x y : Tm Γ X} (q : Tm Γ (Id X x y))
         {X' C' : Ty Δ} (F' : Tm (Δ ▷ X') (C' [ wk ]T)) {x' y' : Tm Δ X'} (q' : Tm Δ (Id X' x' y'))
         (eX : X' ≈ X [ σ ]T) (eC : C' ≈ C [ σ ]T) (ex : coe eX x' ≈t x [ σ ]t)
         (eF : F' ≅ F [ σ ↑ ∘ cc eX ]t) (ey : y' ≅ y [ σ ]t) (eq : q' ≅ q [ σ ]t) where

  private
    module K = JK σ x x' eX ex

    ρX : Sub (Δ ▷ X') (Γ ▷ X)
    ρX = σ ↑ ∘ cc eX

    -- F' at x' is F at x, after σ.
    Fx : F' ⟨ x' ⟩C ≅ (F ⟨ x ⟩C) [ σ ]t
    Fx = ≅coe ≅∙ ≅[] eF ≅∙ ≅[∘] ≅∙ ≅[≈s] (lift⟨⟩ eX K.pa)
         ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (,∘ ∙s ,C≅ id∘ (≅coe ≅∙ ≅[] ≅coe)))

    κρ : K.κ₁ ≈s ρX ∘ wk
    κρ = ≈sV (wk∘, ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘))
             (≅vz ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))

    eT : C [ wk ]T [ wk ]T [ K.κ ]T ≈ C' [ wk ]T [ wk ]T
    eT = tr≈ [∘] (tr≈ ([≈s] wk∘,) (tr≈ [∘] (tr≈ ([≈s] wk∘,) (tr≈ (sym≈ [∘]) (tr≈ ([]≈ (sym≈ eC)) (sym≈ [∘]))))))

    eM : ApM F' x' ≈ ApM F x [ K.κ ]T
    eM = sym≈ (tr≈ Id[] (IdC eT (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] K.ww ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym Fx) ≅∙ ≅sym ≅coe))
                                (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (wk∘, ∙s κρ) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym eF)))))

  apᴸN : apᴸ F' q' ≅ (apᴸ F q) [ σ ]t
  apᴸN = ≅coe ≅∙ ≅[] (K.Jκ eM (≅coe ≅∙ ≅rfl Fx ≅∙ ≅sym (≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe)))
         ≅∙ ≅[∘] ≅∙ ≅[≈s] (K.K1 ey eq) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅coe)
