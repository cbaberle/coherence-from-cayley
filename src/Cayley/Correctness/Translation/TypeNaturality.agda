{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translated types are natural in the substitution and respect
-- conversion.
--
-- hom[] (homSubtr): from the naturality of the worlds and the strict
-- equalities of objects.  IdV↑, IdV[] (IdVLift, IdVSub): instances of IdTrN
-- in Translation.ConversionLemmas.  Π[], ΠC (ΠSubtr, ΠCtr): from ΠTrN, the
-- naturality of the translated Π-type, whose codomain is moved along the
-- application of the function variable (unlam[], unlam-ΠC).  Πo[], ΠoC
-- (ΠoSubtr, ΠoCtr): likewise, from ΠoTrN.  []≈, [∘] (SubConvG, CompConvG):
-- the generic bodies of those clauses, named so that other clauses can spell
-- out their unfoldings.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.TypeNaturality where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel

-- hom[]: the translated hom type along a substitution, given the
-- naturality of the worlds (pa, pb) and the strict equalities of the
-- objects.
homSubtr : {Γ Δ X X' : Con} {a b : Obj Γ} {a' b' : Obj Δ} (p : Sub X Γ) (p' : Sub X' Δ) (ρ : Sub X' X)
           (y : Obj X) (y' : Obj X') (yl : y [ ρ ]o ≡ˢ y')
           (oa : a [ p ]o [ ρ ]o ≡ˢ a' [ p' ]o) (ob : b [ p ]o [ ρ ]o ≡ˢ b' [ p' ]o)
           (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o)))
           (wa' : Tm X' (hom y' (a' [ p' ]o))) (wb' : Tm X' (hom y' (b' [ p' ]o)))
           (pa : wa [ ρ ]t ≅ wa') (pb : wb [ ρ ]t ≅ wb')
           {K : Ty X'} (e : K ≈ hom a b [ p ]T [ ρ ]T) (d : K ≈ hom a' b' [ p' ]T)
         → homT p y wa wb [ ρ ↑ ∘ cc e ]T ≈ homT p' y' wa' wb' [ cc d ]T
homSubtr p p' ρ y y' yl oa ob wa wb wa' wb' pa pb e d =
  tr≈ Id[] (tr≈ (IdC E PL PR) (sym≈ Id[]))
  where
    -- The context map, and its effect on the last variable and on weakening.
    W : wk ∘ (ρ ↑ ∘ cc e) ≈s ρ ∘ wk
    W = wkL
    E : hom (os y) (os _) [ ρ ↑ ∘ cc e ]T ≈ hom (os y') (os _) [ cc d ]T
    E = tr≈ hom[] (tr≈ (homˢ (apˢ os yl) (apˢ os ob)) (sym≈ hom[]))
    PV : vhom p [ ρ ↑ ∘ cc e ]t ≅ vhom p' [ cc d ]t
    PV = ≅[] ≅coe ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅vzcc)
    PW : wkh wa wk [ ρ ↑ ∘ cc e ]t ≅ wkh wa' wk [ cc d ]t
    PW = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] W ≅∙ ≅sym ≅[∘] ≅∙ ≅[] pa
         ≅∙ ≅sym (≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘,)
    PL : coe E ((vhom p · wkh wa wk) [ ρ ↑ ∘ cc e ]t) ≈t (vhom p' · wkh wa' wk) [ cc d ]t
    PL = ≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅·ˢ (apˢ os yl) (apˢ os oa) (apˢ os ob) (≅coe ≅∙ PV ≅∙ ≅sym ≅coe) (≅coe ≅∙ PW ≅∙ ≅sym ≅coe)
               ≅∙ ≅sym ≅·[])
    PR : coe E (wkh wb wk [ ρ ↑ ∘ cc e ]t) ≈t wkh wb' wk [ cc d ]t
    PR = ≅→≈t (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] W ≅∙ ≅sym ≅[∘] ≅∙ ≅[] pb
               ≅∙ ≅sym (≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘,))

------------------------------------------------------------------------
-- IdV↑: the translated IdV type along a lifted substitution.

module IdVLift {X Y : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
               (ρ : Sub Y X) {B₀ : Ty Y} (e : B₀ ≈ A₀ [ ρ ]T) (b₀ : Tm Y B₀) (b̂ : Tm Y (T₀ [ ρ ↑ ∘ cc e ]T [ ⟨ b₀ ⟩ ]T))
               (pb : b₀ ≅ a₀ [ ρ ]t) (pb̂ : b̂ ≅ â [ ρ ]t) where

  module M₁ = IdVTr T₀ a₀ â
  module M₂ = IdVTr (T₀ [ ρ ↑ ∘ cc e ]T) b₀ b̂

  L : Sub (Y ▷ B₀) (X ▷ A₀)
  L = ρ ↑ ∘ cc e

  Lρ : Sub M₂.X' M₁.X'
  Lρ = L ↑

  S1 : ρ ∘ M₂.w2 ≈s M₁.w2 ∘ Lρ
  S1 = sym≈s (∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘)

  eA : B₀ [ M₂.w2 ]T ≈ A₀ [ M₁.w2 ]T [ Lρ ]T
  eA = tr≈ ([]≈ e) (tr≈ [∘] (tr≈ ([≈s] S1) (sym≈ [∘])))

  es : coe eA M₂.s₁ ≈t M₁.s₁ [ Lρ ]t
  es = ≅→≈t (≅coe ≅∙ ≅[] pb ≅∙ ≅[∘] ≅∙ ≅[≈s] S1 ≅∙ ≅sym ≅[∘])

  et : coe eA M₂.t₁ ≈t M₁.t₁ [ Lρ ]t
  et = ≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe)))

  eT : M₂.T₁ ≈ M₁.T₁ [ Lρ ↑ ∘ cc eA ]T
  eT = tr≈ [∘] (tr≈ ([≈s] Q) (sym≈ [∘]))
    where
      Q : L ∘ (M₂.w2 ↑) ≈s (M₁.w2 ↑) ∘ (Lρ ↑ ∘ cc eA)
      Q = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑
               ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘
                         ∙s ∘C (sym≈s S1) refl≈s ∙s ∘∘))
              (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))

  pŝ : M₂.ŝ₁ ≅ M₁.ŝ₁ [ Lρ ]t
  pŝ = ≅coe ≅∙ ≅[] pb̂ ≅∙ ≅[∘] ≅∙ ≅[≈s] S1 ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅[] ≅coe)

  pt̂ : M₂.t̂₁ ≅ M₁.t̂₁ [ Lρ ]t
  pt̂ = ≅coe ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅vz↑)

  module N = IdTrN Lρ M₁.T₁ M₁.s₁ M₁.t₁ M₁.ŝ₁ M₁.t̂₁ M₂.T₁ M₂.s₁ M₂.t₁ M₂.ŝ₁ M₂.t̂₁ eA es et eT pŝ pt̂

  tr : {K₁ : Ty M₁.X'} (EV₁ : K₁ ≈ IdV A₀ a₀ [ wk ]T) {K₂ K₂' : Ty M₂.X'} (eK : K₂ ≈ K₁ [ Lρ ]T)
       (EV₂ : K₂' ≈ IdV B₀ b₀ [ wk ]T) (d : K₂ ≈ K₂')
     → M₁.IdVT [ cc EV₁ ]T [ Lρ ↑ ∘ cc eK ]T ≈ M₂.IdVT [ cc EV₂ ]T [ cc d ]T
  tr EV₁ eK EV₂ d =
    tr≈ [∘]₃ (tr≈ ([≈s] Sq) (sym≈ (tr≈ ([]≈ ([]≈ ([]≈ N.nat))) (tr≈ [∘] (tr≈ [∘] [∘])))))
    where
      Sq = ≈sV (wkcc ∙s wkcc ∙s wkL
                ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wkcc ∙s wk∘,)))
               (vzcc∘ ≅∙ vzcc∘ ≅∙ vzL ≅∙ ≅coe
                ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ vzcc∘ ≅∙ ≅vzcc))

------------------------------------------------------------------------
-- IdV[]: the translated IdV type along a substitution into X ▷ A₀ ▷ T₀,
-- as a translated identity type.

module IdVSub {X Y : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
              (ρ : Sub Y (X ▷ A₀ ▷ T₀)) {A' : Ty Y} (eN : A' ≈ A₀ [ (wk ∘ wk) ∘ ρ ]T)
              (s' t' : Tm Y A') (ŝ' : Tm Y (T₀ [ ((wk ∘ wk) ∘ ρ) ↑ ∘ cc eN ]T [ ⟨ s' ⟩ ]T))
              (t̂' : Tm Y (T₀ [ ((wk ∘ wk) ∘ ρ) ↑ ∘ cc eN ]T [ ⟨ t' ⟩ ]T))
              (ps : s' ≅ a₀ [ (wk ∘ wk) ∘ ρ ]t) (pt : t' ≅ vz [ wk ∘ ρ ]t)
              (pŝ' : ŝ' ≅ â [ (wk ∘ wk) ∘ ρ ]t) (pt̂' : t̂' ≅ vz [ ρ ]t) where

  module M₁ = IdVTr T₀ a₀ â

  eA : A' ≈ A₀ [ M₁.w2 ]T [ ρ ]T
  eA = tr≈ eN (sym≈ [∘])

  es : coe eA s' ≈t M₁.s₁ [ ρ ]t
  es = ≅→≈t (≅coe ≅∙ ps ≅∙ ≅sym ≅[∘])

  et : coe eA t' ≈t M₁.t₁ [ ρ ]t
  et = ≅→≈t (≅coe ≅∙ pt ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘]))

  eT : T₀ [ ((wk ∘ wk) ∘ ρ) ↑ ∘ cc eN ]T ≈ M₁.T₁ [ ρ ↑ ∘ cc eA ]T
  eT = tr≈ ([≈s] Q) (sym≈ [∘])
    where
      Q : ((wk ∘ wk) ∘ ρ) ↑ ∘ cc eN ≈s (M₁.w2 ↑) ∘ (ρ ↑ ∘ cc eA)
      Q = ≈sV (wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘))
              (vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))

  module N = IdTrN ρ M₁.T₁ M₁.s₁ M₁.t₁ M₁.ŝ₁ M₁.t̂₁ (T₀ [ ((wk ∘ wk) ∘ ρ) ↑ ∘ cc eN ]T) s' t' ŝ' t̂' eA es et eT
                   (pŝ' ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘])) (pt̂' ≅∙ ≅sym (≅[] ≅coe))

  tr : {K₁ : Ty M₁.X'} (EV₁ : K₁ ≈ IdV A₀ a₀ [ wk ]T) {K₂ K₂' : Ty Y} (eK : K₂ ≈ K₁ [ ρ ]T)
       (cK : K₂' ≈ Id A' s' t') (d : K₂ ≈ K₂')
     → M₁.IdVT [ cc EV₁ ]T [ ρ ↑ ∘ cc eK ]T ≈ IdTr.IdT (T₀ [ ((wk ∘ wk) ∘ ρ) ↑ ∘ cc eN ]T) s' t' ŝ' t̂' [ cc cK ]T [ cc d ]T
  tr EV₁ eK cK d =
    tr≈ [∘]₃ (tr≈ ([≈s] Sq) (sym≈ (tr≈ ([]≈ ([]≈ N.nat)) [∘]₃)))
    where
      Sq = ≈sV (wkcc ∙s wkcc ∙s wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wk∘,)))
               (vzcc∘ ≅∙ vzcc∘ ≅∙ vzL ≅∙ ≅coe
                ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ ≅vzcc))

------------------------------------------------------------------------
-- The translated Π-type is natural: along ρ, with conversions of the
-- domain, the codomain, the translated domain and translated codomain.

module ΠTrN {X X' : Con} (ρ : Sub X' X)
            (A₁ : Ty X) (B₁ : Ty (X ▷ A₁)) (C₁ : Ty (X ▷ A₁)) {B₁'' : Ty (X ▷ A₁ ▷ C₁)} (eB₁ : B₁'' ≈ B₁ [ wk ]T)
            (D₁ : Ty (X ▷ A₁ ▷ C₁ ▷ B₁''))
            (A₂ : Ty X') (B₂ : Ty (X' ▷ A₂)) (C₂ : Ty (X' ▷ A₂)) {B₂'' : Ty (X' ▷ A₂ ▷ C₂)} (eB₂ : B₂'' ≈ B₂ [ wk ]T)
            (D₂ : Ty (X' ▷ A₂ ▷ C₂ ▷ B₂''))
            (eA : A₂ ≈ A₁ [ ρ ]T) (eB : B₂ ≈ B₁ [ ρ ↑ ∘ cc eA ]T) (eC : C₂ ≈ C₁ [ ρ ↑ ∘ cc eA ]T)
            (eB'' : B₂'' ≈ B₁'' [ (ρ ↑ ∘ cc eA) ↑ ∘ cc eC ]T)
            (eD : D₂ ≈ D₁ [ ((ρ ↑ ∘ cc eA) ↑ ∘ cc eC) ↑ ∘ cc eB'' ]T) where

  module P₁ = ΠTr A₁ B₁ C₁ eB₁ D₁
  module P₂ = ΠTr A₂ B₂ C₂ eB₂ D₂

  ρ₁ : Sub (X' ▷ A₂) (X ▷ A₁)
  ρ₁ = ρ ↑ ∘ cc eA

  ρ₂ : Sub (X' ▷ A₂ ▷ C₂) (X ▷ A₁ ▷ C₁)
  ρ₂ = ρ₁ ↑ ∘ cc eC

  ρ₃ : Sub (X' ▷ A₂ ▷ C₂ ▷ B₂'') (X ▷ A₁ ▷ C₁ ▷ B₁'')
  ρ₃ = ρ₂ ↑ ∘ cc eB''

  EΠ₀ : Π A₂ B₂ ≈ Π A₁ B₁ [ ρ ]T
  EΠ₀ = tr≈ (ΠC eA (tr≈ eB (sym≈ [∘]))) (sym≈ Π[])

  EY : Π A₂ B₂ [ wk {A = Π A₂ B₂} ]T ≈ Π A₁ B₁ [ ρ ∘ wk {A = Π A₂ B₂} ]T
  EY = tr≈ ([]≈ EΠ₀) [∘]

  ρΠ : Sub (X' ▷ Π A₂ B₂) (X ▷ Π A₁ B₁)
  ρΠ = ρ ∘ wk , coe EY vz

  d₁ : A₁ [ wk ]T [ ρΠ ]T ≈ A₂ [ wk ]T
  d₁ = tr≈ [∘] (tr≈ ([≈s] wk∘,) (tr≈ (sym≈ [∘]) ([]≈ (sym≈ eA))))

  Q₂ : wk ↑ ∘ ρΠ ↑ ≈s ρ₁ ∘ (wk ↑ ∘ cc d₁)
  Q₂ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,)))
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))

  d₂ : C₁ [ wk ↑ ]T [ ρΠ ↑ ]T ≈ C₂ [ wk ↑ ]T [ cc d₁ ]T
  d₂ = tr≈ [∘] (tr≈ ([≈s] Q₂) (sym≈ (tr≈ ([]≈ ([]≈ eC)) [∘]₃)))

  -- The application of the function variable, along ρΠ.
  Q' : ρ₁ ∘ wk ↑ ≈s wk ↑ ∘ (ρΠ ↑ ∘ cc (sym≈ d₁))
  Q' = sym≈s (sym≈s ∘∘ ∙s ∘C Q₂ refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s cc-inv ∙s ∘id))

  e' : B₂ [ wk ↑ ]T ≈ B₁ [ wk ↑ ]T [ ρΠ ↑ ]T [ cc (sym≈ d₁) ]T
  e' = tr≈ ([]≈ eB) (tr≈ [∘] (tr≈ ([≈s] Q') (sym≈ [∘]₃)))

  e'' : B₂ [ wk ↑ ]T [ cc (sym≈ (sym≈ d₁)) ]T ≈ B₁ [ wk ↑ ]T [ ρΠ ↑ ]T
  e'' = tr≈ ([]≈ ([]≈ eB)) (tr≈ [∘]₃ (tr≈ ([≈s] Q'') (sym≈ [∘])))
    where
      Q'' : ρ₁ ∘ (wk ↑ ∘ cc (sym≈ (sym≈ d₁))) ≈s wk ↑ ∘ ρΠ ↑
      Q'' = ∘C refl≈s (∘C refl≈s cc≈) ∙s sym≈s Q₂

  P : P₁.fa [ ρΠ ↑ ]t ≅ P₂.fa [ cc (sym≈ (sym≈ d₁)) ]t
  P = ≈t→≅ unlam[]
    ≅∙ ≈t→≅ (unlamC (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅coe {e = ΠC (sym≈ d₁) e'} ≅∙ ≅coe))))
    ≅∙ ≈t→≅ (unlam-ΠC (sym≈ d₁) e' e'') ≅∙ ≅coe

  Q₃ : P₁.ρ ∘ (ρΠ ↑) ↑ ≈s ρ₃ ∘ (P₂.ρ ∘ (cc d₁ ↑ ∘ cc d₂))
  Q₃ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
            ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C Q₂ refl≈s
                    ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘
                              ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘
                                            ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,)
                                            ∙s sym≈s ∘∘)
                              ∙s sym≈s ∘∘))
                   (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑
                    ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s)))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] P
            ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘C cc≈ refl≈s)
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)
                     ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,)))

  e₃ : D₁ [ P₁.ρ ]T [ (ρΠ ↑) ↑ ]T ≈ D₂ [ P₂.ρ ]T [ cc d₁ ↑ ]T [ cc d₂ ]T
  e₃ = tr≈ [∘] (tr≈ ([≈s] Q₃) (sym≈ (tr≈ ([]≈ ([]≈ ([]≈ eD))) (tr≈ [∘] (tr≈ [∘] [∘])))))

  nat : P₂.TΠ ≈ P₁.TΠ [ ρΠ ]T
  nat = sym≈ (tr≈ Π[] (tr≈ (ΠC₂ Π[]) (ΠC d₁ (tr≈ (ΠC d₂ e₃) (sym≈ Π[])))))

-- Naturality, lifted over one variable.
natUp : {Γ Δ X Y : Con} {A : Ty Γ} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (ρ : Sub Y X)
        (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T) → p ∘ ρ ≈s σ ∘ p'
      → _↑ {A = A} σ ∘ _↑ {A = A [ σ ]T} p' ≈s p ↑ ∘ (ρ ↑ ∘ cc e)
natUp p p' σ ρ e nσ =
  ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘
       ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C nσ refl≈s))
      (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))

-- Π[]: the translated Π-type along a substitution.
ΠSubtr : {Γ Δ X Y : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (ρ : Sub Y X)
         (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
         (eA : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T) (nσ : p ∘ ρ ≈s σ ∘ p')
         (N↑ : B [ σ ↑ ]T [ p' ↑ ∘ wk {A = TA [ ρ ↑ ∘ cc eA ]T} ]T ≈ B [ p ↑ ∘ wk ]T [ (ρ ↑ ∘ cc eA) ↑ ]T)
         {K' : Ty Y} (eK : K' ≈ Π A B [ p ]T [ ρ ]T) (d : K' ≈ Π (A [ σ ]T) (B [ σ ↑ ]T) [ p' ]T)
       → ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ρ ↑ ∘ cc eK ]T
         ≈ ΠTr.TΠ (A [ σ ]T [ p' ]T) (B [ σ ↑ ]T [ p' ↑ ]T) (TA [ ρ ↑ ∘ cc eA ]T) (sym≈ [∘])
                  (TB [ ((ρ ↑ ∘ cc eA) ↑) ↑ ∘ cc N↑ ]T) [ cc Π[] ]T [ cc d ]T
ΠSubtr {A = A} {B} p p' σ ρ TA TB eA nσ N↑ eK d =
  tr≈ [∘] (tr≈ ([≈s] Sq) (sym≈ (tr≈ ([]≈ ([]≈ N.nat)) [∘]₃)))
  where
    L = ρ ↑ ∘ cc eA
    NL : _↑ {A = A} σ ∘ _↑ {A = A [ σ ]T} p' ≈s p ↑ ∘ L
    NL = natUp p p' σ ρ eA nσ
    rC : TA [ L ]T ≈ TA [ L ]T
    rC = refl≈
    eB'' : B [ σ ↑ ]T [ p' ↑ ∘ wk ]T ≈ B [ p ↑ ∘ wk ]T [ L ↑ ∘ cc rC ]T
    eB'' = tr≈ [∘] (tr≈ ([≈s] (sym≈s ∘∘ ∙s ∘C NL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s wkL) ∙s sym≈s ∘∘)) (sym≈ [∘]))
    Q4 : (L ↑) ↑ ∘ cc N↑ ≈s (L ↑ ∘ cc rC) ↑ ∘ cc eB''
    Q4 = ≈sV (wkL ∙s sym≈s (wkL ∙s ∘C (∘C refl≈s (cc≈ ∙s cc-id) ∙s ∘id) refl≈s))
             (vzL ≅∙ ≅coe ≅∙ ≅sym (vzL ≅∙ ≅coe))
    module N = ΠTrN ρ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB
                    (A [ σ ]T [ p' ]T) (B [ σ ↑ ]T [ p' ↑ ]T) (TA [ L ]T) (sym≈ [∘]) (TB [ (L ↑) ↑ ∘ cc N↑ ]T)
                    eA (tr≈ [∘] (tr≈ ([≈s] NL) (sym≈ [∘]))) rC eB'' (tr≈ ([≈s] Q4) refl≈)
    Sq = ≈sV (wkcc ∙s wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wk∘,)))
             (vzcc∘ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ ≅vzcc))

-- Substitutions into a context extended by an object agree when their
-- weakenings and their objects do.
spairo : {Θ Ξ : Con} {σ : Sub Θ (Ξ ▷o)} → σ ≈s (wko ∘ σ) ,o (oz [ σ ]o)
spairo = sym≈s id∘ ∙s ∘C ηo refl≈s ∙s ,o∘

≈sVo : {Θ Ξ : Con} {σ₁ σ₂ : Sub Θ (Ξ ▷o)} → wko ∘ σ₁ ≈s wko ∘ σ₂ → oz [ σ₁ ]o ≡ˢ oz [ σ₂ ]o → σ₁ ≈s σ₂
≈sVo e p = spairo ∙s ,oC e ∙s ,oˢ p ∙s sym≈s spairo

------------------------------------------------------------------------
-- The translated Πo-type is natural: along ρ, with conversions of the
-- codomain and the translated codomain.  The world is y [ ρ ]o on the
-- new side (strict equalities of worlds are matched by the callers).

module ΠoTrN {X X' : Con} (ρ : Sub X' X) (y : Obj X)
             (B₁ : Ty (X ▷o)) {B₁'' : Ty (X ▷o ▷ hom (oso y) oz)} (eB₁ : B₁'' ≈ B₁ [ wk ]T)
             (D₁ : Ty (X ▷o ▷ hom (oso y) oz ▷ B₁''))
             (B₂ : Ty (X' ▷o)) {B₂'' : Ty (X' ▷o ▷ hom (oso (y [ ρ ]o)) oz)} (eB₂ : B₂'' ≈ B₂ [ wk ]T)
             (D₂ : Ty (X' ▷o ▷ hom (oso (y [ ρ ]o)) oz ▷ B₂''))
             (eB : B₂ ≈ B₁ [ ρ ↑o ]T)
             (eB'' : B₂'' ≈ B₁'' [ SLiftoG y ρ reflˢ ]T)
             (eD : D₂ ≈ D₁ [ SLiftoG y ρ reflˢ ↑ ∘ cc eB'' ]T) where

  module P₁ = ΠoTr y B₁ eB₁ D₁
  module P₂ = ΠoTr (y [ ρ ]o) B₂ eB₂ D₂

  ρh : Sub (X' ▷o ▷ hom (oso (y [ ρ ]o)) oz) (X ▷o ▷ hom (oso y) oz)
  ρh = SLiftoG y ρ reflˢ

  ρ₃ : Sub (X' ▷o ▷ hom (oso (y [ ρ ]o)) oz ▷ B₂'') (X ▷o ▷ hom (oso y) oz ▷ B₁'')
  ρ₃ = ρh ↑ ∘ cc eB''

  EΠ₀ : Πo B₂ ≈ Πo B₁ [ ρ ]T
  EΠ₀ = tr≈ (ΠoC eB) (sym≈ Πo[])

  EY : Πo B₂ [ wk {A = Πo B₂} ]T ≈ Πo B₁ [ ρ ∘ wk {A = Πo B₂} ]T
  EY = tr≈ ([]≈ EΠ₀) [∘]

  ρΠ : Sub (X' ▷ Πo B₂) (X ▷ Πo B₁)
  ρΠ = ρ ∘ wk , coe EY vz

  -- The lifts of ρΠ and of ρ agree.
  Lo : wk ↑o ∘ ρΠ ↑o ≈s ρ ↑o ∘ wk ↑o
  Lo = ≈sVo (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘↑o ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘↑o ∙s sym≈s ∘∘))
            reflˢ

  d₂ : hom (oso y) oz [ wk ↑o ]T [ ρΠ ↑o ]T ≈ hom (oso (y [ ρ ]o)) oz [ wk ↑o ]T
  d₂ = tr≈ [∘] (tr≈ ([≈s] Lo) (tr≈ (sym≈ [∘]) ([]≈ hom[])))

  -- The application of the function variable, along ρΠ.
  e' : B₂ [ wk ↑o ]T ≈ B₁ [ wk ↑o ]T [ ρΠ ↑o ]T
  e' = tr≈ ([]≈ eB) (tr≈ [∘] (tr≈ ([≈s] (sym≈s Lo)) (sym≈ [∘])))

  P : P₁.fo [ ρΠ ↑o ]t ≅ P₂.fo
  P = ≈t→≅ unlamo[]
    ≅∙ ≈t→≅ (unlamoC (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅coe {e = ΠoC e'} ≅∙ ≅coe))))
    ≅∙ ≈t→≅ (unlamo-ΠoC e') ≅∙ ≅coe

  WH : wk ∘ ρh ≈s ρ ↑o ∘ wk
  WH = wk∘, ∙s sym≈s (∘C ↑o-def refl≈s ∙s ,o∘)

  Q₃ : P₁.ρ ∘ (ρΠ ↑o) ↑ ≈s ρ₃ ∘ (P₂.ρ ∘ cc d₂)
  Q₃ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
            ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C Lo refl≈s
                    ∙s sym≈s (sym≈s ∘∘ ∙s ∘C WH refl≈s ∙s ∘∘
                              ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,) ∙s sym≈s ∘∘))
                   (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑
                    ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s)))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] P
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘,))

  e₃ : D₁ [ P₁.ρ ]T [ (ρΠ ↑o) ↑ ]T ≈ D₂ [ P₂.ρ ]T [ cc d₂ ]T
  e₃ = tr≈ [∘] (tr≈ ([≈s] Q₃) (sym≈ (tr≈ ([]≈ ([]≈ eD)) [∘]₃)))

  nat : P₂.TΠo ≈ P₁.TΠo [ ρΠ ]T
  nat = sym≈ (tr≈ Πo[] (ΠoC (tr≈ Π[] (ΠC d₂ e₃))))

-- Naturality, lifted over an object variable.
natUpo : {Γ Δ X Y : Con} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (ρ : Sub Y X)
       → p ∘ ρ ≈s σ ∘ p' → σ ↑o ∘ p' ↑o ≈s p ↑o ∘ ρ ↑o
natUpo p p' σ ρ nσ =
  ≈sVo (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘↑o ∙s sym≈s ∘∘
        ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘↑o ∙s sym≈s ∘∘ ∙s ∘C nσ refl≈s))
       reflˢ

-- Πo[]: the translated Πo-type along a substitution.
ΠoSubtr : {Γ Δ X Y : Con} {B : Ty (Γ ▷o)} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (ρ : Sub Y X)
          (y : Obj X) {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y')
          (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T)) (nσ : p ∘ ρ ≈s σ ∘ p')
          (N↑ : B [ σ ↑o ]T [ p' ↑o ∘ wk {A = hom (oso y') oz} ]T ≈ B [ p ↑o ∘ wk ]T [ SLiftoG y ρ yl ]T)
          {K' : Ty Y} (eK : K' ≈ Πo B [ p ]T [ ρ ]T) (d : K' ≈ Πo (B [ σ ↑o ]T) [ p' ]T)
        → ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ρ ↑ ∘ cc eK ]T
          ≈ ΠoTr.TΠo y' (B [ σ ↑o ]T [ p' ↑o ]T) (sym≈ [∘]) (TB [ SLiftoG y ρ yl ↑ ∘ cc N↑ ]T) [ cc Πo[] ]T [ cc d ]T
ΠoSubtr {B = B} p p' σ ρ y reflˢ TB nσ N↑ eK d =
  tr≈ [∘] (tr≈ ([≈s] Sq) (sym≈ (tr≈ ([]≈ ([]≈ N.nat)) [∘]₃)))
  where
    module N = ΠoTrN ρ y (B [ p ↑o ]T) (sym≈ [∘]) TB (B [ σ ↑o ]T [ p' ↑o ]T) (sym≈ [∘])
                     (TB [ SLiftoG y ρ reflˢ ↑ ∘ cc N↑ ]T)
                     (tr≈ [∘] (tr≈ ([≈s] (natUpo p p' σ ρ nσ)) (sym≈ [∘]))) N↑ refl≈
    Sq = ≈sV (wkcc ∙s wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wk∘,)))
             (vzcc∘ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ ≅vzcc))

-- The lifting over the hom variable, at the identity.
SLid : {X : Con} (y : Obj X) → SLiftoG y id reflˢ ≈s id
SLid y = ≈sV (wk∘, ∙s ≈sVo (wko∘,o ∙s ∘C id∘ refl≈s) reflˢ ∙s sym≈s ∘id)
             (≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅[id])

idUpo : {X : Con} → id ↑o ≈s id {X ▷o}
idUpo = ↑o-def ∙s ,oC id∘ ∙s sym≈s ηo

-- ΠoC: the translated Πo-type along a conversion of its codomain.
ΠoCtr : {Γ X : Con} {B B' : Ty (Γ ▷o)} (p : Sub X Γ) (y : Obj X)
        (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T)) (TB' : Ty (X ▷o ▷ hom (oso y) oz ▷ B' [ p ↑o ∘ wk ]T))
        (e : B ≈ B') (Ê : TB ≈ TB' [ cc ([]≈ e) ]T)
        {K K' : Ty X} (cK : K ≈ Πo (B [ p ↑o ]T)) (cK' : K' ≈ Πo (B' [ p ↑o ]T)) (dK : K ≈ K')
      → ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc cK ]T ≈ ΠoTr.TΠo y (B' [ p ↑o ]T) (sym≈ [∘]) TB' [ cc cK' ]T [ cc dK ]T
ΠoCtr p y TB TB' e Ê cK cK' dK =
  tr≈ ([]≈ N.nat)
      (tr≈ [∘] (tr≈ ([≈s] (≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s id∘ ∙s wk∘, ∙s sym≈s (wkcc ∙s wk∘,))
                              (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vzcc ≅∙ ≅sym (vzcc∘ ≅∙ ≅vzcc))))
                    (sym≈ [∘])))
  where
    eB'' = tr≈ ([]≈ e) (tr≈ (sym≈ [id]) ([≈s] (sym≈s (SLid y))))
    module N = ΠoTrN id y (_ [ p ↑o ]T) (sym≈ [∘]) TB' (_ [ p ↑o ]T) (sym≈ [∘]) TB
                     (tr≈ ([]≈ e) (tr≈ (sym≈ [id]) ([≈s] (sym≈s idUpo))))
                     eB''
                     (tr≈ Ê ([≈s] (≈sV (wk∘, ∙s sym≈s (wkL ∙s ∘C (SLid y) refl≈s ∙s id∘))
                                       (≅vzcc ≅∙ ≅sym (vzL ≅∙ ≅coe)))))

-- ΠC: the translated Π-type along conversions of its domain and codomain.
-- S is the translation of the context conversion (wk , coe d vz), given
-- by its weakening (KS₁) and its last component (KS₂).
ΠCtr : {Γ X : Con} {A A' : Ty Γ} {B : Ty (Γ ▷ A)} {B' : Ty (Γ ▷ A')} (p : Sub X Γ)
       (TA : Ty (X ▷ A [ p ]T)) (TA' : Ty (X ▷ A' [ p ]T))
       (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T)) (TB' : Ty (X ▷ A' [ p ]T ▷ TA' ▷ B' [ p ↑ ∘ wk ]T))
       (d : A ≈ A') (e : B ≈ B' [ wk , coe ([]≈ d) vz ]T) (ÊA : TA ≈ TA' [ cc ([]≈ d) ]T)
       (S : Sub (X ▷ A [ p ]T ▷ TA) (X ▷ A' [ p ]T ▷ TA'))
       (KS₁ : wk ∘ S ≈s cc ([]≈ d) ∘ wk) (KS₂ : vz [ S ]t ≅ vz {A = TA})
       (NS : B' [ wk , coe ([]≈ d) vz ]T [ p ↑ ∘ wk ]T ≈ B' [ p ↑ ∘ wk ]T [ S ]T)
       (ÊB : TB ≈ TB' [ S ↑ ∘ cc NS ]T [ cc ([]≈ e) ]T)
       {K K' : Ty X} (cK : K ≈ Π (A [ p ]T) (B [ p ↑ ]T)) (cK' : K' ≈ Π (A' [ p ]T) (B' [ p ↑ ]T)) (dK : K ≈ K')
     → ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc cK ]T
       ≈ ΠTr.TΠ (A' [ p ]T) (B' [ p ↑ ]T) TA' (sym≈ [∘]) TB' [ cc cK' ]T [ cc dK ]T
ΠCtr {A = A} {A'} {B} {B'} p TA TA' TB TB' d e ÊA S KS₁ KS₂ NS ÊB cK cK' dK =
  tr≈ ([]≈ N.nat)
      (tr≈ [∘] (tr≈ ([≈s] (≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s id∘ ∙s wk∘, ∙s sym≈s (wkcc ∙s wk∘,))
                              (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vzcc ≅∙ ≅sym (vzcc∘ ≅∙ ≅vzcc))))
                    (sym≈ [∘])))
  where
    eA : A [ p ]T ≈ A' [ p ]T [ id ]T
    eA = tr≈ ([]≈ d) (sym≈ [id])
    L : Sub (_ ▷ A [ p ]T) (_ ▷ A' [ p ]T)
    L = id ↑ ∘ cc eA
    QL : cc ([]≈ d) ≈s L
    QL = ≈sV (wk∘, ∙s sym≈s (wkL ∙s id∘)) (≅vzcc ≅∙ ≅sym (vzL ≅∙ ≅coe))
    Q1 : (wk , coe ([]≈ d) vz) ∘ p ↑ ≈s p ↑ ∘ L
    Q1 = ≈sV (wkcc ∙s wk∘↑ ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkL ∙s id∘)))
             (vzcc∘ ≅∙ ≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))
    eC : TA ≈ TA' [ L ]T
    eC = tr≈ ÊA ([≈s] QL)
    eB'' : B [ p ↑ ∘ wk ]T ≈ B' [ p ↑ ∘ wk ]T [ L ↑ ∘ cc eC ]T
    eB'' = tr≈ ([]≈ e) (tr≈ [∘] (tr≈ ([≈s] (sym≈s ∘∘ ∙s ∘C Q1 refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s wkL) ∙s sym≈s ∘∘))
                                    (sym≈ [∘])))
    KS : S ≈s L ↑ ∘ cc eC
    KS = ≈sV (KS₁ ∙s ∘C QL refl≈s ∙s sym≈s wkL) (KS₂ ≅∙ ≅sym (vzL ≅∙ ≅coe))
    Q4 : (S ↑ ∘ cc NS) ∘ cc ([]≈ e) ≈s (L ↑ ∘ cc eC) ↑ ∘ cc eB''
    Q4 = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘C KS refl≈s ∙s sym≈s wkL)
             (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vzcc ≅∙ ≅sym (vzL ≅∙ ≅coe))
    module N = ΠTrN id (A' [ p ]T) (B' [ p ↑ ]T) TA' (sym≈ [∘]) TB' (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB
                    eA (tr≈ ([]≈ e) (tr≈ [∘] (tr≈ ([≈s] Q1) (sym≈ [∘])))) eC eB''
                    (tr≈ ÊB (tr≈ [∘] ([≈s] Q4)))

-- []≈: a translated conversion along a substitution (the clause []≈).
SubConvG : {Γ Δ X Y : Con} {A B : Ty Γ} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (ρ : Sub Y X)
           (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ B [ p ]T)) (e : A ≈ B)
           (eNA : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T) (eNB : B [ σ ]T [ p' ]T ≈ B [ p ]T [ ρ ]T)
           (Ê : TA ≈ TB [ cc ([]≈ e) ]T)
         → TA [ ρ ↑ ∘ (wk , coe ([]≈ eNA) vz) ]T ≈ TB [ ρ ↑ ∘ (wk , coe ([]≈ eNB) vz) ]T [ cc ([]≈ ([]≈ e)) ]T
SubConvG p p' σ ρ TA TB e eNA eNB Ê =
  tr≈ ([]≈ Ê)
      (tr≈ [∘] (tr≈ ([≈s] (≈sV (wkcc ∙s wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
                               (vzcc∘ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vzcc))))
                    (sym≈ [∘])))

-- [∘]: the translated type under two substitutions (the clause [∘]).
CompConvG : {Γ Δ Θ X Y Z : Con} {A : Ty Γ} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (p : Sub X Γ) (p' : Sub Y Δ) (p'' : Sub Z Θ)
            (TA : Ty (X ▷ A [ p ]T)) (ρσ : Sub Y X) (ρτ : Sub Z Y)
            (eσ : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρσ ]T) (eτ : A [ σ ]T [ τ ]T [ p'' ]T ≈ A [ σ ]T [ p' ]T [ ρτ ]T)
            (eστ : A [ σ ∘ τ ]T [ p'' ]T ≈ A [ p ]T [ ρσ ∘ ρτ ]T)
          → TA [ ρσ ↑ ∘ (wk , coe ([]≈ eσ) vz) ]T [ ρτ ↑ ∘ (wk , coe ([]≈ eτ) vz) ]T
            ≈ TA [ (ρσ ∘ ρτ) ↑ ∘ (wk , coe ([]≈ eστ) vz) ]T [ cc ([]≈ ([∘] {A = A} {σ} {τ})) ]T
CompConvG σ τ p p' p'' TA ρσ ρτ eσ eτ eστ =
  tr≈ [∘] (tr≈ ([≈s] (≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘
                           ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
                          (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ vzL ≅∙ ≅coe
                           ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vzcc))))
               (sym≈ [∘]))
