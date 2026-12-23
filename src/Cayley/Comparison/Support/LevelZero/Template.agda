{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The template from which translated composites are built reads the
-- associator only at one word, which starts at the template's base object.
--
--   UZ Z       Translation.Composition's universal context over a base Z
--              instead of ε ▷ Assocᴸ (at Z = ε ▷ Assocᴸ it is U₇ on the
--              nose), with the associator's value at the word as one more
--              variable (Ũ₈ = Ũ₇ ▷ T̃α, T̃α = (s · t) · wa ≡ s · (t · wa));
--   T̃mpl       the template (P ∙ ap (s ·) t̂) ∙ ŝ over Ũ₈, with P that
--              variable: no associator in its context (at Z = ε);
--   Ĩnst       its instances: ιC (as Translation.Composition.Inst, without
--              the base ℬ) and ιA (with the value), their lookups (Ls … Lt̂)
--              and their naturality (ιCN, ιAN);
--   tmplFact   Tmpl ≅ T̃mpl [ d₈ ]t, with d₈ : U₇ → Ũ₈ the instance at
--              U₇'s own variables and P := assocApp α7 … (o7 oy) … wa7:
--              the template reads α7 only through its value at the word
--              (a, b, c, s, t, y, wa), rooted at the base object y;
--   Sup        for compT at any arguments:
--                compT s t p y bs wa wb wc ŝ t̂ ≅ T̃mpl [ ιS ]t,
--              ιS the template's instance without bs, with P the
--              associator of bs at the word rooted at y.  So compT reads
--              bs only there (compT-sup).
--
-- Syntactic: one proof gives every reading (Interp at either model,
-- Syntax.RelationalModel, Evaluation.StrictLifts) as an outer equality.
-- From LevelZero.Paths's ∙ᴿN and apᴸN.
--
-- Two costs avoided.  Tmpl is unfolded only in Tmpl-def, against its body
-- spelled as Translation.Composition spells it (TmplBody, reflˢ): compared
-- with the same body through named subterms (the associator's application,
-- the middle path), the checker unfolded both through _∙ᴿ_'s coercions and
-- ran past 32 GB.  And the naturality of the instances (ĨN) is applied with
-- every implicit argument given (IL.N): left to unification, tmplSup ran
-- past 8 minutes.
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.Template where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas using (vzL ; wkL)
open import Cayley.Correctness.Translation.Generic using (homAtG)
open import Cayley.Correctness.Translation.Kernel using (homT ; ℬ)
open import Cayley.Correctness.Translation.Composition using (U₇ ; o7 ; oy ; oa ; ob ; oc ; s7 ; t7 ; wa7 ; wb7 ; wc7 ; ŝ7 ; t̂7 ; α7
                                  ; TmplF ; TmplPF ; Tmpl ; compT ; module Inst ; W1 ; ∘,≅ ; ∘,o ; IdWk)
open import Cayley.Comparison.Support.LevelZero.Paths using (∙ᴿN ; apᴸN)

------------------------------------------------------------------------
-- The universal context over a base Z.

module UZ (Z : Con) where

  Ũ₀ : Con
  Ũ₀ = Z ▷o ▷o ▷o ▷o

  õy õa õb õc : Obj Ũ₀
  õy = oso (oso (oso oz))
  õa = oso (oso oz)
  õb = oso oz
  õc = oz

  Ũ₁ Ũ₂ Ũ₃ Ũ₄ Ũ₅ : Con
  Ũ₁ = Ũ₀ ▷ hom õy õa
  Ũ₂ = Ũ₁ ▷ hom (os õy) (os õb)
  Ũ₃ = Ũ₂ ▷ hom (os (os õy)) (os (os õc))
  Ũ₄ = Ũ₃ ▷ hom (os (os (os õb))) (os (os (os õc)))
  Ũ₅ = Ũ₄ ▷ hom (os (os (os (os õa)))) (os (os (os (os õb))))

  õ5 : Obj Ũ₀ → Obj Ũ₅
  õ5 x = os (os (os (os (os x))))

  t̃5 : Tm Ũ₅ (hom (õ5 õa) (õ5 õb))
  t̃5 = vh
  s̃5 : Tm Ũ₅ (hom (õ5 õb) (õ5 õc))
  s̃5 = wkh vh wk
  w̃c5 : Tm Ũ₅ (hom (õ5 õy) (õ5 õc))
  w̃c5 = wkh (wkh vh wk) wk
  w̃b5 : Tm Ũ₅ (hom (õ5 õy) (õ5 õb))
  w̃b5 = wkh (wkh (wkh vh wk) wk) wk
  w̃a5 : Tm Ũ₅ (hom (õ5 õy) (õ5 õa))
  w̃a5 = wkh (wkh (wkh (wkh vh wk) wk) wk) wk

  T̃₆ : Ty Ũ₅
  T̃₆ = Id (hom (õ5 õy) (õ5 õc)) (s̃5 · w̃b5) w̃c5

  Ũ₆ : Con
  Ũ₆ = Ũ₅ ▷ T̃₆

  T̃₇ : Ty Ũ₆
  T̃₇ = Id (hom (os (õ5 õy)) (os (õ5 õb))) (wkh t̃5 wk · wkh w̃a5 wk) (wkh w̃b5 wk)

  Ũ₇ : Con
  Ũ₇ = Ũ₆ ▷ T̃₇

  õ7 : Obj Ũ₀ → Obj Ũ₇
  õ7 x = os (os (õ5 x))

  s̃7 : Tm Ũ₇ (hom (õ7 õb) (õ7 õc))
  s̃7 = wkh (wkh s̃5 wk) wk
  t̃7 : Tm Ũ₇ (hom (õ7 õa) (õ7 õb))
  t̃7 = wkh (wkh t̃5 wk) wk
  w̃a7 : Tm Ũ₇ (hom (õ7 õy) (õ7 õa))
  w̃a7 = wkh (wkh w̃a5 wk) wk
  w̃b7 : Tm Ũ₇ (hom (õ7 õy) (õ7 õb))
  w̃b7 = wkh (wkh w̃b5 wk) wk
  w̃c7 : Tm Ũ₇ (hom (õ7 õy) (õ7 õc))
  w̃c7 = wkh (wkh w̃c5 wk) wk

  ŝ̃7 : Tm Ũ₇ (Id (hom (õ7 õy) (õ7 õc)) (s̃7 · w̃b7) w̃c7)
  ŝ̃7 = coe (tr≈ ([]≈ (IdWk s̃5 w̃b5 w̃c5 wk)) (IdWk (wkh s̃5 wk) (wkh w̃b5 wk) (wkh w̃c5 wk) wk)) (vz [ wk ]t)

  t̂̃7 : Tm Ũ₇ (Id (hom (õ7 õy) (õ7 õb)) (t̃7 · w̃a7) w̃b7)
  t̂̃7 = coe (IdWk (wkh t̃5 wk) (wkh w̃a5 wk) (wkh w̃b5 wk) wk) vz

  -- The associator's value at the template's word.
  T̃α : Ty Ũ₇
  T̃α = Id (hom (õ7 õy) (õ7 õc)) ((s̃7 · t̃7) · w̃a7) (s̃7 · (t̃7 · w̃a7))

  Ũ₈ : Con
  Ũ₈ = Ũ₇ ▷ T̃α

  -- The function of the template's ap.
  T̃F : Tm (Ũ₇ ▷ hom (õ7 õy) (õ7 õb)) (hom (õ7 õy) (õ7 õc) [ wk ]T)
  T̃F = coe (sym≈ hom[]) (wkh s̃7 wk · coe hom[] vz)

  T̃PF : {x : Tm Ũ₇ (hom (õ7 õy) (õ7 õb))} → T̃F ⟨ x ⟩C ≅ s̃7 · x
  T̃PF = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id])
                                       (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe)

  B̃ : Tm Ũ₇ (Id (hom (õ7 õy) (õ7 õc)) (s̃7 · (t̃7 · w̃a7)) (s̃7 · w̃b7))
  B̃ = coe (IdC refl≈ (≅→≈t (≅coe ≅∙ T̃PF)) (≅→≈t (≅coe ≅∙ T̃PF))) (apᴸ T̃F t̂̃7)

  T̃mplT : Ty Ũ₈
  T̃mplT = Id (hom (õ7 õy) (õ7 õc) [ wk ]T) (((s̃7 · t̃7) · w̃a7) [ wk ]t) (w̃c7 [ wk ]t)

  -- Its three paths over Ũ₈.
  P̃ : Tm Ũ₈ (Id (hom (õ7 õy) (õ7 õc) [ wk ]T) (((s̃7 · t̃7) · w̃a7) [ wk ]t) ((s̃7 · (t̃7 · w̃a7)) [ wk ]t))
  P̃ = coe Id[] vz
  B̃w : Tm Ũ₈ (Id (hom (õ7 õy) (õ7 õc) [ wk ]T) ((s̃7 · (t̃7 · w̃a7)) [ wk ]t) ((s̃7 · w̃b7) [ wk ]t))
  B̃w = coe Id[] (B̃ [ wk ]t)
  Ŝw : Tm Ũ₈ (Id (hom (õ7 õy) (õ7 õc) [ wk ]T) ((s̃7 · w̃b7) [ wk ]t) (w̃c7 [ wk ]t))
  Ŝw = coe Id[] (ŝ̃7 [ wk ]t)

  -- The template, with the associator's value a variable.
  opaque
    T̃mpl : Tm Ũ₈ T̃mplT
    T̃mpl = (P̃ ∙ᴿ B̃w) ∙ᴿ Ŝw

  ----------------------------------------------------------------------
  -- Instances.

  module Ĩnst {X : Con} (β : Sub X Z) (y a b c : Obj X)
              (wa : Tm X (hom y a)) (wb : Tm X (hom y b)) (wc : Tm X (hom y c))
              (s : Tm X (hom b c)) (t : Tm X (hom a b)) where

    ι₀ : Sub X Ũ₀
    ι₀ = ((((β ,o y) ,o a) ,o b) ,o c)

    ι₁ : Sub X Ũ₁
    ι₁ = ι₀ , coe (sym≈ hom[]) wa

    ι₂ : Sub X Ũ₂
    ι₂ = ι₁ , coe (sym≈ hom[]) wb

    ι₃ : Sub X Ũ₃
    ι₃ = ι₂ , coe (sym≈ hom[]) wc

    ι₄ : Sub X Ũ₄
    ι₄ = ι₃ , coe (sym≈ hom[]) s

    ι₅ : Sub X Ũ₅
    ι₅ = ι₄ , coe (sym≈ hom[]) t

    E₆ : Id (hom y c) (s · wb) wc ≈ T̃₆ [ ι₅ ]T
    E₆ = sym≈ (tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)
                                                             (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)))
                                   (≅→≈t (≅coe ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe))))

    module _ (ŝ : Tm X (Id (hom y c) (s · wb) wc)) where

      ι₆ : Sub X Ũ₆
      ι₆ = ι₅ , coe E₆ ŝ

      E₇ : Id (hom y b) (t · wa) wb ≈ T̃₇ [ ι₆ ]T
      E₇ = sym≈ (tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)
                                                               (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)))
                                     (≅→≈t (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe))))

      module _ (t̂ : Tm X (Id (hom y b) (t · wa) wb)) where

        ιC : Sub X Ũ₇
        ιC = ι₆ , coe E₇ t̂

        -- Lookups.
        Ls : s̃7 [ ιC ]t ≅ s
        Ls = W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
        Lt : t̃7 [ ιC ]t ≅ t
        Lt = W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
        Lwa : w̃a7 [ ιC ]t ≅ wa
        Lwa = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
        Lwb : w̃b7 [ ιC ]t ≅ wb
        Lwb = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
        Lwc : w̃c7 [ ιC ]t ≅ wc
        Lwc = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
        Lŝ : ŝ̃7 [ ιC ]t ≅ ŝ
        Lŝ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe
        Lt̂ : t̂̃7 [ ιC ]t ≅ t̂
        Lt̂ = ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe

        Lstw : ((s̃7 · t̃7) · w̃a7) [ ιC ]t ≅ (s · t) · wa
        Lstw = ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Ls) (≅coe ≅∙ Lt)) (≅coe ≅∙ Lwa)

        Lstw' : (s̃7 · (t̃7 · w̃a7)) [ ιC ]t ≅ s · (t · wa)
        Lstw' = ≅·[] ≅∙ ≅· (≅coe ≅∙ Ls) (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Lt) (≅coe ≅∙ Lwa))

        Lsw : (s̃7 · w̃b7) [ ιC ]t ≅ s · wb
        Lsw = ≅·[] ≅∙ ≅· (≅coe ≅∙ Ls) (≅coe ≅∙ Lwb)

        EA : Id (hom y c) ((s · t) · wa) (s · (t · wa)) ≈ T̃α [ ιC ]T
        EA = sym≈ (tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ Lstw)) (≅→≈t (≅coe ≅∙ Lstw'))))

        -- With the associator's value.
        ιA : Tm X (Id (hom y c) ((s · t) · wa) (s · (t · wa))) → Sub X Ũ₈
        ιA P = ιC , coe EA P

        -- The type of the template at the instance.
        VĨ : (P : Tm X (Id (hom y c) ((s · t) · wa) (s · (t · wa)))) → T̃mplT [ ιA P ]T ≈ Id (hom y c) ((s · t) · wa) wc
        VĨ P = tr≈ Id[] (IdC (tr≈ [∘] (tr≈ ([≈s] wk∘,) hom[]))
                             (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ Lstw))
                             (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ Lwc)))

  -- Naturality of the instances.
  module ĨN {X X' : Con} (ρ : Sub X' X) (β : Sub X Z) (β' : Sub X' Z) (bl : β ∘ ρ ≈s β')
            {y a b c : Obj X} {y' a' b' c' : Obj X'}
            (yl : y [ ρ ]o ≡ˢ y') (al : a [ ρ ]o ≡ˢ a') (bl' : b [ ρ ]o ≡ˢ b') (cl : c [ ρ ]o ≡ˢ c')
            {wa : Tm X (hom y a)} {wb : Tm X (hom y b)} {wc : Tm X (hom y c)} {s : Tm X (hom b c)} {t : Tm X (hom a b)}
            {wa' : Tm X' (hom y' a')} {wb' : Tm X' (hom y' b')} {wc' : Tm X' (hom y' c')}
            {s' : Tm X' (hom b' c')} {t' : Tm X' (hom a' b')}
            (pa : wa [ ρ ]t ≅ wa') (pb : wb [ ρ ]t ≅ wb') (pc : wc [ ρ ]t ≅ wc') (ps : s [ ρ ]t ≅ s') (pt : t [ ρ ]t ≅ t')
            {ŝ : Tm X (Id (hom y c) (s · wb) wc)} {t̂ : Tm X (Id (hom y b) (t · wa) wb)}
            {ŝ' : Tm X' (Id (hom y' c') (s' · wb') wc')} {t̂' : Tm X' (Id (hom y' b') (t' · wa') wb')}
            (pŝ : ŝ [ ρ ]t ≅ ŝ') (pt̂ : t̂ [ ρ ]t ≅ t̂') where

    private
      module I = Ĩnst β y a b c wa wb wc s t
      module I' = Ĩnst β' y' a' b' c' wa' wb' wc' s' t'

    ιCN : I.ιC ŝ t̂ ∘ ρ ≈s I'.ιC ŝ' t̂'
    ιCN = ∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,o (∘,o (∘,o (∘,o bl yl) al) bl') cl)
                                              (≅[] ≅coe ≅∙ pa ≅∙ ≅sym ≅coe))
                                        (≅[] ≅coe ≅∙ pb ≅∙ ≅sym ≅coe))
                                  (≅[] ≅coe ≅∙ pc ≅∙ ≅sym ≅coe))
                            (≅[] ≅coe ≅∙ ps ≅∙ ≅sym ≅coe))
                      (≅[] ≅coe ≅∙ pt ≅∙ ≅sym ≅coe))
                (≅[] ≅coe ≅∙ pŝ ≅∙ ≅sym ≅coe))
          (≅[] ≅coe ≅∙ pt̂ ≅∙ ≅sym ≅coe)

    ιAN : {P : Tm X (Id (hom y c) ((s · t) · wa) (s · (t · wa)))} {P' : Tm X' (Id (hom y' c') ((s' · t') · wa') (s' · (t' · wa')))}
        → P [ ρ ]t ≅ P' → I.ιA ŝ t̂ P ∘ ρ ≈s I'.ιA ŝ' t̂' P'
    ιAN pP = ∘,≅ ιCN (≅[] ≅coe ≅∙ pP ≅∙ ≅sym ≅coe)

------------------------------------------------------------------------
-- The template reads the associator only through its value at the
-- word, rooted at the base object.

open UZ ε using (Ũ₇ ; Ũ₈ ; T̃mpl ; T̃mplT ; module Ĩnst ; module ĨN)

-- The instance at U₇'s own variables.
module D = Ĩnst ε (o7 oy) (o7 oa) (o7 ob) (o7 oc) wa7 wb7 wc7 s7 t7

d₇ : Sub U₇ Ũ₇
d₇ = D.ιC ŝ7 t̂7

d₈ : Sub U₇ Ũ₈
d₈ = D.ιA ŝ7 t̂7 (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7)

-- Tmpl's body, spelled as Translation.Composition spells it, and T̃mpl's.
TmplBody : Tm U₇ (Id (hom (o7 oy) (o7 oc)) ((s7 · t7) · wa7) wc7)
TmplBody = (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7
            ∙ᴿ coe (IdC refl≈ (≅→≈t (≅coe ≅∙ TmplPF)) (≅→≈t (≅coe ≅∙ TmplPF))) (apᴸ TmplF t̂7))
           ∙ᴿ ŝ7

T̃mplBody : Tm Ũ₈ T̃mplT
T̃mplBody = (UZ.P̃ ε ∙ᴿ UZ.B̃w ε) ∙ᴿ UZ.Ŝw ε

opaque
  unfolding Tmpl UZ.T̃mpl

  Tmpl-def : Tmpl ≡ˢ TmplBody
  Tmpl-def = reflˢ

  T̃mpl-def : T̃mpl ≡ˢ T̃mplBody
  T̃mpl-def = reflˢ

≡ˢ→≅ : {Γ : Con} {A : Ty Γ} {t t' : Tm Γ A} → t ≡ˢ t' → t ≅ t'
≡ˢ→≅ reflˢ = ≅refl

module TF where

  open UZ ε using (s̃7 ; t̃7 ; w̃a7 ; w̃b7 ; w̃c7 ; ŝ̃7 ; t̂̃7 ; B̃ ; T̃F ; P̃ ; B̃w ; Ŝw ; T̃α ; õ7 ; õy ; õb ; õc)

  Ls = D.Ls ŝ7 t̂7 ; Lt = D.Lt ŝ7 t̂7 ; Lwa = D.Lwa ŝ7 t̂7 ; Lwb = D.Lwb ŝ7 t̂7 ; Lwc = D.Lwc ŝ7 t̂7
  Lŝ = D.Lŝ ŝ7 t̂7 ; Lt̂ = D.Lt̂ ŝ7 t̂7

  W8 : {A : Ty Ũ₇} {u : Tm Ũ₇ A} → u [ wk ]t [ d₈ ]t ≅ u [ d₇ ]t
  W8 = ≅[∘] ≅∙ ≅[≈s] wk∘,

  eC : hom (o7 oy) (o7 oc) ≈ hom (õ7 õy) (õ7 õc) [ wk {A = T̃α} ]T [ d₈ ]T
  eC = sym≈ (tr≈ ([]≈ hom[]) hom[])

  eu : (s7 · t7) · wa7 ≅ (((s̃7 · t̃7) · w̃a7) [ wk {A = T̃α} ]t) [ d₈ ]t
  eu = ≅sym (W8 ≅∙ D.Lstw ŝ7 t̂7)

  -- The middle path: apᴸ along d₇.
  eX : hom (o7 oy) (o7 ob) ≈ hom (õ7 õy) (õ7 õb) [ d₇ ]T
  eX = sym≈ hom[]

  eF : TmplF ≅ T̃F [ d₇ ↑ ∘ cc eX ]t
  eF = ≅coe ≅∙ ≅· (≅wkh ≅∙ ≅[] (≅sym Ls) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s wkL) ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅wkh))
                  (≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ vzL ≅∙ ≅coe))
       ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅·[])

  eap : apᴸ TmplF t̂7 ≅ apᴸ T̃F t̂̃7 [ d₇ ]t
  eap = apᴸN d₇ T̃F t̂̃7 TmplF t̂7 eX (sym≈ hom[])
             (≅→≈t (≅coe ≅∙ ≅sym (≅·[] ≅∙ ≅· (≅coe ≅∙ Lt) (≅coe ≅∙ Lwa)))) eF (≅sym Lwb) (≅sym Lt̂)

  ep : assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7
       ∙ᴿ coe (IdC refl≈ (≅→≈t (≅coe ≅∙ TmplPF)) (≅→≈t (≅coe ≅∙ TmplPF))) (apᴸ TmplF t̂7)
       ≅ (P̃ ∙ᴿ B̃w) [ d₈ ]t
  ep = ∙ᴿN d₈ P̃ B̃w _ _ eC eu (≅→≈t (≅coe ≅∙ ≅sym (W8 ≅∙ D.Lstw' ŝ7 t̂7))) (≅sym (W8 ≅∙ D.Lsw ŝ7 t̂7))
           (≅sym (≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe))
           (≅coe ≅∙ eap ≅∙ ≅sym (≅[] ≅coe ≅∙ W8 ≅∙ ≅[] ≅coe))

  body : TmplBody ≅ T̃mplBody [ d₈ ]t
  body = ∙ᴿN d₈ (P̃ ∙ᴿ B̃w) Ŝw _ ŝ7 eC eu (≅→≈t (≅coe ≅∙ ≅sym (W8 ≅∙ D.Lsw ŝ7 t̂7))) (≅sym (W8 ≅∙ Lwc)) ep
             (≅sym (≅[] ≅coe ≅∙ W8 ≅∙ Lŝ))

tmplFact : Tmpl ≅ T̃mpl [ d₈ ]t
tmplFact = ≡ˢ→≅ Tmpl-def ≅∙ TF.body ≅∙ ≅[] (≡ˢ→≅ (symˢ T̃mpl-def))

------------------------------------------------------------------------
-- compT reads its base only through the associator at its word.

-- Lookups through Translation.Composition's instance.
module IL {X : Con} (bs : Sub X ℬ) (y a b c : Obj X)
          (wa : Tm X (hom y a)) (wb : Tm X (hom y b)) (wc : Tm X (hom y c))
          (s : Tm X (hom b c)) (t : Tm X (hom a b))
          (ŝ : Tm X (Id (hom y c) (s · wb) wc)) (t̂ : Tm X (Id (hom y b) (t · wa) wb)) where

  ι : Sub X U₇
  ι = Inst.ιC bs y a b c wa wb wc s t ŝ t̂

  Ls : s7 [ ι ]t ≅ s
  Ls = W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
  Lt : t7 [ ι ]t ≅ t
  Lt = W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
  Lwa : wa7 [ ι ]t ≅ wa
  Lwa = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
  Lwb : wb7 [ ι ]t ≅ wb
  Lwb = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
  Lwc : wc7 [ ι ]t ≅ wc
  Lwc = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
  Lŝ : ŝ7 [ ι ]t ≅ ŝ
  Lŝ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe
  Lt̂ : t̂7 [ ι ]t ≅ t̂
  Lt̂ = ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe

  -- The associator's value at the instance: α of bs at the word
  -- (a, b, c, s, t, y, wa), rooted at y.
  EP : Id (hom (o7 oy) (o7 oc)) ((s7 · t7) · wa7) (s7 · (t7 · wa7)) [ ι ]T ≈ Id (hom y c) ((s · t) · wa) (s · (t · wa))
  EP = tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Ls) (≅coe ≅∙ Lt)) (≅coe ≅∙ Lwa)))
                           (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Ls) (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Lt) (≅coe ≅∙ Lwa)))))

  P : Tm X (Id (hom y c) ((s · t) · wa) (s · (t · wa)))
  P = coe EP (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7 [ ι ]t)

  -- The template's instance without the base.
  ιS : Sub X Ũ₈
  ιS = Ĩnst.ιA ε y a b c wa wb wc s t ŝ t̂ P

  -- d₈ after Translation.Composition's instance is ιS.
  module N = ĨN ι ε ε εη {o7 oy} {o7 oa} {o7 ob} {o7 oc} {y} {a} {b} {c} reflˢ reflˢ reflˢ reflˢ
                {wa7} {wb7} {wc7} {s7} {t7} {wa} {wb} {wc} {s} {t} Lwa Lwb Lwc Ls Lt
                {ŝ7} {t̂7} {ŝ} {t̂} Lŝ Lt̂

  K : d₈ ∘ ι ≈s ιS
  K = N.ιAN {assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7} {P} (≅sym ≅coe)

  -- The template at Translation.Composition's instance is T̃mpl at ιS.
  tmplSup : Tmpl [ ι ]t ≅ T̃mpl [ ιS ]t
  tmplSup = ≅[] tmplFact ≅∙ ≅[∘] ≅∙ ≅[≈s] K

module Sup {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
           (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
           (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T)) where

  open IL bs y (a [ p ]o) (b [ p ]o) (c [ p ]o) wa wb wc (coe hom[] (s [ p ]t)) (coe hom[] (t [ p ]t))
          (coe (homAtG p y wb wc (s [ p ]t)) ŝ) (coe (homAtG p y wa wb (t [ p ]t)) t̂) public

  opaque
    unfolding compT

    compT-sup : compT s t p y bs wa wb wc ŝ t̂ ≅ T̃mpl [ ιS ]t
    compT-sup = ≅coe ≅∙ tmplSup
