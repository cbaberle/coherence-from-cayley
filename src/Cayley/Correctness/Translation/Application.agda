{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Applying a term to all the variables of a word, one binder at a time,
-- agrees with applying it along the translated word pulled back to another
-- context.
--
-- appL m P t applies t : ΠW m B [ P ] to the word's variables, pushing the
-- substitution one binder at a time (Πo[], Π[], then the context conversion
-- of the letter), in the same order as the translated Π-types are evaluated
-- in Translation.PulledBackTelescope (LayerO, LayerL).  So against the
-- telescope's application appPB, each layer differs only by a substitution
-- equality (OLay, LLay), and appPBL compares the two along the whole word,
-- given the agreement of the substitutions (natω).  (unlam in Syntax.Base
-- does not commute with a coercion along an arbitrary conversion of Π-types,
-- only along ΠC; so the codomain conversions are explicit: unlamo≅, unlam≅.)
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Application where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (≈soV)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.TelescopeToChain using (ωo ; ωl ; ω ; fω ; module Orig ; module OrigStep)

------------------------------------------------------------------------
-- Application, one binder at a time.

-- Through an object binder.
lo : {X Z : Con} {C : Ty (X ▷o)} (L : Sub Z X) → Tm Z (Πo C [ L ]T) → Tm (Z ▷o) (C [ L ↑o ]T)
lo L t = unlamo (coe Πo[] t)

-- Through a letter binder, with the letter's type converted.
ll : {X Z : Con} {A : Ty X} {C : Ty (X ▷ A)} (L : Sub Z X) {A₀ : Ty Z} (e : A₀ ≈ A [ L ]T)
   → Tm Z (Π A C [ L ]T) → Tm (Z ▷ A₀) (C [ L ↑ ∘ cc e ]T)
ll L e t = coe [∘] (unlam (coe Π[] t) [ cc e ]t)

-- Along a word.
appL : {Γ Y₀ : Con} (m : ℕᵉ) {B : Ty (Γ ▷W m)} (P : Sub Y₀ Γ)
     → Tm Y₀ (ΠW m B [ P ]T) → Tm (Y₀ ▷W m) (B [ liftW m P ]T)
appL zero P t =
  ll ((P ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[])
     (ll (P ↑o ↑o ↑o) (sym≈ hom[]) (lo (P ↑o ↑o) (lo (P ↑o) (lo P t))))
appL (suc m) P t = ll (liftW m P ↑o) (eW m P) (lo (liftW m P) (appL m P t))

-- A cell, as a variable, applied to its word.
appVL : {Γ : Con} (m : ℕᵉ) {B : Ty (Γ ▷W m)} → Tm (Γ ▷ ΠW m B ▷W m) (B [ liftW m wk ]T)
appVL m = appL m wk vz

------------------------------------------------------------------------
-- Generic facts.

↑o∘↑o : {Γ Δ Θ : Con} {A : Sub Δ Γ} {B : Sub Θ Δ} → (A ↑o) ∘ (B ↑o) ≈s (A ∘ B) ↑o
↑o∘↑o = ≈soV (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘ ∙s ∘C refl≈s wko∘↑o ∙s sym≈s ∘∘ ∙s sym≈s wko∘↑o) reflˢ

↑oC : {Γ Δ : Con} {A A' : Sub Δ Γ} → A ≈s A' → A ↑o ≈s A' ↑o
↑oC e = ≈soV (wko∘↑o ∙s ∘C e refl≈s ∙s sym≈s wko∘↑o) reflˢ

wk↑↑ : {Γ Δ Θ : Con} {A : Ty Γ} {L : Sub Δ Γ} {M : Sub Θ Δ}
     → wk ∘ ((_↑ {A = A} L) ∘ (_↑ {A = A [ L ]T} M)) ≈s (L ∘ M) ∘ wk
wk↑↑ = sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘

-- unlamo and unlam up to coercion, with the codomain conversion explicit.
unlamo≅ : {Γ : Con} {C₁ C₂ : Ty (Γ ▷o)} {s : Tm Γ (Πo C₁)} {t : Tm Γ (Πo C₂)}
        → C₁ ≈ C₂ → s ≅ t → unlamo s ≅ unlamo t
unlamo≅ E p = E ,≅ tr≈t (sym≈t (unlamo-ΠoC E)) (unlamoC (tr≈t (coe-irr (ΠoC E) (tyeq p)) (tmeq p)))

unlam≅ : {Γ : Con} {A₁ A₂ : Ty Γ} {C₁ : Ty (Γ ▷ A₁)} {C₂ : Ty (Γ ▷ A₂)} {s : Tm Γ (Π A₁ C₁)} {t : Tm Γ (Π A₂ C₂)}
         (d : A₁ ≈ A₂) (E : C₁ ≈ C₂ [ wk , coe ([]≈ d) vz ]T)
       → s ≅ t → unlam s [ wk , coe ([]≈ (sym≈ d)) vz ]t ≅ unlam t
unlam≅ d E p =
  e' ,≅ tr≈t (sym≈t (unlam-ΠC d E e')) (unlamC (tr≈t (coe-irr (ΠC d E) (tyeq p)) (tmeq p)))
  where e' = tr≈ ([]≈ E) (tr≈ [∘] (tr≈ ([≈s] cc-inv) [id]))

------------------------------------------------------------------------
-- One layer of the application against one layer of the telescope.

module OLay {Γ' Z₀ : Con} (b' : PB Γ') (L : Sub Z₀ Γ') (ω' : Sub (Y b') Z₀)
            (nL : L ∘ ω' ≈s σ b' ∘ p' b') where

  Q : (L ↑o) ∘ (ω' ↑o) ≈s (σ b' ↑o) ∘ (p' b' ↑o)
  Q = ↑o∘↑o ∙s ↑oC nL ∙s sym≈s ↑o∘↑o

  -- The next layer's agreement.
  nLo : (L ↑o) ∘ ωo b' ω' ≈s σ (PBo b') ∘ p' (PBo b')
  nLo = sym≈s ∘∘ ∙s ∘C Q refl≈s ∙s ∘∘

  lay : {B' : Ty (Γ' ▷o)} (Yt : Tm Z₀ (Πo B' [ L ]T)) (X : Tm (Y b') (Πo B' [ 𝒞p Γ' ]T [ ρ b' ]T))
      → Yt [ ω' ]t ≅ X → lo L Yt [ ωo b' ω' ]t ≅ LayerO.f₂ b' B' X
  lay Yt X h =
    ≅sym ≅[∘] ≅∙ ≅[] (≈t→≅ unlamo[])
    ≅∙ ≅[] (unlamo≅ ([]sq Q) (≅coe ≅∙ ≅[] ≅coe ≅∙ h ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
    ≅∙ ≅sym ≅coe

module LLay {Γ' Z₀ : Con} (b' : PB Γ') {A : Ty Γ'} (L : Sub Z₀ Γ') {A₀ : Ty Z₀}
            (eL : A₀ ≈ A [ L ]T) (ω' : Sub (Y b') Z₀) (eω : A [ σ b' ]T [ p' b' ]T ≈ A₀ [ ω' ]T)
            (nL : L ∘ ω' ≈s σ b' ∘ p' b') where

  d : A [ L ]T [ ω' ]T ≈ A [ σ b' ]T [ p' b' ]T
  d = []sq nL

  -- The lifted agreement, over the converted letter.
  Q' : (_↑ {A = A} L) ∘ (_↑ {A = A [ L ]T} ω') ≈s ((_↑ {A = A} (σ b')) ∘ (_↑ {A = A [ σ b' ]T} (p' b'))) ∘ cc d
  Q' = ≈sV (wk↑↑ ∙s ∘C nL refl≈s
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk↑↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
           (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑) ≅∙ ≅vzcc))

  E : {B' : Ty (Γ' ▷ A)} → B' [ L ↑ ]T [ ω' ↑ ]T ≈ B' [ σ b' ↑ ]T [ p' b' ↑ ]T [ wk , coe ([]≈ d) vz ]T
  E = tr≈ [∘] (tr≈ ([≈s] Q') (tr≈ (sym≈ [∘]) ([]≈ (sym≈ [∘]))))

  -- The letter's conversion moved past ω's lift.
  R₀ : cc eL ∘ (_↑ {A = A₀} ω' ∘ cc eω) ≈s (_↑ {A = A [ L ]T} ω') ∘ cc (sym≈ d)
  R₀ = ≈sV (wkcc ∙s sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
           (vzcc∘ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))

  -- The next layer's agreement.
  nLl : (L ↑ ∘ cc eL) ∘ ωl A b' ω' eω ≈s σ (PBl A b') ∘ p' (PBl A b')
  nLl = sym≈s ∘∘ ∙s ∘C (∘∘ ∙s ∘C refl≈s R₀ ∙s sym≈s ∘∘ ∙s ∘C Q' refl≈s ∙s ∘∘ ∙s ∘C refl≈s cc-inv ∙s ∘id)
                        refl≈s
        ∙s ∘∘

  lay : {B' : Ty (Γ' ▷ A)} (Yt : Tm Z₀ (Π A B' [ L ]T)) (X : Tm (Y b') (Π A B' [ 𝒞p Γ' ]T [ ρ b' ]T))
      → Yt [ ω' ]t ≅ X → ll L eL Yt [ ωl A b' ω' eω ]t ≅ LayerL.f₂ b' A B' X
  lay Yt X h =
    ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C R₀ refl≈s) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘])
    ≅∙ ≅[] (≅[] (≈t→≅ unlam[]))
    ≅∙ ≅[] (unlam≅ d E (≅coe ≅∙ ≅[] ≅coe ≅∙ h ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
    ≅∙ ≅sym ≅coe

------------------------------------------------------------------------
-- Along the word.

module _ {Γ : Con} where

  -- The lifted substitution against the telescope's.
  natω : (m : ℕᵉ) (b : PB Γ) (P : Sub (Y b) Γ) → P ≈s σ b ∘ p' b
       → liftW m P ∘ ω m b ≈s σ (PBW m b) ∘ p' (PBW m b)
  natω zero b P nP = n₅
    where
      n₁ = OLay.nLo b P id (∘id ∙s nP)
      n₂ = OLay.nLo (PBo b) (P ↑o) (ωo b id) n₁
      n₃ = OLay.nLo (PBo (PBo b)) (P ↑o ↑o) (ωo (PBo b) (ωo b id)) n₂
      n₄ = LLay.nLl (Orig.b₃ b) (P ↑o ↑o ↑o) (sym≈ hom[]) (Orig.ω₃ b) (Orig.eg b) n₃
      n₅ = LLay.nLl (PBl _ (Orig.b₃ b)) ((P ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) (Orig.ω₄ b) (Orig.ef b) n₄
  natω (suc m) b P nP =
    LLay.nLl (PBo (PBW m b)) (liftW m P ↑o) (eW m P) (ωo (PBW m b) (ω m b)) (OrigStep.eh b m (ω m b) (fω m b))
             (OLay.nLo (PBW m b) (liftW m P) (ω m b) (natω m b P nP))

  -- The two applications agree.
  appPBL : (m : ℕᵉ) (b : PB Γ) (B : Ty (Γ ▷W m)) (P : Sub (Y b) Γ) (nP : P ≈s σ b ∘ p' b)
           (t : Tm (Y b) (ΠW m B [ P ]T)) (f : Tm (Y b) (ΠW m B [ 𝒞p Γ ]T [ ρ b ]T))
         → t ≅ f → appL m P t [ ω m b ]t ≅ appPB m b B f
  appPBL zero b B P nP t f h = p₅
    where
      n₀ = ∘id ∙s nP
      n₁ = OLay.nLo b P id n₀
      n₂ = OLay.nLo (PBo b) (P ↑o) (ωo b id) n₁
      n₃ = OLay.nLo (PBo (PBo b)) (P ↑o ↑o) (ωo (PBo b) (ωo b id)) n₂
      n₄ = LLay.nLl (Orig.b₃ b) (P ↑o ↑o ↑o) (sym≈ hom[]) (Orig.ω₃ b) (Orig.eg b) n₃
      p₁ = OLay.lay b P id n₀ t f (≅[id] ≅∙ h)
      p₂ = OLay.lay (PBo b) (P ↑o) (ωo b id) n₁ _ _ p₁
      p₃ = OLay.lay (PBo (PBo b)) (P ↑o ↑o) (ωo (PBo b) (ωo b id)) n₂ _ _ p₂
      p₄ = LLay.lay (Orig.b₃ b) (P ↑o ↑o ↑o) (sym≈ hom[]) (Orig.ω₃ b) (Orig.eg b) n₃ _ _ p₃
      p₅ = LLay.lay (PBl _ (Orig.b₃ b)) ((P ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) (Orig.ω₄ b) (Orig.ef b) n₄
                    _ _ p₄
  appPBL (suc m) b B P nP t f h =
    LLay.lay (PBo (PBW m b)) (liftW m P ↑o) (eW m P) (ωo (PBW m b) (ω m b)) (OrigStep.eh b m (ω m b) (fω m b))
             (OLay.nLo (PBW m b) (liftW m P) (ω m b) (natω m b P nP)) _ _
             (OLay.lay (PBW m b) (liftW m P) (ω m b) (natω m b P nP) _ _ (appPBL m b _ P nP t f h))
