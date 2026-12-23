{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- Lemmas for the translation of conversions: substitutions into an extended
-- context are compared componentwise, conversions of contexts compose, and
-- translated conversions satisfy the groupoid laws.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.ConversionLemmas where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic

-- Substitutions into an extended context agree when their weakenings
-- and their last components do.
≈sV : {Θ Ξ : Con} {B : Ty Ξ} {σ₁ σ₂ : Sub Θ (Ξ ▷ B)}
    → wk ∘ σ₁ ≈s wk ∘ σ₂ → vz [ σ₁ ]t ≅ vz [ σ₂ ]t → σ₁ ≈s σ₂
≈sV e p = spair ∙s ,C≅ e (≅coe ≅∙ p ≅∙ ≅sym ≅coe) ∙s sym≈s spair

-- Context conversions compose.
cc∘cc : {Γ : Con} {A B C : Ty Γ} {d : A ≈ B} {d' : B ≈ C} {d'' : A ≈ C} → cc d' ∘ cc d ≈s cc d''
cc∘cc = ,∘ ∙s ,C≅ wk∘, (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vzcc ≅∙ ≅sym ≅coe)

wkcc : {Γ Θ : Con} {A B : Ty Γ} {d : A ≈ B} {τ : Sub Θ (Γ ▷ A)} → wk ∘ (cc d ∘ τ) ≈s wk ∘ τ
wkcc = sym≈s ∘∘ ∙s ∘C wk∘, refl≈s

vzcc∘ : {Γ Θ : Con} {A B : Ty Γ} {d : A ≈ B} {τ : Sub Θ (Γ ▷ A)} → vz [ cc d ∘ τ ]t ≅ vz [ τ ]t
vzcc∘ = ≅sym ≅[∘] ≅∙ ≅[] ≅vzcc

-- Lifts along a conversion of the last type.
wkL : {Γ Δ : Con} {A : Ty Γ} {ρ : Sub Δ Γ} {X : Ty Δ} {u : Tm (Δ ▷ X) (A [ ρ ]T [ wk ]T)}
    → wk ∘ (ρ ↑ ∘ (wk , u)) ≈s ρ ∘ wk
wkL = sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,

vzL : {Γ Δ : Con} {A : Ty Γ} {ρ : Sub Δ Γ} {X : Ty Δ} {u : Tm (Δ ▷ X) (A [ ρ ]T [ wk ]T)}
    → vz [ ρ ↑ ∘ (wk , u) ]t ≅ u
vzL = ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz

------------------------------------------------------------------------
-- Translated conversions of types: T ≈ T' [ cc d ], for T over X ▷ A
-- and T' over X ▷ B.

module _ {X : Con} where

  reflC : {A : Ty X} {T : Ty (X ▷ A)} {d : A ≈ A} → T ≈ T [ cc d ]T
  reflC = tr≈ (sym≈ [id]) ([≈s] (sym≈s (cc≈ ∙s cc-id)))

  symC : {A B : Ty X} {T : Ty (X ▷ A)} {T' : Ty (X ▷ B)} {d : A ≈ B} {d' : B ≈ A}
       → T ≈ T' [ cc d ]T → T' ≈ T [ cc d' ]T
  symC E = sym≈ (tr≈ ([]≈ E) (tr≈ [∘] (tr≈ ([≈s] cc-inv) [id])))

  trC : {A B C : Ty X} {T : Ty (X ▷ A)} {T' : Ty (X ▷ B)} {T'' : Ty (X ▷ C)}
        {d : A ≈ B} {d' : B ≈ C} {d'' : A ≈ C}
      → T ≈ T' [ cc d ]T → T' ≈ T'' [ cc d' ]T → T ≈ T'' [ cc d'' ]T
  trC E E' = tr≈ E (tr≈ ([]≈ E') (tr≈ [∘] ([≈s] cc∘cc)))

------------------------------------------------------------------------
-- Objects.  Object substitution is computed, so conversions of
-- substitutions hold on objects strictly (oConv); terms of hom types
-- over strictly equal objects are compared by matching.

oConv : {Δ Γ : Con} {σ τ : Sub Δ Γ} → σ ≈s τ → (x : Obj Γ) → x [ σ ]o ≡ˢ x [ τ ]o
oConv refl≈s x = reflˢ
oConv (sym≈s e) x = symˢ (oConv e x)
oConv (tr≈s e e') x = oConv e x ∙ˢ oConv e' x
oConv (∘C {σ' = σ'} {τ = τ} e e') x = apˢ (_[ τ ]o) (oConv e x) ∙ˢ oConv e' (x [ σ' ]o)
oConv id∘ x = reflˢ
oConv ∘id x = reflˢ
oConv ∘∘ x = reflˢ
oConv wk∘, x = reflˢ
oConv wko∘,o x = reflˢ
oConv ,∘ (os x) = reflˢ
oConv ,o∘ oz = reflˢ
oConv ,o∘ (oso x) = reflˢ
oConv η (os x) = reflˢ
oConv ηo oz = reflˢ
oConv ηo (oso x) = reflˢ
oConv εη ()
oConv (,C e p) (os x) = oConv e x
oConv (,oC e) oz = reflˢ
oConv (,oC e) (oso x) = oConv e x
oConv ↑-def (os x) = reflˢ
oConv ↑o-def oz = reflˢ
oConv ↑o-def (oso x) = reflˢ
oConv (reflV≈ E) (os (os x)) = reflˢ

,oˢ : {Γ Δ : Con} {σ : Sub Δ Γ} {o o' : Obj Δ} → o ≡ˢ o' → (σ ,o o) ≈s (σ ,o o')
,oˢ reflˢ = refl≈s

≅substh : {Γ : Con} {a a' b b' : Obj Γ} (p : a ≡ˢ a') (q : b ≡ˢ b') {t : Tm Γ (hom a b)} → substh p q t ≅ t
≅substh reflˢ reflˢ = ≅refl

-- Composition, over strictly equal objects.
≅·ˢ : {Γ : Con} {a b c a' b' c' : Obj Γ} → a ≡ˢ a' → b ≡ˢ b' → c ≡ˢ c'
    → {s : Tm Γ (hom b c)} {s' : Tm Γ (hom b' c')} {t : Tm Γ (hom a b)} {t' : Tm Γ (hom a' b')}
    → s ≅ s' → t ≅ t' → s · t ≅ s' · t'
≅·ˢ reflˢ reflˢ reflˢ p q = ≅· p q

-- Hom types over strictly equal objects are convertible.
homˢ : {Γ : Con} {a a' b b' : Obj Γ} → a ≡ˢ a' → b ≡ˢ b' → hom a b ≈ hom a' b'
homˢ reflˢ reflˢ = refl≈

------------------------------------------------------------------------
-- J along a morphism of based path spaces over ρ (JN), with the
-- morphism κ built from conversions of the type and the base point.

module JNM {X X' : Con} (ρ : Sub X' X) {A : Ty X} (a : Tm X A) {A' : Ty X'} (a' : Tm X' A')
           (eA : A' ≈ A [ ρ ]T) (ea : coe eA a' ≈t a [ ρ ]t) where

  Xc : A' [ wk ]T [ wk {A = IdV A' a'} ]T ≈ A [ ρ ∘ (wk ∘ wk {A = IdV A' a'}) ]T
  Xc = tr≈ ([]≈ ([]≈ eA)) [∘]₃

  κ₁ : Sub (X' ▷ A' ▷ IdV A' a') (X ▷ A)
  κ₁ = ρ ∘ (wk ∘ wk) , coe Xc (vz [ wk ]t)

  pa : a' ≅ a [ ρ ]t
  pa = ≅sym ≅coe ≅∙ ≈t→≅ ea

  Yc : IdV A' a' [ wk ]T ≈ IdV A a [ κ₁ ]T
  Yc = tr≈ IdV[] (tr≈ (IdC (tr≈ (sym≈ [∘]) (tr≈ Xc ([≈s] (sym≈s wk∘,))))
                           (≅→≈t (≅coe ≅∙ ≅[] pa ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s wk∘,)))
                           (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅vz ≅∙ ≅coe))))
                      (sym≈ IdV[]))

  κ : Sub (X' ▷ A' ▷ IdV A' a') (X ▷ A ▷ IdV A a)
  κ = κ₁ , coe Yc vz

  VRg : {Γ : Con} {B : Ty Γ} {b : Tm Γ B} → vz [ reflV b ]t ≅ rfl b
  VRg = ≅[≈s] (reflV≈ IdV-at) ≅∙ ≅vz ≅∙ ≅coe

  κR : κ ∘ reflV a' ≈s reflV a ∘ ρ
  κR = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
            ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘reflV ∙s wk∘,) ∙s ∘id
                    ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
                   (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘reflV ≅∙ ≅vz ≅∙ ≅coe ≅∙ pa
                    ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘reflV refl≈s))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ VRg ≅∙ ≅rfl pa
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] VRg ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe))

  -- J along κ, up to coercion.
  Jκ : {C : Ty (X ▷ A ▷ IdV A a)} {d : Tm X (C [ reflV a ]T)}
       {C' : Ty (X' ▷ A' ▷ IdV A' a')} {d' : Tm X' (C' [ reflV a' ]T)}
     → (eC : C' ≈ C [ κ ]T) → d' ≅ d [ ρ ]t → J C' d' ≅ J C d [ κ ]t
  Jκ eC pd = ≅sym ≅coe ≅∙ ≈t→≅ (JN eA ea Xc Yc eC (tr≈ ([]≈ eC) (tr≈ [∘] (tr≈ ([≈s] κR) (sym≈ [∘]))))
                                    (≅→≈t (≅coe ≅∙ pd)))

------------------------------------------------------------------------
-- The translated identity type is natural: along ρ, with conversions
-- of the type, the endpoints, the family and the translated endpoints.

module IdTrN {X X' : Con} (ρ : Sub X' X) {A : Ty X} (T : Ty (X ▷ A)) (s t : Tm X A)
             (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T))
             {A' : Ty X'} (T' : Ty (X' ▷ A')) (s' t' : Tm X' A')
             (ŝ' : Tm X' (T' [ ⟨ s' ⟩ ]T)) (t̂' : Tm X' (T' [ ⟨ t' ⟩ ]T))
             (eA : A' ≈ A [ ρ ]T) (es : coe eA s' ≈t s [ ρ ]t) (et : coe eA t' ≈t t [ ρ ]t)
             (eT : T' ≈ T [ ρ ↑ ∘ cc eA ]T) (pŝ : ŝ' ≅ ŝ [ ρ ]t) (pt̂ : t̂' ≅ t̂ [ ρ ]t) where

  module I = IdTr T s t ŝ t̂
  module I' = IdTr T' s' t' ŝ' t̂'
  module Ms = JNM ρ s s' eA es
  module Mt = JNM ρ t t' eA et

  ps : s' ≅ s [ ρ ]t
  ps = ≅sym ≅coe ≅∙ ≈t→≅ es

  pt : t' ≅ t [ ρ ]t
  pt = ≅sym ≅coe ≅∙ ≈t→≅ et

  -- The lift of ρ to the path variable.
  EY : Id A' s' t' [ wk {A = Id A' s' t'} ]T ≈ Id A s t [ ρ ∘ wk {A = Id A' s' t'} ]T
  EY = tr≈ Id[] (sym≈ (tr≈ Id[] (IdC (tr≈ (sym≈ [∘]) ([]≈ (sym≈ eA)))
                                     (≅→≈t (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ps)))
                                     (≅→≈t (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym pt))))))

  ρY : Sub I'.Y I.Y
  ρY = ρ ∘ wk , coe EY vz

  -- Lifts of ρ, compared.
  WL : wk ∘ ((ρ ↑ ∘ cc eA) ∘ (⟨ s' ⟩ ∘ wk {A = Id A' s' t'})) ≈s ρ ∘ wk
  WL = sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘)

  Sq : ⟨ s ⟩ ∘ (wk ∘ ρY) ≈s (ρ ↑ ∘ cc eA) ∘ (⟨ s' ⟩ ∘ wk)
  Sq = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘ ∙s wk∘, ∙s sym≈s WL)
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ps)
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))

  eTy : T [ ⟨ s ⟩ ]T [ wk ]T [ ρY ]T ≈ T' [ ⟨ s' ⟩ ]T [ wk ]T
  eTy = tr≈ [∘]₃ (tr≈ ([≈s] Sq) (sym≈ (tr≈ ([]≈ ([]≈ eT)) [∘]₃)))

  -- The inverse path.
  Sτ : I.τ ∘ ρY ≈s Ms.κ ∘ I'.τ
  Sτ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
            ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s wk∘,
                    ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,)))
                   (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym pt)
                    ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz))
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
           (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe))

  Psym : I.symπ [ ρY ]t ≅ I'.symπ
  Psym = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] Sτ ≅∙ ≅sym ≅[∘]
         ≅∙ ≅[] (≅sym (Ms.Jκ
              (sym≈ (tr≈ Id[] (IdC (tr≈ [∘] (tr≈ ([≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,)) (tr≈ (sym≈ [∘]) ([]≈ (sym≈ eA)))))
                                   (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe))
                                   (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) ≅∙ ≅sym ≅[∘]
                                          ≅∙ ≅[] (≅sym ps))))))
              (≅coe ≅∙ ≅rfl ps ≅∙ ≅sym (≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe))))
         ≅∙ ≅sym ≅coe

  -- The transported endpoint.
  Sτ' : I.τ' ∘ ρY ≈s Mt.κ ∘ I'.τ'
  Sτ' = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
             ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s wk∘,
                     ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,)))
                    (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ps)
                     ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz))
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
            (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ Psym
             ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe))

  Ptπ : I.tπ [ ρY ]t ≅ I'.tπ
  Ptπ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] Sτ' ≅∙ ≅sym ≅[∘]
        ≅∙ ≅[] (≅sym (Mt.Jκ
             (tr≈ ([]≈ eT) (tr≈ [∘] (tr≈ ([≈s] (≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s sym≈s wk∘,)
                                                     (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅sym (≅vz ≅∙ ≅coe))
                                                ∙s sym≈s wk∘,))
                                         (sym≈ [∘]))))
             (≅coe ≅∙ pt̂ ≅∙ ≅sym (≅[] ≅coe))))
        ≅∙ ≅sym ≅coe

  nat : I'.IdT ≈ I.IdT [ ρY ]T
  nat = sym≈ (tr≈ ([]≈ I.IdT-β) (tr≈ Id[] (tr≈ (IdC eTy (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym pŝ)))
                                                    (≅→≈t (≅coe ≅∙ Ptπ)))
                                          (sym≈ I'.IdT-β))))

------------------------------------------------------------------------
-- The clauses of the translation of conversions for identity types,
-- generically (so that the translated pieces are variables).

-- IdC: along a conversion of the type and the endpoints.
IdCtr : {X : Con} {A₀ B₀ : Ty X} (T : Ty (X ▷ A₀)) (T' : Ty (X ▷ B₀))
        {s₀ t₀ : Tm X A₀} {s₀' t₀' : Tm X B₀}
        {ŝ : Tm X (T [ ⟨ s₀ ⟩ ]T)} {t̂ : Tm X (T [ ⟨ t₀ ⟩ ]T)}
        {ŝ' : Tm X (T' [ ⟨ s₀' ⟩ ]T)} {t̂' : Tm X (T' [ ⟨ t₀' ⟩ ]T)}
        {K K' : Ty X} (cK : K ≈ Id A₀ s₀ t₀) (cK' : K' ≈ Id B₀ s₀' t₀') (dK : K ≈ K')
        (eA : A₀ ≈ B₀) (es : coe eA s₀ ≈t s₀') (et : coe eA t₀ ≈t t₀')
        {d : A₀ ≈ B₀} (eT : T ≈ T' [ cc d ]T) (pŝ : ŝ ≅ ŝ') (pt̂ : t̂ ≅ t̂')
      → IdTr.IdT T s₀ t₀ ŝ t̂ [ cc cK ]T ≈ IdTr.IdT T' s₀' t₀' ŝ' t̂' [ cc cK' ]T [ cc dK ]T
IdCtr T T' {s₀} {t₀} {s₀'} {t₀'} {ŝ} {t̂} {ŝ'} {t̂'} cK cK' dK eA es et eT pŝ pt̂ =
  tr≈ ([]≈ N.nat)
      (tr≈ [∘] (tr≈ ([≈s] (≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s id∘ ∙s wk∘, ∙s sym≈s (wkcc ∙s wk∘,))
                              (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vzcc ≅∙ ≅sym (vzcc∘ ≅∙ ≅vzcc))))
                    (sym≈ [∘])))
  where
    module N = IdTrN id T' s₀' t₀' ŝ' t̂' T s₀ t₀ ŝ t̂
                     (tr≈ eA (sym≈ [id]))
                     (≅→≈t (≅coe ≅∙ ≅sym ≅coe ≅∙ ≈t→≅ es ≅∙ ≅sym ≅[id]))
                     (≅→≈t (≅coe ≅∙ ≅sym ≅coe ≅∙ ≈t→≅ et ≅∙ ≅sym ≅[id]))
                     (tr≈ eT ([≈s] (≈sV (wk∘, ∙s sym≈s (wkL ∙s id∘)) (≅vzcc ≅∙ ≅sym (vzL ≅∙ ≅coe)))))
                     (pŝ ≅∙ ≅sym ≅[id]) (pt̂ ≅∙ ≅sym ≅[id])

-- Id[]: along a substitution ρ, the translated family being substituted.
IdSubtr : {X X' : Con} (ρ : Sub X' X) {A₀ : Ty X} (T : Ty (X ▷ A₀)) {A₀' : Ty X'} (eA : A₀' ≈ A₀ [ ρ ]T)
          {s₀ t₀ : Tm X A₀} {s₀' t₀' : Tm X' A₀'}
          {ŝ : Tm X (T [ ⟨ s₀ ⟩ ]T)} {t̂ : Tm X (T [ ⟨ t₀ ⟩ ]T)}
          {ŝ' : Tm X' (T [ ρ ↑ ∘ cc eA ]T [ ⟨ s₀' ⟩ ]T)} {t̂' : Tm X' (T [ ρ ↑ ∘ cc eA ]T [ ⟨ t₀' ⟩ ]T)}
          {K : Ty X} {K' K'' : Ty X'} (cK : K ≈ Id A₀ s₀ t₀) (eK : K' ≈ K [ ρ ]T)
          (cK'' : K'' ≈ Id A₀' s₀' t₀') (dK : K' ≈ K'')
          (es : coe eA s₀' ≈t s₀ [ ρ ]t) (et : coe eA t₀' ≈t t₀ [ ρ ]t) (pŝ : ŝ' ≅ ŝ [ ρ ]t) (pt̂ : t̂' ≅ t̂ [ ρ ]t)
        → IdTr.IdT T s₀ t₀ ŝ t̂ [ cc cK ]T [ ρ ↑ ∘ cc eK ]T
          ≈ IdTr.IdT (T [ ρ ↑ ∘ cc eA ]T) s₀' t₀' ŝ' t̂' [ cc cK'' ]T [ cc dK ]T
IdSubtr ρ T eA {s₀} {t₀} {s₀'} {t₀'} {ŝ} {t̂} {ŝ'} {t̂'} cK eK cK'' dK es et pŝ pt̂ =
  tr≈ [∘] (tr≈ ([≈s] (≈sV (wkcc ∙s wkL ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wk∘,)))
                          (vzcc∘ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ ≅vzcc))))
               (sym≈ (tr≈ ([]≈ ([]≈ N.nat)) [∘]₃)))
  where
    module N = IdTrN ρ T s₀ t₀ ŝ t̂ (T [ ρ ↑ ∘ cc eA ]T) s₀' t₀' ŝ' t̂' eA es et refl≈ pŝ pt̂
