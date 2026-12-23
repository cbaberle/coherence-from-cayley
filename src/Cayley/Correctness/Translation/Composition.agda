{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translation of a composite: its lift is an associator followed by the
-- lifts of the two factors.
--
-- The translated composite (α ∙ ap (s ·) t̂) ∙ ŝ is one term, Tmpl, over a
-- universal context U₇ (the base, objects y a b c, letters wa wb wc s t, and
-- paths ŝ t̂), instantiated by a substitution (ιC in Inst).  The congruence
-- of the translation (·C) is then a conversion of substitutions (compCG),
-- and its naturality (·[]) is [∘] followed by one (compSubG).
--
-- compT is opaque: the clauses' goals compare it argument by argument, never
-- by its body.  So is Tmpl: its interpretation and translation compute, so
-- comparing two spellings of either at a concrete point unfolds the whole
-- template; the keyed lemmas that need its shape unfold it.  The
-- instantiating substitution is built one named layer at a time (ι₀ … ι₅): a
-- nested pairing in one expression makes every component's type carry the
-- unfolded prefix.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Composition where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel

------------------------------------------------------------------------
-- Helpers.

-- An equation between composites, weakened.
IdWk : {Γ Δ : Con} {x y z : Obj Γ} (f : Tm Γ (hom y z)) (g : Tm Γ (hom x y)) (h : Tm Γ (hom x z)) (σ : Sub Δ Γ)
     → Id (hom x z) (f · g) h [ σ ]T ≈ Id (hom (x [ σ ]o) (z [ σ ]o)) (wkh f σ · wkh g σ) (wkh h σ)
IdWk f g h σ = tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[])) (≅→≈t ≅refl))

-- One step of a lookup through an extended substitution.
W1 : {Γ Δ : Con} {A : Ty Γ} {a b : Obj Γ} {v : Tm Γ (hom a b)} {σ : Sub Δ Γ} {u : Tm Δ (A [ σ ]T)}
   → wkh v (wk {A = A}) [ σ , u ]t ≅ v [ σ ]t
W1 = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘,

-- Substitutions into extended contexts, along ρ.
∘,≅ : {Γ Δ Θ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {σ' : Sub Θ Γ} {ρ : Sub Θ Δ}
      {u : Tm Δ (A [ σ ]T)} {u' : Tm Θ (A [ σ' ]T)}
    → σ ∘ ρ ≈s σ' → u [ ρ ]t ≅ u' → (σ , u) ∘ ρ ≈s (σ' , u')
∘,≅ e q = ,∘ ∙s ,C≅ e (≅coe ≅∙ q)

∘,o : {Γ Δ Θ : Con} {σ : Sub Δ Γ} {σ' : Sub Θ Γ} {ρ : Sub Θ Δ} {o : Obj Δ} {o' : Obj Θ}
    → σ ∘ ρ ≈s σ' → o [ ρ ]o ≡ˢ o' → (σ ,o o) ∘ ρ ≈s (σ' ,o o')
∘,o e q = ,o∘ ∙s ,oC e ∙s ,oˢ q

------------------------------------------------------------------------
-- The universal context: the base, objects y a b c, letters wa wb wc
-- (from y), s : b → c, t : a → b, and paths ŝ, t̂.

U₀ : Con
U₀ = ε ▷ Assocᴸ ▷o ▷o ▷o ▷o

oy oa ob oc : Obj U₀
oy = oso (oso (oso oz))
oa = oso (oso oz)
ob = oso oz
oc = oz

U₁ U₂ U₃ U₄ U₅ : Con
U₁ = U₀ ▷ hom oy oa
U₂ = U₁ ▷ hom (os oy) (os ob)
U₃ = U₂ ▷ hom (os (os oy)) (os (os oc))
U₄ = U₃ ▷ hom (os (os (os ob))) (os (os (os oc)))
U₅ = U₄ ▷ hom (os (os (os (os oa)))) (os (os (os (os ob))))

o5 : Obj U₀ → Obj U₅
o5 x = os (os (os (os (os x))))

t5 : Tm U₅ (hom (o5 oa) (o5 ob))
t5 = vh
s5 : Tm U₅ (hom (o5 ob) (o5 oc))
s5 = wkh vh wk
wc5 : Tm U₅ (hom (o5 oy) (o5 oc))
wc5 = wkh (wkh vh wk) wk
wb5 : Tm U₅ (hom (o5 oy) (o5 ob))
wb5 = wkh (wkh (wkh vh wk) wk) wk
wa5 : Tm U₅ (hom (o5 oy) (o5 oa))
wa5 = wkh (wkh (wkh (wkh vh wk) wk) wk) wk

T₆ : Ty U₅
T₆ = Id (hom (o5 oy) (o5 oc)) (s5 · wb5) wc5

U₆ : Con
U₆ = U₅ ▷ T₆

T₇ : Ty U₆
T₇ = Id (hom (os (o5 oy)) (os (o5 ob))) (wkh t5 wk · wkh wa5 wk) (wkh wb5 wk)

U₇ : Con
U₇ = U₆ ▷ T₇

o7 : Obj U₀ → Obj U₇
o7 x = os (os (o5 x))

s7 : Tm U₇ (hom (o7 ob) (o7 oc))
s7 = wkh (wkh s5 wk) wk
t7 : Tm U₇ (hom (o7 oa) (o7 ob))
t7 = wkh (wkh t5 wk) wk
wa7 : Tm U₇ (hom (o7 oy) (o7 oa))
wa7 = wkh (wkh wa5 wk) wk
wb7 : Tm U₇ (hom (o7 oy) (o7 ob))
wb7 = wkh (wkh wb5 wk) wk
wc7 : Tm U₇ (hom (o7 oy) (o7 oc))
wc7 = wkh (wkh wc5 wk) wk

ŝ7 : Tm U₇ (Id (hom (o7 oy) (o7 oc)) (s7 · wb7) wc7)
ŝ7 = coe (tr≈ ([]≈ (IdWk s5 wb5 wc5 wk)) (IdWk (wkh s5 wk) (wkh wb5 wk) (wkh wc5 wk) wk)) (vz [ wk ]t)

t̂7 : Tm U₇ (Id (hom (o7 oy) (o7 ob)) (t7 · wa7) wb7)
t̂7 = coe (IdWk (wkh t5 wk) (wkh wa5 wk) (wkh wb5 wk) wk) vz

α7 : Tm U₇ (Assocᴸ [ ε ]T)
α7 = coe (tr≈ [∘] ([≈s] εη)) (vz [ wko ∘ wko ∘ wko ∘ wko ∘ wk ∘ wk ∘ wk ∘ wk ∘ wk ∘ wk ∘ wk ]t)

-- The template: (α ∙ ap (s ·) t̂) ∙ ŝ, nested to the left as Cells.K4K5K6's
-- V, so that at canonical lifts it reduces to α ∙ ŝ.
TmplT : Ty U₇
TmplT = Id (hom (o7 oy) (o7 oc)) ((s7 · t7) · wa7) wc7

-- The function of the template's ap, and its value (transparent: an
-- opaque definition's where-functions would stay opaque when it is
-- unfolded).
TmplF : Tm (U₇ ▷ hom (o7 oy) (o7 ob)) (hom (o7 oy) (o7 oc) [ wk ]T)
TmplF = coe (sym≈ hom[]) (wkh s7 wk · coe hom[] vz)

TmplPF : {x : Tm U₇ (hom (o7 oy) (o7 ob))} → TmplF ⟨ x ⟩C ≅ s7 · x
TmplPF = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id])
                                        (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe)

opaque
  Tmpl : Tm U₇ TmplT
  Tmpl = (assocApp α7 (o7 oa) (o7 ob) (o7 oc) (o7 oy) s7 t7 wa7
          ∙ᴿ coe (IdC refl≈ (≅→≈t (≅coe ≅∙ TmplPF)) (≅→≈t (≅coe ≅∙ TmplPF))) (apᴸ TmplF t̂7))
         ∙ᴿ ŝ7

------------------------------------------------------------------------
-- The instantiation.

module Inst {X : Con} (bs : Sub X ℬ) (y a b c : Obj X)
            (wa : Tm X (hom y a)) (wb : Tm X (hom y b)) (wc : Tm X (hom y c))
            (s : Tm X (hom b c)) (t : Tm X (hom a b)) where

  ι₀ : Sub X U₀
  ι₀ = ((((wko ∘ bs) ,o y) ,o a) ,o b) ,o c

  ι₁ : Sub X U₁
  ι₁ = ι₀ , coe (sym≈ hom[]) wa

  ι₂ : Sub X U₂
  ι₂ = ι₁ , coe (sym≈ hom[]) wb

  ι₃ : Sub X U₃
  ι₃ = ι₂ , coe (sym≈ hom[]) wc

  ι₄ : Sub X U₄
  ι₄ = ι₃ , coe (sym≈ hom[]) s

  ι₅ : Sub X U₅
  ι₅ = ι₄ , coe (sym≈ hom[]) t

  E₆ : Id (hom y c) (s · wb) wc ≈ T₆ [ ι₅ ]T
  E₆ = sym≈ (tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)
                                                           (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)))
                                 (≅→≈t (≅coe ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe))))

  module _ (ŝ : Tm X (Id (hom y c) (s · wb) wc)) where

    ι₆ : Sub X U₆
    ι₆ = ι₅ , coe E₆ ŝ

    E₇ : Id (hom y b) (t · wa) wb ≈ T₇ [ ι₆ ]T
    E₇ = sym≈ (tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)
                                                             (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)))
                                   (≅→≈t (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe))))

    ιC : Tm X (Id (hom y b) (t · wa) wb) → Sub X U₇
    ιC t̂ = ι₆ , coe E₇ t̂

    -- The type of the instance.
    VI : (t̂ : Tm X (Id (hom y b) (t · wa) wb)) → TmplT [ ιC t̂ ]T ≈ Id (hom y c) ((s · t) · wa) wc
    VI t̂ = tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)
                                                                            (≅coe ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe))
                                                          (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)))
                               (≅→≈t (≅coe ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe)))

------------------------------------------------------------------------
-- The translation of composition.

-- Opaque: compared argument by argument, never by its body.
opaque
  compT : {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
          (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
          (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T))
        → Tm X (homT p y wa wc [ ⟨ s · t [ p ]t ⟩ ]T)
  compT {a = a} {b} {c} s t p y bs wa wb wc ŝ t̂ =
    coe (tr≈ (Inst.VI bs y (a [ p ]o) (b [ p ]o) (c [ p ]o) wa wb wc (coe hom[] (s [ p ]t)) (coe hom[] (t [ p ]t))
                      (coe (homAtG p y wb wc (s [ p ]t)) ŝ) (coe (homAtG p y wa wb (t [ p ]t)) t̂))
             (tr≈ (IdC refl≈ (≅→≈t (≅coe ≅∙ ≅· (≅sym (≅coe ≅∙ ≅·[])) ≅refl)) coe-refl)
                  (sym≈ (homAtG p y wa wc (s · t [ p ]t)))))
        (Tmpl [ Inst.ιC bs y (a [ p ]o) (b [ p ]o) (c [ p ]o) wa wb wc (coe hom[] (s [ p ]t)) (coe hom[] (t [ p ]t))
                        (coe (homAtG p y wb wc (s [ p ]t)) ŝ) (coe (homAtG p y wa wb (t [ p ]t)) t̂) ]t)

------------------------------------------------------------------------
-- ·C: the translation respects conversions of both factors.

opaque
  unfolding compT

  compCG : {Γ X : Con} {a b c : Obj Γ} (s s' : Tm Γ (hom b c)) (t t' : Tm Γ (hom a b)) (es : s ≈t s') (et : t ≈t t')
           (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
           (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
           (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (ŝ' : Tm X (homT p y wb wc [ ⟨ s' [ p ]t ⟩ ]T))
           (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T)) (t̂' : Tm X (homT p y wa wb [ ⟨ t' [ p ]t ⟩ ]T))
         → ŝ ≅ ŝ' → t̂ ≅ t̂' → compT s t p y bs wa wb wc ŝ t̂ ≅ compT s' t' p y bs wa wb wc ŝ' t̂'
  compCG s s' t t' es et p y bs wa wb wc ŝ ŝ' t̂ t̂' qs qt =
    ≅coe ≅∙ ≅[≈s] (,C≅ (,C≅ (,C≅ (,C≅ refl≈s (≅coe ≅∙ ≅coe ≅∙ ≅[] (≈t→≅ es) ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
                                           (≅coe ≅∙ ≅coe ≅∙ ≅[] (≈t→≅ et) ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
                                 (≅coe ≅∙ ≅coe ≅∙ qs ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
                       (≅coe ≅∙ ≅coe ≅∙ qt ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
    ≅∙ ≅sym ≅coe

  ------------------------------------------------------------------------
  -- ·[]: the translation is natural.

  compSubG : {Γ Δ X Y : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (σ : Sub Δ Γ)
             (p : Sub X Γ) (p' : Sub Y Δ) (ρ : Sub Y X) (nσ : p ∘ ρ ≈s σ ∘ p')
             (y : Obj X) (y' : Obj Y) (yl : y [ ρ ]o ≡ˢ y')
             (bs : Sub X ℬ) (bs' : Sub Y ℬ) (bl : bs ∘ ρ ≈s bs')
             (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
             (wa' : Tm Y (hom y' (a [ σ ]o [ p' ]o))) (wb' : Tm Y (hom y' (b [ σ ]o [ p' ]o)))
             (wc' : Tm Y (hom y' (c [ σ ]o [ p' ]o)))
             (pa : wa [ ρ ]t ≅ wa') (pb : wb [ ρ ]t ≅ wb') (pc : wc [ ρ ]t ≅ wc')
             (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T))
             (ŝ' : Tm Y (homT p' y' wb' wc' [ ⟨ coe hom[] (s [ σ ]t) [ p' ]t ⟩ ]T))
             (t̂' : Tm Y (homT p' y' wa' wb' [ ⟨ coe hom[] (t [ σ ]t) [ p' ]t ⟩ ]T))
             (qs : ŝ' ≅ ŝ [ ρ ]t) (qt : t̂' ≅ t̂ [ ρ ]t)
             {K K' : Ty Y} (E : homT p y wa wc [ ⟨ s · t [ p ]t ⟩ ]T [ ρ ]T ≈ K)
             (F : homT p' y' wa' wc' [ ⟨ coe hom[] (s [ σ ]t) · coe hom[] (t [ σ ]t) [ p' ]t ⟩ ]T ≈ K')
           → coe E (compT s t p y bs wa wb wc ŝ t̂ [ ρ ]t)
             ≅ coe F (compT (coe hom[] (s [ σ ]t)) (coe hom[] (t [ σ ]t)) p' y' bs' wa' wb' wc' ŝ' t̂')
  compSubG {a = a} {b} {c} s t σ p p' ρ nσ y y' yl bs bs' bl wa wb wc wa' wb' wc' pa pb pc ŝ t̂ ŝ' t̂' qs qt E F =
    ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,≅ (∘,o (∘,o (∘,o (∘,o (∘∘ ∙s ∘C refl≈s bl) yl)
                                                               (oConv nσ a)) (oConv nσ b)) (oConv nσ c))
                                          (≅[] ≅coe ≅∙ pa ≅∙ ≅sym ≅coe))
                                    (≅[] ≅coe ≅∙ pb ≅∙ ≅sym ≅coe))
                              (≅[] ≅coe ≅∙ pc ≅∙ ≅sym ≅coe))
                        (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] nσ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅coe) ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
                  (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] nσ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅coe) ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
            (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅sym qs ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
           (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅sym qt ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
    ≅∙ ≅sym (≅coe ≅∙ ≅coe)
