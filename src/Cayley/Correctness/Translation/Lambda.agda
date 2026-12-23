{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translations of abstraction and application satisfy the conversion
-- rules of Π-types.
--
-- The rules are lamC, unlamC, lamoC, unlamoC, unlam-lam, lam-unlam,
-- unlamo-lamo, lamo-unlamo, lam[], lamo[], unlam[], unlamo[], unlam-ΠC, and
-- unlamo-ΠoC.  The translated λ is a double λ, over the translated domain
-- and the translated variable, so that each rule is the corresponding fact
-- for double λs: congruence (≅lam, ≅lamd), substitution (lamSubCore,
-- lamSub2, lamoSubCore), and its inverse (unlam²Sub, unlamoSub).  The clause
-- lemmas are stated with the coercions of the translation abstracted (coe E
-- …), so that they match the clauses' goals.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Lambda where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel

------------------------------------------------------------------------
-- Congruences of λ and its inverse, up to coercion.

≅lam : {Γ : Con} {A : Ty Γ} {B B' : Ty (Γ ▷ A)} {u : Tm (Γ ▷ A) B} {u' : Tm (Γ ▷ A) B'}
     → u ≅ u' → lam u ≅ lam u'
≅lam {Γ} {A} {B} {B'} {u} {u'} q =
  ΠC₂ (tyeq q) ,≅ tr≈t (sym≈t lam-unlam)
                       (lamC (≅→≈t (≈t→≅ (unlam-ΠC refl≈ _ e') ≅∙ ≅coe ≅∙ ≅[] (≈t→≅ unlam-lam)
                                    ≅∙ ≅[≈s] (cc≈ ∙s cc-id) ≅∙ ≅[id] ≅∙ q)))
  where
    e' : B [ wk , coe ([]≈ (sym≈ refl≈)) vz ]T ≈ B'
    e' = tr≈ ([≈s] (cc≈ ∙s cc-id)) (tr≈ [id] (tyeq q))

≅unlam : {Γ : Con} {A : Ty Γ} {B B' : Ty (Γ ▷ A)} (eB : B ≈ B') {s : Tm Γ (Π A B)} {s' : Tm Γ (Π A B')}
       → s ≅ s' → unlam s ≅ unlam s'
≅unlam {B = B} {B'} eB {s} {s'} q =
  ≅sym (≈t→≅ (unlamC (sym≈t (tr≈t (coe-irr (ΠC₂ eB) (tyeq q)) (tmeq q))))
        ≅∙ ≈t→≅ (unlam-ΠC refl≈ _ e') ≅∙ ≅coe ≅∙ ≅[≈s] (cc≈ ∙s cc-id) ≅∙ ≅[id])
  where
    e' : B [ wk , coe ([]≈ (sym≈ refl≈)) vz ]T ≈ B'
    e' = tr≈ ([≈s] (cc≈ ∙s cc-id)) (tr≈ [id] eB)

≅lamo : {Γ : Con} {B B' : Ty (Γ ▷o)} {u : Tm (Γ ▷o) B} {u' : Tm (Γ ▷o) B'} → u ≅ u' → lamo u ≅ lamo u'
≅lamo q = ΠoC (tyeq q) ,≅ tr≈t (sym≈t lamo-unlamo)
                                (lamoC (tr≈t (unlamo-ΠoC (tyeq q)) (tr≈t (coeC unlamo-lamo) (tmeq q))))

≅unlamo : {Γ : Con} {B B' : Ty (Γ ▷o)} (eB : B ≈ B') {s : Tm Γ (Πo B)} {s' : Tm Γ (Πo B')}
        → s ≅ s' → unlamo s ≅ unlamo s'
≅unlamo eB q = ≅sym (≈t→≅ (unlamoC (sym≈t (tr≈t (coe-irr (ΠoC eB) (tyeq q)) (tmeq q))))
                     ≅∙ ≈t→≅ (unlamo-ΠoC eB) ≅∙ ≅coe)

------------------------------------------------------------------------
-- The clauses for the λ rules, generically.

lamCG : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t t' : Tm (Γ ▷ A) B) (p : Sub X Γ)
        (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
        (t̂ : Tm (X ▷ A [ p ]T ▷ TA) (TB [ ⟨ t [ p ↑ ∘ wk ]t ⟩ ]T)) (t̂' : Tm (X ▷ A [ p ]T ▷ TA) (TB [ ⟨ t' [ p ↑ ∘ wk ]t ⟩ ]T))
      → t̂ ≅ t̂' → lamG t p TA TB t̂ ≅ lamG t' p TA TB t̂'
lamCG t t' p TA TB t̂ t̂' q = ≅coe ≅∙ ≅lam (≅lam (≅coe ≅∙ q ≅∙ ≅sym ≅coe)) ≅∙ ≅sym ≅coe

unlamCG : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t t' : Tm Γ (Π A B)) (e : t ≈t t') (p : Sub X Γ)
          (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
          (t̂ : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t [ p ]t ⟩ ]T))
          (t̂' : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t' [ p ]t ⟩ ]T))
        → t̂ ≅ t̂' → unlamG t p TA TB t̂ ≅ unlamG t' p TA TB t̂'
unlamCG t t' e p TA TB t̂ t̂' q =
  ≅coe ≅∙ ≅unlam eD (≅unlam (ΠC₂ eD) (≅coe ≅∙ q ≅∙ ≅sym ≅coe)) ≅∙ ≅sym ≅coe
  where
    eD = [≈s] (,C≅ refl≈s (≅coe ≅∙ ≅[] (≈t→≅ (unlamC (coeC ([]tC e)))) ≅∙ ≅sym ≅coe))

lamoCG : {Γ X : Con} {B : Ty (Γ ▷o)} (t t' : Tm (Γ ▷o) B) (p : Sub X Γ) (y : Obj X)
         (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
         (t̂ : Tm (X ▷o ▷ hom (oso y) oz) (TB [ ⟨ t [ p ↑o ∘ wk ]t ⟩ ]T))
         (t̂' : Tm (X ▷o ▷ hom (oso y) oz) (TB [ ⟨ t' [ p ↑o ∘ wk ]t ⟩ ]T))
       → t̂ ≅ t̂' → lamoG t p y TB t̂ ≅ lamoG t' p y TB t̂'
lamoCG t t' p y TB t̂ t̂' q = ≅coe ≅∙ ≅lamo (≅lam (≅coe ≅∙ q ≅∙ ≅sym ≅coe)) ≅∙ ≅sym ≅coe

unlamoCG : {Γ X : Con} {B : Ty (Γ ▷o)} (t t' : Tm Γ (Πo B)) (e : t ≈t t') (p : Sub X Γ) (y : Obj X)
           (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
           (t̂ : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t [ p ]t ⟩ ]T))
           (t̂' : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t' [ p ]t ⟩ ]T))
         → t̂ ≅ t̂' → unlamoG t p y TB t̂ ≅ unlamoG t' p y TB t̂'
unlamoCG t t' e p y TB t̂ t̂' q =
  ≅coe ≅∙ ≅unlam eD (≅unlamo (ΠC₂ eD) (≅coe ≅∙ q ≅∙ ≅sym ≅coe)) ≅∙ ≅sym ≅coe
  where
    eD = [≈s] (,C≅ refl≈s (≅coe ≅∙ ≅[] (≈t→≅ (unlamoC (coeC ([]tC e)))) ≅∙ ≅sym ≅coe))

unlamLamG : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm (Γ ▷ A) B) (p : Sub X Γ)
            (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
            (t̂ : Tm (X ▷ A [ p ]T ▷ TA) (TB [ ⟨ t [ p ↑ ∘ wk ]t ⟩ ]T))
          → unlamG (lam t) p TA TB (lamG t p TA TB t̂) ≅ t̂
unlamLamG t p TA TB t̂ =
  ≅coe ≅∙ ≈t→≅ (tr≈t (unlamC (tr≈t (unlamC (tr≈t coe-coe (tr≈t (coe-irr _ refl≈) coe-refl))) unlam-lam)) unlam-lam)
  ≅∙ ≅coe

lamUnlamG : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm Γ (Π A B)) (p : Sub X Γ)
            (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
            (t̂ : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t [ p ]t ⟩ ]T))
          → lamG (unlam t) p TA TB (unlamG t p TA TB t̂) ≅ t̂
lamUnlamG t p TA TB t̂ =
  ≅coe ≅∙ ≅lam (≅lam (≅coe ≅∙ ≅coe)) ≅∙ ≈t→≅ (tr≈t (lamC lam-unlam) lam-unlam) ≅∙ ≅coe

unlamoLamoG : {Γ X : Con} {B : Ty (Γ ▷o)} (t : Tm (Γ ▷o) B) (p : Sub X Γ) (y : Obj X)
              (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
              (t̂ : Tm (X ▷o ▷ hom (oso y) oz) (TB [ ⟨ t [ p ↑o ∘ wk ]t ⟩ ]T))
            → unlamoG (lamo t) p y TB (lamoG t p y TB t̂) ≅ t̂
unlamoLamoG t p y TB t̂ =
  ≅coe ≅∙ ≈t→≅ (tr≈t (unlamC (tr≈t (unlamoC (tr≈t coe-coe (tr≈t (coe-irr _ refl≈) coe-refl))) unlamo-lamo)) unlam-lam)
  ≅∙ ≅coe

lamoUnlamoG : {Γ X : Con} {B : Ty (Γ ▷o)} (t : Tm Γ (Πo B)) (p : Sub X Γ) (y : Obj X)
              (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
              (t̂ : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t [ p ]t ⟩ ]T))
            → lamoG (unlamo t) p y TB (unlamoG t p y TB t̂) ≅ t̂
lamoUnlamoG t p y TB t̂ =
  ≅coe ≅∙ ≅lamo (≅lam (≅coe ≅∙ ≅coe)) ≅∙ ≈t→≅ (tr≈t (lamoC lam-unlam) lamo-unlamo) ≅∙ ≅coe

------------------------------------------------------------------------
-- λ along a conversion of its domain.

≅lamd : {Γ : Con} {A A' : Ty Γ} {B : Ty (Γ ▷ A)} {B' : Ty (Γ ▷ A')} (d : A ≈ A')
        {u : Tm (Γ ▷ A) B} {u' : Tm (Γ ▷ A') B'} → u ≅ u' [ wk , coe ([]≈ d) vz ]t → lam u ≅ lam u'
≅lamd {B = B} {B'} d {u} {u'} q =
  ΠC d (tyeq q) ,≅ tr≈t (sym≈t lam-unlam)
                         (lamC (≅→≈t (≈t→≅ (unlam-ΠC d (tyeq q) e') ≅∙ ≅coe ≅∙ ≅[] (≈t→≅ unlam-lam)
                                      ≅∙ ≅[] q ≅∙ ≅[∘] ≅∙ ≅[≈s] cc-inv ≅∙ ≅[id])))
  where
    e' : B [ wk , coe ([]≈ (sym≈ d)) vz ]T ≈ B'
    e' = tr≈ ([]≈ (tyeq q)) (tr≈ [∘] (tr≈ ([≈s] cc-inv) [id]))

-- lam[]: the double λ of the translation, along a substitution.
lamSubCore : {X Y : Con} {A' : Ty X} (TA : Ty (X ▷ A')) {D D₁ : Ty (X ▷ A' ▷ TA)} (V : D ≈ D₁)
             (t̂ : Tm (X ▷ A' ▷ TA) D) (ρ : Sub Y X) {A₂ : Ty Y} (eA : A₂ ≈ A' [ ρ ]T)
             {D₂ : Ty (Y ▷ A₂ ▷ TA [ ρ ↑ ∘ cc eA ]T)} (u : Tm (Y ▷ A₂ ▷ TA [ ρ ↑ ∘ cc eA ]T) D₂)
             (pu : u ≅ t̂ [ (ρ ↑ ∘ cc eA) ↑ ]t)
           → lam ((lam (coe V t̂)) [ ρ ↑ ]t) ≅ lam (lam u)
lamSubCore TA V t̂ ρ eA u pu =
  ≅lam (≈t→≅ lam[] ≅∙ ≅coe)
  ≅∙ ≅lamd d₁ (≅lamd d₂ (≅[] ≅coe ≅∙ ≅[≈s] Sq ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym pu) ≅∙ ≅sym ≅[∘])
               ≅∙ ≅sym (≈t→≅ lam[] ≅∙ ≅coe))
  where
    d₁ = sym≈ eA
    L = ρ ↑ ∘ cc eA
    LI : L ∘ cc d₁ ≈s ρ ↑
    LI = ∘∘ ∙s ∘C refl≈s cc-inv ∙s ∘id
    d₂ : TA [ ρ ↑ ]T ≈ TA [ L ]T [ cc d₁ ]T
    d₂ = sym≈ (tr≈ [∘] ([≈s] LI))
    Sq : (ρ ↑) ↑ ≈s L ↑ ∘ (cc d₁ ↑ ∘ cc d₂)
    Sq = ≈sV (wk∘↑ ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL
                             ∙s sym≈s ∘∘ ∙s ∘C LI refl≈s))
             (≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe))

-- λλ along a substitution, with conversions of both domains.
lamSub2 : {X Y : Con} (ρ : Sub Y X) {A' : Ty X} {CA : Ty (X ▷ A')} {D : Ty (X ▷ A' ▷ CA)} (x : Tm (X ▷ A' ▷ CA) D)
          {A₂ : Ty Y} (eA : A₂ ≈ A' [ ρ ]T) {CA₂ : Ty (Y ▷ A₂)} (eC : CA₂ ≈ CA [ ρ ↑ ∘ cc eA ]T)
        → lam ((lam x) [ ρ ↑ ]t) ≅ lam (lam (x [ (ρ ↑ ∘ cc eA) ↑ ∘ cc eC ]t))
lamSub2 ρ {CA = CA} x eA {CA₂} eC =
  ≅lam (≈t→≅ lam[] ≅∙ ≅coe)
  ≅∙ ≅lamd d₁ (≅lamd d₂ (≅[≈s] Sq ≅∙ ≅sym ≅[∘] ≅∙ ≅sym ≅[∘]) ≅∙ ≅sym (≈t→≅ lam[] ≅∙ ≅coe))
  where
    d₁ = sym≈ eA
    L = ρ ↑ ∘ cc eA
    LI : L ∘ cc d₁ ≈s ρ ↑
    LI = ∘∘ ∙s ∘C refl≈s cc-inv ∙s ∘id
    d₂ : CA [ ρ ↑ ]T ≈ CA₂ [ cc d₁ ]T
    d₂ = sym≈ (tr≈ ([]≈ eC) (tr≈ [∘] ([≈s] LI)))
    Sq : (ρ ↑) ↑ ≈s (L ↑ ∘ cc eC) ∘ (cc d₁ ↑ ∘ cc d₂)
    Sq = ≈sV (wk∘↑ ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C LI refl≈s))
             (≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ vzL ≅∙ ≅coe))

-- The clause for lam[]: both sides, stripped of their coercions.
lamSubG : {X Y : Con} (ρ : Sub Y X) {A' : Ty X} {CA : Ty (X ▷ A')} {D D₁ : Ty (X ▷ A' ▷ CA)} (V : D ≈ D₁)
          (x : Tm (X ▷ A' ▷ CA) D) {K : Ty X} (V₀ : Π A' (Π CA D₁) ≈ K) {K' : Ty Y} (E : K [ ρ ]T ≈ K')
          {A₂ : Ty Y} (eA : A₂ ≈ A' [ ρ ]T) {D₂ : Ty (Y ▷ A₂ ▷ CA [ ρ ↑ ∘ cc eA ]T)}
          (u : Tm (Y ▷ A₂ ▷ CA [ ρ ↑ ∘ cc eA ]T) D₂) (pu : u ≅ x [ (ρ ↑ ∘ cc eA) ↑ ]t)
        → coe E (coe V₀ (lam (lam (coe V x))) [ ρ ]t) ≅ lam (lam u)
lamSubG ρ {CA = CA} V x V₀ E eA u pu =
  ≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ lam[] ≅∙ ≅coe ≅∙ lamSubCore CA V x ρ eA u pu

-- λ over the hom variable, along the lift of ρ over an object variable.
lamoSubCore : {X Y : Con} (ρ : Sub Y X) (y : Obj X) {D : Ty (X ▷o ▷ hom (oso y) oz)}
              (x : Tm (X ▷o ▷ hom (oso y) oz) D)
            → lamo ((lam x) [ ρ ↑o ]t) ≅ lamo (lam (x [ SLiftoG y ρ reflˢ ]t))
lamoSubCore ρ y x = ≅lamo (≈t→≅ lam[] ≅∙ ≅coe ≅∙ ≅lamd hom[] (≅[≈s] Sq ≅∙ ≅sym ≅[∘]))
  where
    Sq : _↑ {A = hom (oso y) oz} (ρ ↑o) ≈s SLiftoG y ρ reflˢ ∘ cc hom[]
    Sq = ≈sV (wk∘↑ ∙s sym≈s (sym≈s ∘∘ ∙s ∘C (wk∘, ∙s sym≈s (∘C ↑o-def refl≈s ∙s ,o∘)) refl≈s
                             ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
             (≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅coe) ≅∙ ≅vzcc))

-- The clause for lamo[].
lamoSubG : {X Y : Con} (ρ : Sub Y X) (y : Obj X) {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y')
           {D D₁ : Ty (X ▷o ▷ hom (oso y) oz)} (V : D ≈ D₁) (x : Tm (X ▷o ▷ hom (oso y) oz) D)
           {K : Ty X} (V₀ : Πo (Π (hom (oso y) oz) D₁) ≈ K) {K' : Ty Y} (E : K [ ρ ]T ≈ K')
           {D₂ : Ty (Y ▷o ▷ hom (oso y') oz)} (u : Tm (Y ▷o ▷ hom (oso y') oz) D₂) (pu : u ≅ x [ SLiftoG y ρ yl ]t)
         → coe E (coe V₀ (lamo (lam (coe V x))) [ ρ ]t) ≅ lamo (lam u)
lamoSubG ρ y reflˢ V x V₀ E u pu =
  ≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ lamo[] ≅∙ ≅coe ≅∙ ≅lamo (≅[] (≅lam ≅coe)) ≅∙ lamoSubCore ρ y x
  ≅∙ ≅lamo (≅lam (≅sym pu))

------------------------------------------------------------------------
-- The inverse of λ under a substitution, generically.

unlam²Sub : {X Y : Con} (ρ : Sub Y X) {A' : Ty X} {CA : Ty (X ▷ A')} {D : Ty (X ▷ A' ▷ CA)}
            (s₀ : Tm X (Π A' (Π CA D))) {A₂ : Ty Y} (eA : A₂ ≈ A' [ ρ ]T) {CA₂ : Ty (Y ▷ A₂)}
            (eC : CA₂ ≈ CA [ ρ ↑ ∘ cc eA ]T) {D₂ : Ty (Y ▷ A₂ ▷ CA₂)} (eD : D₂ ≈ D [ (ρ ↑ ∘ cc eA) ↑ ∘ cc eC ]T)
            (v : Tm Y (Π A₂ (Π CA₂ D₂))) (pv : v ≅ s₀ [ ρ ]t)
          → unlam (unlam v) ≅ unlam (unlam s₀) [ (ρ ↑ ∘ cc eA) ↑ ∘ cc eC ]t
unlam²Sub ρ s₀ eA eC eD v pv =
  ≅unlam eD (≅unlam (ΠC₂ eD) (pv ≅∙ ≅[] P ≅∙ ≈t→≅ lam[] ≅∙ ≅coe ≅∙ lamSub2 ρ (unlam (unlam s₀)) eA eC))
  ≅∙ ≈t→≅ (tr≈t (unlamC unlam-lam) unlam-lam)
  where
    P : s₀ ≅ lam (lam (unlam (unlam s₀)))
    P = ≅sym (≈t→≅ (tr≈t (lamC lam-unlam) lam-unlam))

-- The clause for unlam[].
unlamSubG : {Γ Δ X Y : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm Γ (Π A B)) (σ : Sub Δ Γ) (p : Sub X Γ) (p' : Sub Y Δ)
            (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T)) (ρ : Sub Y X)
            (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T)
            (n↑ : (p ↑ ∘ wk) ∘ (ρ ↑ ∘ cc e) ↑ ≈s σ ↑ ∘ (p' ↑ ∘ wk))
            (e'' : B [ σ ↑ ]T [ p' ↑ ∘ wk ]T ≈ B [ p ↑ ∘ wk ]T [ (ρ ↑ ∘ cc e) ↑ ]T)
            {D : Ty (X ▷ A [ p ]T ▷ TA)} (s₀ : Tm X (Π (A [ p ]T) (Π TA D)))
            (V₁ : D ≈ TB [ ⟨ unlam t [ p ↑ ∘ wk ]t ⟩ ]T) {K' : Ty (Y ▷ A [ σ ]T [ p' ]T ▷ TA [ ρ ↑ ∘ cc e ]T)}
            (E : TB [ ⟨ unlam t [ p ↑ ∘ wk ]t ⟩ ]T [ (ρ ↑ ∘ cc e) ↑ ]T ≈ K')
            {D₂ : Ty (Y ▷ A [ σ ]T [ p' ]T ▷ TA [ ρ ↑ ∘ cc e ]T)}
            (V₂ : D₂ ≈ TB [ (ρ ↑ ∘ cc e) ↑ ↑ ∘ cc e'' ]T [ ⟨ unlam (coe Π[] (t [ σ ]t)) [ p' ↑ ∘ wk ]t ⟩ ]T)
            (v : Tm Y (Π (A [ σ ]T [ p' ]T) (Π (TA [ ρ ↑ ∘ cc e ]T) D₂))) (pv : v ≅ s₀ [ ρ ]t)
          → coe E (coe V₁ (unlam (unlam s₀)) [ (ρ ↑ ∘ cc e) ↑ ]t) ≅ coe V₂ (unlam (unlam v))
unlamSubG {A = A} t σ p p' TA TB ρ e n↑ e'' s₀ V₁ E V₂ v pv =
  ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[≈s] (sym≈s RL) ≅∙ ≅sym (unlam²Sub ρ s₀ e refl≈ eD v pv) ≅∙ ≅sym ≅coe
  where
    L = ρ ↑ ∘ cc e
    RL : L ↑ ∘ cc (refl≈ {A = TA [ L ]T}) ≈s L ↑
    RL = ∘C refl≈s cc-id ∙s ∘id
    U : unlam (coe Π[] (t [ σ ]t)) [ p' ↑ ∘ wk ]t ≅ unlam t [ p ↑ ∘ wk ]t [ L ↑ ∘ cc refl≈ ]t
    U = ≅[] (≈t→≅ (sym≈t unlam[])) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s n↑ ∙s ∘C refl≈s (sym≈s RL)) ≅∙ ≅sym ≅[∘]
    S : (L ↑ ↑ ∘ cc e'') ∘ ⟨ unlam (coe Π[] (t [ σ ]t)) [ p' ↑ ∘ wk ]t ⟩ ≈s ⟨ unlam t [ p ↑ ∘ wk ]t ⟩ ∘ (L ↑ ∘ cc refl≈)
    S = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘id
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘ ∙s RL))
            (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe ≅∙ U ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))
    eD = tr≈ V₂ (tr≈ (tr≈ [∘] (tr≈ ([≈s] S) (sym≈ [∘]))) (sym≈ ([]≈ V₁)))

-- unlam over the hom variable and unlamo, along the lift over an object variable.
unlamoSub : {X Y : Con} (ρ : Sub Y X) (y : Obj X) {D : Ty (X ▷o ▷ hom (oso y) oz)}
            (s₀ : Tm X (Πo (Π (hom (oso y) oz) D))) {D₂ : Ty (Y ▷o ▷ hom (oso (y [ ρ ]o)) oz)}
            (eD : D₂ ≈ D [ SLiftoG y ρ reflˢ ]T)
            (v : Tm Y (Πo (Π (hom (oso (y [ ρ ]o)) oz) D₂))) (pv : v ≅ s₀ [ ρ ]t)
          → unlam (unlamo v) ≅ unlam (unlamo s₀) [ SLiftoG y ρ reflˢ ]t
unlamoSub ρ y s₀ eD v pv =
  ≅unlam eD (≅unlamo (ΠC₂ eD) (pv ≅∙ ≅[] P ≅∙ ≈t→≅ lamo[] ≅∙ ≅coe ≅∙ lamoSubCore ρ y (unlam (unlamo s₀))))
  ≅∙ ≈t→≅ (tr≈t (unlamC unlamo-lamo) unlam-lam)
  where
    P : s₀ ≅ lamo (lam (unlam (unlamo s₀)))
    P = ≅sym (≈t→≅ (tr≈t (lamoC lam-unlam) lamo-unlamo))

-- The clause for unlamo[].
unlamoSubG : {Γ Δ X Y : Con} {B : Ty (Γ ▷o)} (t : Tm Γ (Πo B)) (σ : Sub Δ Γ) (p : Sub X Γ) (p' : Sub Y Δ)
             (y : Obj X) (ρ : Sub Y X) {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y')
             (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
             (n↑ : (p ↑o ∘ wk) ∘ SLiftoG y ρ yl ≈s σ ↑o ∘ (p' ↑o ∘ wk))
             (e'' : B [ σ ↑o ]T [ p' ↑o ∘ wk ]T ≈ B [ p ↑o ∘ wk ]T [ SLiftoG y ρ yl ]T)
             {D : Ty (X ▷o ▷ hom (oso y) oz)} (s₀ : Tm X (Πo (Π (hom (oso y) oz) D)))
             (V₁ : D ≈ TB [ ⟨ unlamo t [ p ↑o ∘ wk ]t ⟩ ]T) {K' : Ty (Y ▷o ▷ hom (oso y') oz)}
             (E : TB [ ⟨ unlamo t [ p ↑o ∘ wk ]t ⟩ ]T [ SLiftoG y ρ yl ]T ≈ K')
             {D₂ : Ty (Y ▷o ▷ hom (oso y') oz)}
             (V₂ : D₂ ≈ TB [ SLiftoG y ρ yl ↑ ∘ cc e'' ]T [ ⟨ unlamo (coe Πo[] (t [ σ ]t)) [ p' ↑o ∘ wk ]t ⟩ ]T)
             (v : Tm Y (Πo (Π (hom (oso y') oz) D₂))) (pv : v ≅ s₀ [ ρ ]t)
           → coe E (coe V₁ (unlam (unlamo s₀)) [ SLiftoG y ρ yl ]t) ≅ coe V₂ (unlam (unlamo v))
unlamoSubG t σ p p' y ρ reflˢ TB n↑ e'' s₀ V₁ E V₂ v pv =
  ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym (unlamoSub ρ y s₀ eD v pv) ≅∙ ≅sym ≅coe
  where
    ρh = SLiftoG y ρ reflˢ
    U : unlamo (coe Πo[] (t [ σ ]t)) [ p' ↑o ∘ wk ]t ≅ unlamo t [ p ↑o ∘ wk ]t [ ρh ]t
    U = ≅[] (≈t→≅ (sym≈t unlamo[])) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s n↑) ≅∙ ≅sym ≅[∘]
    S : (ρh ↑ ∘ cc e'') ∘ ⟨ unlamo (coe Πo[] (t [ σ ]t)) [ p' ↑o ∘ wk ]t ⟩ ≈s ⟨ unlamo t [ p ↑o ∘ wk ]t ⟩ ∘ ρh
    S = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘id
             ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
            (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe ≅∙ U ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))
    eD = tr≈ V₂ (tr≈ (tr≈ [∘] (tr≈ ([≈s] S) (sym≈ [∘]))) (sym≈ ([]≈ V₁)))

-- The clause for unlam-ΠC.
unlamΠCG : {Γ X : Con} {A A' : Ty Γ} {B : Ty (Γ ▷ A)} {B' : Ty (Γ ▷ A')} (d : A ≈ A')
           (e : B ≈ B' [ wk , coe ([]≈ d) vz ]T) (e' : B [ wk , coe ([]≈ (sym≈ d)) vz ]T ≈ B') (s : Tm Γ (Π A B))
           (p : Sub X Γ) (TA : Ty (X ▷ A [ p ]T)) (TA' : Ty (X ▷ A' [ p ]T))
           (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T)) (TB' : Ty (X ▷ A' [ p ]T ▷ TA' ▷ B' [ p ↑ ∘ wk ]T))
           (ÊA : TA ≈ TA' [ cc ([]≈ d) ]T)
           (S : Sub (X ▷ A' [ p ]T ▷ TA') (X ▷ A [ p ]T ▷ TA))
           (KS₁ : wk ∘ S ≈s cc ([]≈ (sym≈ d)) ∘ wk) (KS₂ : vz [ S ]t ≅ vz {A = TA'})
           (NS : B [ wk , coe ([]≈ (sym≈ d)) vz ]T [ p ↑ ∘ wk ]T ≈ B [ p ↑ ∘ wk ]T [ S ]T)
           (Ê' : TB [ S ↑ ∘ cc NS ]T ≈ TB' [ cc ([]≈ e') ]T)
           {D : Ty (X ▷ A [ p ]T ▷ TA)} (s₀ : Tm X (Π (A [ p ]T) (Π TA D)))
           (V₁ : D ≈ TB [ ⟨ unlam s [ p ↑ ∘ wk ]t ⟩ ]T) {K₁ K₂ : Ty (X ▷ A' [ p ]T ▷ TA')}
           (E : TB [ ⟨ unlam s [ p ↑ ∘ wk ]t ⟩ ]T [ S ]T ≈ K₁) (F : K₁ ≈ K₂)
           {D₂ : Ty (X ▷ A' [ p ]T ▷ TA')}
           (V₂ : D₂ ≈ TB' [ ⟨ unlam (coe (ΠC d e) s) [ p ↑ ∘ wk ]t ⟩ ]T)
           (v : Tm X (Π (A' [ p ]T) (Π TA' D₂))) (pv : v ≅ s₀)
         → coe V₂ (unlam (unlam v)) ≅ coe F (coe E (coe V₁ (unlam (unlam s₀)) [ S ]t))
unlamΠCG {A = A} {A'} {B} {B'} d e e' s p TA TA' TB TB' ÊA S KS₁ KS₂ NS Ê' s₀ V₁ E F V₂ v pv =
  ≅coe ≅∙ unlam²Sub id s₀ eA eC eD v (pv ≅∙ ≅sym ≅[id]) ≅∙ ≅[≈s] (sym≈s KS) ≅∙ ≅[] (≅sym ≅coe)
  ≅∙ ≅sym (≅coe ≅∙ ≅coe)
  where
    eA : A' [ p ]T ≈ A [ p ]T [ id ]T
    eA = tr≈ ([]≈ (sym≈ d)) (sym≈ [id])
    QL : cc ([]≈ (sym≈ d)) ≈s id ↑ ∘ cc eA
    QL = ≈sV (wk∘, ∙s sym≈s (wkL ∙s id∘)) (≅vzcc ≅∙ ≅sym (vzL ≅∙ ≅coe))
    eC : TA' ≈ TA [ id ↑ ∘ cc eA ]T
    eC = tr≈ (sym≈ [id]) (tr≈ ([≈s] (sym≈s cc-inv)) (tr≈ (sym≈ [∘]) (tr≈ ([]≈ (sym≈ ÊA)) ([≈s] QL))))
    KS : S ≈s (id ↑ ∘ cc eA) ↑ ∘ cc eC
    KS = ≈sV (KS₁ ∙s ∘C QL refl≈s ∙s sym≈s wkL) (KS₂ ≅∙ ≅sym (vzL ≅∙ ≅coe))
    PL : p ↑ ∘ (id ↑ ∘ cc eA) ≈s (wk , coe ([]≈ (sym≈ d)) vz) ∘ p ↑
    PL = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkL ∙s id∘) ∙s sym≈s (wkcc ∙s wk∘↑))
             (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ vzL ≅∙ ≅coe ≅∙ ≅sym (vzcc∘ ≅∙ ≅vz↑))
    n : (p ↑ ∘ wk) ∘ S ≈s (wk , coe ([]≈ (sym≈ d)) vz) ∘ (p ↑ ∘ wk)
    n = ∘C refl≈s KS ∙s ∘∘ ∙s ∘C refl≈s wkL ∙s sym≈s ∘∘ ∙s ∘C PL refl≈s ∙s ∘∘
    U : unlam (coe (ΠC d e) s) [ p ↑ ∘ wk ]t ≅ unlam s [ p ↑ ∘ wk ]t [ S ]t
    U = ≅[] (≈t→≅ (unlam-ΠC d e e') ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s n) ≅∙ ≅sym ≅[∘]
    S2 : (S ↑ ∘ cc NS) ∘ (cc (sym≈ ([]≈ e')) ∘ ⟨ unlam (coe (ΠC d e) s) [ p ↑ ∘ wk ]t ⟩) ≈s ⟨ unlam s [ p ↑ ∘ wk ]t ⟩ ∘ S
    S2 = ≈sV (sym≈s ∘∘ ∙s ∘C wkL refl≈s ∙s ∘∘ ∙s ∘C refl≈s (wkcc ∙s wk∘,) ∙s ∘id
              ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
             (≅sym ≅[∘] ≅∙ ≅[] (vzL ≅∙ ≅coe) ≅∙ vzcc∘ ≅∙ ≅vz ≅∙ ≅coe ≅∙ U ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)))
    E'' : TB' [ ⟨ unlam (coe (ΠC d e) s) [ p ↑ ∘ wk ]t ⟩ ]T ≈ TB [ ⟨ unlam s [ p ↑ ∘ wk ]t ⟩ ]T [ S ]T
    E'' = tr≈ ([≈s] (sym≈s (∘C cc-inv refl≈s ∙s id∘) ∙s ∘∘))
              (tr≈ (sym≈ [∘]) (tr≈ ([]≈ (sym≈ Ê')) (tr≈ [∘] (tr≈ ([≈s] S2) (sym≈ [∘])))))
    eD = tr≈ V₂ (tr≈ E'' (tr≈ ([]≈ (sym≈ V₁)) ([≈s] KS)))

-- The clause for unlamo-ΠoC.
unlamoΠoCG : {Γ X : Con} {B B' : Ty (Γ ▷o)} (e : B ≈ B') (s : Tm Γ (Πo B)) (p : Sub X Γ) (y : Obj X)
             (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T)) (TB' : Ty (X ▷o ▷ hom (oso y) oz ▷ B' [ p ↑o ∘ wk ]T))
             (Ê : TB ≈ TB' [ cc ([]≈ e) ]T)
             {D : Ty (X ▷o ▷ hom (oso y) oz)} (s₀ : Tm X (Πo (Π (hom (oso y) oz) D)))
             (V₁ : D ≈ TB [ ⟨ unlamo s [ p ↑o ∘ wk ]t ⟩ ]T) {K₁ : Ty (X ▷o ▷ hom (oso y) oz)}
             (F : TB [ ⟨ unlamo s [ p ↑o ∘ wk ]t ⟩ ]T ≈ K₁)
             {D₂ : Ty (X ▷o ▷ hom (oso y) oz)}
             (V₂ : D₂ ≈ TB' [ ⟨ unlamo (coe (ΠoC e) s) [ p ↑o ∘ wk ]t ⟩ ]T)
             (v : Tm X (Πo (Π (hom (oso y) oz) D₂))) (pv : v ≅ s₀)
           → coe V₂ (unlam (unlamo v)) ≅ coe F (coe V₁ (unlam (unlamo s₀)))
unlamoΠoCG e s p y TB TB' Ê {D} s₀ V₁ F {D₂} V₂ v pv =
  ≅coe ≅∙ ≅unlam eD (≅unlamo (ΠC₂ eD) pv) ≅∙ ≅sym (≅coe ≅∙ ≅coe)
  where
    U : unlamo (coe (ΠoC e) s) [ p ↑o ∘ wk ]t ≅ unlamo s [ p ↑o ∘ wk ]t
    U = ≅[] (≈t→≅ (unlamo-ΠoC e) ≅∙ ≅coe)
    S2 : cc (sym≈ ([]≈ e)) ∘ ⟨ unlamo (coe (ΠoC e) s) [ p ↑o ∘ wk ]t ⟩ ≈s ⟨ unlamo s [ p ↑o ∘ wk ]t ⟩
    S2 = ≈sV (wkcc ∙s wk∘, ∙s sym≈s wk∘,) (vzcc∘ ≅∙ ≅vz ≅∙ ≅coe ≅∙ U ≅∙ ≅sym (≅vz ≅∙ ≅coe))
    eD : D₂ ≈ D
    eD = tr≈ V₂ (tr≈ ([≈s] (sym≈s (∘C cc-inv refl≈s ∙s id∘) ∙s ∘∘))
                     (tr≈ (sym≈ [∘]) (tr≈ ([]≈ (sym≈ Ê)) (tr≈ ([≈s] S2) (sym≈ V₁)))))
