{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The clauses of the Cayley translation, each as a definition of its own
-- over free substitutions, types, and terms.
--
-- Each clause of the mutual block in Translation.Translation is one
-- application of a definition here to recursive calls and pattern variables.
-- The block must stay thin: inside a mutual block, Agda's occurs check
-- traverses the bodies of the block's definitions for every metavariable it
-- solves, so large clause bodies make every clause slow.  Shared pieces
-- (EV, SReflG) are named once, so that the block and the lemmas about it
-- spell them alike.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Kernel where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic

-- The base context: the associator, and the world y.
ℬ : Con
ℬ = (ε ▷ Assocᴸ) ▷o

------------------------------------------------------------------------
-- Types.

homT : {Γ X : Con} {a b : Obj Γ} (p : Sub X Γ) (y : Obj X)
       (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) → Ty (X ▷ hom a b [ p ]T)
homT {b = b} p y wa wb = Id (hom (os y) (os (b [ p ]o))) (vhom p · wkh wa wk) (wkh wb wk)

------------------------------------------------------------------------
-- reflV.

K₁G : {Γ X : Con} (p : Sub X Γ) {A : Ty Γ} (a : Tm Γ A) {T : Ty (X ▷ A [ p ]T)} (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
    → (p ↑ ∘ wk) ∘ (⟨ a [ p ]t ⟩ , â) ≈s (p , a [ p ]t)
K₁G p a â = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑∘, {u' = coe ([≈s] (sym≈s ∘id)) (a [ p ]t)} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ ∘id ≅coe

rVG : {Γ X : Con} (p : Sub X Γ) {A : Ty Γ} (a : Tm Γ A) {T : Ty (X ▷ A [ p ]T)} (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
    → Tm X (IdV A a [ p ↑ ∘ wk ]T [ ⟨ a [ p ]t ⟩ , â ]T)
rVG p a â = coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] (K₁G p a â)) (tr≈ IdV[] (IdC ([≈s] wk∘,) (≅→≈t (≅coe ≅∙ ≅[≈s] wk∘,))
                                                                       (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅vz)))))))
                (rfl (a [ p ]t))

-- The conversion of the path variable's type, named once so that every
-- use is spelled alike.
EV : {Γ X : Con} {A : Ty Γ} (a : Tm Γ A) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T))
   → IdV A a [ p ↑ ∘ wk {A = T} ]T ≈ IdV (A [ p ]T) (a [ p ]t) [ wk {A = T} ]T
EV a p T = tr≈ (sym≈ [∘]) ([]≈ IdV↑)

-- The translation of reflV.
SReflG : {Γ X : Con} {A : Ty Γ} (a : Tm Γ A) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
       → Sub X (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T)
SReflG a p T â = JTr.ρr T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe

------------------------------------------------------------------------
-- Substitutions.

SPairG : {Y X : Con} {A₀ : Ty X} (T : Ty (X ▷ A₀)) (ρ : Sub Y X) {B : Ty Y} (e : B ≈ A₀ [ ρ ]T) (u : Tm Y B)
         (û : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ u ⟩ ]T)) → Sub Y (X ▷ A₀ ▷ T)
SPairG T ρ e u û = (ρ , coe e u) , coe (tr≈ [∘] ([≈s] (lift⟨⟩ e (≅sym ≅coe)))) û

SPairoG : {Y X : Con} (y : Obj X) (ρ : Sub Y X) (o : Obj Y) {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y') (w : Tm Y (hom y' o))
        → Sub Y (X ▷o ▷ hom (oso y) oz)
SPairoG y ρ o yl w = (ρ ,o o) , coe (sym≈ hom[]) (substh (symˢ yl) reflˢ w)

SLiftoG : {Y X : Con} (y : Obj X) (ρ : Sub Y X) {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y')
        → Sub (Y ▷o ▷ hom (oso y') oz) (X ▷o ▷ hom (oso y) oz)
SLiftoG y ρ yl = ((ρ ∘ wko ∘ wk) ,o os oz) , coe (sym≈ hom[]) (substh (apˢ (λ z → os (oso z)) (symˢ yl)) reflˢ vh)

------------------------------------------------------------------------
-- Naturality of the projection.

natPairG : {Γ Δ X Y : Con} {A : Ty Γ} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (t : Tm Δ (A [ σ ]T))
           (T : Ty (X ▷ A [ p ]T)) (ρ : Sub Y X) (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T)
           (û : Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ t [ p' ]t ⟩ ]T))
         → p ∘ ρ ≈s σ ∘ p'
         → (p ↑ ∘ wk) ∘ SPairG T ρ e (t [ p' ]t) û ≈s (σ , t) ∘ p'
natPairG p p' σ t T ρ e û nσ =
  ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑∘, {u' = coe [∘] (coe e (t [ p' ]t))} (≅sym ≅coe)
  ∙s ,C≅ nσ (≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe) ∙s sym≈s ,∘

natLiftG : {Γ Δ X Y : Con} {A : Ty Γ} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (T : Ty (X ▷ A [ p ]T))
           (ρ : Sub Y X) (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T)
         → p ∘ ρ ≈s σ ∘ p'
         → (p ↑ ∘ wk {A = T}) ∘ (_↑ {A = T} (ρ ↑ ∘ (wk , coe ([]≈ e) vz)))
           ≈s (_↑ {A = A} σ) ∘ (_↑ {A = A [ σ ]T} p' ∘ wk {A = T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T})
natLiftG p p' σ T ρ e nσ = ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C K refl≈s ∙s ∘∘
  where
    K = spair ∙s ,C≅ (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s
                        (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,)
                      ∙s sym≈s ∘∘ ∙s ∘C nσ refl≈s ∙s ∘∘ ∙s ∘C refl≈s (sym≈s wk∘↑)
                      ∙s sym≈s ∘∘ ∙s ∘C (sym≈s wk∘↑) refl≈s ∙s ∘∘)
                     (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz ≅∙ ≅coe
                      ≅∙ ≅sym ≅vz↑ ≅∙ ≅sym (≅[] ≅vz↑) ≅∙ ≅[∘] ≅∙ ≅sym ≅coe)
         ∙s sym≈s spair

natLiftoG : {Γ Δ X Y : Con} (p : Sub X Γ) (p' : Sub Y Δ) (σ : Sub Δ Γ) (y : Obj X) (ρ : Sub Y X)
            {y' : Obj Y} (yl : y [ ρ ]o ≡ˢ y')
          → p ∘ ρ ≈s σ ∘ p'
          → (p ↑o ∘ wk {A = hom (oso y) oz}) ∘ SLiftoG y ρ yl ≈s (σ ↑o) ∘ (p' ↑o ∘ wk {A = hom (oso y') oz})
natLiftoG p p' σ y ρ yl nσ =
  ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑o∘,o
  ∙s ,oC (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘) refl≈s ∙s ∘C (∘C nσ refl≈s) refl≈s
          ∙s ∘C ∘∘ refl≈s ∙s ∘C (∘C refl≈s (sym≈s wko∘↑o)) refl≈s
          ∙s ∘C (sym≈s ∘∘) refl≈s ∙s ∘∘)
  ∙s sym≈s ,o∘ ∙s ∘C (sym≈s ↑o-def) refl≈s

natReflG : {Γ X : Con} {A : Ty Γ} (a : Tm Γ A) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
         → (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p
natReflG {A = A} a p T â =
  ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑∘, {u' = coe [∘] (rVG p a â)} (≅sym ≅coe) ∙s ,C≅ {t' = U₃} (K₁G p a â) P₃
  ∙s sym≈s (∘C (reflV≈ IdV-at) refl≈s ∙s ,∘ ∙s ,C≅ Kr (≅sym ≅coe))
  where
    Kr : (id , coe (sym≈ [id]) a) ∘ p ≈s (p , a [ p ]t)
    Kr = ,∘ ∙s ,C≅ id∘ (≅coe ≅∙ ≅[] ≅coe)
    U₃ : Tm _ (IdV A a [ p , a [ p ]t ]T)
    U₃ = coe ([≈s] Kr) (coe [∘] (coe IdV-at (rfl a) [ p ]t))
    P₃ = ≅coe ≅∙ ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe)

------------------------------------------------------------------------
-- Terms.

vzG : {Γ X : Con} (A : Ty Γ) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T))
      (e : A [ wk ]T [ p ↑ ∘ wk {A = T} ]T ≈ A [ p ]T [ wk ∘ wk {A = T} ]T)
    → Tm (X ▷ A [ p ]T ▷ T) (T [ (wk ∘ wk) ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ vz [ p ↑ ∘ wk ]t ⟩ ]T)
vzG A p T e = coe (tr≈ ([≈s] (spair ∙s sym≈s (lift⟨⟩ e (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅sym ≅coe)))) (sym≈ [∘])) vz

subG : {Γ Δ X Y : Con} {A : Ty Γ} (t : Tm Γ A) (σ : Sub Δ Γ) (p : Sub X Γ) (p' : Sub Y Δ) (T : Ty (X ▷ A [ p ]T))
       (ρ : Sub Y X) (e : A [ σ ]T [ p' ]T ≈ A [ p ]T [ ρ ]T) (nσ : p ∘ ρ ≈s σ ∘ p')
       (t̂ : Tm X (T [ ⟨ t [ p ]t ⟩ ]T))
     → Tm Y (T [ ρ ↑ ∘ (wk , coe ([]≈ e) vz) ]T [ ⟨ t [ σ ]t [ p' ]t ⟩ ]T)
subG t σ p p' T ρ e nσ t̂ =
  coe ([]sq (,∘ ∙s ,C≅ {t' = t [ p ]t [ ρ ]t} id∘ (≅coe ≅∙ ≅[] ≅coe)
             ∙s sym≈s (lift⟨⟩ e (≅[∘] ≅∙ ≅[≈s] (sym≈s nσ) ≅∙ ≅sym ≅[∘]))))
      (t̂ [ ρ ]t)

lamG : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm (Γ ▷ A) B) (p : Sub X Γ)
       (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
       (t̂ : Tm (X ▷ A [ p ]T ▷ TA) (TB [ ⟨ t [ p ↑ ∘ wk ]t ⟩ ]T))
     → Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ lam t [ p ]t ⟩ ]T)
lamG {A = A} {B} t p TA TB t̂ =
  coe (sym≈ (tr≈ (tr≈ [∘] ([≈s] cc∘⟨⟩)) (M.PiSub (coe Π[] (lam t [ p ]t)))))
      (lam (lam (coe ([≈s] (,C≅ refl≈s (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅coe ≅∙ ≅[] (≈t→≅
                    (tr≈t (unlamC (tr≈t (coeC lam[]) coe-cancel)) unlam-lam)))))) t̂)))
  where module M = ΠTr (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB

unlamG : {Γ X : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm Γ (Π A B)) (p : Sub X Γ)
         (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ A [ p ]T ▷ TA ▷ B [ p ↑ ∘ wk ]T))
         (t̂ : Tm X (ΠTr.TΠ (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB [ cc Π[] ]T [ ⟨ t [ p ]t ⟩ ]T))
       → Tm (X ▷ A [ p ]T ▷ TA) (TB [ ⟨ unlam t [ p ↑ ∘ wk ]t ⟩ ]T)
unlamG {A = A} {B} t p TA TB t̂ =
  coe ([≈s] (,C≅ refl≈s (≅coe ≅∙ ≅[] (≈t→≅ (sym≈t unlam[])) ≅∙ ≅[∘] ≅∙ ≅sym ≅coe)))
      (unlam (unlam (coe (tr≈ (tr≈ [∘] ([≈s] cc∘⟨⟩)) (M.PiSub (coe Π[] (t [ p ]t)))) t̂)))
  where module M = ΠTr (A [ p ]T) (B [ p ↑ ]T) TA (sym≈ [∘]) TB

lamoG : {Γ X : Con} {B : Ty (Γ ▷o)} (t : Tm (Γ ▷o) B) (p : Sub X Γ) (y : Obj X)
        (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
        (t̂ : Tm (X ▷o ▷ hom (oso y) oz) (TB [ ⟨ t [ p ↑o ∘ wk ]t ⟩ ]T))
      → Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ lamo t [ p ]t ⟩ ]T)
lamoG {B = B} t p y TB t̂ =
  coe (sym≈ (tr≈ (tr≈ [∘] ([≈s] cc∘⟨⟩)) (M.PioSub (coe Πo[] (lamo t [ p ]t)))))
      (lamo (lam (coe ([≈s] (,C≅ refl≈s (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅sym (≅coe ≅∙ ≅[] (≈t→≅
                    (tr≈t (unlamoC (tr≈t (coeC lamo[]) coe-cancel)) unlamo-lamo)))))) t̂)))
  where module M = ΠoTr y (B [ p ↑o ]T) (sym≈ [∘]) TB

unlamoG : {Γ X : Con} {B : Ty (Γ ▷o)} (t : Tm Γ (Πo B)) (p : Sub X Γ) (y : Obj X)
          (TB : Ty (X ▷o ▷ hom (oso y) oz ▷ B [ p ↑o ∘ wk ]T))
          (t̂ : Tm X (ΠoTr.TΠo y (B [ p ↑o ]T) (sym≈ [∘]) TB [ cc Πo[] ]T [ ⟨ t [ p ]t ⟩ ]T))
        → Tm (X ▷o ▷ hom (oso y) oz) (TB [ ⟨ unlamo t [ p ↑o ∘ wk ]t ⟩ ]T)
unlamoG {B = B} t p y TB t̂ =
  coe ([≈s] (,C≅ refl≈s (≅coe ≅∙ ≅[] (≈t→≅ (sym≈t unlamo[])) ≅∙ ≅[∘] ≅∙ ≅sym ≅coe)))
      (unlam (unlamo (coe (tr≈ (tr≈ [∘] ([≈s] cc∘⟨⟩)) (M.PioSub (coe Πo[] (t [ p ]t)))) t̂)))
  where module M = ΠoTr y (B [ p ↑o ]T) (sym≈ [∘]) TB

rflG : {Γ X : Con} {A : Ty Γ} (a : Tm Γ A) (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
     → Tm X (IdTr.IdT T (a [ p ]t) (a [ p ]t) â â [ cc Id[] ]T [ ⟨ rfl a [ p ]t ⟩ ]T)
rflG a p T â =
  coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] (cc∘⟨⟩ ∙s ,C≅ refl≈s (≅coe ≅∙ ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅sym ≅coe)))
                        (IdTrR.reflT T (a [ p ]t) â))))
      (rfl â)

coeG : {Γ X : Con} {A B : Ty Γ} (e : A ≈ B) (t : Tm Γ A) (p : Sub X Γ)
       (TA : Ty (X ▷ A [ p ]T)) (TB : Ty (X ▷ B [ p ]T)) (Ê : TA ≈ TB [ cc ([]≈ e) ]T)
       (t̂ : Tm X (TA [ ⟨ t [ p ]t ⟩ ]T)) → Tm X (TB [ ⟨ coe e t [ p ]t ⟩ ]T)
coeG e t p TA TB Ê t̂ =
  coe (tr≈ ([]≈ Ê) (tr≈ [∘] ([≈s] (cc∘⟨⟩ ∙s ,C≅ refl≈s (≅coe ≅∙ ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)))))) t̂

-- The base case of the translation of Jc C eD d: the translation of
-- coe eD d, at the type the translated eliminator expects (by naturality
-- at reflV and Jcβ).
JBase : {Γ X Z : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
        (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
        (p : Sub X Γ) (p' : Sub Z (Γ ▷ A ▷ IdV A a)) (ρr : Sub X Z) (C' : Ty (Z ▷ C [ p' ]T))
        (natR : p' ∘ ρr ≈s reflV a ∘ p) (eN : C [ reflV a ]T [ p ]T ≈ C [ p' ]T [ ρr ]T)
      → Tm X (C' [ ρr ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ ⟨ coe eD d [ p ]t ⟩ ]T)
      → Tm X (C' [ ⟨ Jc C eD d [ p' ]t ⟩ ]T [ ρr ]T)
JBase C eD d p p' ρr C' natR eN d̂ =
  coe ([]sq (sym≈s (,∘ ∙s ,C≅ {t' = Jc C eD d [ p' ]t [ ρr ]t} id∘ (≅coe ≅∙ ≅[] ≅coe)
                    ∙s sym≈s (lift⟨⟩ eN (≅sym (≅[∘] ≅∙ ≅[≈s] natR ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≈t→≅ Jcβ)))))))
      d̂

-- The translation of Jc C eD d, from the translations TD of D, ÊD of eD
-- and d̂ of d.
JG : {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
     (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
     (p : Sub X Γ) (T : Ty (X ▷ A [ p ]T)) (â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T))
     (C' : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T
               ▷ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T))
     (natR : (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p)
     (eN : C [ reflV a ]T [ p ]T ≈ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T [ SReflG a p T â ]T)
     (TD : Ty (X ▷ D [ p ]T)) (ÊD : TD ≈ C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eD) ]T)
   → Tm X (TD [ ⟨ d [ p ]t ⟩ ]T)
   → Tm (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T)
        (C' [ ⟨ Jc C eD d [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]t ⟩ ]T)
JG {a = a} C eD d p T â C' natR eN TD ÊD d̂ =
  JTr.JT T (a [ p ]t) â (EV a p T) (rVG p a â) ≅coe (C' [ ⟨ Jc C eD d [ _↑ {A = IdV _ a} (p ↑ ∘ wk) ∘ wk ]t ⟩ ]T)
         (JBase C eD d p (_↑ {A = IdV _ a} (p ↑ ∘ wk) ∘ wk) (SReflG a p T â) C' natR eN
                (coeG eD d p TD (C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T) ÊD d̂))

-- Composition: the V-clause, α ∙ ap (s' ·) t̂ ∙ ŝ, with α from the base.
compG : {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
        (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
        (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T))
      → Tm X (homT p y wa wc [ ⟨ s · t [ p ]t ⟩ ]T)
compG {X = X} {a} {b} {c} s t p y bs wa wb wc ŝ t̂ =
  coe (sym≈ (homAtG p y wa wc (s · t [ p ]t)))
      (coe (IdC refl≈ (≅→≈t (≅coe ≅∙ ≅· (≅sym (≅coe ≅∙ ≅·[])) ≅refl)) coe-refl)
           (αt ∙ᴿ (coe (IdC refl≈ (≅→≈t (≅coe ≅∙ PF)) (≅→≈t (≅coe ≅∙ PF)))
                       (apᴸ F (coe (homAtG p y wa wb (t [ p ]t)) t̂))
                   ∙ᴿ coe (homAtG p y wb wc (s [ p ]t)) ŝ)))
  where
    a' = a [ p ]o
    b' = b [ p ]o
    c' = c [ p ]o
    s' : Tm X (hom b' c')
    s' = coe hom[] (s [ p ]t)
    t' : Tm X (hom a' b')
    t' = coe hom[] (t [ p ]t)
    F : Tm (X ▷ hom y b') (hom y c' [ wk ]T)
    F = coe (sym≈ hom[]) (wkh s' wk · coe hom[] vz)
    PF : {x : Tm X (hom y b')} → F ⟨ x ⟩C ≅ s' · x
    PF = ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id])
                                          (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe)
    αt : Tm X (Id (hom y c') ((s' · t') · wa) (s' · (t' · wa)))
    αt = assocApp (coe (tr≈ [∘]₃ ([≈s] εη)) (vz [ wko ]t [ bs ]t)) a' b' c' y s' t' wa
