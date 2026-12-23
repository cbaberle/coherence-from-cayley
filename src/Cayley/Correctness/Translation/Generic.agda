{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translations of the type formers, over any context: Π-types over
-- arrows and over objects, identity types, and based path types, with path
-- induction over the last.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.Generic where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (wkh)
open import Cayley.Correctness.Syntax.Conversions

------------------------------------------------------------------------
-- The translation of Π-types, generically: over a context X, a
-- domain A' and codomain B', a translated domain CA, and a translated
-- codomain CB over X ▷ A' ▷ CA ▷ B''.  TΠ is the translated Π-type
-- (over X ▷ Π A' B'), and PiSub computes it at a function f: it is the
-- Π-type over A' and CA of CB at the application of f (σapp f).

module ΠTr {X : Con} (A' : Ty X) (B' : Ty (X ▷ A')) (CA : Ty (X ▷ A'))
           {B'' : Ty (X ▷ A' ▷ CA)} (eB : B'' ≈ B' [ wk ]T) (CB : Ty (X ▷ A' ▷ CA ▷ B'')) where

  fa : Tm (X ▷ Π A' B' ▷ A' [ wk ]T) (B' [ wk ↑ ]T)
  fa = unlam (coe Π[] vz)

  ρ : Sub (X ▷ Π A' B' ▷ A' [ wk ]T ▷ CA [ wk ↑ ]T) (X ▷ A' ▷ CA ▷ B'')
  ρ = (wk ↑) ↑ , coe (sym≈ (tr≈ ([]≈ eB) (tr≈ [∘] (tr≈ ([≈s] wk∘↑) (sym≈ [∘]))))) (fa [ wk ]t)

  TΠ : Ty (X ▷ Π A' B')
  TΠ = Π (A' [ wk ]T) (Π (CA [ wk ↑ ]T) (CB [ ρ ]T))

  σapp : Tm X (Π A' B') → Sub (X ▷ A' ▷ CA) (X ▷ A' ▷ CA ▷ B'')
  σapp f = id , coe (tr≈ (sym≈ eB) (sym≈ [id])) (unlam f [ wk ]t)

  PiSub : (f : Tm X (Π A' B')) → TΠ [ ⟨ f ⟩ ]T ≈ Π A' (Π CA (CB [ σapp f ]T))
  PiSub f = tr≈ Π[] (tr≈ (ΠC₂ Π[]) (ΠC d₁ (tr≈ (ΠC d₂ e₃) (sym≈ Π[]))))
    where
      σf : Sub X (X ▷ Π A' B')
      σf = ⟨ f ⟩
      d₁ : A' [ wk ]T [ σf ]T ≈ A'
      d₁ = tr≈ [∘] (tr≈ ([≈s] wk∘,) [id])
      L₁ : (wk ↑) ∘ (σf ↑) ≈s cc d₁
      L₁ = spair ∙s ,C≅ (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘)
                        (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑ ≅∙ ≅sym ≅coe)
      d₂ : CA [ wk ↑ ]T [ σf ↑ ]T ≈ CA [ cc d₁ ]T
      d₂ = tr≈ [∘] ([≈s] L₁)
      e' : B' ≈ B' [ wk ↑ ]T [ σf ↑ ]T [ cc (sym≈ d₁) ]T
      e' = sym≈ (tr≈ [∘]₃ (tr≈ ([≈s] (sym≈s ∘∘ ∙s ∘C L₁ refl≈s ∙s cc-inv)) [id]))
      e'' : B' [ cc (sym≈ (sym≈ d₁)) ]T ≈ B' [ wk ↑ ]T [ σf ↑ ]T
      e'' = tr≈ ([≈s] (cc≈ ∙s sym≈s L₁)) (sym≈ [∘])
      P : fa [ σf ↑ ]t ≅ unlam f [ cc (sym≈ (sym≈ d₁)) ]t
      P = ≈t→≅ unlam[]
        ≅∙ ≈t→≅ (unlamC (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅coe {e = ΠC (sym≈ d₁) e'}))))
        ≅∙ ≈t→≅ (unlam-ΠC (sym≈ d₁) e' e'') ≅∙ ≅coe
      M : ((wk ↑) ↑) ∘ ((σf ↑) ↑) ≈s (cc d₁ ↑) ∘ cc d₂
      M = spair ∙s ,C≅ (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C L₁ refl≈s
                        ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
                       (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑
                        ≅∙ ≅sym (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))
           ∙s sym≈s spair
      L₂ : ρ ∘ ((σf ↑) ↑) ≈s (σapp f ∘ (cc d₁ ↑)) ∘ cc d₂
      L₂ = spair ∙s ,C≅ (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s M
                         ∙s sym≈s (sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘) refl≈s ∙s ∘C (∘C wk∘, refl≈s) refl≈s ∙s ∘C id∘ refl≈s))
                        (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘↑ ≅∙ ≅sym ≅[∘]
                         ≅∙ ≅[] P ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘C cc≈ refl≈s)
                         ≅∙ ≅sym (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘]) ≅∙ ≅[] (≅[] ≅vz) ≅∙ ≅[] (≅[] ≅coe)
                                  ≅∙ ≅[] ≅[∘] ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,)))
           ∙s sym≈s spair
      e₃ : CB [ ρ ]T [ (σf ↑) ↑ ]T ≈ CB [ σapp f ]T [ cc d₁ ↑ ]T [ cc d₂ ]T
      e₃ = tr≈ [∘] (tr≈ ([≈s] L₂) (sym≈ (tr≈ ([]≈ [∘]) [∘])))

module ΠoTr {X : Con} (Y : Obj X) (B' : Ty (X ▷o)) {B'' : Ty (X ▷o ▷ hom (oso Y) oz)}
            (eB : B'' ≈ B' [ wk ]T) (CB : Ty (X ▷o ▷ hom (oso Y) oz ▷ B'')) where

  fo : Tm (X ▷ Πo B' ▷o) (B' [ wk ↑o ]T)
  fo = unlamo (coe Πo[] vz)

  ρ : Sub (X ▷ Πo B' ▷o ▷ hom (oso Y) oz [ wk ↑o ]T) (X ▷o ▷ hom (oso Y) oz ▷ B'')
  ρ = (wk ↑o) ↑ , coe (sym≈ (tr≈ ([]≈ eB) (tr≈ [∘] (tr≈ ([≈s] wk∘↑) (sym≈ [∘]))))) (fo [ wk ]t)

  TΠo : Ty (X ▷ Πo B')
  TΠo = Πo (Π (hom (oso Y) oz [ wk ↑o ]T) (CB [ ρ ]T))

  σappo : Tm X (Πo B') → Sub (X ▷o ▷ hom (oso Y) oz) (X ▷o ▷ hom (oso Y) oz ▷ B'')
  σappo f = id , coe (tr≈ (sym≈ eB) (sym≈ [id])) (unlamo f [ wk ]t)

  PioSub : (f : Tm X (Πo B')) → TΠo [ ⟨ f ⟩ ]T ≈ Πo (Π (hom (oso Y) oz) (CB [ σappo f ]T))
  PioSub f = tr≈ Πo[] (ΠoC (tr≈ Π[] (ΠC d₂ e₃)))
    where
      σf : Sub X (X ▷ Πo B')
      σf = ⟨ f ⟩
      I : (wk ↑o) ∘ (σf ↑o) ≈s id
      I = wk↑o∘ wk∘,
      d₂ : hom (oso Y) oz [ wk ↑o ]T [ σf ↑o ]T ≈ hom (oso Y) oz
      d₂ = tr≈ [∘] (tr≈ ([≈s] I) [id])
      e' : B' ≈ B' [ wk ↑o ]T [ σf ↑o ]T
      e' = sym≈ (tr≈ [∘] (tr≈ ([≈s] I) [id]))
      P : fo [ σf ↑o ]t ≅ unlamo f
      P = ≈t→≅ unlamo[]
        ≅∙ ≈t→≅ (unlamoC (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅coe {e = ΠoC e'}))))
        ≅∙ ≈t→≅ (unlamo-ΠoC e') ≅∙ ≅coe
      Mo : ((wk ↑o) ↑) ∘ ((σf ↑o) ↑) ≈s cc d₂
      Mo = spair ∙s ,C≅ (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C I refl≈s ∙s id∘)
                        (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑ ≅∙ ≅sym ≅coe)
      L₂ : ρ ∘ ((σf ↑o) ↑) ≈s σappo f ∘ cc d₂
      L₂ = spair ∙s ,C≅ (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s Mo ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘))
                        (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘↑ ≅∙ ≅sym ≅[∘]
                         ≅∙ ≅[] P
                         ≅∙ ≅sym (≅coe ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘,))
           ∙s sym≈s spair
      e₃ : CB [ ρ ]T [ (σf ↑o) ↑ ]T ≈ CB [ σappo f ]T [ cc d₂ ]T
      e₃ = tr≈ [∘] (tr≈ ([≈s] L₂) (sym≈ [∘]))

------------------------------------------------------------------------
-- The translation of identity types, generically: unary parametricity,
-- 𝒞(Id A s t)(π) = (ŝ ≡ π* t̂), the transport of t̂ back along π.
-- Both J's are over the base X, and the path variable enters only by
-- substitution, so that the value at refl follows from J[]-β.

-- The variable of a hom type, at its objects.
vhom : {Γ X : Con} {a b : Obj Γ} (p : Sub X Γ) → Tm (X ▷ hom a b [ p ]T) (hom (os (a [ p ]o)) (os (b [ p ]o)))
vhom p = coe (tr≈ ([]≈ hom[]) hom[]) vz

-- The translated hom type at a point, generically (over the explicit
-- form of 𝒞T (hom a b), so that no call to 𝒞T is needed).
homAtG : {Γ X : Con} {a b : Obj Γ} (p : Sub X Γ) (y : Obj X)
         (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (u : Tm X (hom a b [ p ]T))
       → Id (hom (os y) (os (b [ p ]o))) (vhom p · wkh wa wk) (wkh wb wk) [ ⟨ u ⟩ ]T
         ≈ Id (hom y (b [ p ]o)) (coe hom[] u · wa) wb
homAtG p y wa wb u =
  tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe)
                                               (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id])))
                      (≅→≈t (≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id])))

-- Paths to x: the motive of symmetry.
PathTo : {Γ : Con} {A : Ty Γ} (x y : Tm Γ A) → Ty (Γ ▷ A ▷ IdV A y)
PathTo {A = A} x y = Id (A [ wk ∘ wk ]T) (coe [∘] (vz [ wk ]t)) (x [ wk ∘ wk ]t)

PathTo-at : {Γ Y : Con} {A : Ty Γ} {x y : Tm Γ A} {τ : Sub Y (Γ ▷ A ▷ IdV A y)} {ρ : Sub Y Γ} {z : Tm Y (A [ ρ ]T)}
          → wk ∘ τ ≈s (ρ , z) → PathTo x y [ τ ]T ≈ Id (A [ ρ ]T) z (x [ ρ ]t)
PathTo-at e = tr≈ Id[] (IdC (tr≈ [∘] ([≈s] W)) (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] e ≅∙ ≅vz))
                                     (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W)))
  where W = ∘∘ ∙s ∘C refl≈s e ∙s wk∘,

module IdTr {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s t : Tm X A')
            (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) (t̂ : Tm X (T [ ⟨ t ⟩ ]T)) where

  Y : Con
  Y = X ▷ Id A' s t

  -- The path variable, as a substitution into the based path space at s.
  τ : Sub Y (X ▷ A' ▷ IdV A' s)
  τ = (wk , t [ wk ]t)
    , coe (tr≈ Id[] (sym≈ (tr≈ IdV[] (IdC ([≈s] wk∘,) (≅→≈t (≅coe ≅∙ ≅[≈s] wk∘,)) (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅vz))))))
          vz

  -- Its inverse, t ≡ s, by J over X.
  symπ : Tm Y (Id (A' [ wk ]T) (t [ wk ]t) (s [ wk ]t))
  symπ = coe (PathTo-at wk∘,) (J (PathTo s s) (coe (tr≈ (IdC (sym≈ [id]) refl≈t (≅→≈t (≅coe ≅∙ ≅sym ≅[id]))) (sym≈ (PathTo-at wk∘reflV))) (rfl s)) [ τ ]t)

  -- The inverse path, as a substitution into the based path space at t.
  τ' : Sub Y (X ▷ A' ▷ IdV A' t)
  τ' = (wk , s [ wk ]t)
     , coe (tr≈ (IdC refl≈ coe-refl coe-refl)
                (sym≈ (tr≈ IdV[] (IdC ([≈s] wk∘,) (≅→≈t (≅coe ≅∙ ≅[≈s] wk∘,)) (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅vz))))))
           symπ

  -- t̂ transported back to s along the path variable.
  tπ : Tm Y (T [ ⟨ s ⟩ ]T [ wk ]T)
  tπ = coe (tr≈ [∘] (tr≈ ([≈s] Q) (sym≈ [∘])))
           (J (T [ wk ]T) (coe (sym≈ (tr≈ [∘] ([≈s] wk∘reflV))) t̂) [ τ' ]t)
    where
      Q : wk ∘ τ' ≈s ⟨ s ⟩ ∘ wk
      Q = wk∘, ∙s sym≈s (,∘ ∙s ,C≅ id∘ (≅coe ≅∙ ≅[] ≅coe))

  -- Opaque, so that instances are compared by their arguments.
  opaque
    IdT : Ty Y
    IdT = Id (T [ ⟨ s ⟩ ]T [ wk ]T) (ŝ [ wk ]t) tπ

  opaque
    unfolding IdT
    IdT-β : IdT ≈ Id (T [ ⟨ s ⟩ ]T [ wk ]T) (ŝ [ wk ]t) tπ
    IdT-β = refl≈

-- At refl: the translated identity type at (s , s , rfl s) is ŝ ≡ ŝ.
module IdTrR {X : Con} {A' : Ty X} (T : Ty (X ▷ A')) (s : Tm X A') (ŝ : Tm X (T [ ⟨ s ⟩ ]T)) where

  open IdTr T s s ŝ ŝ

  F₀ : (wk , s [ wk ]t) ∘ ⟨ rfl s ⟩ ≈s (id , coe (sym≈ [id]) s)
  F₀ = ,∘ ∙s ,C≅ wk∘, (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id] ≅∙ ≅sym ≅coe)

  R : τ ∘ ⟨ rfl s ⟩ ≈s reflV s ∘ id
  R = ,∘ ∙s ,C≅ F₀ (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym ≅coe) ∙s sym≈s (reflV≈ IdV-at) ∙s sym≈s ∘id

  Psym : symπ [ ⟨ rfl s ⟩ ]t ≅ rfl s
  Psym = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ J[]-β R ≅∙ ≅[id] ≅∙ ≅coe

  R' : τ' ∘ ⟨ rfl s ⟩ ≈s reflV s ∘ id
  R' = ,∘ ∙s ,C≅ F₀ (≅coe ≅∙ ≅[] ≅coe ≅∙ Psym ≅∙ ≅sym ≅coe) ∙s sym≈s (reflV≈ IdV-at) ∙s sym≈s ∘id

  reflT : IdT [ ⟨ rfl s ⟩ ]T ≈ Id (T [ ⟨ s ⟩ ]T) ŝ ŝ
  reflT = tr≈ ([]≈ IdT-β) (tr≈ Id[] (IdC (tr≈ [∘] (tr≈ ([≈s] wk∘,) [id])) (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id]))
                        (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ J[]-β R' ≅∙ ≅[id] ≅∙ ≅coe))))

-- IdV, generically: over X ▷ A₀ ▷ T₀ (a point y and its translation ŷ),
-- the translated identity type of a path from a₀ to y; and its value at
-- the refl point (y , ŷ , q) = (a₀ , â , refl).
module IdVTr {X : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T)) where

  X' : Con
  X' = X ▷ A₀ ▷ T₀

  w2 : Sub X' X
  w2 = wk ∘ wk

  s₁ t₁ : Tm X' (A₀ [ w2 ]T)
  s₁ = a₀ [ w2 ]t
  t₁ = coe [∘] (vz [ wk ]t)

  T₁ : Ty (X' ▷ A₀ [ w2 ]T)
  T₁ = T₀ [ w2 ↑ ]T

  Sw : ⟨ a₀ ⟩ ∘ w2 ≈s (w2 ↑) ∘ ⟨ s₁ ⟩
  Sw = ,∘ ∙s ,C≅ {t' = U} (id∘ ∙s sym≈s ∘id) (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym ≅coe)
          ∙s sym≈s (↑∘, {u' = U} (≅coe ≅∙ ≅sym ≅coe))
    where
      U : Tm X' (A₀ [ w2 ∘ id ]T)
      U = coe ([≈s] (sym≈s ∘id)) s₁

  ŝ₁ : Tm X' (T₁ [ ⟨ s₁ ⟩ ]T)
  ŝ₁ = coe ([]sq Sw) (â [ w2 ]t)

  t̂₁ : Tm X' (T₁ [ ⟨ t₁ ⟩ ]T)
  t̂₁ = coe (tr≈ ([≈s] (spair ∙s sym≈s (↑∘, {u' = U'} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ ∘id ≅coe))) (sym≈ [∘])) vz
    where
      U' : Tm X' (A₀ [ w2 ∘ id ]T)
      U' = coe ([≈s] (sym≈s ∘id)) t₁

  open IdTr T₁ s₁ t₁ ŝ₁ t̂₁ public

  IdVT : Ty (X' ▷ IdV A₀ a₀ [ wk ]T)
  IdVT = IdT [ cc IdV[] ]T

  σ₂ : Sub X X'
  σ₂ = ⟨ a₀ ⟩ , â

  W2 : w2 ∘ σ₂ ≈s id
  W2 = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,

  Pa : s₁ [ σ₂ ]t ≅ a₀
  Pa = ≅[∘] ≅∙ ≅[≈s] W2 ≅∙ ≅[id]

  Pt : t₁ [ σ₂ ]t ≅ a₀
  Pt = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe

  module AtRefl (r₁ : Tm X (Id (A₀ [ w2 ]T) s₁ t₁ [ σ₂ ]T)) (pr : r₁ ≅ rfl a₀) where

    ρ₀ : Sub X Y
    ρ₀ = σ₂ , r₁

    R₁ : τ ∘ ρ₀ ≈s reflV s₁ ∘ σ₂
    R₁ = ,∘ ∙s ,C≅ (,∘ ∙s ,C≅ (wk∘, ∙s sym≈s id∘)
                              (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ Pt ≅∙ ≅sym Pa ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe))
                     ∙s sym≈s ,∘)
                   (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ pr
                    ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅rfl Pa))
       ∙s sym≈s (∘C (reflV≈ IdV-at) refl≈s ∙s ,∘)

    Psym : symπ [ ρ₀ ]t ≅ rfl a₀
    Psym = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ J[]-β R₁ ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅rfl Pa

    R₁' : τ' ∘ ρ₀ ≈s reflV t₁ ∘ σ₂
    R₁' = ,∘ ∙s ,C≅ (,∘ ∙s ,C≅ (wk∘, ∙s sym≈s id∘)
                               (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ Pa ≅∙ ≅sym Pt ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe))
                      ∙s sym≈s ,∘)
                    (≅coe ≅∙ ≅[] ≅coe ≅∙ Psym
                     ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅rfl Pt))
        ∙s sym≈s (∘C (reflV≈ IdV-at) refl≈s ∙s ,∘)

    reflT : IdT [ ρ₀ ]T ≈ Id (T₀ [ ⟨ a₀ ⟩ ]T) â â
    reflT = tr≈ ([]≈ IdT-β) (tr≈ Id[] (IdC (tr≈ ([]≈ ([]≈ (sym≈ ([]sq Sw)))) (tr≈ [∘]₃ (tr≈ ([≈s] (∘C refl≈s wk∘, ∙s W2)) [id])))
                          (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W2 ≅∙ ≅[id]))
                          (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ J[]-β R₁' ≅∙ ≅[] ≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz))))

  -- The same, at any point (y , ŷ , q) = (a₀ , ŷ , refl) over a base π:
  -- the translated identity type is the path type from â to ŷ.
  module AtReflG {U : Con} (π : Sub U X) (ρ₀ : Sub U Y)
                 (F2 : wk ∘ (wk ∘ ρ₀) ≈s ⟨ a₀ ⟩ ∘ π) (F4 : vz [ ρ₀ ]t ≅ rfl (a₀ [ π ]t))
                 (ŷ : Tm U (T₀ [ ⟨ a₀ ⟩ ]T [ π ]T)) (F3 : vz [ wk ∘ ρ₀ ]t ≅ ŷ) where

    σ : Sub U X'
    σ = wk ∘ ρ₀

    W2' : w2 ∘ σ ≈s π
    W2' = ∘∘ ∙s ∘C refl≈s F2 ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s id∘

    Pa' : s₁ [ σ ]t ≅ a₀ [ π ]t
    Pa' = ≅[∘] ≅∙ ≅[≈s] W2'

    Pt' : t₁ [ σ ]t ≅ a₀ [ π ]t
    Pt' = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] F2 ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)

    R₁ : τ ∘ ρ₀ ≈s reflV s₁ ∘ σ
    R₁ = ,∘ ∙s ,C≅ (,∘ ∙s ,C≅ (sym≈s id∘)
                              (≅coe ≅∙ ≅[∘] ≅∙ Pt' ≅∙ ≅sym Pa' ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe))
                     ∙s sym≈s ,∘)
                   (≅coe ≅∙ ≅[] ≅coe ≅∙ F4
                    ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅rfl Pa'))
       ∙s sym≈s (∘C (reflV≈ IdV-at) refl≈s ∙s ,∘)

    Psym : symπ [ ρ₀ ]t ≅ rfl (a₀ [ π ]t)
    Psym = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ J[]-β R₁ ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅rfl Pa'

    R₁' : τ' ∘ ρ₀ ≈s reflV t₁ ∘ σ
    R₁' = ,∘ ∙s ,C≅ (,∘ ∙s ,C≅ (sym≈s id∘)
                               (≅coe ≅∙ ≅[∘] ≅∙ Pa' ≅∙ ≅sym Pt' ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe))
                      ∙s sym≈s ,∘)
                    (≅coe ≅∙ ≅[] ≅coe ≅∙ Psym
                     ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe ≅∙ ≅rfl Pt'))
        ∙s sym≈s (∘C (reflV≈ IdV-at) refl≈s ∙s ,∘)

    Ptπ : tπ [ ρ₀ ]t ≅ vz [ σ ]t
    Ptπ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ J[]-β R₁' ≅∙ ≅[] ≅coe ≅∙ ≅[] ≅coe

    reflTG : IdT [ ρ₀ ]T ≈ Id (T₀ [ ⟨ a₀ ⟩ ]T [ π ]T) (â [ π ]t) ŷ
    reflTG = tr≈ ([]≈ IdT-β) (tr≈ Id[] (IdC (tr≈ ([]≈ ([]≈ (sym≈ ([]sq Sw)))) (tr≈ [∘]₃ ([≈s] W2')))
                           (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W2'))
                           (≅→≈t (≅coe ≅∙ Ptπ ≅∙ F3))))

-- The based path type, as an identity type over the extended context.
IdVη : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} → IdV A a ≈ Id (A [ wk ]T) (a [ wk ]t) vz
IdVη = tr≈ (sym≈ [id]) (tr≈ IdV[] (IdC ([≈s] ∘id) (≅→≈t (≅coe ≅∙ ≅[≈s] ∘id))
                                                  (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅[id]))))

------------------------------------------------------------------------
-- Path induction over the translated based path space.  Over
-- Z = X ▷ A₀ ▷ T₀ ▷ Q ▷ Q̂ (a point y, its translation ŷ, a path
-- q : a₀ ≡ y, and its translation q̂ : â ≡ q* ŷ), a term of any type D
-- from its value at the refl point ρr = (a₀ , â , rq , rq̂).  Exchange to
-- (y , q , ŷ , q̂); J on (y , q), with a Π-motive over (ŷ , q̂); and at
-- q = refl, where the translated IdV is the based path space at â
-- (AtReflG), J on (ŷ , q̂).  Q is the type of q in the translated
-- context, converted to IdV by E; rq is the path at refl, as a term of Q.

module JTr {X : Con} {A₀ : Ty X} (T₀ : Ty (X ▷ A₀)) (a₀ : Tm X A₀) (â : Tm X (T₀ [ ⟨ a₀ ⟩ ]T))
           {Q : Ty (X ▷ A₀ ▷ T₀)} (E : Q ≈ IdV A₀ a₀ [ wk ]T)
           (rq : Tm X (Q [ ⟨ a₀ ⟩ , â ]T)) (prq : rq ≅ rfl a₀) where

  open IdVTr T₀ a₀ â

  Q̂ : Ty (X' ▷ Q)
  Q̂ = IdVT [ cc E ]T

  Z : Con
  Z = X' ▷ Q ▷ Q̂

  -- The refl point.
  r₁ : Tm X (Id (A₀ [ w2 ]T) s₁ t₁ [ σ₂ ]T)
  r₁ = coe ([]≈ (tr≈ E IdV[])) rq

  module MR = AtRefl r₁ (≅coe ≅∙ prq)

  rq̂ : Tm X (Q̂ [ σ₂ , rq ]T)
  rq̂ = coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] (cc∘, {u' = coe ([]≈ E) rq} (≅sym ≅coe)))
                  (tr≈ [∘] (tr≈ ([≈s] (cc∘, {u' = r₁} (≅coe ≅∙ ≅sym ≅coe))) MR.reflT)))))
           (rfl â)

  ρr : Sub X Z
  ρr = (σ₂ , rq) , rq̂

  V : Con
  V = X ▷ A₀ ▷ IdV A₀ a₀

  -- The exchange, (y , q , ŷ , q̂) ↦ (y , ŷ , q , q̂).
  ex₄ : Sub (V ▷ T₀ [ wk ]T) (X' ▷ Q)
  ex₄ = wk ↑ , coe (sym≈ (tr≈ ([]≈ E) (tr≈ [∘] (tr≈ ([≈s] wk∘↑) (sym≈ [∘]))))) (vz [ wk ]t)

  ex : Sub (V ▷ T₀ [ wk ]T ▷ Q̂ [ ex₄ ]T) Z
  ex = ex₄ ↑

  -- And back.
  π₃ : Sub (X' ▷ Q) V
  π₃ = wk ∘ wk , coe (tr≈ ([]≈ E) [∘]) vz

  ex⁻ : Sub Z V
  ex⁻ = π₃ ∘ wk

  Wy : (wk ∘ wk) ∘ wk ≈s wk ∘ ex⁻
  Wy = ∘C (sym≈s wk∘,) refl≈s ∙s ∘∘

  ŷz : Tm Z (T₀ [ wk ]T [ ex⁻ ]T)
  ŷz = coe (tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] Wy) (sym≈ [∘])))) (vz [ wk ]t [ wk ]t)

  A1 : wk ↑ ∘ (ex⁻ , ŷz) ≈s wk ∘ wk
  A1 = ↑∘, {u' = coe [∘] ŷz} (≅sym ≅coe)
       ∙s ,C≅ (sym≈s Wy ∙s ∘∘) (≅coe ≅∙ ≅coe ≅∙ ≅[∘] ≅∙ ≅sym ≅coe)
       ∙s sym≈s spair

  exA : ex₄ ∘ (ex⁻ , ŷz) ≈s wk
  exA = ,∘ ∙s ,C≅ A1 (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅sym ≅coe)
        ∙s sym≈s spair

  q̂z : Tm Z (Q̂ [ ex₄ ]T [ ex⁻ , ŷz ]T)
  q̂z = coe (tr≈ ([≈s] (sym≈s exA)) (sym≈ [∘])) vz

  exB : ex ∘ ((ex⁻ , ŷz) , q̂z) ≈s id
  exB = ↑∘, {u' = coe ([≈s] (sym≈s exA)) vz} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ exA ≅coe ∙s sym≈s η

  -- At q = refl.
  T̂ : Ty X
  T̂ = T₀ [ ⟨ a₀ ⟩ ]T

  E₁ : T̂ ≈ T₀ [ wk ]T [ reflV a₀ ]T
  E₁ = sym≈ (tr≈ [∘] ([≈s] wk∘reflV))

  ρ₁ : Sub (X ▷ T₀ [ wk ]T [ reflV a₀ ]T) (V ▷ T₀ [ wk ]T)
  ρ₁ = reflV a₀ ↑

  θ : Sub (X ▷ T̂) Y
  θ = cc IdV[] ∘ (cc E ∘ (ex₄ ∘ (ρ₁ ∘ cc E₁)))

  L1 : wk ∘ θ ≈s wk ↑ ∘ (ρ₁ ∘ cc E₁)
  L1 = sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s

  Wr : wk ∘ (ρ₁ ∘ cc E₁) ≈s reflV a₀ ∘ wk
  Wr = sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,

  F2 : wk ∘ (wk ∘ θ) ≈s ⟨ a₀ ⟩ ∘ wk
  F2 = ∘C refl≈s L1 ∙s sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s Wr ∙s sym≈s ∘∘ ∙s ∘C wk∘reflV refl≈s

  F3 : vz [ wk ∘ θ ]t ≅ vz {A = T̂}
  F3 = ≅[≈s] L1 ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc

  VR : vz [ reflV a₀ ]t ≅ rfl a₀
  VR = ≅[≈s] (reflV≈ IdV-at) ≅∙ ≅vz ≅∙ ≅coe

  F4 : vz [ θ ]t ≅ rfl (a₀ [ wk ]t)
  F4 = ≅sym ≅[∘] ≅∙ ≅[] ≅vzcc ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vzcc ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe)
       ≅∙ ≅[∘] ≅∙ ≅[≈s] Wr ≅∙ ≅sym ≅[∘] ≅∙ ≅[] VR ≅∙ ≈t→≅ rfl[] ≅∙ ≅coe

  module G = AtReflG wk θ F2 F4 vz F3

  E₂ : IdV T̂ â ≈ Q̂ [ ex₄ ]T [ ρ₁ ]T [ cc E₁ ]T
  E₂ = tr≈ IdVη (tr≈ (sym≈ G.reflTG) (sym≈ (tr≈ [∘] (tr≈ [∘] (tr≈ [∘] [∘])))))

  -- The refl point, reached through the exchange.
  r₃ : Sub X (X ▷ T̂ ▷ IdV T̂ â)
  r₃ = reflV â

  W₂ : wk ∘ (cc E₁ ↑ ∘ (cc E₂ ∘ r₃)) ≈s ⟨ coe E₁ â ⟩
  W₂ = sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘
       ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s wk∘reflV) ∙s cc∘⟨⟩

  U₁ : Tm X (T₀ [ wk ]T [ reflV a₀ ∘ id ]T)
  U₁ = coe ([≈s] (sym≈s ∘id)) (coe E₁ â)

  ν : Sub X (V ▷ T₀ [ wk ]T)
  ν = reflV a₀ ∘ id , U₁

  Wμ : wk ∘ (ρ₁ ↑ ∘ (cc E₁ ↑ ∘ (cc E₂ ∘ r₃))) ≈s ν
  Wμ = sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s W₂ ∙s ↑∘, (≅coe ≅∙ ≅sym ≅coe)

  Z3 : wk ↑ ∘ ν ≈s σ₂
  Z3 = ↑∘, {u' = coe [∘] U₁} (≅sym ≅coe) ∙s ,C≅ (∘C refl≈s ∘id ∙s wk∘reflV) (≅coe ≅∙ ≅coe ≅∙ ≅coe)

  Z4 : ex₄ ∘ (wk ∘ (ρ₁ ↑ ∘ (cc E₁ ↑ ∘ (cc E₂ ∘ r₃)))) ≈s (σ₂ , rq)
  Z4 = ∘C refl≈s Wμ ∙s ,∘
       ∙s ,C≅ Z3 (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[≈s] ∘id ≅∙ VR ≅∙ ≅sym prq)

  Vμ : vz [ ρ₁ ↑ ∘ (cc E₁ ↑ ∘ (cc E₂ ∘ r₃)) ]t ≅ rfl â
  Vμ = ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vzcc
       ≅∙ ≅[≈s] (reflV≈ IdV-at) ≅∙ ≅vz ≅∙ ≅coe

  Z5 : ex ∘ (ρ₁ ↑ ∘ (cc E₁ ↑ ∘ (cc E₂ ∘ r₃))) ≈s ρr
  Z5 = ∘C ↑-def refl≈s ∙s ,∘ ∙s ,C≅ (∘∘ ∙s Z4) (≅coe ≅∙ ≅[] ≅coe ≅∙ Vμ ≅∙ ≅sym ≅coe)

  module _ (D : Ty Z) where

    C₁ : Ty V
    C₁ = Π (T₀ [ wk ]T) (Π (Q̂ [ ex₄ ]T) (D [ ex ]T))

    G₂ : Ty (X ▷ T̂ ▷ IdV T̂ â)
    G₂ = D [ ex ]T [ ρ₁ ↑ ]T [ cc E₁ ↑ ]T [ cc E₂ ]T

    ΠE : Π T̂ (Π (IdV T̂ â) G₂) ≈ C₁ [ reflV a₀ ]T
    ΠE = tr≈ (ΠC E₁ (tr≈ (ΠC E₂ refl≈) (sym≈ Π[]))) (sym≈ (tr≈ Π[] (ΠC₂ Π[])))

    -- The base case's conversion (named, so that lemmas about JT can
    -- spell JT's body as it is: Evaluation.GenericJ).
    Ed : D [ ρr ]T ≈ G₂ [ r₃ ]T
    Ed = sym≈ (tr≈ [∘] (tr≈ [∘] (tr≈ [∘] (tr≈ [∘] ([≈s] Z5)))))

    JT : Tm X (D [ ρr ]T) → Tm Z D
    JT d = coe (tr≈ [∘] (tr≈ ([≈s] exB) [id]))
               (appS (appS (J C₁ (coe ΠE (lam (lam (J G₂ (coe Ed d))))) [ ex⁻ ]t) ŷz) q̂z)
