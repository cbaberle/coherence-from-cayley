{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translated word of a cell can be pulled back along a substitution into
-- a translated context.
--
-- The J-extension of a cell is a term of the translated Π-type of the cell
-- below it, over θ's domain, so its λ-telescope is the translated word
-- pulled back along θ.  A pullback datum PB Γ is a substitution ρ into 𝒞C Γ
-- from a context Y, with a projection p' to a source context Δ, a source
-- substitution σ, the naturality of the projection, and the image y' of the
-- translated base object.  PBo and PBl lift it over an object and a letter,
-- as the translation's own clauses for σ ↑o and σ ↑ do (SLiftoG with
-- natLiftoG; the lift with natLiftG); PBW lifts it along a word.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.PulledBackTelescope where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.TypeNaturality
open import Cayley.Correctness.Translation.JBeta using (↑⟨⟩)
open import Cayley.Correctness.Translation.CanonicalSubstitution using (lwk ; lvz)

record PB (Γ : Con) : SSet where
  constructor pb
  field
    Y  : Con
    Δ  : Con
    p' : Sub Y Δ
    σ  : Sub Δ Γ
    ρ  : Sub Y (𝒞C Γ)
    nσ : 𝒞p Γ ∘ ρ ≈s σ ∘ p'
open PB public

-- The image of the translated base object (defined, so that every
-- transport along it computes away).
y' : {Γ : Con} (b : PB Γ) → Obj (Y b)
y' {Γ} b = 𝒞y Γ [ ρ b ]o

-- The conversion of a type along a pullback datum.
Nb : {Γ : Con} (b : PB Γ) (A : Ty Γ) → A [ σ b ]T [ p' b ]T ≈ A [ 𝒞p Γ ]T [ ρ b ]T
Nb b A = []sq (sym≈s (nσ b))

-- The naturality of the lifted data, opaque: unfolded along a concrete
-- word, the conversion derivations of the layers nest, and every
-- comparison of the lifted substitutions would unfold them.
abstract
  nσo : {Γ : Con} (b : PB Γ)
      → (𝒞p Γ ↑o ∘ wk {A = hom (oso (𝒞y Γ)) oz}) ∘ SLiftoG (𝒞y Γ) (ρ b) reflˢ
        ≈s (σ b ↑o) ∘ (p' b ↑o ∘ wk {A = hom (oso (y' b)) oz})
  nσo {Γ} b = natLiftoG (𝒞p Γ) (p' b) (σ b) (𝒞y Γ) (ρ b) reflˢ (nσ b)

  nσl : {Γ : Con} (A : Ty Γ) (b : PB Γ)
      → (𝒞p Γ ↑ ∘ wk {A = 𝒞T A}) ∘ (_↑ {A = 𝒞T A} (ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz)))
        ≈s (_↑ {A = A} (σ b)) ∘ (_↑ {A = A [ σ b ]T} (p' b) ∘ wk {A = 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T})
  nσl {Γ} A b = natLiftG (𝒞p Γ) (p' b) (σ b) (𝒞T A) (ρ b) (Nb b A) (nσ b)

-- Over one object.
PBo : {Γ : Con} → PB Γ → PB (Γ ▷o)
PBo {Γ} b = pb (Y b ▷o ▷ hom (oso (y' b)) oz) (Δ b ▷o) (p' b ↑o ∘ wk) (σ b ↑o)
               (SLiftoG (𝒞y Γ) (ρ b) reflˢ) (nσo b)

-- Over one letter.
PBl : {Γ : Con} (A : Ty Γ) → PB Γ → PB (Γ ▷ A)
PBl {Γ} A b = pb (Y b ▷ A [ σ b ]T [ p' b ]T ▷ 𝒞T A [ ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz) ]T)
                 (Δ b ▷ A [ σ b ]T) (p' b ↑ ∘ wk) (σ b ↑)
                 ((ρ b ↑ ∘ (wk , coe ([]≈ (Nb b A)) vz)) ↑) (nσl A b)

-- Along a word.
PBW : {Γ : Con} (m : ℕᵉ) → PB Γ → PB (Γ ▷W m)
PBW zero b    = PBl _ (PBl _ (PBo (PBo (PBo b))))
PBW (suc m) b = PBl _ (PBo (PBW m b))

------------------------------------------------------------------------
-- One layer of λ-closure: the translated Π-type at (ρ , f) is the Π over
-- the pulled-back binders of the translated codomain at the lifted ρ and
-- at f applied.  By ΠoSubtr/ΠSubtr (pullback), PioSub/PiSub (evaluation
-- at f), and a conversion of substitutions back to the form (ρ₁ , f₂).

-- A pair as a lift and a section.
pairS : {Γ Y : Con} {A : Ty Γ} {ρ : Sub Y Γ} {f : Tm Y (A [ ρ ]T)}
      → (ρ , f) ≈s (_↑ {A = A} ρ ∘ cc (refl≈ {A = A [ ρ ]T})) ∘ ⟨ f ⟩
pairS = sym≈s (∘∘ ∙s ∘C refl≈s (∘C cc-id refl≈s ∙s id∘) ∙s ↑⟨⟩)

module LayerO {Γ : Con} (b : PB Γ) (B' : Ty (Γ ▷o)) where

  S₁ : Sub (Y (PBo b)) (𝒞C (Γ ▷o))
  S₁ = SLiftoG (𝒞y Γ) (ρ b) reflˢ

  N↑ : B' [ σ b ↑o ]T [ p' b ↑o ∘ wk {A = hom (oso (y' b)) oz} ]T ≈ B' [ 𝒞p Γ ↑o ∘ wk ]T [ S₁ ]T
  N↑ = []sq (sym≈s (nσo b))

  d : Πo B' [ 𝒞p Γ ]T [ ρ b ]T ≈ Πo (B' [ σ b ↑o ]T) [ p' b ]T
  d = tr≈ (sym≈ (Nb b (Πo B'))) ([]≈ Πo[])

  module T' = ΠoTr (y' b) (B' [ σ b ↑o ]T [ p' b ↑o ]T) (sym≈ [∘]) (𝒞T B' [ S₁ ↑ ∘ cc N↑ ]T)

  sub : 𝒞T (Πo B') [ ρ b ↑ ∘ cc refl≈ ]T ≈ T'.TΠo [ cc Πo[] ]T [ cc d ]T
  sub = ΠoSubtr (𝒞p Γ) (p' b) (σ b) (ρ b) (𝒞y Γ) reflˢ (𝒞T B') (nσ b) N↑ refl≈ d

  module _ (f : Tm (Y b) (Πo B' [ 𝒞p Γ ]T [ ρ b ]T)) where

    f₁ : Tm (Y b) (Πo (B' [ σ b ↑o ]T [ p' b ↑o ]T))
    f₁ = coe Πo[] (coe d f)

    f₂ : Tm (Y (PBo b)) (B' [ 𝒞p (Γ ▷o) ]T [ S₁ ]T)
    f₂ = coe (tr≈ [∘] N↑) (unlamo f₁ [ wk ]t)

    Lσ : (S₁ ↑ ∘ cc N↑) ∘ T'.σappo f₁ ≈s (S₁ , f₂)
    Lσ = ≈sV (lwk ∙s ∘C refl≈s wk∘, ∙s ∘id ∙s sym≈s wk∘,)
             (lvz ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅vz ≅∙ ≅coe))

    step : 𝒞T (Πo B') [ ρ b , f ]T ≈ Πo (Π (hom (oso (y' b)) oz) (𝒞T B' [ S₁ , f₂ ]T))
    step = tr≈ ([≈s] pairS) (tr≈ (sym≈ [∘]) (tr≈ ([]≈ sub) (tr≈ ([]≈ [∘]) (tr≈ [∘]
             (tr≈ ([≈s] (∘∘ ∙s ∘C refl≈s cc∘⟨⟩ ∙s cc∘⟨⟩))
             (tr≈ (T'.PioSub f₁) (ΠoC (ΠC₂ (tr≈ [∘] ([≈s] Lσ))))))))))

module LayerL {Γ : Con} (b : PB Γ) (A : Ty Γ) (B' : Ty (Γ ▷ A)) where

  S₁ : Sub (Y (PBl A b)) (𝒞C (Γ ▷ A))
  S₁ = (ρ b ↑ ∘ cc (Nb b A)) ↑

  N↑ : B' [ σ b ↑ ]T [ p' b ↑ ∘ wk {A = 𝒞T A [ ρ b ↑ ∘ cc (Nb b A) ]T} ]T ≈ B' [ 𝒞p Γ ↑ ∘ wk ]T [ S₁ ]T
  N↑ = []sq (sym≈s (nσl A b))

  d : Π A B' [ 𝒞p Γ ]T [ ρ b ]T ≈ Π (A [ σ b ]T) (B' [ σ b ↑ ]T) [ p' b ]T
  d = tr≈ (sym≈ (Nb b (Π A B'))) ([]≈ Π[])

  module T' = ΠTr (A [ σ b ]T [ p' b ]T) (B' [ σ b ↑ ]T [ p' b ↑ ]T) (𝒞T A [ ρ b ↑ ∘ cc (Nb b A) ]T) (sym≈ [∘])
                  (𝒞T B' [ S₁ ↑ ∘ cc N↑ ]T)

  sub : 𝒞T (Π A B') [ ρ b ↑ ∘ cc refl≈ ]T ≈ T'.TΠ [ cc Π[] ]T [ cc d ]T
  sub = ΠSubtr (𝒞p Γ) (p' b) (σ b) (ρ b) (𝒞T A) (𝒞T B') (Nb b A) (nσ b) N↑ refl≈ d

  module _ (f : Tm (Y b) (Π A B' [ 𝒞p Γ ]T [ ρ b ]T)) where

    f₁ : Tm (Y b) (Π (A [ σ b ]T [ p' b ]T) (B' [ σ b ↑ ]T [ p' b ↑ ]T))
    f₁ = coe Π[] (coe d f)

    f₂ : Tm (Y (PBl A b)) (B' [ 𝒞p (Γ ▷ A) ]T [ S₁ ]T)
    f₂ = coe (tr≈ [∘] N↑) (unlam f₁ [ wk ]t)

    Lσ : (S₁ ↑ ∘ cc N↑) ∘ T'.σapp f₁ ≈s (S₁ , f₂)
    Lσ = ≈sV (lwk ∙s ∘C refl≈s wk∘, ∙s ∘id ∙s sym≈s wk∘,)
             (lvz ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅vz ≅∙ ≅coe))

    step : 𝒞T (Π A B') [ ρ b , f ]T
           ≈ Π (A [ σ b ]T [ p' b ]T) (Π (𝒞T A [ ρ b ↑ ∘ cc (Nb b A) ]T) (𝒞T B' [ S₁ , f₂ ]T))
    step = tr≈ ([≈s] pairS) (tr≈ (sym≈ [∘]) (tr≈ ([]≈ sub) (tr≈ ([]≈ [∘]) (tr≈ [∘]
             (tr≈ ([≈s] (∘∘ ∙s ∘C refl≈s cc∘⟨⟩ ∙s cc∘⟨⟩))
             (tr≈ (T'.PiSub f₁) (ΠC₂ (ΠC₂ (tr≈ [∘] ([≈s] Lσ))))))))))

------------------------------------------------------------------------
-- λ-closure along a word: the Π-closure over the pulled-back telescope
-- (ΠPBW), its congruence, the application of a function to the telescope
-- (appPB), the conversion of the translated Π-type (TPB), and the λ's
-- (lamPB).

ΠPBo : {Γ : Con} (b : PB Γ) → Ty (Y (PBo b)) → Ty (Y b)
ΠPBo b X = Πo (Π (hom (oso (y' b)) oz) X)

ΠPBl : {Γ : Con} (A : Ty Γ) (b : PB Γ) → Ty (Y (PBl A b)) → Ty (Y b)
ΠPBl A b X = Π (A [ σ b ]T [ p' b ]T) (Π (𝒞T A [ ρ b ↑ ∘ cc (Nb b A) ]T) X)

ΠPBW : {Γ : Con} (m : ℕᵉ) (b : PB Γ) → Ty (Y (PBW m b)) → Ty (Y b)
ΠPBW zero b X    = ΠPBo b (ΠPBo (PBo b) (ΠPBo (PBo (PBo b))
                     (ΠPBl _ (PBo (PBo (PBo b))) (ΠPBl _ (PBl _ (PBo (PBo (PBo b)))) X))))
ΠPBW (suc m) b X = ΠPBW m b (ΠPBo (PBW m b) (ΠPBl _ (PBo (PBW m b)) X))

ΠPBWC : {Γ : Con} (m : ℕᵉ) (b : PB Γ) {X X' : Ty (Y (PBW m b))} → X ≈ X' → ΠPBW m b X ≈ ΠPBW m b X'
ΠPBWC zero b e    = ΠoC (ΠC₂ (ΠoC (ΠC₂ (ΠoC (ΠC₂ (ΠC₂ (ΠC₂ (ΠC₂ (ΠC₂ e)))))))))
ΠPBWC (suc m) b e = ΠPBWC m b (ΠoC (ΠC₂ (ΠC₂ (ΠC₂ e))))

lamPB : {Γ : Con} (m : ℕᵉ) (b : PB Γ) {X : Ty (Y (PBW m b))} → Tm (Y (PBW m b)) X → Tm (Y b) (ΠPBW m b X)
lamPB zero b t    = lamo (lam (lamo (lam (lamo (lam (lam (lam (lam (lam t)))))))))
lamPB (suc m) b t = lamPB m b (lamo (lam (lam (lam t))))

appPB : {Γ : Con} (m : ℕᵉ) (b : PB Γ) (B : Ty (Γ ▷W m))
      → Tm (Y b) (ΠW m B [ 𝒞p Γ ]T [ ρ b ]T) → Tm (Y (PBW m b)) (B [ 𝒞p (Γ ▷W m) ]T [ ρ (PBW m b) ]T)
appPB zero b B f =
  LayerL.f₂ (PBl _ (PBo (PBo (PBo b)))) _ B
    (LayerL.f₂ (PBo (PBo (PBo b))) _ _
      (LayerO.f₂ (PBo (PBo b)) _
        (LayerO.f₂ (PBo b) _
          (LayerO.f₂ b _ f))))
appPB (suc m) b B f =
  LayerL.f₂ (PBo (PBW m b)) _ B (LayerO.f₂ (PBW m b) _ (appPB m b _ f))

TPB : {Γ : Con} (m : ℕᵉ) (b : PB Γ) (B : Ty (Γ ▷W m)) (f : Tm (Y b) (ΠW m B [ 𝒞p Γ ]T [ ρ b ]T))
    → 𝒞T (ΠW m B) [ ρ b , f ]T ≈ ΠPBW m b (𝒞T B [ ρ (PBW m b) , appPB m b B f ]T)
TPB zero b B f =
  tr≈ (LayerO.step b _ f)
  (ΠoC (ΠC₂ (tr≈ (LayerO.step (PBo b) _ f₁)
  (ΠoC (ΠC₂ (tr≈ (LayerO.step (PBo (PBo b)) _ f₂)
  (ΠoC (ΠC₂ (tr≈ (LayerL.step (PBo (PBo (PBo b))) _ _ f₃)
  (ΠC₂ (ΠC₂ (LayerL.step (PBl _ (PBo (PBo (PBo b)))) _ B f₄))))))))))))
  where
    f₁ = LayerO.f₂ b _ f
    f₂ = LayerO.f₂ (PBo b) _ f₁
    f₃ = LayerO.f₂ (PBo (PBo b)) _ f₂
    f₄ = LayerL.f₂ (PBo (PBo (PBo b))) _ _ f₃
TPB (suc m) b B f =
  tr≈ (TPB m b _ f)
      (ΠPBWC m b (tr≈ (LayerO.step (PBW m b) _ fm)
                      (ΠoC (ΠC₂ (LayerL.step (PBo (PBW m b)) _ B (LayerO.f₂ (PBW m b) _ fm))))))
  where
    fm = appPB m b _ f
