{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The translated word, pulled back to another context, maps into the chain
-- of singletons over the word.
--
-- With this map, a term built over the chain gives a term of the translated
-- Π-type.
--
-- The J-extension is built over the chain (Translation.JExtension), whose
-- singletons come in the opposite order to the pulled-back translated word
-- (Translation.PulledBackTelescope): the chain starts at the word's first
-- object, the telescope ends with it.  ζG maps the telescope into the chain
-- with an accumulator: over a map ψ into the chain's base Ψ and a map χ into
-- the telescope's m-prefix, coherent with them (C1 on the word, C2 on the
-- first world), the step m + 1 → m extends ψ by the first object's world and
-- the new letter's lift (turned from the translated hom-type into IdV), and
-- projects χ.
--
-- The word's originals are read off the telescope by ω, built layer by layer
-- in the same shape as the datum's projection, so that objects compute
-- equally on both sides; Oy and Of are the facts about the base object and
-- the first object, by computation on the two cases.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.TelescopeToChain where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Kernel
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW ; lwk ; lvz ; ≈soV)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain

------------------------------------------------------------------------
-- The originals of a pulled-back telescope, layer by layer.

ωo : {Γ : Con} (b : PB Γ) {Y₀ : Con} → Sub (Y b) Y₀ → Sub (Y (PBo b)) (Y₀ ▷o)
ωo b ω' = ω' ↑o ∘ wk

ωl : {Γ : Con} (A : Ty Γ) (b : PB Γ) {Y₀ : Con} {A₀ : Ty Y₀} (ω' : Sub (Y b) Y₀)
   → A [ σ b ]T [ p' b ]T ≈ A₀ [ ω' ]T → Sub (Y (PBl A b)) (Y₀ ▷ A₀)
ωl A b ω' e = (ω' ↑ ∘ cc e) ∘ wk

module Orig {Γ : Con} (b : PB Γ) where

  b₃ : PB (Γ ▷o ▷o ▷o)
  b₃ = PBo (PBo (PBo b))

  ω₃ : Sub (Y b₃) (Y b ▷o ▷o ▷o)
  ω₃ = ωo (PBo (PBo b)) (ωo (PBo b) (ωo b id))

  eg : hom (oso oz) oz [ σ b₃ ]T [ p' b₃ ]T ≈ hom (oso oz) oz [ ω₃ ]T
  eg = tr≈ ([]≈ hom[]) (tr≈ hom[] (sym≈ hom[]))

  ω₄ : Sub (Y (PBl (hom (oso oz) oz) b₃)) (Y b ▷o ▷o ▷o ▷ hom (oso oz) oz)
  ω₄ = ωl _ b₃ ω₃ eg

  ef : hom (os (oso (oso oz))) (os (oso oz)) [ σ (PBl (hom (oso oz) oz) b₃) ]T [ p' (PBl (hom (oso oz) oz) b₃) ]T
       ≈ hom (os (oso (oso oz))) (os (oso oz)) [ ω₄ ]T
  ef = tr≈ ([]≈ hom[]) (tr≈ hom[] (sym≈ hom[]))

  ω₀ : Sub (Y (PBW zero b)) (Y b ▷W zero)
  ω₀ = ωl _ (PBl _ b₃) ω₄ ef

module OrigStep {Γ : Con} (b : PB Γ) (m : ℕᵉ) (ωm : Sub (Y (PBW m b)) (Y b ▷W m))
                (fω : fstW m [ σ (PBW m b) ]o [ p' (PBW m b) ]o ≡ˢ fstW m [ ωm ]o) where

  eh : hom oz (oso (fstW m)) [ σ (PBo (PBW m b)) ]T [ p' (PBo (PBW m b)) ]T
       ≈ hom oz (oso (fstW m)) [ ωo (PBW m b) ωm ]T
  eh = tr≈ ([]≈ hom[]) (tr≈ hom[] (tr≈ (homˢ reflˢ (apˢ (λ z → os (oso z)) fω)) (sym≈ hom[])))

  ωS : Sub (Y (PBW (suc m) b)) (Y b ▷W suc m)
  ωS = ωl _ (PBo (PBW m b)) (ωo (PBW m b) ωm) eh

-- The thin block.
module _ {Γ : Con} where

  ω : (m : ℕᵉ) (b : PB Γ) → Sub (Y (PBW m b)) (Y b ▷W m)
  fω : (m : ℕᵉ) (b : PB Γ) → fstW m [ σ (PBW m b) ]o [ p' (PBW m b) ]o ≡ˢ fstW m [ ω m b ]o

  ω zero b    = Orig.ω₀ b
  ω (suc m) b = OrigStep.ωS b m (ω m b) (fω m b)

  fω zero b    = reflˢ
  fω (suc m) b = reflˢ

  -- The base object and the first object, through the translated
  -- telescope and through ω.
  Oy : (m : ℕᵉ) (b : PB Γ) → 𝒞y (Γ ▷W m) [ ρ (PBW m b) ]o ≡ˢ y' b [ wkW m ]o [ ω m b ]o
  Oy zero b    = reflˢ
  Oy (suc m) b = apˢ (λ z → os (os (os (oso z)))) (Oy m b)

  Of : (m : ℕᵉ) (b : PB Γ) → fstW m [ 𝒞p (Γ ▷W m) ]o [ ρ (PBW m b) ]o ≡ˢ fstW m [ ω m b ]o
  Of zero b    = reflˢ
  Of (suc m) b = reflˢ

  -- ω one letter down.
  ωP : (m : ℕᵉ) (b : PB Γ) → (wko ∘ wk) ∘ ω (suc m) b ≈s ω m b ∘ (wko ∘ (wk ∘ (wk ∘ wk)))
  ωP m b = ∘∘ ∙s ∘C refl≈s lwk ∙s sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s) refl≈s ∙s ∘∘ ∙s ∘∘

------------------------------------------------------------------------
-- Generic facts about translated letters and pulled-back layers.

-- The lift in a substitution into a translated letter.
liftOf : {Γ' Z : Con} {a b : Obj Γ'} (Sf : Sub Z (𝒞C (Γ' ▷ hom a b)))
       → Tm Z (𝒞T (hom a b) [ (wk ∘ (wk ∘ Sf)) , coe [∘] (vz [ wk ∘ Sf ]t) ]T)
liftOf Sf = coe (tr≈ [∘] ([≈s] spair)) (vz [ Sf ]t)

-- The translated lift as an IdV-path, from its type, source and target.
singC : {Γ' Z Ψ : Con} {a b : Obj Γ'} (S : Sub Z (𝒞C Γ')) (x : Tm Z (hom a b [ 𝒞p Γ' ]T [ S ]T))
        {A : Ty Ψ} {a' : Tm Ψ A} (ψc : Sub Z (Ψ ▷ A))
      → hom (𝒞y Γ' [ S ]o) (b [ 𝒞p Γ' ]o [ S ]o) ≈ A [ wk ∘ ψc ]T
      → coe (tr≈ ([]≈ hom[]) hom[]) x · coe hom[] (𝒞w a [ S ]t) ≅ a' [ wk ∘ ψc ]t
      → coe hom[] (𝒞w b [ S ]t) ≅ vz [ ψc ]t
      → 𝒞T (hom a b) [ S , x ]T ≈ IdV A a' [ ψc ]T
singC S x ψc eT pS pT =
  tr≈ (liftT S x) (tr≈ (IdC eT (≅→≈t (≅coe ≅∙ pS)) (≅→≈t (≅coe ≅∙ pT ≅∙ ≅sym ≅coe))) (sym≈ IdV[]))

-- A world one letter up.
wL2 : {Γ' Z : Con} {A : Ty Γ'} (o : Obj Γ') (R : Sub Z (𝒞C (Γ' ▷ A)))
    → 𝒞w o [ wk ∘ (wk ∘ R) ]t ≅ 𝒞w (os o) [ R ]t
wL2 o R = ≅[≈s] (sym≈s ∘∘) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅wkh)

-- Through a pulled-back letter layer: the prefix and the letter.
wwL : {Γ' Z : Con} {A : Ty Γ'} (b' : PB Γ') (χ : Sub Z (Y (PBl A b')))
    → wk ∘ (wk ∘ (ρ (PBl A b') ∘ χ)) ≈s ρ b' ∘ (wk ∘ (wk ∘ χ))
wwL b' χ = ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘) ∙s lwk

lvL : {Γ' Z : Con} {A : Ty Γ'} (b' : PB Γ') (χ : Sub Z (Y (PBl A b')))
    → vz [ wk ∘ (ρ (PBl A b') ∘ χ) ]t ≅ vz [ wk ∘ χ ]t
lvL b' χ = ≅[≈s] (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘) ≅∙ lvz

-- Through ω's letter layer.
wkω : {Γ' Z Y₀ : Con} {A : Ty Γ'} {A₀ : Ty Y₀} (b' : PB Γ') (ω' : Sub (Y b') Y₀)
      (e : A [ σ b' ]T [ p' b' ]T ≈ A₀ [ ω' ]T) (χ : Sub Z (Y (PBl A b')))
    → wk ∘ (ωl A b' ω' e ∘ χ) ≈s ω' ∘ (wk ∘ (wk ∘ χ))
wkω b' ω' e χ = ∘C refl≈s ∘∘ ∙s lwk

lvω : {Γ' Z Y₀ : Con} {A : Ty Γ'} {A₀ : Ty Y₀} (b' : PB Γ') (ω' : Sub (Y b') Y₀)
      (e : A [ σ b' ]T [ p' b' ]T ≈ A₀ [ ω' ]T) (χ : Sub Z (Y (PBl A b')))
    → vz [ ωl A b' ω' e ∘ χ ]t ≅ vz [ wk ∘ χ ]t
lvω b' ω' e χ = ≅[≈s] ∘∘ ≅∙ lvz

-- Through a pulled-back object layer.
wkSL : {Y X : Con} {y : Obj X} {ρ' : Sub Y X} {y'' : Obj Y} {yl : y [ ρ' ]o ≡ˢ y''}
     → (wko ∘ wk) ∘ SLiftoG y ρ' yl ≈s (ρ' ∘ wko) ∘ wk
wkSL = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o

------------------------------------------------------------------------
-- The step: the first object's world and the new letter's lift.

module ZStep {Γ : Con} (b : PB Γ) {Z : Con} (m : ℕᵉ) (Ψ : Con)
             (τ : Sub Ψ (Y b ▷W suc m)) (w : Tm Ψ (JExt.World (y' b) (suc m) τ))
             (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW (suc m) b)))
             (C1 : τ ∘ ψ ≈s ω (suc m) b ∘ χ)
             (C2 : w [ ψ ]t ≅ 𝒞w (fstW (suc m)) [ ρ (PBW (suc m) b) ]t [ χ ]t) where

  open JExt (y' b)
  open Step m Ψ τ w

  P : Sub (Y (PBW (suc m) b)) (Y (PBW m b))
  P = wko ∘ (wk ∘ (wk ∘ wk))

  χ' : Sub Z (Y (PBW m b))
  χ' = P ∘ χ

  Sf : Sub Z (𝒞C (Γ ▷W suc m))
  Sf = ρ (PBW (suc m) b) ∘ χ

  -- The objects: the base object, the shorter word's first object, and
  -- the new object.
  Ey : 𝒞y (Γ ▷W m) [ ρ (PBW m b) ]o [ χ' ]o ≡ˢ yW m [ τ₁ ]o [ ψ ]o
  Ey = apˢ (_[ χ' ]o) (Oy m b) ∙ˢ symˢ (oConv C1 (os (oso (yW m))))

  Ef : fstW m [ 𝒞p (Γ ▷W m) ]o [ ρ (PBW m b) ]o [ χ' ]o ≡ˢ fstW m [ τ₁ ]o [ ψ ]o
  Ef = apˢ (_[ χ' ]o) (Of m b) ∙ˢ symˢ (oConv C1 (os (oso (fstW m))))

  S : Sub Z (𝒞C (Γ ▷W m ▷o))
  S = wk ∘ (wk ∘ Sf)

  Ex : oz [ 𝒞p (Γ ▷W m ▷o) ]o [ S ]o ≡ˢ os oz [ τ ]o [ ψ ]o
  Ex = symˢ (oConv C1 (os oz))

  -- The world of the shorter word's first object.
  Fm : Tm (Y (PBW m b)) (hom (𝒞y (Γ ▷W m)) (fstW m [ 𝒞p (Γ ▷W m) ]o) [ ρ (PBW m b) ]T)
  Fm = 𝒞w (fstW m) [ ρ (PBW m b) ]t

  c₁ : Tm Z (A [ ψ ]T)
  c₁ = coe (tr≈ [∘] (tr≈ hom[] (tr≈ (homˢ Ey Ef) (sym≈ hom[])))) (Fm [ χ' ]t)

  ψc : Sub Z (Ψ ▷ A)
  ψc = ψ , c₁

  -- The new letter's lift.
  xl : Tm Z (hom oz (oso (fstW m)) [ 𝒞p (Γ ▷W m ▷o) ]T [ S ]T)
  xl = coe [∘] (vz [ wk ∘ Sf ]t)

  pl : coe (tr≈ ([]≈ hom[]) hom[]) xl ≅ coe hom[] (coe hom[] (hW m [ τ ]t) [ ψ ]t)
  pl = ≅coe ≅∙ ≅coe ≅∙ lvL (PBo (PBW m b)) χ
       ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] C1 ≅∙ ≅[] ≅coe ≅∙ lvω (PBo (PBW m b)) _ _ χ)

  pw : coe hom[] (𝒞w oz [ S ]t) ≅ coe hom[] (w [ ψ ]t)
  pw = ≅coe ≅∙ wL2 oz Sf ≅∙ ≅sym ≅[∘] ≅∙ ≅sym C2 ≅∙ ≅sym ≅coe

  eT : hom (𝒞y (Γ ▷W m ▷o) [ S ]o) (oso (fstW m) [ 𝒞p (Γ ▷W m ▷o) ]o [ S ]o) ≈ A [ wk ∘ ψc ]T
  eT = tr≈ (homˢ Ey Ef) (tr≈ (sym≈ hom[]) ([≈s] (sym≈s wk∘,)))

  pS : coe (tr≈ ([]≈ hom[]) hom[]) xl · coe hom[] (𝒞w oz [ S ]t) ≅ a [ wk ∘ ψc ]t
  pS = ≅·ˢ Ey Ex Ef pl pw ≅∙ ≅sym (≅[≈s] wk∘, ≅∙ ≅·[])

  Pχ : P ∘ χ ≈s wko ∘ (wk ∘ (wk ∘ (wk ∘ χ)))
  Pχ = ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s ∘∘)

  Q2 : (wko ∘ wk) ∘ S ≈s ρ (PBW m b) ∘ χ'
  Q2 = ∘C refl≈s (wwL (PBo (PBW m b)) χ) ∙s sym≈s ∘∘ ∙s ∘C wkSL refl≈s ∙s ∘∘ ∙s ∘∘
       ∙s ∘C refl≈s (sym≈s Pχ)

  pT : coe hom[] (𝒞w (oso (fstW m)) [ S ]t) ≅ vz [ ψc ]t
  pT = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] Q2 ≅∙ ≅sym ≅[∘] ≅∙ ≅sym ≅coe ≅∙ ≅sym ≅vz

  c₂ : Tm Z (IdV A a [ ψc ]T)
  c₂ = coe (singC S xl ψc eT pS pT) (liftOf Sf)

  -- The data for the shorter word.
  ψ' : Sub Z Ψ'
  ψ' = ψc , c₂

  C1' : τ' ∘ ψ' ≈s ω m b ∘ χ'
  C1' = ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) ∙s ∘∘ ∙s ∘C refl≈s C1 ∙s sym≈s ∘∘
        ∙s ∘C (ωP m b) refl≈s ∙s ∘∘

  C2' : w' [ ψ' ]t ≅ 𝒞w (fstW m) [ ρ (PBW m b) ]t [ χ' ]t
  C2' = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe

------------------------------------------------------------------------
-- Facts for ζ against the chain: weakenings, and the chain's layers
-- against the lifted datum's.

-- Two weakenings past a pair of pairs.
ww : {Θ Ξ : Con} {A : Ty Ξ} {B : Ty (Ξ ▷ A)} {X : Sub Θ Ξ} {u : Tm Θ (A [ X ]T)} {v : Tm Θ (B [ X , u ]T)}
   → (wk ∘ wk) ∘ ((X , u) , v) ≈s X
ww = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,

-- Through ω's object layer.
wkoω : {Γ' Z Y₀ : Con} (b' : PB Γ') (ω' : Sub (Y b') Y₀) (V : Sub Z (Y (PBo b')))
     → wko ∘ (ωo b' ω' ∘ V) ≈s ω' ∘ (wko ∘ (wk ∘ V))
wkoω b' ω' V = sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s) refl≈s ∙s ∘∘ ∙s ∘∘

-- The last variable through a lift, and through a lifted object.
vz↑∘ : {Γ' Δ' Z : Con} {A : Ty Γ'} (L : Sub Δ' Γ') (V : Sub Z (Δ' ▷ A [ L ]T))
     → vz [ _↑ {A = A} L ∘ V ]t ≅ vz [ V ]t
vz↑∘ L V = ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑

vzSL : {X Y' Z : Con} (y : Obj X) (ρ₂ : Sub Y' X) (V : Sub Z (Y' ▷o ▷ hom (oso (y [ ρ₂ ]o)) oz))
     → vz [ SLiftoG y ρ₂ reflˢ ∘ V ]t ≅ vz [ V ]t
vzSL y ρ₂ V = ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅coe)

-- Worlds through the lifted layers.
Wo : {Γ' Z : Con} (o : Obj Γ') (b' : PB Γ') (V : Sub Z (Y (PBo b')))
   → 𝒞w {Γ' ▷o} (oso o) [ ρ (PBo b') ∘ V ]t ≅ 𝒞w o [ ρ b' ∘ (wko ∘ (wk ∘ V)) ]t
Wo o b' V = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C wkSL refl≈s ∙s ∘∘ ∙s ∘∘)

Wl : {Γ' Z : Con} {A : Ty Γ'} (o : Obj Γ') (b' : PB Γ') (V : Sub Z (Y (PBl A b')))
   → 𝒞w {Γ' ▷ A} (os o) [ ρ (PBl A b') ∘ V ]t ≅ 𝒞w o [ ρ b' ∘ (wk ∘ (wk ∘ V)) ]t
Wl o b' V = ≅sym (wL2 o (ρ (PBl _ b') ∘ V)) ≅∙ ≅[≈s] (wwL b' V)

Wz : {Γ' Z : Con} (b' : PB Γ') (V : Sub Z (Y (PBo b')))
   → 𝒞w {Γ' ▷o} oz [ ρ (PBo b') ∘ V ]t ≅ vz [ V ]t
Wz {Γ'} b' V = ≅[] ≅coe ≅∙ vzSL (𝒞y Γ') (ρ b') V

-- An object layer of the chain map against the lifted datum.
LO : {X Y₁ Y' Z : Con} (y : Obj X) (ρ₁ : Sub Y₁ X) (o : Obj Y₁) {y₁ : Obj Y₁} (yl₁ : y [ ρ₁ ]o ≡ˢ y₁)
     (w₁ : Tm Y₁ (hom y₁ o)) (ζ : Sub Z Y₁) (ρ₂ : Sub Y' X) (V : Sub Z (Y' ▷o ▷ hom (oso (y [ ρ₂ ]o)) oz))
   → ρ₁ ∘ ζ ≈s ρ₂ ∘ (wko ∘ (wk ∘ V))
   → o [ ζ ]o ≡ˢ os oz [ V ]o
   → w₁ [ ζ ]t ≅ vz [ V ]t
   → SPairoG y ρ₁ o yl₁ w₁ ∘ ζ ≈s SLiftoG y ρ₂ reflˢ ∘ V
LO y ρ₁ o yl₁ w₁ ζ ρ₂ V e₁ e₂ e₃ =
  ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘
       ∙s ≈soV (wko∘,o ∙s e₁ ∙s sym≈s (∘∘ ∙s ∘∘) ∙s sym≈s wko∘,o) e₂
       ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘))
      (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe ≅∙ ≅substh (symˢ yl₁) reflˢ) ≅∙ e₃ ≅∙ ≅sym (vzSL y ρ₂ V))

-- A letter layer of the chain map against the lifted datum.
LL : {Γ' Y₁ Z : Con} {A : Ty Γ'} (b' : PB Γ') (σ₁ : Sub Y₁ (𝒞C Γ')) (h₁ : Tm Y₁ (A [ 𝒞p Γ' ]T [ σ₁ ]T))
     (ĥ₁ : Tm Y₁ (𝒞T A [ σ₁ , h₁ ]T)) (ζ : Sub Z Y₁) (V : Sub Z (Y (PBl A b')))
   → σ₁ ∘ ζ ≈s ρ b' ∘ (wk ∘ (wk ∘ V))
   → h₁ [ ζ ]t ≅ vz [ wk ∘ V ]t
   → ĥ₁ [ ζ ]t ≅ vz [ V ]t
   → ((σ₁ , h₁) , ĥ₁) ∘ ζ ≈s ρ (PBl A b') ∘ V
LL b' σ₁ h₁ ĥ₁ ζ V e₁ e₂ e₃ =
  ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s
       ∙s ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s e₁ ∙s sym≈s (wwL b' V))
              (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ e₂ ≅∙ ≅sym (lvL b' V)))
      (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ e₃ ≅∙ ≅sym (vz↑∘ _ V))

------------------------------------------------------------------------
-- The base: the word of composition, its worlds at b and c and the
-- lifts of f and g.

module ZBase {Γ : Con} (b : PB Γ) {Z : Con} (Ψ : Con) (τ : Sub Ψ (Y b ▷W zero))
             (w : Tm Ψ (JExt.World (y' b) zero τ))
             (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW zero b)))
             (C1 : τ ∘ ψ ≈s ω zero b ∘ χ)
             (C2 : w [ ψ ]t ≅ 𝒞w (fstW zero) [ ρ (PBW zero b) ]t [ χ ]t) where

  open JExt (y' b)
  open Base Ψ τ w

  ρ₀ : Sub (Y (PBW zero b)) (𝒞C (Γ ▷W zero))
  ρ₀ = ρ (PBW zero b)

  Sf : Sub Z (𝒞C (Γ ▷W zero))
  Sf = ρ₀ ∘ χ

  -- The source objects, in the contexts where their worlds are taken.
  bS cS : Obj (Γ ▷W zero)
  bS = os (os (oso oz))
  cS = os (os oz)

  a₄ b₄ c₄ : Obj (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz)
  a₄ = os (oso (oso oz))
  b₄ = os (oso oz)
  c₄ = os oz

  b₃ c₃ : Obj (Γ ▷o ▷o ▷o)
  b₃ = oso oz
  c₃ = oz

  Ey : 𝒞y (Γ ▷W zero) [ ρ₀ ]o [ χ ]o ≡ˢ yW zero [ τ ]o [ ψ ]o
  Ey = symˢ (oConv C1 (yW zero))

  Ea : fstW zero [ 𝒞p (Γ ▷W zero) ]o [ ρ₀ ]o [ χ ]o ≡ˢ fstW zero [ τ ]o [ ψ ]o
  Ea = symˢ (oConv C1 (fstW zero))

  Eb : bS [ 𝒞p (Γ ▷W zero) ]o [ ρ₀ ]o [ χ ]o ≡ˢ b₀ [ τ ]o [ ψ ]o
  Eb = symˢ (oConv C1 b₀)

  Ec : cS [ 𝒞p (Γ ▷W zero) ]o [ ρ₀ ]o [ χ ]o ≡ˢ c₀ [ τ ]o [ ψ ]o
  Ec = symˢ (oConv C1 c₀)

  -- b's world.
  b̂c : Tm Z (B₁ [ ψ ]T)
  b̂c = coe (tr≈ [∘] (tr≈ hom[] (tr≈ (homˢ Ey Eb) (sym≈ hom[])))) (𝒞w bS [ ρ₀ ]t [ χ ]t)

  ψb : Sub Z (Ψ ▷ B₁)
  ψb = ψ , b̂c

  -- f's lift.
  Sff : Sub Z (𝒞C (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz))
  Sff = wk ∘ (wk ∘ Sf)

  xf : Tm Z (hom (os (oso (oso oz))) (os (oso oz)) [ 𝒞p (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) ]T [ Sff ]T)
  xf = coe [∘] (vz [ wk ∘ Sf ]t)

  pf : coe (tr≈ ([]≈ hom[]) hom[]) xf ≅ coe hom[] (coe hom[] (f₀ [ τ ]t) [ ψ ]t)
  pf = ≅coe ≅∙ ≅coe ≅∙ lvL (PBl _ (Orig.b₃ b)) χ
       ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] C1 ≅∙ ≅[] ≅coe ≅∙ lvω (PBl _ (Orig.b₃ b)) _ _ χ)

  pwa : coe hom[] (𝒞w a₄ [ Sff ]t) ≅ coe hom[] (w [ ψ ]t)
  pwa = ≅coe ≅∙ wL2 a₄ Sf ≅∙ ≅sym ≅[∘] ≅∙ ≅sym C2 ≅∙ ≅sym ≅coe

  eTf : hom (𝒞y (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) [ Sff ]o)
            (os (oso oz) [ 𝒞p (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz) ]o [ Sff ]o) ≈ B₁ [ wk ∘ ψb ]T
  eTf = tr≈ (homˢ Ey Eb) (tr≈ (sym≈ hom[]) ([≈s] (sym≈s wk∘,)))

  pSf : coe (tr≈ ([]≈ hom[]) hom[]) xf · coe hom[] (𝒞w a₄ [ Sff ]t) ≅ a₁ [ wk ∘ ψb ]t
  pSf = ≅·ˢ Ey Ea Eb pf pwa ≅∙ ≅sym (≅[≈s] wk∘, ≅∙ ≅·[])

  pTf : coe hom[] (𝒞w b₄ [ Sff ]t) ≅ vz [ ψb ]t
  pTf = ≅coe ≅∙ wL2 b₄ Sf ≅∙ ≅sym ≅[∘] ≅∙ ≅sym ≅coe ≅∙ ≅sym ≅vz

  f̂c : Tm Z (IdV B₁ a₁ [ ψb ]T)
  f̂c = coe (singC Sff xf ψb eTf pSf pTf) (liftOf Sf)

  ψf : Sub Z Ψ₁
  ψf = ψb , f̂c

  -- c's world.
  ĉc : Tm Z (C₁ [ ψf ]T)
  ĉc = coe (tr≈ [∘] (tr≈ hom[] (tr≈ (homˢ Ey Ec) (sym≈ hom[])))) (𝒞w cS [ ρ₀ ]t [ χ ]t)

  ψg : Sub Z (Ψ₁ ▷ C₁)
  ψg = ψf , ĉc

  -- g's lift.
  Sfg : Sub Z (𝒞C (Γ ▷o ▷o ▷o))
  Sfg = wk ∘ (wk ∘ Sff)

  xg : Tm Z (hom (oso oz) oz [ 𝒞p (Γ ▷o ▷o ▷o) ]T [ Sfg ]T)
  xg = coe [∘] (vz [ wk ∘ Sff ]t)

  τψ : τ₂ ∘ ψf ≈s τ ∘ ψ
  τψ = ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,)

  pg : coe (tr≈ ([]≈ hom[]) hom[]) xg ≅ coe hom[] (coe hom[] (g₀ [ τ₂ ]t) [ ψf ]t)
  pg = ≅coe ≅∙ ≅coe ≅∙ ≅[≈s] (∘C refl≈s (wwL (PBl _ (Orig.b₃ b)) χ)) ≅∙ lvL (Orig.b₃ b) (wk ∘ (wk ∘ χ))
       ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] τψ ≅∙ ≅[≈s] C1 ≅∙ ≅[] (≅coe ≅∙ ≅[] ≅coe) ≅∙ ≅[∘]
                ≅∙ ≅[≈s] (wkω (PBl _ (Orig.b₃ b)) _ _ χ) ≅∙ lvω (Orig.b₃ b) _ _ (wk ∘ (wk ∘ χ)))

  pwb : coe hom[] (𝒞w b₃ [ Sfg ]t) ≅ coe hom[] (wvar [ ψf ]t)
  pwb = ≅coe ≅∙ wL2 b₃ Sff ≅∙ wL2 b₄ Sf ≅∙ ≅sym ≅[∘]
        ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe)

  eTg : hom (𝒞y (Γ ▷o ▷o ▷o) [ Sfg ]o) (oz [ 𝒞p (Γ ▷o ▷o ▷o) ]o [ Sfg ]o) ≈ C₁ [ wk ∘ ψg ]T
  eTg = tr≈ (homˢ Ey Ec) (tr≈ (sym≈ hom[]) ([≈s] (sym≈s wk∘,)))

  pSg : coe (tr≈ ([]≈ hom[]) hom[]) xg · coe hom[] (𝒞w b₃ [ Sfg ]t) ≅ a₂ [ wk ∘ ψg ]t
  pSg = ≅·ˢ Ey Eb Ec pg pwb ≅∙ ≅sym (≅[≈s] wk∘, ≅∙ ≅·[])

  pTg : coe hom[] (𝒞w c₃ [ Sfg ]t) ≅ vz [ ψg ]t
  pTg = ≅coe ≅∙ wL2 c₃ Sff ≅∙ wL2 c₄ Sf ≅∙ ≅sym ≅[∘] ≅∙ ≅sym ≅coe ≅∙ ≅sym ≅vz

  ĝc : Tm Z (IdV C₁ a₂ [ ψg ]T)
  ĝc = coe (singC Sfg xg ψg eTg pSg pTg) (liftOf Sff)

  ζ₀ : Sub Z (ext zero Ψ τ w)
  ζ₀ = ψg , ĝc

------------------------------------------------------------------------
-- ζ against the chain map: the step (one more letter) and the base.

module L2Step {Γ : Con} (b : PB Γ) {Z : Con} (m : ℕᵉ) (Ψ : Con)
              (τ : Sub Ψ (Y b ▷W suc m)) (w : Tm Ψ (JExt.World (y' b) (suc m) τ))
              (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW (suc m) b)))
              (C1 : τ ∘ ψ ≈s ω (suc m) b ∘ χ)
              (C2 : w [ ψ ]t ≅ 𝒞w (fstW (suc m)) [ ρ (PBW (suc m) b) ]t [ χ ]t) where

  open JExt (y' b)
  open Step m Ψ τ w

  V : Sub Z (Y (PBo (PBW m b)))
  V = wk ∘ (wk ∘ χ)

  module _ (ζ' : Sub Z (ext m Ψ' τ' w'))
           (L1' : wkE m Ψ' τ' w' ∘ ζ' ≈s ZStep.ψ' b m Ψ τ w ψ χ C1 C2)
           (ρIn : Sub (ext m Ψ' τ' w') (𝒞C (Γ ▷W m)))
           (ylIn : 𝒞y (Γ ▷W m) [ ρIn ]o ≡ˢ yW m [ τ' ]o [ wkE m Ψ' τ' w' ]o)
           (fIn : fstW m [ 𝒞p (Γ ▷W m) ]o [ ρIn ]o ≡ˢ fstW m [ τ' ]o [ wkE m Ψ' τ' w' ]o)
           (wIn : 𝒞w (fstW m) [ ρIn ]t ≅ w' [ wkE m Ψ' τ' w' ]t)
           (IH : ρIn ∘ ζ' ≈s ρ (PBW m b) ∘ ZStep.χ' b m Ψ τ w ψ χ C1 C2) where

    wwζ : ((wk ∘ wk) ∘ wkE m Ψ' τ' w') ∘ ζ' ≈s ψ
    wwζ = ∘∘ ∙s ∘C refl≈s L1' ∙s ww

    τEζ : ChainStep.τE (ρ b) m Ψ τ w ρIn ylIn fIn wIn ∘ ζ' ≈s τ ∘ ψ
    τEζ = ∘∘ ∙s ∘C refl≈s wwζ

    -- The new object, with its world.
    e₂ : ChainStep.xE (ρ b) m Ψ τ w ρIn ylIn fIn wIn [ ζ' ]o ≡ˢ os oz [ V ]o
    e₂ = oConv τEζ (os oz) ∙ˢ oConv C1 (os oz)

    e₃ : ChainStep.wE (ρ b) m Ψ τ w ρIn ylIn fIn wIn [ ζ' ]t ≅ vz [ V ]t
    e₃ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wwζ ≅∙ C2 ≅∙ ≅[∘] ≅∙ Wl oz (PBo (PBW m b)) χ ≅∙ Wz (PBW m b) V

    σ'ζ : ChainStep.σ' (ρ b) m Ψ τ w ρIn ylIn fIn wIn ∘ ζ' ≈s ρ (PBo (PBW m b)) ∘ V
    σ'ζ = LO (𝒞y (Γ ▷W m)) ρIn (ChainStep.xE (ρ b) m Ψ τ w ρIn ylIn fIn wIn) ylIn
             (ChainStep.wE (ρ b) m Ψ τ w ρIn ylIn fIn wIn) ζ' (ρ (PBW m b)) V
             (IH ∙s ∘C refl≈s (ZStep.Pχ b m Ψ τ w ψ χ C1 C2)) e₂ e₃

    -- The new letter, and its lift.
    eh : ChainStep.h' (ρ b) m Ψ τ w ρIn ylIn fIn wIn [ ζ' ]t ≅ vz [ wk ∘ χ ]t
    eh = ≅[] (≅coe ≅∙ ≅substh reflˢ (symˢ fIn) ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] τEζ ≅∙ ≅[≈s] C1 ≅∙ ≅[] ≅coe
         ≅∙ lvω (PBo (PBW m b)) _ _ χ

    eĥ : ChainStep.ĥ (ρ b) m Ψ τ w ρIn ylIn fIn wIn [ ζ' ]t ≅ vz [ χ ]t
    eĥ = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] L1' ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ vz↑∘ _ χ

    L2S : ChainStep.ρS (ρ b) m Ψ τ w ρIn ylIn fIn wIn ∘ ζ' ≈s ρ (PBW (suc m) b) ∘ χ
    L2S = LL (PBo (PBW m b)) (ChainStep.σ' (ρ b) m Ψ τ w ρIn ylIn fIn wIn)
             (ChainStep.h' (ρ b) m Ψ τ w ρIn ylIn fIn wIn) (ChainStep.ĥ (ρ b) m Ψ τ w ρIn ylIn fIn wIn)
             ζ' χ σ'ζ eh eĥ

module L2Base {Γ : Con} (b : PB Γ) {Z : Con} (Ψ : Con) (τ : Sub Ψ (Y b ▷W zero))
              (w : Tm Ψ (JExt.World (y' b) zero τ))
              (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW zero b)))
              (C1 : τ ∘ ψ ≈s ω zero b ∘ χ)
              (C2 : w [ ψ ]t ≅ 𝒞w (fstW zero) [ ρ (PBW zero b) ]t [ χ ]t) where

  open JExt (y' b)

  ζ₀ : Sub Z (ext zero Ψ τ w)
  ζ₀ = ZBase.ζ₀ b Ψ τ w ψ χ C1 C2

  -- The telescope's prefixes.
  V₂ : Sub Z (Y (PBl (hom (oso oz) oz) (Orig.b₃ b)))
  V₂ = wk ∘ (wk ∘ χ)
  V₃ : Sub Z (Y (Orig.b₃ b))
  V₃ = wk ∘ (wk ∘ V₂)
  V₄ : Sub Z (Y (PBo (PBo b)))
  V₄ = wko ∘ (wk ∘ V₃)
  V₅ : Sub Z (Y (PBo b))
  V₅ = wko ∘ (wk ∘ V₄)
  V₆ : Sub Z (Y b)
  V₆ = wko ∘ (wk ∘ V₅)

  wζ : wkE zero Ψ τ w ∘ ζ₀ ≈s ψ
  wζ = ∘∘ ∙s ∘C refl≈s ww ∙s ww

  τEζ : ChainBase.τE (ρ b) Ψ τ w ∘ ζ₀ ≈s τ ∘ ψ
  τEζ = ∘∘ ∙s ∘C refl≈s wζ

  -- The originals of the telescope, down to its base.
  s1 : wk ∘ (ω zero b ∘ χ) ≈s Orig.ω₄ b ∘ V₂
  s1 = wkω (PBl _ (Orig.b₃ b)) (Orig.ω₄ b) (Orig.ef b) χ

  Wω0 : wkW zero ∘ (ω zero b ∘ χ) ≈s V₆
  Wω0 = ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s ∘∘))
        ∙s ∘C refl≈s (∘C refl≈s (∘C refl≈s (∘C refl≈s s1 ∙s wkω (Orig.b₃ b) (Orig.ω₃ b) (Orig.eg b) V₂)
                                 ∙s wkoω (PBo (PBo b)) (ωo (PBo b) (ωo b id)) V₃)
                     ∙s wkoω (PBo b) (ωo b id) V₄)
        ∙s wkoω b id V₅ ∙s id∘

  πζ : ChainBase.πE (ρ b) Ψ τ w ∘ ζ₀ ≈s ρ b ∘ V₆
  πζ = ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (τEζ ∙s C1) ∙s Wω0)

  -- The objects.
  ea : ChainBase.aE (ρ b) Ψ τ w [ ζ₀ ]o ≡ˢ os oz [ V₅ ]o
  ea = oConv τEζ (fstW zero) ∙ˢ oConv C1 (fstW zero)
  eb : ChainBase.bE (ρ b) Ψ τ w [ ζ₀ ]o ≡ˢ os oz [ V₄ ]o
  eb = oConv τEζ b₀ ∙ˢ oConv C1 b₀
  ec : ChainBase.cE (ρ b) Ψ τ w [ ζ₀ ]o ≡ˢ os oz [ V₃ ]o
  ec = oConv τEζ c₀ ∙ˢ oConv C1 c₀

  -- The worlds.
  Wa : 𝒞w {Γ ▷W zero} (fstW zero) [ ρ (PBW zero b) ]t [ χ ]t ≅ vz [ V₅ ]t
  Wa = ≅[∘] ≅∙ Wl (os (oso (oso oz))) (PBl _ (Orig.b₃ b)) χ ≅∙ Wl (oso (oso oz)) (Orig.b₃ b) V₂
       ≅∙ Wo (oso oz) (PBo (PBo b)) V₃ ≅∙ Wo oz (PBo b) V₄ ≅∙ Wz b V₅
  Wb : 𝒞w {Γ ▷W zero} (os (os (oso oz))) [ ρ (PBW zero b) ]t [ χ ]t ≅ vz [ V₄ ]t
  Wb = ≅[∘] ≅∙ Wl (os (oso oz)) (PBl _ (Orig.b₃ b)) χ ≅∙ Wl (oso oz) (Orig.b₃ b) V₂
       ≅∙ Wo oz (PBo (PBo b)) V₃ ≅∙ Wz (PBo b) V₄
  Wc : 𝒞w {Γ ▷W zero} (os (os oz)) [ ρ (PBW zero b) ]t [ χ ]t ≅ vz [ V₃ ]t
  Wc = ≅[∘] ≅∙ Wl (os oz) (PBl _ (Orig.b₃ b)) χ ≅∙ Wl oz (Orig.b₃ b) V₂ ≅∙ Wz (PBo (PBo b)) V₃

  wa : ChainBase.âE (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ V₅ ]t
  wa = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wζ ≅∙ C2 ≅∙ Wa
  wb : ChainBase.b̂E (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ V₄ ]t
  wb = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s ww ∙s wk∘,) ≅∙ ≅vz ≅∙ ≅coe ≅∙ Wb
  wc : ChainBase.ĉE (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ V₃ ]t
  wc = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe ≅∙ Wc

  -- The object layers.
  σaζ : ChainBase.σa (ρ b) Ψ τ w ∘ ζ₀ ≈s ρ (PBo b) ∘ V₅
  σaζ = LO (𝒞y Γ) (ChainBase.πE (ρ b) Ψ τ w) (ChainBase.aE (ρ b) Ψ τ w) reflˢ (ChainBase.âE (ρ b) Ψ τ w)
           ζ₀ (ρ b) V₅ πζ ea wa
  σbζ : ChainBase.σb (ρ b) Ψ τ w ∘ ζ₀ ≈s ρ (PBo (PBo b)) ∘ V₄
  σbζ = LO (𝒞y (Γ ▷o)) (ChainBase.σa (ρ b) Ψ τ w) (ChainBase.bE (ρ b) Ψ τ w) reflˢ
           (ChainBase.b̂E (ρ b) Ψ τ w) ζ₀ (ρ (PBo b)) V₄ σaζ eb wb
  σcζ : ChainBase.σc (ρ b) Ψ τ w ∘ ζ₀ ≈s ρ (Orig.b₃ b) ∘ V₃
  σcζ = LO (𝒞y (Γ ▷o ▷o)) (ChainBase.σb (ρ b) Ψ τ w) (ChainBase.cE (ρ b) Ψ τ w) reflˢ
           (ChainBase.ĉE (ρ b) Ψ τ w) ζ₀ (ρ (PBo (PBo b))) V₃ σbζ ec wc

  -- The letter layers.
  eg' : ChainBase.g' (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ wk ∘ V₂ ]t
  eg' = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (τEζ ∙s C1) ≅∙ ≅[] (≅coe ≅∙ ≅[] ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] s1
        ≅∙ lvω (Orig.b₃ b) _ _ V₂
  eĝ : ChainBase.ĝ (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ V₂ ]t
  eĝ = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅[≈s] (wwL (PBl _ (Orig.b₃ b)) χ) ≅∙ vz↑∘ _ V₂

  σgζ : ChainBase.σg (ρ b) Ψ τ w ∘ ζ₀ ≈s ρ (PBl _ (Orig.b₃ b)) ∘ V₂
  σgζ = LL (Orig.b₃ b) (ChainBase.σc (ρ b) Ψ τ w) (ChainBase.g' (ρ b) Ψ τ w) (ChainBase.ĝ (ρ b) Ψ τ w)
           ζ₀ V₂ σcζ eg' eĝ

  ef' : ChainBase.f' (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ wk ∘ χ ]t
  ef' = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (τEζ ∙s C1) ≅∙ ≅[] ≅coe ≅∙ lvω (PBl _ (Orig.b₃ b)) _ _ χ
  ef̂ : ChainBase.f̂ (ρ b) Ψ τ w [ ζ₀ ]t ≅ vz [ χ ]t
  ef̂ = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] ww ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅coe ≅∙ vz↑∘ _ χ

  L2B : ChainBase.ρ₀ (ρ b) Ψ τ w ∘ ζ₀ ≈s ρ (PBW zero b) ∘ χ
  L2B = LL (PBl _ (Orig.b₃ b)) (ChainBase.σg (ρ b) Ψ τ w) (ChainBase.f' (ρ b) Ψ τ w) (ChainBase.f̂ (ρ b) Ψ τ w)
           ζ₀ χ σgζ ef' ef̂

------------------------------------------------------------------------
-- ζ, by recursion on the word (one function: the step only applies
-- ZStep).

module Zeta {Γ : Con} (b : PB Γ) {Z : Con} where

  open JExt (y' b)

  ζG : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y b ▷W m)) (w : Tm Ψ (World m τ))
       (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW m b)))
     → τ ∘ ψ ≈s ω m b ∘ χ → w [ ψ ]t ≅ 𝒞w (fstW m) [ ρ (PBW m b) ]t [ χ ]t
     → Sub Z (ext m Ψ τ w)
  ζG zero Ψ τ w ψ χ C1 C2    = ZBase.ζ₀ b Ψ τ w ψ χ C1 C2
  ζG (suc m) Ψ τ w ψ χ C1 C2 =
    ζG m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w)
       (ZStep.ψ' b m Ψ τ w ψ χ C1 C2) (ZStep.χ' b m Ψ τ w ψ χ C1 C2)
       (ZStep.C1' b m Ψ τ w ψ χ C1 C2) (ZStep.C2' b m Ψ τ w ψ χ C1 C2)

  -- ζ against the chain's projection and against the chain map.
  L1 : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y b ▷W m)) (w : Tm Ψ (World m τ))
       (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW m b)))
       (C1 : τ ∘ ψ ≈s ω m b ∘ χ) (C2 : w [ ψ ]t ≅ 𝒞w (fstW m) [ ρ (PBW m b) ]t [ χ ]t)
     → wkE m Ψ τ w ∘ ζG m Ψ τ w ψ χ C1 C2 ≈s ψ
  L1 zero Ψ τ w ψ χ C1 C2    = ∘∘ ∙s ∘C refl≈s ww ∙s ww
  L1 (suc m) Ψ τ w ψ χ C1 C2 =
    ∘∘ ∙s ∘C refl≈s (L1 m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w)
                         (ZStep.ψ' b m Ψ τ w ψ χ C1 C2) (ZStep.χ' b m Ψ τ w ψ χ C1 C2)
                         (ZStep.C1' b m Ψ τ w ψ χ C1 C2) (ZStep.C2' b m Ψ τ w ψ χ C1 C2))
    ∙s ww

  L2 : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y b ▷W m)) (w : Tm Ψ (World m τ))
       (ψ : Sub Z Ψ) (χ : Sub Z (Y (PBW m b)))
       (C1 : τ ∘ ψ ≈s ω m b ∘ χ) (C2 : w [ ψ ]t ≅ 𝒞w (fstW m) [ ρ (PBW m b) ]t [ χ ]t)
     → ChainMap.ρG (ρ b) m Ψ τ w ∘ ζG m Ψ τ w ψ χ C1 C2 ≈s ρ (PBW m b) ∘ χ
  L2 zero Ψ τ w ψ χ C1 C2    = L2Base.L2B b Ψ τ w ψ χ C1 C2
  L2 (suc m) Ψ τ w ψ χ C1 C2 =
    L2Step.L2S b m Ψ τ w ψ χ C1 C2 (ζG m Ψ' τ' w' ψ' χ' C1' C2') (L1 m Ψ' τ' w' ψ' χ' C1' C2')
      (ChainMap.ρG (ρ b) m Ψ' τ' w') (ChainMap.ylG (ρ b) m Ψ' τ' w') (ChainMap.fG (ρ b) m Ψ' τ' w')
      (ChainMap.wG (ρ b) m Ψ' τ' w') (L2 m Ψ' τ' w' ψ' χ' C1' C2')
    where
      Ψ' = Step.Ψ' m Ψ τ w
      τ' = Step.τ' m Ψ τ w
      w' = Step.w' m Ψ τ w
      ψ' = ZStep.ψ' b m Ψ τ w ψ χ C1 C2
      χ' = ZStep.χ' b m Ψ τ w ψ χ C1 C2
      C1' = ZStep.C1' b m Ψ τ w ψ χ C1 C2
      C2' = ZStep.C2' b m Ψ τ w ψ χ C1 C2
