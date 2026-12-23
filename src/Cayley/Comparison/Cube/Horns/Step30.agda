{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For arbitrary data, the given end Ξ is natural in the state's value, along
-- the path from the next state's value to the step's.
--
-- This is how Ξ at the next state is compared with the piece Ξ⁺ from which
-- κ′ is made.  Both chains use it.
--
--   sΞnat    paths Ξ x : Lg (bw x) ≡ low x, for x in a type V of values,
--            along p : v ≡ v′ (the stepped state's value and the step's):
--            Ξ v is Ξ⁺ := Ξ v′ ∙ s, between e (bw along p) and N2
--            backwards, as soon as N2 is low along p, then s;
--   apFst₃   the first component of CoherenceState.Step13's composite is
--            that of its first path (the other two are over one point);
--   apFstF   the first component of CoherenceState.Step09.packUᵢ's
--            composite; with ap∘, read through the pack lemma's three edges;
--   apFst∙   the first component of a composite;
--   Legs.edg      the three edges moved along the legs at Γ ▷ A are the
--                 pairs of the edges moved at Γ and the cells moved (J on
--                 the legs);
--   Legs.pk-edg   CoherenceState.Step08.Legs.pk, read at its three edges, is
--                 edg.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step30 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (module Pk)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)
open import Cayley.Comparison.Cube.GivenTriangles.Step05 using (module PkT)
import Cayley.Comparison.Cube.CoherenceState.Step08 as N0
import Cayley.Comparison.Cube.CoherenceState.Step09 as N1

sΞnat : {V U B : Set} (bw : V → U) (Lg : U → B) (low : V → B) (Ξ : (x : V) → Lg (bw x) ≡ low x)
        {v v' : V} (p : v ≡ v') (e : bw v ≡ bw v') → e ≡ ap bw p → {z : B} (s : low v' ≡ z) (N2 : low v ≡ z) → N2 ≡ ap low p ∙ s
      → (Ξ⁺ : Lg (bw v') ≡ z) → Ξ⁺ ≡ Ξ v' ∙ s → Ξ v ≡ ap Lg e ∙ (Ξ⁺ ∙ sym N2)
sΞnat bw Lg low Ξ {v} refl _ refl s _ refl _ refl = canc (Ξ v) s
  where
    canc : {A : Set} {a b c : A} (q : a ≡ b) (s : b ≡ c) → q ≡ (q ∙ s) ∙ sym s
    canc refl refl = refl

apFst₃ : {W T : Set} {Y : W → Set} {u : Σ W Y} (w : W) (g : T → Y w) {a b : T} (hP : u ≡ (w , g a)) (hm : a ≡ b)
       → ap fst (hP ∙ (ap (λ m → _,_ {B = Y} w (g m)) hm ∙ refl)) ≡ ap fst hP
apFst₃ w g refl refl = refl

apFstF : {U W : Set} {Y : W → Set} (mk : U → Σ W Y) {x y : U} (p : x ≡ y) → ap fst (refl ∙ (N1.apF p mk ∙ refl)) ≡ ap (λ u → fst (mk u)) p
apFstF mk refl = refl

ap∘ : {U E W : Set} (e : U → E) (k : E → W) {x y : U} (p : x ≡ y) → ap (λ u → k (e u)) p ≡ ap k (ap e p)
ap∘ e k refl = refl

apFst∙ : {W : Set} {Y : W → Set} {u v w : Σ W Y} (q : u ≡ v) (r : v ≡ w) {a : fst u ≡ fst v} {b : fst v ≡ fst w}
       → ap fst q ≡ a → ap fst r ≡ b → ap fst (q ∙ r) ≡ a ∙ b
apFst∙ refl r refl e = e

module Legs {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
            (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)

  edg : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Pk.Pkg H₁ H₂ m₁ m₂ ι₁} {P₂ P₂' : Pk.Pkg H₂ H₃ m₂ m₃ ι₂} {P₃ P₃' : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
       {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
       {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃} {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
     → _≡_ {A = (NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁') (snd P₁') (Γ ▷ A) γ₁ γ₂) × ((NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂') (snd P₂') (Γ ▷ A) γ₂ γ₃) × (NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃') (snd P₃') (Γ ▷ A) γ₁ γ₃))}
         ((Pk.cellTr H₁ H₂ m₁ m₂ ι₁ (Γ ▷ A) e₁ γ₁₂) , (Pk.cellTr H₂ H₃ m₂ m₃ ι₂ (Γ ▷ A) e₂ γ₂₃) , (Pk.cellTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) (Γ ▷ A) e₃ γ₁₃))
         (((Pk.cellTr H₁ H₂ m₁ m₂ ι₁ Γ e₁ (fst γ₁₂)) , (PkT.tyTr H₁ H₂ m₁ m₂ ι₁ Γ A e₁ (snd γ₁₂)))
           , ((Pk.cellTr H₂ H₃ m₂ m₃ ι₂ Γ e₂ (fst γ₂₃)) , (PkT.tyTr H₂ H₃ m₂ m₃ ι₂ Γ A e₂ (snd γ₂₃)))
           , ((Pk.cellTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ e₃ (fst γ₁₃)) , (PkT.tyTr H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a)) Γ A e₃ (snd γ₁₃))))
  edg Γ A refl refl refl = refl

  pk-edg : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Pk.Pkg H₁ H₂ m₁ m₂ ι₁} {P₂ P₂' : Pk.Pkg H₂ H₃ m₂ m₃ ι₂} {P₃ P₃' : Pk.Pkg H₁ H₃ m₁ m₃ (λ a → ι₂ (ι₁ a))}
         (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
         {D : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃} {D' DC : FaceG.Side3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁' P₂' P₃'}
         (σ : FaceG.trSide3 ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ e₁ e₂ e₃ D ≡ D') (cp : DC ≡ D')
       {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
       {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂} {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃} {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃}
       (t : FaceG.TriAt ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃)
         → ap (λ u → fst u , (fst (snd u) , fst (snd (snd u)))) (N0.Legs.pk ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ Γ A e₁ e₂ e₃ σ cp {γ₁₂ = γ₁₂} {γ₂₃ = γ₂₃} {γ₁₃ = γ₁₃} t) ≡ edg Γ A e₁ e₂ e₃ {γ₁₂ = γ₁₂} {γ₂₃} {γ₁₃}
  pk-edg Γ A refl refl refl refl refl t = refl
