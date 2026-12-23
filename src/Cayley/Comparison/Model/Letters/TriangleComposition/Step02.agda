{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The label of a composite at an edge: lemmas that strip coercions and
-- substitutions from it, over arbitrary towers, maps, and terms.
--
--   coeT≅, tx≅    the top label of coeT (suc k) e t (of tx (suc k) f A
--                 t at (σ, s, x)) is ≅ that of t (at the mapped point
--                 (cmS f σ s, mL f σ s x));
--   pmcoe≅₁, ₂    the last component of the label of ⟨f , coeT e t⟩
--                 (of ⟨⟨f , coeT e t⟩ , u⟩'s first component) is ≅ t's
--                 label;
--   dsk2≅, φ≅, dskcoe≅
--                 an edge boundary (tt , (r₁ , (r₂ , tt))) is ≅ another
--                 if its vertex letters are; φ moves an edge boundary by
--                 φL at each vertex; the boundary of a coerced level-1
--                 term is ≅ the term's own;
--   labRel        related maps (Seq) have ≅ labels.
--
-- Every lemma about a particular term w, map G or section T takes it
-- with an outer equation (w ≡ᵉ coeT …, G ≡ᵉ pm …), proved by reflᵉ at
-- the use: the use then compares sections or maps (pairs and records,
-- compared field by field), never a top label with a coercion, whose
-- whnf would enter the coercion's path (coeT-dsk, and the conversion's
-- own proof).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step02 where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; reflᶠ ; Thᵉ ; done ; keep ; skip)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; DSk ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec ; dsk ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; module LvlM ; rx ; φ ; φ-nat ; module RxStep ; c-trF)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; seq-S ; module LvlEq)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ ; ≅sym ; ≅tr ; coe≅ ; co≅ ; ≡≅)

coeT≅ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (t : DSec (suc k) Γ A)
        (w : DSec (suc k) Γ B) → w ≡ᵉ coeT (suc k) {Γ = Γ} {A} {B} e t
      → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
      → sndᵉ w σ s x ≅ᶠ sndᵉ t σ s x
coeT≅ k e t _ reflᵉ σ s x = ≅tr (≅sym (coe≅ _ _)) (≅sym (coe≅ _ _))

tx≅ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A)
      (w : DSec (suc k) Δ (rx (suc k) f A)) → w ≡ᵉ tx (suc k) f A t
    → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
    → sndᵉ w σ s x ≅ᶠ sndᵉ t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x)
tx≅ k f A t _ reflᵉ σ s x = ≅sym (coe≅ _ _)

------------------------------------------------------------------------
-- The second component of a pair map's label, when the term is a
-- coercion (one and two levels of pairing).  The map is given with an
-- outer equation, proved by reflᵉ at the use (a comparison of maps).

pmcoe≅₁ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (f : CMap (suc (suc k)) Δ Γ) (A : DTw (suc (suc k)) Γ)
          {B : DTw (suc (suc k)) Δ} (e : Cv (suc (suc k)) Δ B (rx (suc (suc k)) f A)) (t : DSec (suc (suc k)) Δ B)
          (G : CMap (suc (suc k)) Δ (ext (suc (suc k)) Γ A))
        → G ≡ᵉ pm (suc (suc k)) f A (coeT (suc (suc k)) {Γ = Δ} {B} {rx (suc (suc k)) f A} e t)
        → (σ : Thᵉ (suc (suc k)) (suc d)) (s : CS (suc k) (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → snd (LvlM.mL (sndᵉ G) σ s x) ≅ᶠ sndᵉ t σ s x
pmcoe≅₁ k {Δ = Δ} f A {B} e t _ reflᵉ σ s x =
  coeT≅ (suc k) {Γ = Δ} {B} {rx (suc (suc k)) f A} e t (coeT (suc (suc k)) {Γ = Δ} {B} {rx (suc (suc k)) f A} e t) reflᵉ σ s x

pmcoe≅₂ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc (suc k)) d} (f : CMap (suc (suc k)) Δ Γ) (A : DTw (suc (suc k)) Γ)
          {B : DTw (suc (suc k)) Δ} (e : Cv (suc (suc k)) Δ B (rx (suc (suc k)) f A)) (t : DSec (suc (suc k)) Δ B)
          (G₁ : CMap (suc (suc k)) Δ (ext (suc (suc k)) Γ A))
        → G₁ ≡ᵉ pm (suc (suc k)) f A (coeT (suc (suc k)) {Γ = Δ} {B} {rx (suc (suc k)) f A} e t)
        → (B' : DTw (suc (suc k)) (ext (suc (suc k)) Γ A)) (u : DSec (suc (suc k)) Δ (rx (suc (suc k)) G₁ B'))
          (G : CMap (suc (suc k)) Δ (ext (suc (suc k)) (ext (suc (suc k)) Γ A) B'))
        → G ≡ᵉ pm (suc (suc k)) G₁ B' u
        → (σ : Thᵉ (suc (suc k)) (suc d)) (s : CS (suc k) (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → snd (fst (LvlM.mL (sndᵉ G) σ s x)) ≅ᶠ sndᵉ t σ s x
pmcoe≅₂ k {Δ = Δ} f A {B} e t _ reflᵉ B' u _ reflᵉ σ s x =
  coeT≅ (suc k) {Γ = Δ} {B} {rx (suc (suc k)) f A} e t (coeT (suc (suc k)) {Γ = Δ} {B} {rx (suc (suc k)) f A} e t) reflᵉ σ s x

------------------------------------------------------------------------
-- Level-1 boundaries over an edge (σ : Δ¹ → Δ^d, two vertices): a
-- boundary is (tt , (r₁ , (r₂ , tt))).

v₁ v₂ : Thᵉ (suc zero) (suc (suc zero))
v₁ = keep (skip done)
v₂ = skip (keep done)

dsk2≅ : {T₁ T₁' T₂ T₂' : Set} {q q' : ⊤} {r₁ : T₁} {r₁' : T₁'} {r₂ : T₂} {r₂' : T₂'}
      → r₁ ≅ᶠ r₁' → r₂ ≅ᶠ r₂'
      → _≅ᶠ_ {Σ ⊤ (λ _ → Σ T₁ (λ _ → Σ T₂ (λ _ → ⊤)))} {Σ ⊤ (λ _ → Σ T₁' (λ _ → Σ T₂' (λ _ → ⊤)))}
             (q , (r₁ , (r₂ , tt))) (q' , (r₁' , (r₂' , tt)))
dsk2≅ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- φ at an edge boundary is ≅ the boundary (each vertex letter is moved
-- by φL).
φ≅ : {d : ℕᵉ} {Δ Γ : CTw (suc zero) d} (f : CMap (suc zero) Δ Γ) (A : DTw (suc zero) Γ)
     (σ : Thᵉ (suc (suc zero)) (suc d)) (s : CS (suc zero) Δ σ) (q : DSk (suc zero) Δ (rx (suc zero) f A) σ s)
   → φ (suc zero) f A σ s q ≅ᶠ q
φ≅ f A σ s (q , (z₁ , (z₂ , tt))) =
  dsk2≅ (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) f A σ s q v₁ z₁)))
        (≅sym (co≅ (RxStep.φL-c zero (rx zero) (φ zero) (φ-nat zero) f A σ s q v₂ z₂)))

-- The boundary of a coerced level-1 term is ≅ the term's own.
dskcoe≅ : {d : ℕᵉ} {Γ : CTw (suc zero) d} {A B : DTw (suc zero) Γ} (e : Cv (suc zero) Γ A B) (t : DSec (suc zero) Γ A)
          (T : DSec (suc zero) Γ B) → T ≡ᵉ coeT (suc zero) {Γ = Γ} {A} {B} e t
        → (σ : Thᵉ (suc (suc zero)) (suc d)) (s : CS (suc zero) Γ σ)
        → dsk (suc zero) Γ B T σ s ≅ᶠ dsk (suc zero) Γ A t σ s
dskcoe≅ e t _ reflᵉ σ s =
  dsk2≅ (≅sym (coe≅ _ _)) (≅sym (coe≅ _ _))

------------------------------------------------------------------------
-- Related maps have ≅ labels (the label path of Seq, read along its
-- skeleton path).

labRel : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} {f g : CMap (suc k) Δ Γ} (h : Seq (suc k) f g)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
       → LvlM.mL (sndᵉ f) σ s x ≅ᶠ LvlM.mL (sndᵉ g) σ s x
labRel k {Γ = Γ} {f} h σ s x =
  ≅tr (co≅ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (seq-S k (fstᵉ h) σ s)
                   (LvlM.mL (sndᵉ f) σ s x)))
      (≡≅ (LvlEq.mLp (sndᵉ h) σ s x))
