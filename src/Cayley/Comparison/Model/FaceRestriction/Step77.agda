{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The context map of a conversion depends only on its two types, and the
-- inverse of λ commutes with the congruence of Π.
--
--   χ-irr      χm a ≈s χm b for any conversions a and b with the same ends;
--   unlamΠC′   Conversions.Step27's unlamΠC, with its two sides written out,
--              so that its instances meet syntactically.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step77 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Pi using (ΠT)
open import Cayley.Comparison.Model.Lambda using (unlam)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; Seq)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘id ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm ; ΠC)
open import Cayley.Comparison.Model.Conversions.Step27 using (unlamΠC)
open import Cayley.Comparison.Model.Conversions.Step31 using (χχ)

------------------------------------------------------------------------
-- Generic lemmas, with their terms written out.

-- χm depends only on the ends of its conversion.
χ-irr : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (a b : Cv k Γ A' A)
      → Seq k {Δ = ext k Γ A'} {Γ = ext k Γ A} (χm k {Γ = Γ} {A'} {A} a) (χm k {Γ = Γ} {A'} {A} b)
χ-irr k {Γ = Γ} {A} {A'} a b =
  seq-trans k {Δ = ext k Γ A'} {Γ = ext k Γ A} {χa} {cm∘ k χa (idm k (ext k Γ A'))} {χb}
    (seq-sym k {Δ = ext k Γ A'} {Γ = ext k Γ A} {cm∘ k χa (idm k (ext k Γ A'))} {χa} (∘id k χa))
    (seq-trans k {Δ = ext k Γ A'} {Γ = ext k Γ A} {cm∘ k χa (idm k (ext k Γ A'))} {cm∘ k χa (cm∘ k χc χb)} {χb}
      (∘C k {f = χa} {χa} {idm k (ext k Γ A')} {cm∘ k χc χb} (seq-refl k χa)
          (seq-sym k {Δ = ext k Γ A'} {Γ = ext k Γ A'} {cm∘ k χc χb} {idm k (ext k Γ A')} (χχ k {Γ = Γ} {A} {A'} c b)))
      (seq-trans k {Δ = ext k Γ A'} {Γ = ext k Γ A} {cm∘ k χa (cm∘ k χc χb)} {cm∘ k (cm∘ k χa χc) χb} {χb}
        (seq-sym k {Δ = ext k Γ A'} {Γ = ext k Γ A} {cm∘ k (cm∘ k χa χc) χb} {cm∘ k χa (cm∘ k χc χb)} (∘assoc k χa χc χb))
        (seq-trans k {Δ = ext k Γ A'} {Γ = ext k Γ A} {cm∘ k (cm∘ k χa χc) χb} {cm∘ k (idm k (ext k Γ A)) χb} {χb}
          (∘C k {f = cm∘ k χa χc} {idm k (ext k Γ A)} {χb} {χb} (χχ k {Γ = Γ} {A'} {A} a c) (seq-refl k χb))
          (id∘ k χb))))
  where
    c = cv-sym k {Γ = Γ} {A'} {A} b
    χa = χm k {Γ = Γ} {A'} {A} a
    χb = χm k {Γ = Γ} {A'} {A} b
    χc = χm k {Γ = Γ} {A} {A'} c

-- unlam-ΠC with its two sides written out.
unlamΠC′ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (B : DTw k (ext k Γ A)) (B' : DTw k (ext k Γ A'))
           (dc : Cv k Γ A A') (e : Cv k (ext k Γ A) B (rx k (χm k {Γ = Γ} {A} {A'} dc) B'))
           (e' : Cv k (ext k Γ A') (rx k (χm k {Γ = Γ} {A'} {A} (cv-sym k {Γ = Γ} {A} {A'} dc)) B) B')
           (S : DSec k Γ (ΠT k Γ A B))
         → Teq k {Γ = ext k Γ A'} {B'}
               (unlam k Γ A' B' (coeT k {Γ = Γ} {ΠT k Γ A B} {ΠT k Γ A' B'} (ΠC k {Γ = Γ} {A} {A'} B B' dc e) S))
               (coeT k {Γ = ext k Γ A'} {rx k (χm k {Γ = Γ} {A'} {A} (cv-sym k {Γ = Γ} {A} {A'} dc)) B} {B'} e'
                     (tx k {Δ = ext k Γ A'} {Γ = ext k Γ A} (χm k {Γ = Γ} {A'} {A} (cv-sym k {Γ = Γ} {A} {A'} dc)) B
                         (unlam k Γ A B S)))
unlamΠC′ k B B' dc e e' S = unlamΠC k B B' dc e e' S
