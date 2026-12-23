{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For a composable pair of terms over a triangle, each component of its
-- boundary is the matching component of one of the terms, over arbitrary
-- towers and maps.
--
--   R23V, R23E01, R23E02, R23E12
--             the lower part and the three edge letters of the second
--             factor's boundary in the pair map's skeleton are ≅ those
--             of the term's boundary: the pair maps' skeleta (pm-S, on
--             the nose once the equations are matched), φ of the coerced
--             term's boundary, and the coercion
--             (TriangleComposition.Step03's φ…₂≅, dskcoe…₂≅).  The type
--             families stay variables, so the steps through φ P W at either
--             end are taken at the use;
--   R12V, R12E01, R12E02, R12E12
--             the same for the first factor;
--   LN.lab2n  TriangleComposition.Step03.LC2.lab2≅ with the arguments of the
--             level-2 composition input spelled out (the vertex skeleta and
--             labels at the generic triple's projections, the boundaries as
--             φ of the pair map's skeleton): lab2≅ leaves them to
--             unification, which solves them in reduced form (RxStep's
--             internals), and every later comparison with them then whnfs
--             the other side; here the spelled form is checked once, over
--             abstract towers;
--   pmSk2, pmSkW, pmLb2, pmLbW
--             the vertex skeleta and labels of the generic triple at the
--             pair map: the pair map's lower parts, on the nose.
--
-- Cost.  At Interpretation.Composition's generic pair the same chains exceed
-- 20 GB: a comparison such as fst (snd (fst (cmS (g) σ s₀))) against fst
-- (snd (cmS (g₁) σ s₀)) whnfs both sides through the pair maps, the boundary
-- of the coerced term and φ's coercions.  Here the maps, coercions and terms
-- are variables, matched against their equations only inside each lemma, so
-- every reduction stops at a variable.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.TriangleComposition.Step06 where

open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS ; module LvlR)
open import Cayley.Comparison.Model.Terms using (DSec ; dsk ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; cmS ; rx ; φ ; module LvlM)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; ≅refl ; ≅tr)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step03 using (φV₂≅ ; φE01₂≅ ; φE02₂≅ ; φE12₂≅ ; dskcoeV₂≅ ; dskcoeE01₂≅ ; dskcoeE02₂≅ ; dskcoeE12₂≅ ; module LC2)
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Letters.Composition.Step01 using (module C1)
open import Cayley.Comparison.Model.Letters.Composition.Step02 using (module C2)

------------------------------------------------------------------------
-- The second factor's boundary: from the pair map's lower skeleton to
-- the term's boundary.

R23V : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HBC : DTw ₑ2 Θ) {B : DTw ₑ2 (ext ₑ2 Θ HBC)}
       (gθ : CMap ₑ2 Δ Θ) (e₁ : Cv ₑ2 Δ A' (rx ₑ2 gθ HBC)) (sv : DSec ₑ2 Δ A')
       (C1 : DSec ₑ2 Δ (rx ₑ2 gθ HBC)) → C1 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv
     → (g₁ : CMap ₑ2 Δ (ext ₑ2 Θ HBC)) → g₁ ≡ᵉ pm ₑ2 gθ HBC C1
     → (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ B)) (G : CMap ₑ2 Δ (ext ₑ2 (ext ₑ2 Θ HBC) B)) → G ≡ᵉ pm ₑ2 g₁ B C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (snd (fst (cmS ₑ2 G σ s₀))) ≅ᶠ fst (dsk ₑ2 Δ A' sv σ s₀)
R23V {Δ = Δ} {A' = A'} HBC gθ e₁ sv _ reflᵉ _ reflᵉ C2 _ reflᵉ σ s₀ =
  ≅tr (φV₂≅ gθ HBC σ s₀ (dsk ₑ2 Δ (rx ₑ2 gθ HBC) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) σ s₀))
      (dskcoeV₂≅ {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) reflᵉ σ s₀)

R23E01 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HBC : DTw ₑ2 Θ) {B : DTw ₑ2 (ext ₑ2 Θ HBC)}
       (gθ : CMap ₑ2 Δ Θ) (e₁ : Cv ₑ2 Δ A' (rx ₑ2 gθ HBC)) (sv : DSec ₑ2 Δ A')
       (C1 : DSec ₑ2 Δ (rx ₑ2 gθ HBC)) → C1 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv
     → (g₁ : CMap ₑ2 Δ (ext ₑ2 Θ HBC)) → g₁ ≡ᵉ pm ₑ2 gθ HBC C1
     → (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ B)) (G : CMap ₑ2 Δ (ext ₑ2 (ext ₑ2 Θ HBC) B)) → G ≡ᵉ pm ₑ2 g₁ B C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (fst (snd (snd (fst (cmS ₑ2 G σ s₀))))) ≅ᶠ fst (fst (snd (dsk ₑ2 Δ A' sv σ s₀)))
R23E01 {Δ = Δ} {A' = A'} HBC gθ e₁ sv _ reflᵉ _ reflᵉ C2 _ reflᵉ σ s₀ =
  ≅tr (φE01₂≅ gθ HBC σ s₀ (dsk ₑ2 Δ (rx ₑ2 gθ HBC) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) σ s₀))
      (dskcoeE01₂≅ {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) reflᵉ σ s₀)

R23E02 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HBC : DTw ₑ2 Θ) {B : DTw ₑ2 (ext ₑ2 Θ HBC)}
       (gθ : CMap ₑ2 Δ Θ) (e₁ : Cv ₑ2 Δ A' (rx ₑ2 gθ HBC)) (sv : DSec ₑ2 Δ A')
       (C1 : DSec ₑ2 Δ (rx ₑ2 gθ HBC)) → C1 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv
     → (g₁ : CMap ₑ2 Δ (ext ₑ2 Θ HBC)) → g₁ ≡ᵉ pm ₑ2 gθ HBC C1
     → (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ B)) (G : CMap ₑ2 Δ (ext ₑ2 (ext ₑ2 Θ HBC) B)) → G ≡ᵉ pm ₑ2 g₁ B C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (snd (fst (snd (snd (fst (cmS ₑ2 G σ s₀)))))) ≅ᶠ fst (snd (fst (snd (dsk ₑ2 Δ A' sv σ s₀))))
R23E02 {Δ = Δ} {A' = A'} HBC gθ e₁ sv _ reflᵉ _ reflᵉ C2 _ reflᵉ σ s₀ =
  ≅tr (φE02₂≅ gθ HBC σ s₀ (dsk ₑ2 Δ (rx ₑ2 gθ HBC) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) σ s₀))
      (dskcoeE02₂≅ {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) reflᵉ σ s₀)

R23E12 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HBC : DTw ₑ2 Θ) {B : DTw ₑ2 (ext ₑ2 Θ HBC)}
       (gθ : CMap ₑ2 Δ Θ) (e₁ : Cv ₑ2 Δ A' (rx ₑ2 gθ HBC)) (sv : DSec ₑ2 Δ A')
       (C1 : DSec ₑ2 Δ (rx ₑ2 gθ HBC)) → C1 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv
     → (g₁ : CMap ₑ2 Δ (ext ₑ2 Θ HBC)) → g₁ ≡ᵉ pm ₑ2 gθ HBC C1
     → (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ B)) (G : CMap ₑ2 Δ (ext ₑ2 (ext ₑ2 Θ HBC) B)) → G ≡ᵉ pm ₑ2 g₁ B C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (fst (snd (snd (snd (fst (cmS ₑ2 G σ s₀)))))) ≅ᶠ fst (fst (snd (snd (dsk ₑ2 Δ A' sv σ s₀))))
R23E12 {Δ = Δ} {A' = A'} HBC gθ e₁ sv _ reflᵉ _ reflᵉ C2 _ reflᵉ σ s₀ =
  ≅tr (φE12₂≅ gθ HBC σ s₀ (dsk ₑ2 Δ (rx ₑ2 gθ HBC) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) σ s₀))
      (dskcoeE12₂≅ {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 gθ HBC} e₁ sv) reflᵉ σ s₀)

------------------------------------------------------------------------
-- The first factor's boundary: from the pair map's top skeleton to the
-- term's boundary.

R12V : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HAB : DTw ₑ2 Θ)
       (g₁ : CMap ₑ2 Δ Θ) (e₂ : Cv ₑ2 Δ A' (rx ₑ2 g₁ HAB)) (tv : DSec ₑ2 Δ A')
       (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ HAB)) → C2 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv
     → (G : CMap ₑ2 Δ (ext ₑ2 Θ HAB)) → G ≡ᵉ pm ₑ2 g₁ HAB C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (snd (cmS ₑ2 G σ s₀)) ≅ᶠ fst (dsk ₑ2 Δ A' tv σ s₀)
R12V {Δ = Δ} {A' = A'} HAB g₁ e₂ tv _ reflᵉ _ reflᵉ σ s₀ =
  ≅tr (φV₂≅ g₁ HAB σ s₀ (dsk ₑ2 Δ (rx ₑ2 g₁ HAB) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) σ s₀))
      (dskcoeV₂≅ {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) reflᵉ σ s₀)

R12E01 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HAB : DTw ₑ2 Θ)
       (g₁ : CMap ₑ2 Δ Θ) (e₂ : Cv ₑ2 Δ A' (rx ₑ2 g₁ HAB)) (tv : DSec ₑ2 Δ A')
       (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ HAB)) → C2 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv
     → (G : CMap ₑ2 Δ (ext ₑ2 Θ HAB)) → G ≡ᵉ pm ₑ2 g₁ HAB C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (fst (snd (snd (cmS ₑ2 G σ s₀)))) ≅ᶠ fst (fst (snd (dsk ₑ2 Δ A' tv σ s₀)))
R12E01 {Δ = Δ} {A' = A'} HAB g₁ e₂ tv _ reflᵉ _ reflᵉ σ s₀ =
  ≅tr (φE01₂≅ g₁ HAB σ s₀ (dsk ₑ2 Δ (rx ₑ2 g₁ HAB) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) σ s₀))
      (dskcoeE01₂≅ {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) reflᵉ σ s₀)

R12E02 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HAB : DTw ₑ2 Θ)
       (g₁ : CMap ₑ2 Δ Θ) (e₂ : Cv ₑ2 Δ A' (rx ₑ2 g₁ HAB)) (tv : DSec ₑ2 Δ A')
       (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ HAB)) → C2 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv
     → (G : CMap ₑ2 Δ (ext ₑ2 Θ HAB)) → G ≡ᵉ pm ₑ2 g₁ HAB C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (snd (fst (snd (snd (cmS ₑ2 G σ s₀))))) ≅ᶠ fst (snd (fst (snd (dsk ₑ2 Δ A' tv σ s₀))))
R12E02 {Δ = Δ} {A' = A'} HAB g₁ e₂ tv _ reflᵉ _ reflᵉ σ s₀ =
  ≅tr (φE02₂≅ g₁ HAB σ s₀ (dsk ₑ2 Δ (rx ₑ2 g₁ HAB) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) σ s₀))
      (dskcoeE02₂≅ {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) reflᵉ σ s₀)

R12E12 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A' : DTw ₑ2 Δ} (HAB : DTw ₑ2 Θ)
       (g₁ : CMap ₑ2 Δ Θ) (e₂ : Cv ₑ2 Δ A' (rx ₑ2 g₁ HAB)) (tv : DSec ₑ2 Δ A')
       (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ HAB)) → C2 ≡ᵉ coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv
     → (G : CMap ₑ2 Δ (ext ₑ2 Θ HAB)) → G ≡ᵉ pm ₑ2 g₁ HAB C2
     → (σ : Thᵉ ₑ3 (suc d)) (s₀ : CS ₑ2 Δ σ)
     → fst (fst (snd (snd (snd (cmS ₑ2 G σ s₀))))) ≅ᶠ fst (fst (snd (snd (dsk ₑ2 Δ A' tv σ s₀))))
R12E12 {Δ = Δ} {A' = A'} HAB g₁ e₂ tv _ reflᵉ _ reflᵉ σ s₀ =
  ≅tr (φE12₂≅ g₁ HAB σ s₀ (dsk ₑ2 Δ (rx ₑ2 g₁ HAB) (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) σ s₀))
      (dskcoeE12₂≅ {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv (coeT ₑ2 {Γ = Δ} {A'} {rx ₑ2 g₁ HAB} e₂ tv) reflᵉ σ s₀)

------------------------------------------------------------------------
-- The vertex skeleta and labels of the generic triple at the pair map.

pmSk2 : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A : DTw ₑ2 Θ} {B : DTw ₑ2 (ext ₑ2 Θ A)}
        (gθ : CMap ₑ2 Δ Θ) (C1 : DSec ₑ2 Δ (rx ₑ2 gθ A)) (g₁ : CMap ₑ2 Δ (ext ₑ2 Θ A)) → g₁ ≡ᵉ pm ₑ2 gθ A C1
      → (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ B)) (G : CMap ₑ2 Δ (ext ₑ2 (ext ₑ2 Θ A) B)) → G ≡ᵉ pm ₑ2 g₁ B C2
      → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Δ σ)
      → fst (fst (cmS ₑ2 G σ s)) ≡ᶠ cmS ₑ2 gθ σ s
pmSk2 gθ C1 _ reflᵉ C2 _ reflᵉ σ s = reflᶠ

pmSkW : {d : ℕᵉ} {Δ Θ : CTw ₑ2 d} {A : DTw ₑ2 Θ} {B : DTw ₑ2 (ext ₑ2 Θ A)}
        (gθ : CMap ₑ2 Δ Θ) (C1 : DSec ₑ2 Δ (rx ₑ2 gθ A)) (g₁ : CMap ₑ2 Δ (ext ₑ2 Θ A)) → g₁ ≡ᵉ pm ₑ2 gθ A C1
      → (C2 : DSec ₑ2 Δ (rx ₑ2 g₁ B)) (G : CMap ₑ2 Δ (ext ₑ2 (ext ₑ2 Θ A) B)) → G ≡ᵉ pm ₑ2 g₁ B C2
      → (WK : CMap ₑ2 (ext ₑ2 Θ A) Θ) → WK ≡ᵉ wkm ₑ2 Θ A
      → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Δ σ)
      → cmS ₑ2 WK σ (fst (cmS ₑ2 G σ s)) ≡ᶠ cmS ₑ2 gθ σ s
pmSkW gθ C1 _ reflᵉ C2 _ reflᵉ _ reflᵉ σ s = reflᶠ

pmLb2 : {d : ℕᵉ} {Δ Θ : CTw ₑ3 d} {A : DTw ₑ3 Θ} {B : DTw ₑ3 (ext ₑ3 Θ A)}
        (gθ : CMap ₑ3 Δ Θ) (C1 : DSec ₑ3 Δ (rx ₑ3 gθ A)) (g₁ : CMap ₑ3 Δ (ext ₑ3 Θ A)) → g₁ ≡ᵉ pm ₑ3 gθ A C1
      → (C2 : DSec ₑ3 Δ (rx ₑ3 g₁ B)) (G : CMap ₑ3 Δ (ext ₑ3 (ext ₑ3 Θ A) B)) → G ≡ᵉ pm ₑ3 g₁ B C2
      → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
      → fst (fst (LvlM.mL (sndᵉ G) σ s x)) ≅ᶠ LvlM.mL (sndᵉ gθ) σ s x
pmLb2 gθ C1 _ reflᵉ C2 _ reflᵉ σ s x = ≅refl

pmLbW : {d : ℕᵉ} {Δ Θ : CTw ₑ3 d} {A : DTw ₑ3 Θ} {B : DTw ₑ3 (ext ₑ3 Θ A)}
        (gθ : CMap ₑ3 Δ Θ) (C1 : DSec ₑ3 Δ (rx ₑ3 gθ A)) (g₁ : CMap ₑ3 Δ (ext ₑ3 Θ A)) → g₁ ≡ᵉ pm ₑ3 gθ A C1
      → (C2 : DSec ₑ3 Δ (rx ₑ3 g₁ B)) (G : CMap ₑ3 Δ (ext ₑ3 (ext ₑ3 Θ A) B)) → G ≡ᵉ pm ₑ3 g₁ B C2
      → (WK : CMap ₑ3 (ext ₑ3 Θ A) Θ) → WK ≡ᵉ wkm ₑ3 Θ A
      → (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
      → LvlM.mL (sndᵉ WK) σ (fst (cmS ₑ2 (fstᵉ G) σ s)) (fst (LvlM.mL (sndᵉ G) σ s x)) ≅ᶠ LvlM.mL (sndᵉ gθ) σ s x
pmLbW gθ C1 _ reflᵉ C2 _ reflᵉ _ reflᵉ σ s x = ≅refl

------------------------------------------------------------------------
-- The label of Composition.Step02's section, with the composition input's
-- arguments spelled out.

module LN {d : ℕᵉ} (O₃ : DTw ₑ3 (ε ₑ3 {d}))
          (H₃ : DTw ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) O₃) (ext ₑ3 (ε ₑ3) O₃)))
          (mv' : (v : Thᵉ ₑ1 (suc d)) (la lb lc : LvlR.CL (sndᵉ (ext ₑ1 (ε ₑ1) (fstᵉ (fstᵉ O₃)))) v tt)
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (lb , lc) tt → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lb) tt
               → sndᵉ (fstᵉ (fstᵉ H₃)) v tt (la , lc) tt)
          (cmp : C1.LComp1 (fstᵉ O₃) (fstᵉ H₃) mv') where

  lab2n : (cmp2 : C2.LComp2 O₃ H₃ mv' cmp) (E : C2.Tr2Ty O₃ H₃ mv' cmp)
          (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 (fstᵉ (CompM.G O₃ H₃)) σ) (x : LvlR.CL (sndᵉ (CompM.G O₃ H₃)) σ s)
        → sndᵉ (C2.L2.mc₂ O₃ H₃ mv' cmp cmp2 E) σ s x
          ≅ᶠ cmp2 σ (cmS ₑ2 (fstᵉ (CompM.x₁ O₃ H₃)) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)))
                    (cmS ₑ2 (fstᵉ (CompM.x₂ O₃ H₃)) σ (fst (fst s)))
                    (cmS ₑ2 (fstᵉ (CompM.x₃ O₃ H₃)) σ (fst (fst s)))
                    (LvlM.mL (sndᵉ (CompM.x₁ O₃ H₃)) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s)) (LvlM.mL (sndᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s) (fst x)))
                    (LvlM.mL (sndᵉ (CompM.x₂ O₃ H₃)) σ (fst (fst s)) (fst (fst x)))
                    (LvlM.mL (sndᵉ (CompM.x₃ O₃ H₃)) σ (fst (fst s)) (fst (fst x)))
                    (φ ₑ2 (fstᵉ (pr ₑ3 (CompM.x₂ O₃ H₃) (CompM.x₃ O₃ H₃))) (fstᵉ H₃) σ (fst (fst s)) (snd (fst s)))
                    (φ ₑ2 (fstᵉ (pr ₑ3 (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃))) (fstᵉ H₃) σ (cmS ₑ2 (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) σ (fst s))
                          (φ ₑ2 (fstᵉ (Model.wkᴹ O₃ H₃ {CompM.Θ₃ O₃ H₃} {CompM.Hbc O₃ H₃})) (fstᵉ (rx ₑ3 (pr ₑ3 (CompM.x₁ O₃ H₃) (CompM.x₂ O₃ H₃)) H₃)) σ (fst s) (snd s)))
                    (snd (fst x)) (snd x)
  lab2n cmp2 E σ s x = LC2.lab2≅ O₃ H₃ mv' cmp cmp2 E σ s x
