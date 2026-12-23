{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows at faces of dimension 3, given a composition of
-- boundaries that is compatible with the canonical arrows.
--
-- The inputs are the composition of boundaries (B), its compatibility with
-- the canonical 2-skeleton (Cl), and the transfer (T).  Step05 supplies the
-- first, Cube.ChainModels the second for the cube's chains, and Main the
-- third.
--
-- A level-(4 + j) label sits at a face of dimension 3 + j, so the level-4
-- labels of Strict.HigherLevels's fibre tower HN (HN 1 = HN 0 ,ᵉ LabN 0) sit
-- at the 3-faces ρ : Thᵉ 4 (suc d), and their composition reads the closure
-- of ψ₃ only there.  Over Strict.HigherLevels's data, at every d:
--
--   B3Ty       a boundary composite at level 3, at the 3-faces only
--              (B3AtTy ρ: at one 3-face ρ);
--   Cl3Ty B    ψ₃ closed against B at the 3-faces, strictly (Cl3AtTy ρ:
--              at one 3-face);
--   LC₃        the composite of two level-4 labels (u₂ , p₂), (u₁ , p₁):
--              (mv u₂ u₁ , Cl coerced), by J on the three object fibre
--              paths and the two letter fibre paths;
--   respell    a section at level k in level k + 1's spelling (the
--              identity, stated at a variable k);
--   mc₃        the section at level 3, Composition.Main's mc₂ at
--              Hi := jext F₀ (its tower at level 3 is HN 0 on the nose),
--              respelled;
--   L4         over abstract towers O₄, H₄, a level-3 section mc₃ in
--              level 4's spelling and a boundary composite B: C2's
--              LComp2, Rout, R23, R12, Tr2Ty and L2 one level up
--              (LComp3, Rout₄, R23₄, R12₄, Tr3Ty, L3.lab3, L3.mc₄);
--   Tr3Ty B    L4's transfer at (O 4, HN 1, mc₃, B): the composite's
--              boundary in CompM's spelling is B of the inputs'
--              (Composition.Step03's tr2 one level up; an input here;
--              Tr3AtTy B σ at one face);
--   mc₄        the section at level 4: L4.L3.mc₄ at LC₃ (lcomp₃).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Transfer.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec ; dsk)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Reindexing using (rx ; cmS) renaming (φ to φR)
open import Cayley.Comparison.Model.Clauses using (module Model)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)

------------------------------------------------------------------------
-- A section at level k in the spelling of level k + 1.  The two
-- spellings of the generic pair's context are convertible, cheaply at a
-- variable level (under a second) and expensively at a concrete one
-- (comparing CompM.G₁ at level 3 with fstᵉ of it at level 4 runs past
-- 60 s): so the conversion is stated once, here, at a variable k.

respell : (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d}))
          (H : DTw (suc k) (prod (suc k) (ext (suc k) (ε (suc k)) O) (ext (suc k) (ε (suc k)) O)))
        → DSec k (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)) → DSec k (fstᵉ (CompM.G O H)) (fstᵉ (CompM.Hac O H))
respell k O H t = t

------------------------------------------------------------------------
-- The level-4 label and section over abstract towers (Composition.Step02's
-- LComp2, Rout, R23, R12, Tr2Ty and L2 one level up, with a section mc₃
-- at level 3 in level 4's spelling and a boundary composite B at the
-- 3-faces in place of C1u's mc₁u and C2's bcomp2).  Over abstract towers
-- as C2 is: the same text over the concrete towers O 4 and HN 1 ran
-- past 5 minutes.

module L4 {d : ℕᵉ} (O₄ : DTw ₑ4 (ε ₑ4 {d}))
          (H₄ : DTw ₑ4 (prod ₑ4 (ext ₑ4 (ε ₑ4) O₄) (ext ₑ4 (ε ₑ4) O₄)))
          (mc₃ : DSec ₑ3 (fstᵉ (CompM.G O₄ H₄)) (fstᵉ (CompM.Hac O₄ H₄)))
          (B : (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
             → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)
             → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb)
             → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cc)) where

  LComp3 : SSet
  LComp3 = (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
           (La : LvlR.CL (sndᵉ (ext ₑ4 (ε ₑ4) O₄)) σ Ca) (Lb : LvlR.CL (sndᵉ (ext ₑ4 (ε ₑ4) O₄)) σ Cb) (Lc : LvlR.CL (sndᵉ (ext ₑ4 (ε ₑ4) O₄)) σ Cc)
           (R₂₃ : DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)) (R₁₂ : DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb))
         → sndᵉ H₄ σ (Cb , Cc) (Lb , Lc) R₂₃ → sndᵉ H₄ σ (Ca , Cb) (La , Lb) R₁₂
         → sndᵉ H₄ σ (Ca , Cc) (La , Lc) (B σ Ca Cb Cc R₂₃ R₁₂)

  ----------------------------------------------------------------------
  -- The boundaries at the generic pair: of the composite (Rout), and of
  -- the two inputs (R23, R12), spelled with the original names.

  Rout₄ : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (fstᵉ (CompM.G O₄ H₄)) σ)
       → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₃ O₄ H₄))) σ (cmS ₑ3 (fstᵉ (CompM.w2 O₄ H₄)) σ s))
  Rout₄ σ s = φR ₑ3 (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₃ O₄ H₄))) (fstᵉ H₄) σ (cmS ₑ3 (fstᵉ (CompM.w2 O₄ H₄)) σ s)
                 (φR ₑ3 (fstᵉ (CompM.w2 O₄ H₄)) (fstᵉ (rx ₑ4 (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₃ O₄ H₄)) H₄)) σ s
                    (dsk ₑ3 (fstᵉ (CompM.G O₄ H₄)) (fstᵉ (CompM.Hac O₄ H₄)) mc₃ σ s))

  R23₄ : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (fstᵉ (CompM.G O₄ H₄)) σ)
      → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (cmS ₑ3 (fstᵉ (pr ₑ4 (CompM.x₂ O₄ H₄) (CompM.x₃ O₄ H₄))) σ (fst (fst s)))
  R23₄ σ s = φR ₑ3 (fstᵉ (pr ₑ4 (CompM.x₂ O₄ H₄) (CompM.x₃ O₄ H₄))) (fstᵉ H₄) σ (fst (fst s)) (snd (fst s))

  R12₄ : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (fstᵉ (CompM.G O₄ H₄)) σ)
      → DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ
            (cmS ₑ3 (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₂ O₄ H₄))) σ
                 (cmS ₑ3 (fstᵉ (Model.wkᴹ O₄ H₄ {CompM.Θ₃ O₄ H₄} {CompM.Hbc O₄ H₄})) σ (fst s)))
  R12₄ σ s = φR ₑ3 (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₂ O₄ H₄))) (fstᵉ H₄) σ
                (cmS ₑ3 (fstᵉ (Model.wkᴹ O₄ H₄ {CompM.Θ₃ O₄ H₄} {CompM.Hbc O₄ H₄})) σ (fst s))
                (φR ₑ3 (fstᵉ (Model.wkᴹ O₄ H₄ {CompM.Θ₃ O₄ H₄} {CompM.Hbc O₄ H₄})) (fstᵉ (rx ₑ4 (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₂ O₄ H₄)) H₄))
                   σ (fst s) (snd s))

  -- The transfer: the composite's boundary is the boundary composite of
  -- the inputs' boundaries.
  Tr3AtTy : Thᵉ ₑ4 (suc d) → SSet
  Tr3AtTy σ = (s : CS ₑ3 (fstᵉ (CompM.G O₄ H₄)) σ)
        → Rout₄ σ s ≡ᶠ B σ (fst (cmS ₑ3 (fstᵉ (pr ₑ4 (CompM.x₁ O₄ H₄) (CompM.x₂ O₄ H₄))) σ
                                          (cmS ₑ3 (fstᵉ (Model.wkᴹ O₄ H₄ {CompM.Θ₃ O₄ H₄} {CompM.Hbc O₄ H₄})) σ (fst s))))
                              (fst (cmS ₑ3 (fstᵉ (pr ₑ4 (CompM.x₂ O₄ H₄) (CompM.x₃ O₄ H₄))) σ (fst (fst s))))
                              (snd (cmS ₑ3 (fstᵉ (pr ₑ4 (CompM.x₂ O₄ H₄) (CompM.x₃ O₄ H₄))) σ (fst (fst s))))
                              (R23₄ σ s) (R12₄ σ s)

  Tr3Ty : SSet
  Tr3Ty = (σ : Thᵉ ₑ4 (suc d)) → Tr3AtTy σ

  module L3 (cmp3 : LComp3) (E : Tr3Ty) where
    lab3' : (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) σ)
            (La : LvlR.CL (sndᵉ (ext ₑ4 (ε ₑ4) O₄)) σ Ca) (Lb : LvlR.CL (sndᵉ (ext ₑ4 (ε ₑ4) O₄)) σ Cb) (Lc : LvlR.CL (sndᵉ (ext ₑ4 (ε ₑ4) O₄)) σ Cc)
            (R₂₃ : DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Cb , Cc)) (R₁₂ : DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cb))
            {R : DSk ₑ3 (prod ₑ3 (ext ₑ3 (ε ₑ3) (fstᵉ O₄)) (ext ₑ3 (ε ₑ3) (fstᵉ O₄))) (fstᵉ H₄) σ (Ca , Cc)}
          → sndᵉ H₄ σ (Cb , Cc) (Lb , Lc) R₂₃ → sndᵉ H₄ σ (Ca , Cb) (La , Lb) R₁₂
          → R ≡ᶠ B σ Ca Cb Cc R₂₃ R₁₂
          → sndᵉ H₄ σ (Ca , Cc) (La , Lc) R
    lab3' σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ {R} u w e =
      coeᶠ (apᶠ (sndᵉ H₄ σ (Ca , Cc) (La , Lc)) (symᶠ e)) (cmp3 σ Ca Cb Cc La Lb Lc R₂₃ R₁₂ u w)

    lab3 : (σ : Thᵉ ₑ4 (suc d)) (s : CS ₑ3 (fstᵉ (CompM.G O₄ H₄)) σ) (x : LvlR.CL (sndᵉ (CompM.G O₄ H₄)) σ s)
         → sndᵉ (CompM.Hac O₄ H₄) σ s x (dsk ₑ3 (fstᵉ (CompM.G O₄ H₄)) (fstᵉ (CompM.Hac O₄ H₄)) mc₃ σ s)
    lab3 σ s x = lab3' σ _ _ _ _ _ _ _ _ (snd (fst x)) (snd x)
                       (E σ s)

    mc₄ : DSec ₑ4 (CompM.G O₄ H₄) (CompM.Hac O₄ H₄)
    mc₄ = mc₃ ,ᵉ lab3

module Hi3 {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
          (cmp : Mv.CmpTy X g)
          (Tl : Lt.Lt1.TlTy X g gc Hv mv S Sm cmp) (Tlm : Lt.Lt1.TlmTyσ X g gc Hv mv S Sm cmp Tl)
          (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
             → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b))
          (gc' : GcTy X Hv g G)
          (ψ₃ : N.Ψ3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc') (nat₃ : N.Nat3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃) where

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp
  open N X g gc Hv mv S Sm cmp Tl Tlm G gc'
  open Up ψ₃ nat₃

  ----------------------------------------------------------------------
  -- The inputs at the 3-faces.

  -- At one 3-face ρ.
  B3AtTy : Thᵉ ₑ4 (suc d) → Set
  B3AtTy ρ = (qa qb qc : DSk ₑ3 (ε ₑ3) (O ₑ3) ρ tt)
           → DSk ₑ3 (ℍ ₑ3) (HN zero) ρ ((tt , qb) , (tt , qc))
           → DSk ₑ3 (ℍ ₑ3) (HN zero) ρ ((tt , qa) , (tt , qb))
           → DSk ₑ3 (ℍ ₑ3) (HN zero) ρ ((tt , qa) , (tt , qc))

  Cl3AtTy : (ρ : Thᵉ ₑ4 (suc d)) → B3AtTy ρ → SSet
  Cl3AtTy ρ B = (a b c : X (ρ ⊙ᵉ ν₀ ₑ3)) (u₂ : Hv (ρ ⊙ᵉ ν₀ ₑ3) b c) (u₁ : Hv (ρ ⊙ᵉ ν₀ ₑ3) a b)
              → ψ zero ρ (a , (c , mv (ρ ⊙ᵉ ν₀ ₑ3) a b c u₂ u₁))
                ≡ᶠ B (φ ₑ3 ρ tt a) (φ ₑ3 ρ tt b) (φ ₑ3 ρ tt c) (ψ zero ρ (b , (c , u₂))) (ψ zero ρ (a , (b , u₁)))

  -- At every 3-face.
  B3Ty : SSet
  B3Ty = (ρ : Thᵉ ₑ4 (suc d)) → B3AtTy ρ

  Cl3Ty : B3Ty → SSet
  Cl3Ty B = (ρ : Thᵉ ₑ4 (suc d)) → Cl3AtTy ρ (B ρ)

  ----------------------------------------------------------------------
  -- Composition of level-4 labels.

  LC₃ : (B : B3Ty) → Cl3Ty B
      → (ρ : Thᵉ ₑ4 (suc d)) (qa qb qc : DSk ₑ3 (ε ₑ3) (O ₑ3) ρ tt)
        (la : Σ (X (ρ ⊙ᵉ ν₀ ₑ3)) (λ a → φ ₑ3 ρ tt a ≡ qa))
        (lb : Σ (X (ρ ⊙ᵉ ν₀ ₑ3)) (λ b → φ ₑ3 ρ tt b ≡ qb))
        (lc : Σ (X (ρ ⊙ᵉ ν₀ ₑ3)) (λ c → φ ₑ3 ρ tt c ≡ qc))
        (r₂ : DSk ₑ3 (ℍ ₑ3) (HN zero) ρ ((tt , qb) , (tt , qc)))
        (r₁ : DSk ₑ3 (ℍ ₑ3) (HN zero) ρ ((tt , qa) , (tt , qb)))
      → LabN zero ρ ((tt , qb) , (tt , qc)) ((tt , lb) , (tt , lc)) r₂
      → LabN zero ρ ((tt , qa) , (tt , qb)) ((tt , la) , (tt , lb)) r₁
      → LabN zero ρ ((tt , qa) , (tt , qc)) ((tt , la) , (tt , lc)) (B ρ qa qb qc r₂ r₁)
  LC₃ B Cl ρ .(φ ₑ3 ρ tt a) .(φ ₑ3 ρ tt b) .(φ ₑ3 ρ tt c) (a , refl) (b , refl) (c , refl)
      .(ψ zero ρ (b , (c , u₂))) .(ψ zero ρ (a , (b , u₁))) (u₂ , refl) (u₁ , refl) =
    mv _ a b c u₂ u₁ , coeᶠ (apᶠ (λ z → ψ zero ρ (a , (c , mv _ a b c u₂ u₁)) ≡ z) (Cl ρ a b c u₂ u₁)) refl

  ----------------------------------------------------------------------
  -- The section at level 3, and the generic pair at level 4.

  mc₃ : DSec ₑ3 (fstᵉ (CompM.G (O ₑ4) (HN (suc zero)))) (fstᵉ (CompM.Hac (O ₑ4) (HN (suc zero))))
  mc₃ = respell ₑ3 (O ₑ4) (HN (suc zero)) (C3S.mc₂ X g gc Hv mv S Sm cmp Tl Tlm (jext F₀))

  ----------------------------------------------------------------------
  -- The level-4 label and the section at level 4: L4 at (O 4, HN 1).

  B' : B3Ty → (σ : Thᵉ ₑ4 (suc d)) (Ca Cb Cc : LvlR.CS' (sndᵉ (ext ₑ3 (ε ₑ3) (O ₑ3))) σ)
     → DSk ₑ3 (ℍ ₑ3) (HN zero) σ (Cb , Cc) → DSk ₑ3 (ℍ ₑ3) (HN zero) σ (Ca , Cb) → DSk ₑ3 (ℍ ₑ3) (HN zero) σ (Ca , Cc)
  B' B σ Ca Cb Cc r₂ r₁ = B σ (snd Ca) (snd Cb) (snd Cc) r₂ r₁

  lcomp₃ : (B : B3Ty) → Cl3Ty B → L4.LComp3 (O ₑ4) (HN (suc zero)) mc₃ (B' B)
  lcomp₃ B Cl σ Ca Cb Cc La Lb Lc r₂ r₁ u w = LC₃ B Cl σ (snd Ca) (snd Cb) (snd Cc) (snd La) (snd Lb) (snd Lc) r₂ r₁ u w

  Tr3Ty : B3Ty → SSet
  Tr3Ty B = L4.Tr3Ty (O ₑ4) (HN (suc zero)) mc₃ (B' B)

  Tr3AtTy : B3Ty → Thᵉ ₑ4 (suc d) → SSet
  Tr3AtTy B σ = L4.Tr3AtTy (O ₑ4) (HN (suc zero)) mc₃ (B' B) σ

  mc₄ : (B : B3Ty) (Cl : Cl3Ty B) → Tr3Ty B → DSec ₑ4 (CompM.G (O ₑ4) (HN (suc zero))) (CompM.Hac (O ₑ4) (HN (suc zero)))
  mc₄ B Cl T = L4.L3.mc₄ (O ₑ4) (HN (suc zero)) mc₃ (B' B) (lcomp₃ B Cl) T
