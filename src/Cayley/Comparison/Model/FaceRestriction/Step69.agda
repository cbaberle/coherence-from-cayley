{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- What relates the data of a J-term over a face to the restricted data, and
-- the comparison of the two J-terms at vertices.
--
-- For a face τ : Δ^{d'} → Δ^d, the J clause compares Jt over the
-- restricted data (Rτ Γ, RτD A, RτS a, a type C′ over the restricted
-- based path space, a base d′) at σ with Jt over the original data at
-- τ ⊙ σ.  Jt's labels are Interp's Jstd (level 0), NatI's JR (level 1)
-- and NatTri's JT (level 2), so each level is Conversions.Step10.Jstd-rel,
-- Conversions.Step11.JR-rel or JT-rel along relations of the data.  This
-- module states those relations as hypotheses:
--
--   HC0, HC1, HC2   C′'s labels at a face ρ′ of Δ^{d'} are C's at τ ⊙ ρ′
--                   at related points (levelwise coercions across the
--                   arities, DCoX, and coercions of the labels);
--   HC0P, HC1P      the same along any path of faces e : ρ ≡ τ ⊙ ρ′, with
--                   the closure moved by trᵉ and the label by hLB (the
--                   restricted towers' faces of a face σ ⊙ υ are moved
--                   along ⊙ᵉ-assoc τ σ υ); hc0P, hc1P derive them by J;
--   SX0 … SX2,      the base d′'s labels are coercions of d's at τ ⊙ ρ′
--   SX0P, SX1P      (and along paths of faces: sx0P, sx1P);
--
-- and proves level 0 (lab0): Jstd-rel with the motives by HC0 and the
-- base by SX0, at any related label.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step69 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-inv ; rx)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jlab)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.Conversions.Step10 using (Jstd-rel)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)

module RJ1 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ

  ----------------------------------------------------------------------
  -- The relations of C′ and C.

  -- Vertices (K = 1).
  HC0 : (Γ : CTw N1 d) (A : DTw N1 Γ) (a : DSec N1 Γ A) (C : DTw N1 (DppN N1 Γ A a))
        (C' : DTw N1 (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a))) → SSet₁
  HC0 Γ A a C C' =
    (ρ' : Thᵉ N1 (suc d')) (γ : LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ ρ') tt)
    (z' : sndᵉ A (τ ⊙ᵉ ρ') tt γ tt) (p' : sndᵉ a (τ ⊙ᵉ ρ') tt γ ≡ z')
    (z : sndᵉ A (τ ⊙ᵉ ρ') tt γ tt) (p : sndᵉ a (τ ⊙ᵉ ρ') tt γ ≡ z)
    → CoeOf z z' → CoeOf p p'
    → sndᵉ C' ρ' tt ((γ , z') , p') tt ≡ᶠ sndᵉ C (τ ⊙ᵉ ρ') tt ((γ , z) , p) tt

  HC0P : (Γ : CTw N1 d) (A : DTw N1 Γ) (a : DSec N1 Γ A) (C : DTw N1 (DppN N1 Γ A a))
         (C' : DTw N1 (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a))) → SSet₁
  HC0P Γ A a C C' =
    (ρ' : Thᵉ N1 (suc d')) {ρ : Thᵉ N1 (suc d)} (e : ρ ≡ᵉ τ ⊙ᵉ ρ') (γ : LvlR.CL (sndᵉ Γ) ρ tt)
    (z' : sndᵉ A (τ ⊙ᵉ ρ') tt (L0.hLB (sndᵉ Γ) e γ) tt) (p' : sndᵉ a (τ ⊙ᵉ ρ') tt (L0.hLB (sndᵉ Γ) e γ) ≡ z')
    (z : sndᵉ A ρ tt γ tt) (p : sndᵉ a ρ tt γ ≡ z)
    → CoeOf z z' → CoeOf p p'
    → sndᵉ C' ρ' tt ((L0.hLB (sndᵉ Γ) e γ , z') , p') tt ≡ᶠ sndᵉ C ρ tt ((γ , z) , p) tt

  hc0P : (Γ : CTw N1 d) (A : DTw N1 Γ) (a : DSec N1 Γ A) (C : DTw N1 (DppN N1 Γ A a))
         (C' : DTw N1 (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a))) → HC0 Γ A a C C' → HC0P Γ A a C C'
  hc0P Γ A a C C' h ρ' reflᵉ γ = h ρ' γ

  -- Edges (K = 2).
  HC1 : (Γ : CTw N2 d) (A : DTw N2 Γ) (a : DSec N2 Γ A) (C : DTw N2 (DppN N2 Γ A a))
        (C' : DTw N2 (DppN N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a))) → SSet₁
  HC1 Γ A a C C' =
    (ρ' : Thᵉ N2 (suc d')) (t : CS N1 Γ₀ (τ ⊙ᵉ ρ'))
    (Q : DSk N1 Γ₀ A₀ (τ ⊙ᵉ ρ') t) (R : DSk N1 (ext N1 Γ₀ A₀) (P N1 Γ₀ A₀ a₀) (τ ⊙ᵉ ρ') (t , Q))
    (K : DSk N1 (DppN N1 Γ₀ A₀ a₀) (fstᵉ C) (τ ⊙ᵉ ρ') ((t , Q) , R))
    (γ : LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ ρ') t) (y : sndᵉ A (τ ⊙ᵉ ρ') t γ Q) (p : Plab N1 Γ A a (τ ⊙ᵉ ρ') (t , Q) (γ , y) R)
    (Q' : DSk N1 Γ'₀ A'₀ ρ' t) (R' : DSk N1 (ext N1 Γ'₀ A'₀) (P N1 Γ'₀ A'₀ a'₀) ρ' (t , Q'))
    (K' : DSk N1 (DppN N1 Γ'₀ A'₀ a'₀) (fstᵉ C') ρ' ((t , Q') , R'))
    (y' : sndᵉ (RτD₂ Γ A) ρ' t γ Q') (p' : Plab N1 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a) ρ' (t , Q') (γ , y') R')
    → DCoX N1 {Γ = Γ₀} {Γ'₀} {A₀} {A'₀} {N1} {τ ⊙ᵉ ρ'} {ρ'} {t} {t} Q Q'
    → DCoX N1 {Γ = ext N1 Γ₀ A₀} {ext N1 Γ'₀ A'₀} {P N1 Γ₀ A₀ a₀} {P N1 Γ'₀ A'₀ a'₀} {N1} {τ ⊙ᵉ ρ'} {ρ'} {t , Q} {t , Q'} R R'
    → DCoX N1 {Γ = DppN N1 Γ₀ A₀ a₀} {DppN N1 Γ'₀ A'₀ a'₀} {fstᵉ C} {fstᵉ C'} {N1} {τ ⊙ᵉ ρ'} {ρ'}
              {(t , Q) , R} {(t , Q') , R'} K K'
    → CoeOf y y' → CoeOf p p'
    → sndᵉ C' ρ' ((t , Q') , R') ((γ , y') , p') K' ≡ᶠ sndᵉ C (τ ⊙ᵉ ρ') ((t , Q) , R) ((γ , y) , p) K
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      Γ'₀ = Rτ₁ Γ₀
      A'₀ = RτD₁ Γ₀ A₀
      a'₀ = RτS₁ Γ₀ A₀ a₀

  HC1P : (Γ : CTw N2 d) (A : DTw N2 Γ) (a : DSec N2 Γ A) (C : DTw N2 (DppN N2 Γ A a))
         (C' : DTw N2 (DppN N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a))) → SSet₁
  HC1P Γ A a C C' =
    (ρ' : Thᵉ N2 (suc d')) {ρ : Thᵉ N2 (suc d)} (e : ρ ≡ᵉ τ ⊙ᵉ ρ') (t : CS N1 Γ₀ ρ)
    (Q : DSk N1 Γ₀ A₀ ρ t) (R : DSk N1 (ext N1 Γ₀ A₀) (P N1 Γ₀ A₀ a₀) ρ (t , Q))
    (K : DSk N1 (DppN N1 Γ₀ A₀ a₀) (fstᵉ C) ρ ((t , Q) , R))
    (γ : LvlR.CL (sndᵉ Γ) ρ t) (y : sndᵉ A ρ t γ Q) (p : Plab N1 Γ A a ρ (t , Q) (γ , y) R)
    (Q' : DSk N1 Γ'₀ A'₀ ρ' (trᵉ (λ i → CS N1 Γ₀ i) e t))
    (R' : DSk N1 (ext N1 Γ'₀ A'₀) (P N1 Γ'₀ A'₀ a'₀) ρ' (trᵉ (λ i → CS N1 Γ₀ i) e t , Q'))
    (K' : DSk N1 (DppN N1 Γ'₀ A'₀ a'₀) (fstᵉ C') ρ' ((trᵉ (λ i → CS N1 Γ₀ i) e t , Q') , R'))
    (y' : sndᵉ (RτD₂ Γ A) ρ' (trᵉ (λ i → CS N1 Γ₀ i) e t) (Ls.hLB (sndᵉ Γ) e γ) Q')
    (p' : Plab N1 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a) ρ' (trᵉ (λ i → CS N1 Γ₀ i) e t , Q') (Ls.hLB (sndᵉ Γ) e γ , y') R')
    → DCoX N1 {Γ = Γ₀} {Γ'₀} {A₀} {A'₀} {N1} {ρ} {ρ'} {t} {trᵉ (λ i → CS N1 Γ₀ i) e t} Q Q'
    → DCoX N1 {Γ = ext N1 Γ₀ A₀} {ext N1 Γ'₀ A'₀} {P N1 Γ₀ A₀ a₀} {P N1 Γ'₀ A'₀ a'₀} {N1} {ρ} {ρ'}
              {t , Q} {trᵉ (λ i → CS N1 Γ₀ i) e t , Q'} R R'
    → DCoX N1 {Γ = DppN N1 Γ₀ A₀ a₀} {DppN N1 Γ'₀ A'₀ a'₀} {fstᵉ C} {fstᵉ C'} {N1} {ρ} {ρ'}
              {(t , Q) , R} {(trᵉ (λ i → CS N1 Γ₀ i) e t , Q') , R'} K K'
    → CoeOf y y' → CoeOf p p'
    → sndᵉ C' ρ' ((trᵉ (λ i → CS N1 Γ₀ i) e t , Q') , R') ((Ls.hLB (sndᵉ Γ) e γ , y') , p') K'
      ≡ᶠ sndᵉ C ρ ((t , Q) , R) ((γ , y) , p) K
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      Γ'₀ = Rτ₁ Γ₀
      A'₀ = RτD₁ Γ₀ A₀
      a'₀ = RτS₁ Γ₀ A₀ a₀

  hc1P : (Γ : CTw N2 d) (A : DTw N2 Γ) (a : DSec N2 Γ A) (C : DTw N2 (DppN N2 Γ A a))
         (C' : DTw N2 (DppN N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a))) → HC1 Γ A a C C' → HC1P Γ A a C C'
  hc1P Γ A a C C' h ρ' reflᵉ t = h ρ' t

  -- Triangles (K = 3), at τ ⊙ σ.
  HC2 : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (C : DTw N3 (DppN N3 Γ A a))
        (C' : DTw N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) → SSet₁
  HC2 Γ A a C C' =
    (σ : Thᵉ N3 (suc d')) (s : CS N2 Γ₀ (τ ⊙ᵉ σ))
    (q : DSk N2 Γ₀ A₀ (τ ⊙ᵉ σ) s) (r : DSk N2 (ext N2 Γ₀ A₀) (P N2 Γ₀ A₀ a₀) (τ ⊙ᵉ σ) (s , q))
    (k : DSk N2 (DppN N2 Γ₀ A₀ a₀) (fstᵉ C) (τ ⊙ᵉ σ) ((s , q) , r))
    (γ : LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ σ) s) (y : sndᵉ A (τ ⊙ᵉ σ) s γ q) (p : Plab N2 Γ A a (τ ⊙ᵉ σ) (s , q) (γ , y) r)
    (q' : DSk N2 Γ'₀ A'₀ σ s) (r' : DSk N2 (ext N2 Γ'₀ A'₀) (P N2 Γ'₀ A'₀ a'₀) σ (s , q'))
    (k' : DSk N2 (DppN N2 Γ'₀ A'₀ a'₀) (fstᵉ C') σ ((s , q') , r'))
    (y' : sndᵉ (RτD₃ Γ A) σ s γ q') (p' : Plab N2 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) σ (s , q') (γ , y') r')
    → DCoX N2 {Γ = Γ₀} {Γ'₀} {A₀} {A'₀} {N2} {τ ⊙ᵉ σ} {σ} {s} {s} q q'
    → DCoX N2 {Γ = ext N2 Γ₀ A₀} {ext N2 Γ'₀ A'₀} {P N2 Γ₀ A₀ a₀} {P N2 Γ'₀ A'₀ a'₀} {N2} {τ ⊙ᵉ σ} {σ} {s , q} {s , q'} r r'
    → DCoX N2 {Γ = DppN N2 Γ₀ A₀ a₀} {DppN N2 Γ'₀ A'₀ a'₀} {fstᵉ C} {fstᵉ C'} {N2} {τ ⊙ᵉ σ} {σ}
              {(s , q) , r} {(s , q') , r'} k k'
    → CoeOf y y' → CoeOf p p'
    → sndᵉ C' σ ((s , q') , r') ((γ , y') , p') k' ≡ᶠ sndᵉ C (τ ⊙ᵉ σ) ((s , q) , r) ((γ , y) , p) k
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      Γ'₀ = Rτ₂ Γ₀
      A'₀ = RτD₂ Γ₀ A₀
      a'₀ = RτS₂ Γ₀ A₀ a₀

  ----------------------------------------------------------------------
  -- The relations of the bases.

  SX0 : (Γ : CTw N1 d) (B : DTw N1 Γ) (B' : DTw N1 (Rτ₁ Γ)) (t : DSec N1 Γ B) (t' : DSec N1 (Rτ₁ Γ) B') → SSet₁
  SX0 Γ B B' t t' = (ρ' : Thᵉ N1 (suc d')) (γ : LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ ρ') tt)
                  → CoeOf (sndᵉ t (τ ⊙ᵉ ρ') tt γ) (sndᵉ t' ρ' tt γ)

  SX0P : (Γ : CTw N1 d) (B : DTw N1 Γ) (B' : DTw N1 (Rτ₁ Γ)) (t : DSec N1 Γ B) (t' : DSec N1 (Rτ₁ Γ) B') → SSet₁
  SX0P Γ B B' t t' = (ρ' : Thᵉ N1 (suc d')) {ρ : Thᵉ N1 (suc d)} (e : ρ ≡ᵉ τ ⊙ᵉ ρ') (γ : LvlR.CL (sndᵉ Γ) ρ tt)
                   → CoeOf (sndᵉ t ρ tt γ) (sndᵉ t' ρ' tt (L0.hLB (sndᵉ Γ) e γ))

  sx0P : (Γ : CTw N1 d) (B : DTw N1 Γ) (B' : DTw N1 (Rτ₁ Γ)) (t : DSec N1 Γ B) (t' : DSec N1 (Rτ₁ Γ) B')
       → SX0 Γ B B' t t' → SX0P Γ B B' t t'
  sx0P Γ B B' t t' h ρ' reflᵉ γ = h ρ' γ

  SX1 : (Γ : CTw N2 d) (B : DTw N2 Γ) (B' : DTw N2 (Rτ₂ Γ)) (t : DSec N2 Γ B) (t' : DSec N2 (Rτ₂ Γ) B') → SSet₁
  SX1 Γ B B' t t' = (ρ' : Thᵉ N2 (suc d')) (s : CS N1 (fstᵉ Γ) (τ ⊙ᵉ ρ')) (γ : LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ ρ') s)
                  → CoeOf (sndᵉ t (τ ⊙ᵉ ρ') s γ) (sndᵉ t' ρ' s γ)

  SX1P : (Γ : CTw N2 d) (B : DTw N2 Γ) (B' : DTw N2 (Rτ₂ Γ)) (t : DSec N2 Γ B) (t' : DSec N2 (Rτ₂ Γ) B') → SSet₁
  SX1P Γ B B' t t' = (ρ' : Thᵉ N2 (suc d')) {ρ : Thᵉ N2 (suc d)} (e : ρ ≡ᵉ τ ⊙ᵉ ρ') (s : CS N1 (fstᵉ Γ) ρ)
                     (γ : LvlR.CL (sndᵉ Γ) ρ s)
                   → CoeOf (sndᵉ t ρ s γ) (sndᵉ t' ρ' (trᵉ (λ i → CS N1 (fstᵉ Γ) i) e s) (Ls.hLB (sndᵉ Γ) e γ))

  sx1P : (Γ : CTw N2 d) (B : DTw N2 Γ) (B' : DTw N2 (Rτ₂ Γ)) (t : DSec N2 Γ B) (t' : DSec N2 (Rτ₂ Γ) B')
       → SX1 Γ B B' t t' → SX1P Γ B B' t t'
  sx1P Γ B B' t t' h ρ' reflᵉ s γ = h ρ' s γ

  SX2 : (Γ : CTw N3 d) (B : DTw N3 Γ) (B' : DTw N3 (Rτ₃ Γ)) (t : DSec N3 Γ B) (t' : DSec N3 (Rτ₃ Γ) B') → SSet₁
  SX2 Γ B B' t t' = (σ : Thᵉ N3 (suc d')) (s : CS N2 (fstᵉ Γ) (τ ⊙ᵉ σ)) (γ : LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ σ) s)
                  → CoeOf (sndᵉ t (τ ⊙ᵉ σ) s γ) (sndᵉ t' σ s γ)

  ----------------------------------------------------------------------
  -- Level 0: Interp's Jstd on both sides.

  lab0 : (Γ : CTw N1 d) (A : DTw N1 Γ) (a : DSec N1 Γ A) (C : DTw N1 (DppN N1 Γ A a))
         (d₁ : DSec N1 Γ (rx N1 (reflV N1 Γ A a) C))
         (C' : DTw N1 (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a)))
         (d₁' : DSec N1 (Rτ₁ Γ) (rx N1 (reflV N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a)) C'))
       → HC0 Γ A a C C'
       → SX0 Γ (rx N1 (reflV N1 Γ A a) C) (rx N1 (reflV N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a)) C') d₁ d₁'
       → (σ : Thᵉ N1 (suc d')) (c : CS zero (fstᵉ (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a))) σ)
         (x : LvlR.CL (sndᵉ (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a))) σ c)
         (y* : sndᵉ A (τ ⊙ᵉ σ) tt (fst (fst x)) tt) (p* : sndᵉ a (τ ⊙ᵉ σ) tt (fst (fst x)) ≡ y*)
       → CoeOf y* (snd (fst x)) → CoeOf p* (snd x)
       → CoeOf (Jlab zero (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a) C' d₁' σ c x)
               (Jlab zero Γ A a C d₁ (τ ⊙ᵉ σ) tt ((fst (fst x) , y*) , p*))
  lab0 Γ A a C d₁ C' d₁' hC hd σ c x y* p* hy hp =
    Jstd-rel (cmk reflᶠ reflᶠ)
             {P' = λ z r → sndᵉ C' σ tt ((fst (fst x) , z) , r) tt} {P = λ z r → sndᵉ C (τ ⊙ᵉ σ) tt ((fst (fst x) , z) , r) tt}
             (λ z' p' z p h₁ h₂ → hC σ (fst (fst x)) z' p' z p h₁ h₂)
             (c-inv (hd σ (fst (fst x)))) (snd x) p* hy hp
