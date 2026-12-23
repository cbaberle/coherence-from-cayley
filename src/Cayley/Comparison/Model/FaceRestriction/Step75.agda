{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A motive over the face that converts to the restricted motive has related
-- labels, as the comparison of J-terms needs.
--
-- For a face τ : Δ^{d'} → Δ^d, over abstract Γ, A, a, C and any τ:
--
--   ιJg Γ A a e   Rτ Γ ▷ RτD A ▷ IdV (RτD A) (RτS a) → Rτ (Γ ▷ A ▷ IdV A a),
--                 ι▷ twice along any conversion e of the restricted IdV
--                 with the reindexed one, written without where-names;
--   rxSpell₁₂     rx's labels at levels 1 and 2 unfolded to the label of
--                 the type at the image (reflᶠ over abstract data);
--   HC.hc0 … hc2  FaceRestriction.Step69's HC0, HC1, HC2 for any C′ with
--                 eC : C′ ≈ (RτD C) [ιJg e];
--   HC.M1, M2     the image of an edge (triangle) closure under ιJg as
--                 levelwise coercions of the closure (dqI, drI).
--
-- Each hcₖ is eC's label equality at the closure, read by rxSpell, then
-- FaceRestriction.Step74.auxG along the image closure's paths to the given
-- related one (dcoX-same) and coercions of its label and boundary.
--
-- Spelling.  (1) The conversion e is a module parameter: the image's label
-- is a coeᶠ along e's label path, and comparing it forces that path to whnf;
-- for an abstract e this is neutral, for e := rIdV⁻¹ it unfolds
-- FaceRestriction.Step43's level-2 proof (hc1: 21 s and 10 GB as a meta
-- solution; 1.4 s abstract).  (2) Every implicit tower argument of rx, φ,
-- cmS, χc, cvS and of the DCo/DCoX lemmas is written out: left to
-- unification, rx's {Δ Γ} are solved through CMap's unfolding as
-- eta-expanded records (pairs of SigL/Ls.RL fields), and dco→X's through
-- DCo's, and every later comparison with a spelled tower unfolds those
-- records.  (3) rx's label is read through rxSpell, so that φ's map is fstᵉ
-- ιJg, not RxStep.f₀ of ιJg (whose comparison with fstᵉ ιJg forces φ along
-- the composite); the boundary passed to auxG is then the reduct's own term,
-- written out (no where-names inside it), down to D2.ρD₂'s implicit face
-- arity.  (4) Towers are spelled by projections of the K = 3 data or by
-- constructions of projections (the two whnf alike), never through
-- where-names.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step75 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (cmk ; c-co ; c-∘ ; c-eq ; c-inv ; CMap ; cmS ; LvlM ; rx ; φ)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.Conversions.Step09 using (dco-φ ; dco-cvS ; dco-coe)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dco→X ; dcoX-∘ ; dcoX-same)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)
open import Cayley.Comparison.Model.FaceRestriction.Step74 using (sigCo ; auxG ; dcoX→coe ; clPath)

-- rx's labels, unfolded: judgmental over abstract data, so that the K = 3
-- instances read in the spelling of the projections (no RxStep names, no
-- reduct of the type argument), with no comparison at the instance.
rxSpell₁ : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (B : DTw N3 Γ) (σ : Thᵉ N2 (suc d))
           (c : CS N1 (fstᵉ (fstᵉ Δ)) σ) (x : LvlR.CL (sndᵉ (fstᵉ Δ)) σ c)
           (q : DSk N1 (fstᵉ (fstᵉ Δ)) (fstᵉ (fstᵉ (rx N3 {d} {Δ} {Γ} f B))) σ c)
         → sndᵉ (fstᵉ (rx N3 {d} {Δ} {Γ} f B)) σ c x q
           ≡ᶠ sndᵉ (fstᵉ B) σ (cmS N1 {d} {fstᵉ (fstᵉ Δ)} {fstᵉ (fstᵉ Γ)} (fstᵉ (fstᵉ f)) σ c) (LvlM.mL (sndᵉ (fstᵉ f)) σ c x)
                  (φ N1 {d} {fstᵉ (fstᵉ Δ)} {fstᵉ (fstᵉ Γ)} (fstᵉ (fstᵉ f)) (fstᵉ (fstᵉ B)) σ c q)
rxSpell₁ f B σ c x q = reflᶠ

rxSpell₂ : {d : ℕᵉ} {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (B : DTw N3 Γ) (σ : Thᵉ N3 (suc d))
           (c : CS N2 (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ c)
           (q : DSk N2 (fstᵉ Δ) (fstᵉ (rx N3 {d} {Δ} {Γ} f B)) σ c)
         → sndᵉ (rx N3 {d} {Δ} {Γ} f B) σ c x q
           ≡ᶠ sndᵉ B σ (cmS N2 {d} {fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) σ c) (LvlM.mL (sndᵉ f) σ c x)
                  (φ N2 {d} {fstᵉ Δ} {fstᵉ Γ} (fstᵉ f) (fstᵉ B) σ c q)
rxSpell₂ f B σ c x q = reflᶠ

module IJ {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ
  open IX τ

  ιJg : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A)
      → Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
      → CMap N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (Rτ₃ (DppN N3 Γ A a))
  ιJg Γ A a e =
    cm∘ N3 {d'} {Θ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)}
        {Δ = ext N3 (Rτ₃ (ext N3 Γ A)) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} {Γ = Rτ₃ (DppN N3 Γ A a)}
        (ι▷ (ext N3 Γ A) (P N3 Γ A a))
        (cm∘ N3 {d'} {Θ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)}
             {Δ = ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))}
             {Γ = ext N3 (Rτ₃ (ext N3 Γ A)) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))}
             (upm N3 {d'} {Δ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Γ = Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
             (χc N3 {d'} {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} e))

module HC {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A)
  (e : Cv N3 (ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)) (P N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a))
           (rx N3 {d'} {ext N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A)} {Restr.Rτ₃ τ (ext N3 Γ A)}
               (IX.ι▷ τ Γ A) (Restr.RτD₃ τ (ext N3 Γ A) (P N3 Γ A a))))
  (C : DTw N3 (DppN N3 Γ A a))
  (C' : DTw N3 (DppN N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)))
  (eC : Cv N3 (DppN N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)) C'
           (rx N3 {d'} {DppN N3 (Restr.Rτ₃ τ Γ) (Restr.RτD₃ τ Γ A) (RS.RτS₃ τ Γ A a)} {Restr.Rτ₃ τ (DppN N3 Γ A a)}
               (IJ.ιJg τ Γ A a e) (Restr.RτD₃ τ (DppN N3 Γ A a) C))) where
  open Restr τ
  open RS τ
  open IX τ
  open RJ1 τ
  open IJ τ using (ιJg)

  ----------------------------------------------------------------------
  -- Vertices.

  hc0 : HC0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ C'))
  hc0 ρ' γ z' p' z p hz hp =
    sndᵉ (fstᵉ (fstᵉ eC)) ρ' tt ((γ , z') , p') tt
    ∙ᶠ apᶠ (λ w → sndᵉ (fstᵉ (fstᵉ C)) (τ ⊙ᵉ ρ') tt w tt)
           (sigCo (c-eq (sigCo (cmk reflᶠ reflᶠ) (c-inv hz)) (cmk reflᶠ reflᶠ)) (c-∘ (c-co _ p') (c-inv hp)))

  ----------------------------------------------------------------------
  -- Edges.

  -- The image of an edge closure of the restricted based path space.
  module M1 (σ : Thᵉ N2 (suc d')) (s : CS N1 (fstᵉ (fstᵉ (Γ))) (τ ⊙ᵉ σ))
            (q' : DSk N1 (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) σ s)
            (r' : DSk N1 (fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))) (fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))) σ (s , q'))
            where
    X = cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')
    qI = snd (fst X)
    rI = snd X
    u = cvS N1 {d'} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))} (fstᵉ (fstᵉ (e))) σ (s , q') r'
    φq = φ N1 {d'} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))} (fstᵉ (fstᵉ (ι▷ Γ A))) (fstᵉ (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))) σ (s , q') u
    dqI : DCoX N1 {Γ = fstᵉ (fstᵉ (Γ))} {fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (A))} {fstᵉ (fstᵉ (RτD₃ Γ A))} {N1} {τ ⊙ᵉ σ} {σ} {s} {s} qI q'
    dqI = dcoX-ρD₁ (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A))) σ s q'
    drI : DCoX N1 {Γ = fstᵉ (fstᵉ (ext N3 Γ A))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (P N3 Γ A a))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {N1} {τ ⊙ᵉ σ} {σ} {s , qI} {s , q'} rI r'
    drI = dcoX-∘ N1 {d} {d'} {d'} {fstᵉ (fstᵉ (ext N3 Γ A))} {fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (P N3 Γ A a))} {fstᵉ (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {N1}
                 {τ ⊙ᵉ σ} {σ} {σ} {s , qI} {s , qI} {s , q'} {rI} {φq} {r'}
                 (dcoX-ρD₁ (fstᵉ (fstᵉ (ext N3 Γ A))) (fstᵉ (fstᵉ (P N3 Γ A a))) σ (s , qI) φq)
                 (dcoX-∘ N1 {d'} {d'} {d'} {fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} {fstᵉ (fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {N1}
                         {σ} {σ} {σ} {s , qI} {s , q'} {s , q'} {φq} {u} {r'}
                         (dco→X N1 {d'} {fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} {rx N1 {d'} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))} (fstᵉ (fstᵉ (ι▷ Γ A))) (fstᵉ (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))} {N1} {σ}
                                {s , qI} {s , q'} {φq} {u}
                                (dco-φ N1 {d'} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (Rτ₃ (ext N3 Γ A)))} (fstᵉ (fstᵉ (ι▷ Γ A))) (fstᵉ (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))) σ (s , q') u))
                         (dco→X N1 {d'} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {N1} {σ} {s , q'} {s , q'} {u} {r'}
                                (dco-cvS N1 {d'} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))} (fstᵉ (fstᵉ (e))) σ (s , q') r')))

  hc1 : HC1 (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ C')
  hc1 σ s q r k γ y p q' r' k' y' p' dq dr dk hy hp =
    (sndᵉ (fstᵉ eC) σ ((s , q') , r') ((γ , y') , p') k'
     ∙ᶠ rxSpell₁ {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) σ ((s , q') , r') ((γ , y') , p')
                  (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'))
    ∙ᶠ auxG zero {d} {fstᵉ Γ} {fstᵉ A} {fstᵉ (P N3 Γ A a)} (fstᵉ C) {τ ⊙ᵉ σ} {s} {I.qI} {I.rI} {γ} {y'} {_}
            {D1.ρD₁ (fstᵉ (fstᵉ (DppN N3 Γ A a))) (fstᵉ (fstᵉ (C))) {suc zero} σ (cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')) (φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'))}
            q eq r er y p k hy (c-∘ hp (c-inv (c-co _ p'))) hK
    where
      module I = M1 σ s q' r'
      eq = dcoX-same N1 {d} {d'} {fstᵉ (fstᵉ (Γ))} {fstᵉ (fstᵉ (Rτ₃ Γ))} {fstᵉ (fstᵉ (A))} {fstᵉ (fstᵉ (RτD₃ Γ A))} {N1} {τ ⊙ᵉ σ} {σ} {s} {s} I.qI q q' I.dqI dq
      hrc = dcoX-∘ N1 {d} {d} {d'} {ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))} {ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (P N3 Γ A a))} {fstᵉ (fstᵉ (P N3 Γ A a))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {N1}
                   {τ ⊙ᵉ σ} {τ ⊙ᵉ σ} {σ} {s , q} {s , I.qI} {s , q'} {coeᶠ (apᶠ (DSk (suc zero) (ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))) (fstᵉ (fstᵉ (P N3 Γ A a))) (τ ⊙ᵉ σ)) (apᶠ (λ z → _,_ {B = DSk (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A))) (τ ⊙ᵉ σ)} s z) eq)) I.rI} {I.rI} {r'}
                   (dco→X N1 {d} {ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))} {ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))} {fstᵉ (fstᵉ (P N3 Γ A a))} {fstᵉ (fstᵉ (P N3 Γ A a))} {N1} {τ ⊙ᵉ σ} {s , q} {s , I.qI} {coeᶠ (apᶠ (DSk (suc zero) (ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))) (fstᵉ (fstᵉ (P N3 Γ A a))) (τ ⊙ᵉ σ)) (apᶠ (λ z → _,_ {B = DSk (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A))) (τ ⊙ᵉ σ)} s z) eq)) I.rI} {I.rI}
                          (dco-coe N1 {d} {ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))} {fstᵉ (fstᵉ (P N3 Γ A a))} {N1} {τ ⊙ᵉ σ} {s , I.qI} {s , q} (apᶠ (λ z → _,_ {B = DSk (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A))) (τ ⊙ᵉ σ)} s z) eq) I.rI))
                   I.drI
      er = dcoX-same N1 {d} {d'} {ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))} {fstᵉ (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)))} {fstᵉ (fstᵉ (P N3 Γ A a))} {fstᵉ (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {N1} {τ ⊙ᵉ σ} {σ} {s , q} {s , q'}
                     (coeᶠ (apᶠ (DSk (suc zero) (ext (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A)))) (fstᵉ (fstᵉ (P N3 Γ A a))) (τ ⊙ᵉ σ)) (apᶠ (λ z → _,_ {B = DSk (suc zero) (fstᵉ (fstᵉ (Γ))) (fstᵉ (fstᵉ (A))) (τ ⊙ᵉ σ)} s z) eq)) I.rI) r r' hrc dr
      hK2 = dco→X N1 {d'} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))} {rx N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C)))} {N1} {σ}
                  {cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')} {((s , q') , r')} {φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k')} {cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'}
                  (dco-φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'))
      hK3 = dco→X N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {rx N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C)))} {fstᵉ (fstᵉ (C'))} {N1} {σ} {((s , q') , r')} {((s , q') , r')} {cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'} {k'}
                  (dco-cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k')
      hK4 = dcoX-∘ N1 {d'} {d'} {d'} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))} {rx N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C)))} {fstᵉ (fstᵉ (C'))} {N1}
                   {σ} {σ} {σ} {cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')} {((s , q') , r')} {((s , q') , r')} {φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k')} {cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'} {k'} hK2 hK3
      dKI = dcoX-∘ N1 {d} {d'} {d'} {fstᵉ (fstᵉ (DppN N3 Γ A a))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C))} {fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))} {fstᵉ (fstᵉ (C'))} {N1}
                   {τ ⊙ᵉ σ} {σ} {σ} {cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')} {cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')} {((s , q') , r')} {D1.ρD₁ (fstᵉ (fstᵉ (DppN N3 Γ A a))) (fstᵉ (fstᵉ (C))) {suc zero} σ (cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')) (φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'))} {φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k')} {k'}
                   (dcoX-ρD₁ (fstᵉ (fstᵉ (DppN N3 Γ A a))) (fstᵉ (fstᵉ (C))) {suc zero} σ (cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')) (φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'))) hK4
      hK = dcoX→coe N1 {d} {d'} {fstᵉ (fstᵉ (DppN N3 Γ A a))} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C))} {fstᵉ (fstᵉ (C'))} {N1} {τ ⊙ᵉ σ} {σ}
                    {(s , I.qI) , I.rI} {(s , q) , r} {((s , q') , r')}
                    (clPath zero {d} {fstᵉ (fstᵉ (Γ))} {fstᵉ (fstᵉ (A))} (fstᵉ (fstᵉ (P N3 Γ A a))) {N1} {τ ⊙ᵉ σ} {s} {I.qI} {q} eq {I.rI} {r} er)
                    {D1.ρD₁ (fstᵉ (fstᵉ (DppN N3 Γ A a))) (fstᵉ (fstᵉ (C))) {suc zero} σ (cmS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) σ ((s , q') , r')) (φ N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (Rτ₃ (DppN N3 Γ A a)))} (fstᵉ (fstᵉ (ιJg Γ A a e))) (fstᵉ (fstᵉ (RτD₃ (DppN N3 Γ A a) C))) σ ((s , q') , r') (cvS N1 {d'} {fstᵉ (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))} {fstᵉ (fstᵉ (C'))} {fstᵉ (fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))} (fstᵉ (fstᵉ (eC))) σ ((s , q') , r') k'))} {k} {k'} dKI dk

  ----------------------------------------------------------------------
  -- Triangles.

  -- The image of a triangle closure of the restricted based path space.
  module M2 (σ : Thᵉ N3 (suc d')) (s : CS N2 (fstᵉ (Γ)) (τ ⊙ᵉ σ))
            (q' : DSk N2 (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) σ s)
            (r' : DSk N2 (fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))) (fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) σ (s , q'))
            where
    X = cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')
    qI = snd (fst X)
    rI = snd X
    u = cvS N2 {d'} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} (fstᵉ (e)) σ (s , q') r'
    φq = φ N2 {d'} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (Rτ₃ (ext N3 Γ A))} (fstᵉ (ι▷ Γ A)) (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) σ (s , q') u
    dqI : DCoX N2 {Γ = fstᵉ (Γ)} {fstᵉ (Rτ₃ Γ)} {fstᵉ (A)} {fstᵉ (RτD₃ Γ A)} {N2} {τ ⊙ᵉ σ} {σ} {s} {s} qI q'
    dqI = dcoX-ρD₂ (fstᵉ (Γ)) (fstᵉ (A)) σ s q'
    drI : DCoX N2 {Γ = fstᵉ (ext N3 Γ A)} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (P N3 Γ A a)} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {N2} {τ ⊙ᵉ σ} {σ} {s , qI} {s , q'} rI r'
    drI = dcoX-∘ N2 {d} {d'} {d'} {fstᵉ (ext N3 Γ A)} {fstᵉ (Rτ₃ (ext N3 Γ A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (P N3 Γ A a)} {fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {N2}
                 {τ ⊙ᵉ σ} {σ} {σ} {s , qI} {s , qI} {s , q'} {rI} {φq} {r'}
                 (dcoX-ρD₂ (fstᵉ (ext N3 Γ A)) (fstᵉ (P N3 Γ A a)) σ (s , qI) φq)
                 (dcoX-∘ N2 {d'} {d'} {d'} {fstᵉ (Rτ₃ (ext N3 Γ A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} {fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {N2}
                         {σ} {σ} {σ} {s , qI} {s , q'} {s , q'} {φq} {u} {r'}
                         (dco→X N2 {d'} {fstᵉ (Rτ₃ (ext N3 Γ A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} {rx N2 {d'} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (Rτ₃ (ext N3 Γ A))} (fstᵉ (ι▷ Γ A)) (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} {N2} {σ}
                                {s , qI} {s , q'} {φq} {u}
                                (dco-φ N2 {d'} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (Rτ₃ (ext N3 Γ A))} (fstᵉ (ι▷ Γ A)) (fstᵉ (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) σ (s , q') u))
                         (dco→X N2 {d'} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {N2} {σ} {s , q'} {s , q'} {u} {r'}
                                (dco-cvS N2 {d'} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))} (fstᵉ (e)) σ (s , q') r')))

  hc2 : HC2 Γ A a C C'
  hc2 σ s q r k γ y p q' r' k' y' p' dq dr dk hy hp =
    (sndᵉ eC σ ((s , q') , r') ((γ , y') , p') k'
     ∙ᶠ rxSpell₂ {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) σ ((s , q') , r') ((γ , y') , p')
                  (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'))
    ∙ᶠ auxG N1 {d} {Γ} {A} {P N3 Γ A a} (C) {τ ⊙ᵉ σ} {s} {I.qI} {I.rI} {γ} {y'} {_}
            {D2.ρD₂ (fstᵉ (DppN N3 Γ A a)) (fstᵉ (C)) {suc (suc zero)} σ (cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')) (φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'))}
            q eq r er y p k hy (c-∘ hp (c-inv (c-co _ p'))) hK
    where
      module I = M2 σ s q' r'
      eq = dcoX-same N2 {d} {d'} {fstᵉ (Γ)} {fstᵉ (Rτ₃ Γ)} {fstᵉ (A)} {fstᵉ (RτD₃ Γ A)} {N2} {τ ⊙ᵉ σ} {σ} {s} {s} I.qI q q' I.dqI dq
      hrc = dcoX-∘ N2 {d} {d} {d'} {ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))} {ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (P N3 Γ A a)} {fstᵉ (P N3 Γ A a)} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {N2}
                   {τ ⊙ᵉ σ} {τ ⊙ᵉ σ} {σ} {s , q} {s , I.qI} {s , q'} {coeᶠ (apᶠ (DSk (suc N1) (ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))) (fstᵉ (P N3 Γ A a)) (τ ⊙ᵉ σ)) (apᶠ (λ z → _,_ {B = DSk (suc N1) (fstᵉ (Γ)) (fstᵉ (A)) (τ ⊙ᵉ σ)} s z) eq)) I.rI} {I.rI} {r'}
                   (dco→X N2 {d} {ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))} {ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))} {fstᵉ (P N3 Γ A a)} {fstᵉ (P N3 Γ A a)} {N2} {τ ⊙ᵉ σ} {s , q} {s , I.qI} {coeᶠ (apᶠ (DSk (suc N1) (ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))) (fstᵉ (P N3 Γ A a)) (τ ⊙ᵉ σ)) (apᶠ (λ z → _,_ {B = DSk (suc N1) (fstᵉ (Γ)) (fstᵉ (A)) (τ ⊙ᵉ σ)} s z) eq)) I.rI} {I.rI}
                          (dco-coe N2 {d} {ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))} {fstᵉ (P N3 Γ A a)} {N2} {τ ⊙ᵉ σ} {s , I.qI} {s , q} (apᶠ (λ z → _,_ {B = DSk (suc N1) (fstᵉ (Γ)) (fstᵉ (A)) (τ ⊙ᵉ σ)} s z) eq) I.rI))
                   I.drI
      er = dcoX-same N2 {d} {d'} {ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))} {fstᵉ (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))} {fstᵉ (P N3 Γ A a)} {fstᵉ (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {N2} {τ ⊙ᵉ σ} {σ} {s , q} {s , q'}
                     (coeᶠ (apᶠ (DSk (suc N1) (ext (suc N1) (fstᵉ (Γ)) (fstᵉ (A))) (fstᵉ (P N3 Γ A a)) (τ ⊙ᵉ σ)) (apᶠ (λ z → _,_ {B = DSk (suc N1) (fstᵉ (Γ)) (fstᵉ (A)) (τ ⊙ᵉ σ)} s z) eq)) I.rI) r r' hrc dr
      hK2 = dco→X N2 {d'} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (RτD₃ (DppN N3 Γ A a) C)} {rx N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C))} {N2} {σ}
                  {cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')} {((s , q') , r')} {φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k')} {cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'}
                  (dco-φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'))
      hK3 = dco→X N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {rx N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C))} {fstᵉ (C')} {N2} {σ} {((s , q') , r')} {((s , q') , r')} {cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'} {k'}
                  (dco-cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k')
      hK4 = dcoX-∘ N2 {d'} {d'} {d'} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (RτD₃ (DppN N3 Γ A a) C)} {rx N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C))} {fstᵉ (C')} {N2}
                   {σ} {σ} {σ} {cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')} {((s , q') , r')} {((s , q') , r')} {φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k')} {cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'} {k'} hK2 hK3
      dKI = dcoX-∘ N2 {d} {d'} {d'} {fstᵉ (DppN N3 Γ A a)} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C)} {fstᵉ (RτD₃ (DppN N3 Γ A a) C)} {fstᵉ (C')} {N2}
                   {τ ⊙ᵉ σ} {σ} {σ} {cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')} {cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')} {((s , q') , r')} {D2.ρD₂ (fstᵉ (DppN N3 Γ A a)) (fstᵉ (C)) {suc (suc zero)} σ (cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')) (φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'))} {φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k')} {k'}
                   (dcoX-ρD₂ (fstᵉ (DppN N3 Γ A a)) (fstᵉ (C)) {suc (suc zero)} σ (cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')) (φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'))) hK4
      hK = dcoX→coe N2 {d} {d'} {fstᵉ (DppN N3 Γ A a)} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C)} {fstᵉ (C')} {N2} {τ ⊙ᵉ σ} {σ}
                    {(s , I.qI) , I.rI} {(s , q) , r} {((s , q') , r')}
                    (clPath N1 {d} {fstᵉ (Γ)} {fstᵉ (A)} (fstᵉ (P N3 Γ A a)) {N2} {τ ⊙ᵉ σ} {s} {I.qI} {q} eq {I.rI} {r} er)
                    {D2.ρD₂ (fstᵉ (DppN N3 Γ A a)) (fstᵉ (C)) {suc (suc zero)} σ (cmS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) σ ((s , q') , r')) (φ N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (Rτ₃ (DppN N3 Γ A a))} (fstᵉ (ιJg Γ A a e)) (fstᵉ (RτD₃ (DppN N3 Γ A a) C)) σ ((s , q') , r') (cvS N2 {d'} {fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {fstᵉ (C')} {fstᵉ (rx N3 {d'} {DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (fstᵉ (eC)) σ ((s , q') , r') k'))} {k} {k'} dKI dk
