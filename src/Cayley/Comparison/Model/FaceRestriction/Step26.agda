{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with reading an object as a term of the
-- type of objects.
--
-- Model.ObjectPairing's tA O f a, the term of (O [!]) [f] read off a map
-- a : Δ → ε ▷ O, has at (σ , s , x) the O-label of a's label (oL),
-- coerced.  Restricted along a face τ, its label at σ is a's O-label
-- at τ ⊙ σ; on the face, tA O′ (Rτm f) a′ has a′'s O′-label at σ.  So
-- whenever a′'s O′-labels are coercions of a's at τ ⊙ σ (ARel), the two
-- terms are related after any conversions into a common type:
--
--   TLab, teq-c    a term relation from label coercions alone, at a
--                  variable level (Teq's boundary paths are never looked
--                  at: c-same against c-co);
--   ARel₁₋₃        a′'s O′-labels at σ are coercions of a's at τ ⊙ σ,
--                  at each level, spelled as projections of K = 3 maps;
--   rtA₁₋₃, rtA    coeT e₁ (tA O′ (Rτm f) a′) ≈t coe e₂ (RτS (tA O f a)),
--                  for any e₁, e₂ into one type: one chain per level
--                  (coeTc, RτS-lab, tAc, ARel), each level's statement
--                  the projection of the K = 3 one; rtAu, the same at any
--                  name u of the right-hand term (u ≡ᵉ … by reflᵉ);
--   AC             at a face object tower O′ with eO : O′ ≈ (RτD O)[ιε]
--                  (FaceRestriction.Step31's spelling; bridge relates
--                  FaceRestriction.Step25's IO.O′ to it by cv-refl): eX :
--                  IO.O′ ≈ O′ (abstract), the comparisons ιO := ι𝕆 ∘ χc eX⁻¹
--                  and ιO⁻¹ := χc eX ∘ ι𝕆⁻¹ for the object context,
--                  ιO-lab₁₋₃ (ιO's O-label is a coercion of the O′-label: ι▷
--                  and ιε ↑ are the identity on it, χc coerces), and
--                  ARelh₁₋₃: ARel for any a′ with h : ιO ∘ a′ ≈s Rτm a
--                  (c-app along h's skeleton path, then h's label path mLp).
--
-- Checking notes.  Each level of rtA is stated as the projection of the
-- K = 3 statement: with the K = 2 lemma as its first component, the
-- level-3 step compared the two spellings of the lower types (rx N2 of
-- fstᵉ (Rτm₃ f) against Rτm₂ (fstᵉ f), RτD₂ against fstᵉ of RτD₃) by
-- normalising φ N1 and ρD₁ inside them: 39 s; projected, 0.4 s.  a′ is
-- kept abstract in ARel, and eX opaque: read off ι𝕆⁻¹'s label on the
-- nose, the coercions along dcι (cvBack) and along eX's composite force
-- whnf of their label paths, and c-co chains at levels 2–3 did not
-- finish in 180 s.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step26 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; εpt ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx ; !m)
open import Cayley.Comparison.Model.MapComposition using (c-app ; cm∘)
open import Cayley.Comparison.Model.ObjectPairing using (oB ; oL ; tA)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-refl ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; Seq ; seq-S ; LvlEq)
open import Cayley.Comparison.Model.Conversions.Step04 using (tAc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step25 using (module IO)

------------------------------------------------------------------------
-- Generic: a term relation from label coercions.

TLab : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} → DSec k Γ A → DSec k Γ A → SSet₁
TLab zero    t t' = ⊤ᵉ₁
TLab (suc k) {d} {Γ} {A} t t' =
  Σᵉ (TLab k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ t) (fstᵉ t'))
     (λ _ → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
          → CoeOf (sndᵉ t' σ s x) (sndᵉ t σ s x))

teq-c : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} {t t' : DSec k Γ A}
      → TLab k {Γ = Γ} {A} t t' → Teq k {Γ = Γ} {A} t t'
teq-c zero    h = record {}
teq-c (suc k) h = teq-c k (fstᵉ h) ,ᵉ (λ σ s x → c-same (c-co _ _) (sndᵉ h σ s x))

module RA {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ using (RτS₃)
  open RT τ using (RτS₂-lab ; RτS₃-lab)

  ----------------------------------------------------------------------
  -- a′'s O-labels at σ are coercions of a's at τ ⊙ σ, at each level of
  -- K = 3 maps (spelled through fstᵉ, as the projections of TLab N3).

  module _ {Δ : CTw N3 d} (O : DTw N3 (ε N3 {d})) (a : CMap N3 Δ (ext N3 (ε N3) O))
           (O' : DTw N3 (ε N3 {d'})) (a' : CMap N3 (Rτ₃ Δ) (ext N3 (ε N3) O')) where

    ARel₁ : SSet₁
    ARel₁ =
      (σ : Thᵉ N1 (suc d')) (s : CS zero (fstᵉ (fstᵉ (fstᵉ (Rτ₃ Δ)))) σ) (x : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (Rτ₃ Δ)))) σ s)
      → CoeOf (oL zero (fstᵉ (fstᵉ O')) σ (cmS zero (fstᵉ (fstᵉ (fstᵉ a'))) σ s) (LvlM.mL (sndᵉ (fstᵉ (fstᵉ a'))) σ s x))
              (oL zero (fstᵉ (fstᵉ O)) (τ ⊙ᵉ σ) (cmS zero (fstᵉ (fstᵉ (fstᵉ a))) (τ ⊙ᵉ σ) s)
                  (LvlM.mL (sndᵉ (fstᵉ (fstᵉ a))) (τ ⊙ᵉ σ) s x))

    ARel₂ : SSet₁
    ARel₂ =
      (σ : Thᵉ N2 (suc d')) (s : CS N1 (fstᵉ (fstᵉ (Rτ₃ Δ))) σ) (x : LvlR.CL (sndᵉ (fstᵉ (Rτ₃ Δ))) σ s)
      → CoeOf (oL N1 (fstᵉ O') σ (cmS N1 (fstᵉ (fstᵉ a')) σ s) (LvlM.mL (sndᵉ (fstᵉ a')) σ s x))
              (oL N1 (fstᵉ O) (τ ⊙ᵉ σ) (cmS N1 (fstᵉ (fstᵉ a)) (τ ⊙ᵉ σ) s) (LvlM.mL (sndᵉ (fstᵉ a)) (τ ⊙ᵉ σ) s x))

    ARel₃ : SSet₁
    ARel₃ =
      (σ : Thᵉ N3 (suc d')) (s : CS N2 (fstᵉ (Rτ₃ Δ)) σ) (x : LvlR.CL (sndᵉ (Rτ₃ Δ)) σ s)
      → CoeOf (oL N2 O' σ (cmS N2 (fstᵉ a') σ s) (LvlM.mL (sndᵉ a') σ s x))
              (oL N2 O (τ ⊙ᵉ σ) (cmS N2 (fstᵉ a) (τ ⊙ᵉ σ) s) (LvlM.mL (sndᵉ a) (τ ⊙ᵉ σ) s x))

  ----------------------------------------------------------------------
  -- The two terms' labels, level by level, each level's statement
  -- spelled as the projection of the K = 3 one (so that no level is
  -- compared with a differently spelled lower lemma).

  module _ {Δ Γ : CTw N3 d} (O : DTw N3 (ε N3 {d})) (f : CMap N3 Δ Γ) (a : CMap N3 Δ (ext N3 (ε N3) O))
           (O' : DTw N3 (ε N3 {d'})) (a' : CMap N3 (Rτ₃ Δ) (ext N3 (ε N3) O')) {Bm : DTw N3 (Rτ₃ Δ)}
           (e₁ : Cv N3 (Rτ₃ Δ) (rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')) Bm)
           (e₂ : Cv N3 (Rτ₃ Δ) (RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))) Bm) where

    rtA₁ : ARel₁ O a O' a'
         → TLab N1 {Γ = fstᵉ (fstᵉ (Rτ₃ Δ))} {fstᵉ (fstᵉ Bm)}
                (fstᵉ (fstᵉ (coeT N3 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')} {Bm} e₁ (tA N3 O' (Rτm₃ f) a'))))
                (fstᵉ (fstᵉ (coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm} e₂
                                  (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a)))))
    rtA₁ ar = ttᵉ ,ᵉ
      (λ σ s x →
        c-∘ (coeTc zero {Γ = fstᵉ (fstᵉ (Rτ₃ Δ))} {fstᵉ (fstᵉ (RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))))} {fstᵉ (fstᵉ Bm)}
                   (fstᵉ (fstᵉ e₂)) (fstᵉ (fstᵉ (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a)))) σ s x)
        (c-∘ (tAc zero (fstᵉ (fstᵉ O)) (fstᵉ (fstᵉ f)) (fstᵉ (fstᵉ a)) (τ ⊙ᵉ σ) s x)
        (c-∘ (c-inv (ar σ s x))
        (c-∘ (c-inv (tAc zero (fstᵉ (fstᵉ O')) (fstᵉ (fstᵉ (Rτm₃ f))) (fstᵉ (fstᵉ a')) σ s x))
             (c-inv (coeTc zero {Γ = fstᵉ (fstᵉ (Rτ₃ Δ))} {fstᵉ (fstᵉ (rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')))}
                           {fstᵉ (fstᵉ Bm)} (fstᵉ (fstᵉ e₁)) (fstᵉ (fstᵉ (tA N3 O' (Rτm₃ f) a'))) σ s x))))))

    rtA₂ : ARel₁ O a O' a' → ARel₂ O a O' a'
         → TLab N2 {Γ = fstᵉ (Rτ₃ Δ)} {fstᵉ Bm}
                (fstᵉ (coeT N3 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')} {Bm} e₁ (tA N3 O' (Rτm₃ f) a')))
                (fstᵉ (coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm} e₂
                            (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a))))
    rtA₂ ar₁ ar₂ = rtA₁ ar₁ ,ᵉ
      (λ σ s x →
        c-∘ (coeTc N1 {Γ = fstᵉ (Rτ₃ Δ)} {fstᵉ (RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)))} {fstᵉ Bm}
                   (fstᵉ e₂) (fstᵉ (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a))) σ s x)
        (c-∘ (RτS₂-lab (fstᵉ Δ) (fstᵉ (rx N3 f (rx N3 (!m N3 Γ) O))) (fstᵉ (tA N3 O f a)) σ s x)
        (c-∘ (tAc N1 (fstᵉ O) (fstᵉ f) (fstᵉ a) (τ ⊙ᵉ σ) s x)
        (c-∘ (c-inv (ar₂ σ s x))
        (c-∘ (c-inv (tAc N1 (fstᵉ O') (fstᵉ (Rτm₃ f)) (fstᵉ a') σ s x))
             (c-inv (coeTc N1 {Γ = fstᵉ (Rτ₃ Δ)} {fstᵉ (rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O'))} {fstᵉ Bm}
                           (fstᵉ e₁) (fstᵉ (tA N3 O' (Rτm₃ f) a')) σ s x)))))))

    rtA₃ : ARel₁ O a O' a' → ARel₂ O a O' a' → ARel₃ O a O' a'
         → TLab N3 {Γ = Rτ₃ Δ} {Bm}
                (coeT N3 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')} {Bm} e₁ (tA N3 O' (Rτm₃ f) a'))
                (coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm} e₂
                      (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a)))
    rtA₃ ar₁ ar₂ ar₃ = rtA₂ ar₁ ar₂ ,ᵉ
      (λ σ s x →
        c-∘ (coeTc N2 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm}
                   e₂ (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a)) σ s x)
        (c-∘ (RτS₃-lab Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a) σ s x)
        (c-∘ (tAc N2 O f a (τ ⊙ᵉ σ) s x)
        (c-∘ (c-inv (ar₃ σ s x))
        (c-∘ (c-inv (tAc N2 O' (Rτm₃ f) a' σ s x))
             (c-inv (coeTc N2 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')} {Bm}
                           e₁ (tA N3 O' (Rτm₃ f) a') σ s x)))))))

    -- The term relation.
    rtA : ARel₁ O a O' a' → ARel₂ O a O' a' → ARel₃ O a O' a'
        → Teq N3 {Γ = Rτ₃ Δ} {Bm}
              (coeT N3 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')} {Bm} e₁ (tA N3 O' (Rτm₃ f) a'))
              (coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm} e₂
                    (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a)))
    rtA ar₁ ar₂ ar₃ = teq-c N3 {Γ = Rτ₃ Δ} {Bm} (rtA₃ ar₁ ar₂ ar₃)

    -- The same at any name u of the right-hand term: a use states the
    -- relation with its own name for the term, which must not be compared
    -- with a second spelling inside Teq (whose teq-dsk paths would be
    -- normalised); the equation reflᵉ is checked at the term itself.
    rtAu : (u : DSec N3 (Rτ₃ Δ) Bm)
         → u ≡ᵉ coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm} e₂
                     (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a))
         → ARel₁ O a O' a' → ARel₂ O a O' a' → ARel₃ O a O' a'
         → Teq N3 {Γ = Rτ₃ Δ} {Bm}
               (coeT N3 {Γ = Rτ₃ Δ} {rx N3 (Rτm₃ f) (rx N3 (!m N3 (Rτ₃ Γ)) O')} {Bm} e₁ (tA N3 O' (Rτm₃ f) a')) u
    rtAu .(coeT N3 {Γ = Rτ₃ Δ} {RτD₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O))} {Bm} e₂
                (RτS₃ Δ (rx N3 f (rx N3 (!m N3 Γ) O)) (tA N3 O f a))) reflᵉ ar₁ ar₂ ar₃ = rtA ar₁ ar₂ ar₃

------------------------------------------------------------------------
-- ARel from a relation h : ιO ∘ a′ ≈s Rτm a, where ιO := ι𝕆 ∘ χc eX⁻¹ is
-- the comparison for the object context at a face object tower O′ with
-- eO : O′ ≈ (RτD O)[ιε] (FaceRestriction.Step31's spelling; bridge relates
-- FaceRestriction.Step25's IO.O′ to it, by cv-refl).  At each level: a′'s O′-label
-- is a coercion of ιO's O-label at a′'s label (ιO-lab: ι▷ and the lift
-- ιε ↑ are the identity on it, χc coerces), which is a's at τ ⊙ σ moved
-- along h's skeleton path (c-app, then h's label path mLp).  a′ stays
-- abstract, so no label of ι𝕆⁻¹ is ever unfolded.

module AC {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O : DTw N3 (ε N3 {d})) (O' : DTw N3 (ε N3 {d'}))
          (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O))) where
  open Restr τ
  open RP τ using (ιε₃)
  open RA τ using (ARel₁ ; ARel₂ ; ARel₃)

  bridge : Cv N3 (ε N3 {d'}) (rx N3 ιε₃ (RτD₃ (ε N3) O)) (IO.O' τ O)
  bridge = cv-refl N3 (ε N3 {d'}) (rx N3 ιε₃ (RτD₃ (ε N3) O))

  -- Opaque: a coercion along eX is then stuck at once, and whnf never
  -- evaluates the composite's label paths (cv-sym, cv-trans, cvS-sym).
  abstract
    eX : Cv N3 (ε N3 {d'}) (IO.O' τ O) O'
    eX = cv-sym N3 {Γ = ε N3 {d'}} {O'} {IO.O' τ O}
                (cv-trans N3 {Γ = ε N3 {d'}} {O'} {rx N3 ιε₃ (RτD₃ (ε N3) O)} {IO.O' τ O} eO bridge)

  ιO : CMap N3 (ext N3 (ε N3 {d'}) O') (Rτ₃ (ext N3 (ε N3 {d}) O))
  ιO = cm∘ N3 {Θ = ext N3 (ε N3) O'} {Δ = ext N3 (ε N3) (IO.O' τ O)} {Γ = Rτ₃ (ext N3 (ε N3) O)}
           (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX))

  ιO⁻¹ : CMap N3 (Rτ₃ (ext N3 (ε N3 {d}) O)) (ext N3 (ε N3 {d'}) O')
  ιO⁻¹ = cm∘ N3 {Θ = Rτ₃ (ext N3 (ε N3) O)} {Δ = ext N3 (ε N3) (IO.O' τ O)} {Γ = ext N3 (ε N3) O'}
             (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)

  -- ιO's O-label is a coercion of the O′-label, at every level.
  ιO-lab₁ : (σ : Thᵉ N1 (suc d')) (c : CS zero (fstᵉ (fstᵉ (fstᵉ (ext N3 (ε N3 {d'}) O')))) σ)
            (y : LvlR.CL (sndᵉ (fstᵉ (fstᵉ (ext N3 (ε N3 {d'}) O')))) σ c)
          → CoeOf (oL zero (fstᵉ (fstᵉ O)) (τ ⊙ᵉ σ) (cmS zero (fstᵉ (fstᵉ (fstᵉ ιO))) σ c) (LvlM.mL (sndᵉ (fstᵉ (fstᵉ ιO))) σ c y))
                  (oL zero (fstᵉ (fstᵉ O')) σ c y)
  ιO-lab₁ σ c y = c-co _ _

  ιO-lab₂ : (σ : Thᵉ N2 (suc d')) (c : CS N1 (fstᵉ (fstᵉ (ext N3 (ε N3 {d'}) O'))) σ)
            (y : LvlR.CL (sndᵉ (fstᵉ (ext N3 (ε N3 {d'}) O'))) σ c)
          → CoeOf (oL N1 (fstᵉ O) (τ ⊙ᵉ σ) (cmS N1 (fstᵉ (fstᵉ ιO)) σ c) (LvlM.mL (sndᵉ (fstᵉ ιO)) σ c y))
                  (oL N1 (fstᵉ O') σ c y)
  ιO-lab₂ σ c y = c-co _ _

  ιO-lab₃ : (σ : Thᵉ N3 (suc d')) (c : CS N2 (fstᵉ (ext N3 (ε N3 {d'}) O')) σ)
            (y : LvlR.CL (sndᵉ (ext N3 (ε N3 {d'}) O')) σ c)
          → CoeOf (oL N2 O (τ ⊙ᵉ σ) (cmS N2 (fstᵉ ιO) σ c) (LvlM.mL (sndᵉ ιO) σ c y)) (oL N2 O' σ c y)
  ιO-lab₃ σ c y = c-co _ _

  -- ARel from h : ιO ∘ a′ ≈s Rτm a, level by level.
  module _ {Δ : CTw N3 d} (a : CMap N3 Δ (ext N3 (ε N3) O)) (a' : CMap N3 (Rτ₃ Δ) (ext N3 (ε N3 {d'}) O'))
           (h : Seq N3 (cm∘ N3 ιO a') (Rτm₃ a)) where

    ARelh₁ : ARel₁ O a O' a'
    ARelh₁ σ s x = c-inv
      (c-∘ (c-eq (apᶠ (oL zero (fstᵉ (fstᵉ O)) (τ ⊙ᵉ σ) (cmS zero (fstᵉ (fstᵉ (fstᵉ (Rτm₃ a)))) σ s))
                      (symᶠ (LvlEq.mLp (sndᵉ (fstᵉ (fstᵉ h))) σ s x)))
                 (c-app {S = λ i → CS zero (fstᵉ (fstᵉ (fstᵉ (Rτ₃ (ext N3 (ε N3) O))))) i}
                        (λ i c → LvlR.CL (sndᵉ (fstᵉ (fstᵉ (Rτ₃ (ext N3 (ε N3) O))))) i c)
                        (λ i c → sndᵉ (fstᵉ (fstᵉ O)) (τ ⊙ᵉ i) (εpt zero (τ ⊙ᵉ i)) tt (oB zero (fstᵉ (fstᵉ (fstᵉ O))) (τ ⊙ᵉ i) c))
                        (oL zero (fstᵉ (fstᵉ O)) (τ ⊙ᵉ σ)) (seq-S zero (fstᵉ (fstᵉ (fstᵉ h))) σ s)
                        (LvlM.mL (sndᵉ (fstᵉ (fstᵉ (cm∘ N3 ιO a')))) σ s x)))
           (ιO-lab₁ σ (cmS zero (fstᵉ (fstᵉ (fstᵉ a'))) σ s) (LvlM.mL (sndᵉ (fstᵉ (fstᵉ a'))) σ s x)))

    ARelh₂ : ARel₂ O a O' a'
    ARelh₂ σ s x = c-inv
      (c-∘ (c-eq (apᶠ (oL N1 (fstᵉ O) (τ ⊙ᵉ σ) (cmS N1 (fstᵉ (fstᵉ (Rτm₃ a))) σ s))
                      (symᶠ (LvlEq.mLp (sndᵉ (fstᵉ h)) σ s x)))
                 (c-app {S = λ i → CS N1 (fstᵉ (fstᵉ (Rτ₃ (ext N3 (ε N3) O)))) i}
                        (λ i c → LvlR.CL (sndᵉ (fstᵉ (Rτ₃ (ext N3 (ε N3) O)))) i c)
                        (λ i c → sndᵉ (fstᵉ O) (τ ⊙ᵉ i) (εpt N1 (τ ⊙ᵉ i)) tt (oB N1 (fstᵉ (fstᵉ O)) (τ ⊙ᵉ i) c))
                        (oL N1 (fstᵉ O) (τ ⊙ᵉ σ)) (seq-S N1 (fstᵉ (fstᵉ h)) σ s)
                        (LvlM.mL (sndᵉ (fstᵉ (cm∘ N3 ιO a'))) σ s x)))
           (ιO-lab₂ σ (cmS N1 (fstᵉ (fstᵉ a')) σ s) (LvlM.mL (sndᵉ (fstᵉ a')) σ s x)))

    ARelh₃ : ARel₃ O a O' a'
    ARelh₃ σ s x = c-inv
      (c-∘ (c-eq (apᶠ (oL N2 O (τ ⊙ᵉ σ) (cmS N2 (fstᵉ (Rτm₃ a)) σ s)) (symᶠ (LvlEq.mLp (sndᵉ h) σ s x)))
                 (c-app {S = λ i → CS N2 (fstᵉ (Rτ₃ (ext N3 (ε N3) O))) i}
                        (λ i c → LvlR.CL (sndᵉ (Rτ₃ (ext N3 (ε N3) O))) i c)
                        (λ i c → sndᵉ O (τ ⊙ᵉ i) (εpt N2 (τ ⊙ᵉ i)) tt (oB N2 (fstᵉ O) (τ ⊙ᵉ i) c))
                        (oL N2 O (τ ⊙ᵉ σ)) (seq-S N2 (fstᵉ h) σ s)
                        (LvlM.mL (sndᵉ (cm∘ N3 ιO a')) σ s x)))
           (ιO-lab₃ σ (cmS N2 (fstᵉ a') σ s) (LvlM.mL (sndᵉ a') σ s x)))
