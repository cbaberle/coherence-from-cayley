{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The map from the restriction of an extended context back to the extension
-- of the restricted context.
--
-- It is the inverse of the comparison map ι▷ (Step11); the round trips are
-- Step19.  For a face τ, a context Γ, and a type A:
--
--   ι◁ Γ A   : CMap 3 (Rτ (Γ ▷ A)) (Rτ Γ ▷ RτD A).
--
-- ι◁ is the identity on the context component and ρU
-- (FaceRestriction.Step17) on the type component; on labels at level k it
-- coerces the type part along ρDρUₖ (the two label families differ by
-- ρD ∘ ρU).  Its mS-res is trΣ and ρU-nat; its mL-lab matches ⊙ᵉ-assoc and
-- the paths Pu and ix-tab generically (hMLU₀₋₂) and is then one coercion
-- (trF-pairSnd).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres)
open import Cayley.Comparison.Model.Terms using (ext ; SigL ; CLΣ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-inv ; c-same ; CMap)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3 ; module RI)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (trFR ; module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step17 using (module RU)

------------------------------------------------------------------------
-- Generic outer lemmas.

-- Transport of a pair along an index path.
trΣ : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) (a : S i) (b : F i a)
    → trᵉ (λ i → Σ (S i) (F i)) e (a , b) ≡ᶠ (trᵉ S e a , trF {S = S} F e reflᶠ b)
trΣ F reflᵉ a b = reflᶠ

-- A trF along reflᵉ, over a path of points that fixes the first
-- component, of a label pair: the second component is coerced.
trF-pairSnd : {I : SSet} {S₁ : I → Set} {S₂ : (i : I) → S₁ i → Set} {T : (i : I) → S₁ i → Set}
              (G : (i : I) (x : S₁ i) → T i x → S₂ i x → Set) {i : I} {x : S₁ i} {q q' : S₂ i x}
              (p : _≡ᶠ_ {A = Σ (S₁ i) (S₂ i)} (x , q) (x , q')) (t : T i x) (g : G i x t q) {g' : G i x t q'}
            → CoeOf g' g
            → trF {S = λ i → Σ (S₁ i) (S₂ i)} (λ i c → Σ (T i (fst c)) (λ y → G i (fst c) y (snd c))) {i} reflᵉ p (t , g)
              ≡ᶠ (t , g')
trF-pairSnd G reflᶠ t g c = apᶠ (λ g₀ → (t , g₀)) (c-same (cmk reflᶠ reflᶠ) c)

module RY {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RI τ
  open IX τ
  open RU τ

  ----------------------------------------------------------------------
  -- K = 1.

  module J1 (Γ : CTw N1 d) (A : DTw N1 Γ) where

    hMLU : {i j : Thᵉ N1 (suc d)} (a : i ≡ᵉ j) (l : LvlR.CL (sndᵉ Γ) i tt) (z : sndᵉ A i tt l tt)
           (z' : sndᵉ A j tt (L0.hLB (sndᵉ Γ) a l) tt) → z' ≡ᶠ U1.hU Γ A a l z
         → (p : tt ≡ᶠ tt)
         → trF {S = λ _ → ⊤} (λ i' c → CLΣ zero Γ A i' c) {j} reflᵉ p (L0.hLB (SigL zero Γ A) a (l , z))
           ≡ᶠ (L0.hLB (sndᵉ Γ) a l , z')
    hMLU reflᵉ l z .z reflᶠ reflᶠ = reflᶠ

    mS₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) → Σ (CS N1 Γ (τ ⊙ᵉ σ)) (DSk N1 Γ A (τ ⊙ᵉ σ))
        → Σ (CS N1 Γ (τ ⊙ᵉ σ)) (DSk N1 (Rτ₁ Γ) (RτD₁ Γ A) σ)
    mS₁ σ sq = fst sq , U1.ρU₁ Γ A σ (fst sq) (snd sq)

    ι◁₁ : CMap N1 (Rτ₁ (ext N1 Γ A)) (ext N1 (Rτ₁ Γ) (RτD₁ Γ A))
    ι◁₁ = record {} ,ᵉ record
      { mS     = mS₁
      ; mS-res = λ σ υ sq →
          apᶠ (mS₁ (σ ⊙ᵉ υ)) (trΣ (λ i c → DSk N1 Γ A i c) (⊙ᵉ-assoc τ σ υ) (res N1 Γ (τ ⊙ᵉ σ) υ (fst sq))
                                  (dres N1 Γ A (τ ⊙ᵉ σ) υ (fst sq) (snd sq)))
          ∙ᶠ apᶠ (λ z → (res N1 (Rτ₁ Γ) σ υ (fst sq) , z)) (U1.ρU₁-nat Γ A σ υ (fst sq) (snd sq))
      ; mS-dec = λ σ sq → reflᶠ
      ; mL     = λ σ s x → x
      ; mL-lab = λ {m} σ sq υ p →
          trFR (λ i → τ ⊙ᵉ i) {S = λ _ → ⊤} (λ i c → CLΣ zero Γ A i c) p _
          ∙ᶠ hMLU (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) υ)
                  (ix {N1} {suc m} {λ u → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u) tt (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u) tt} (snd (snd sq)) υ)
                  _
                  (ix-tab {N1} {suc m} {λ u → sndᵉ A (τ ⊙ᵉ (σ ⊙ᵉ u)) tt (LvlR.lab (sndᵉ (Rτ₁ Γ)) σ (fst sq) u) tt}
                          (λ u → U1.hU Γ A (⊙ᵉ-assoc τ σ u) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u)
                                   (ix {N1} {suc m} {λ u' → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u') tt (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u') tt}
                                       (snd (snd sq)) u))
                          υ)
                  p }

  ----------------------------------------------------------------------
  -- K = 2.

  module J2 (Γ : CTw N2 d) (A : DTw N2 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A

    mS₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) → Σ (CS N1 Γ₀ (τ ⊙ᵉ σ)) (DSk N1 Γ₀ A₀ (τ ⊙ᵉ σ))
        → Σ (CS N1 Γ₀ (τ ⊙ᵉ σ)) (DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ)
    mS₁ = J1.mS₁ Γ₀ A₀

    -- The label map: the type part coerced along ρDρU₁.
    mL₁ : (σ : Thᵉ N2 (suc d')) (w : Σ (CS N1 Γ₀ (τ ⊙ᵉ σ)) (DSk N1 Γ₀ A₀ (τ ⊙ᵉ σ)))
        → Σ (LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ σ) (fst w)) (λ y → sndᵉ A (τ ⊙ᵉ σ) (fst w) y (snd w))
        → Σ (LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ σ) (fst w)) (λ y → sndᵉ A (τ ⊙ᵉ σ) (fst w) y (D1.ρD₁ Γ₀ A₀ σ (fst w) (U1.ρU₁ Γ₀ A₀ σ (fst w) (snd w))))
    mL₁ σ w x = fst x , coeᶠ (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst w) (fst x)) (symᶠ (U1.ρDρU₁ Γ₀ A₀ σ (fst w) (snd w)))) (snd x)

    hMLU : {k' : Thᵉ N2 (suc d')} {i : Thᵉ N2 (suc d)} (a : i ≡ᵉ τ ⊙ᵉ k') {y : CS N1 Γ₀ i} (l : LvlR.CL (sndᵉ Γ) i y)
           {q₂ : DSk N1 Γ₀ A₀ i y} (z : sndᵉ A i y l q₂)
           (q₁ : DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) k' (trᵉ (λ i → CS N1 Γ₀ i) a y))
           (P : trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ D1.ρD₁ Γ₀ A₀ k' (trᵉ (λ i → CS N1 Γ₀ i) a y) q₁)
           (z' : sndᵉ A (τ ⊙ᵉ k') (trᵉ (λ i → CS N1 Γ₀ i) a y) (Ls.hLB (sndᵉ Γ) a l) (D1.ρD₁ Γ₀ A₀ k' (trᵉ (λ i → CS N1 Γ₀ i) a y) q₁))
         → z' ≡ᶠ U2.hU Γ A a l _ P z
         → (p : _≡ᶠ_ {A = Σ (CS N1 Γ₀ (τ ⊙ᵉ k')) (DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) k')}
                    (mS₁ k' (trᵉ (λ i → Σ (CS N1 Γ₀ i) (DSk N1 Γ₀ A₀ i)) a (y , q₂))) (trᵉ (λ i → CS N1 Γ₀ i) a y , q₁))
         → trF {S = λ i' → Σ (CS N1 Γ₀ (τ ⊙ᵉ i')) (DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) i')} (λ i' c → CLΣ N1 (Rτ₂ Γ) (RτD₂ Γ A) i' c)
               {k'} reflᵉ p (mL₁ k' (trᵉ (λ i → Σ (CS N1 Γ₀ i) (DSk N1 Γ₀ A₀ i)) a (y , q₂)) (Ls.hLB (SigL N1 Γ A) a (l , z)))
           ≡ᶠ (Ls.hLB (sndᵉ Γ) a l , z')
    hMLU {k'} reflᵉ {y} l z q₁ reflᶠ .z reflᶠ p =
      trF-pairSnd {S₂ = λ i' c → DSk N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) i' c} {T = λ i' c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i') c}
                  (λ i' c x r → sndᵉ A (τ ⊙ᵉ i') c x (D1.ρD₁ Γ₀ A₀ i' c r)) p l _
                  (c-inv (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ k') y l) (symᶠ (U1.ρDρU₁ Γ₀ A₀ k' y (D1.ρD₁ Γ₀ A₀ k' y q₁)))) z))

    ι◁₂ : CMap N2 (Rτ₂ (ext N2 Γ A)) (ext N2 (Rτ₂ Γ) (RτD₂ Γ A))
    ι◁₂ = J1.ι◁₁ Γ₀ A₀ ,ᵉ record
      { mS     = λ σ sq → fst sq , U2.ρU₂ Γ A σ (fst sq) (snd sq)
      ; mS-res = λ σ υ sq →
          apᶠ (λ w → fst w , U2.ρU₂ Γ A (σ ⊙ᵉ υ) (fst w) (snd w))
              (trΣ (λ i c → DSk N2 Γ A i c) (⊙ᵉ-assoc τ σ υ) (res N2 Γ (τ ⊙ᵉ σ) υ (fst sq)) (dres N2 Γ A (τ ⊙ᵉ σ) υ (fst sq) (snd sq)))
          ∙ᶠ apᶠ (λ z → (res N2 (Rτ₂ Γ) σ υ (fst sq) , z)) (U2.ρU₂-nat Γ A σ υ (fst sq) (snd sq))
      ; mS-dec = λ σ sq → reflᶠ
      ; mL     = mL₁
      ; mL-lab = λ {m} σ sq υ p →
          hMLU (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) υ)
               (ix {N2} {suc m} {λ u → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u) (res N1 Γ₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                              (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u)
                                              (dres N1 Γ₀ A₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                   (snd (snd sq)) υ)
               _ (U2.Pu Γ A σ υ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
               _
               (ix-tab {N2} {suc m}
                       {λ u → sndᵉ (RτD₂ Γ A) (σ ⊙ᵉ u) (res N1 (Rτ₁ Γ₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                     (LvlR.lab (Ls.RL (sndᵉ Γ)) σ (fst sq) u)
                                     (dres N1 (Rτ₁ Γ₀) (RτD₁ Γ₀ A₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq))
                                           (U1.ρU₁ Γ₀ A₀ σ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq))))}
                       (λ u → U2.hU Γ A (⊙ᵉ-assoc τ σ u) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u) _
                                (U2.Pu Γ A σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
                                (ix {N2} {suc m} {λ u' → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u') (res N1 Γ₀ (τ ⊙ᵉ σ) u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                                          (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u')
                                                          (dres N1 Γ₀ A₀ (τ ⊙ᵉ σ) u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                                    (snd (snd sq)) u))
                       υ)
               p }

  ----------------------------------------------------------------------
  -- K = 3.

  module J3 (Γ : CTw N3 d) (A : DTw N3 Γ) where
    private
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A

    mS₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) → Σ (CS N2 Γ₀ (τ ⊙ᵉ σ)) (DSk N2 Γ₀ A₀ (τ ⊙ᵉ σ))
        → Σ (CS N2 Γ₀ (τ ⊙ᵉ σ)) (DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) σ)
    mS₂ σ sq = fst sq , U2.ρU₂ Γ₀ A₀ σ (fst sq) (snd sq)

    mL₂ : (σ : Thᵉ N3 (suc d')) (w : Σ (CS N2 Γ₀ (τ ⊙ᵉ σ)) (DSk N2 Γ₀ A₀ (τ ⊙ᵉ σ)))
        → Σ (LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ σ) (fst w)) (λ y → sndᵉ A (τ ⊙ᵉ σ) (fst w) y (snd w))
        → Σ (LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ σ) (fst w)) (λ y → sndᵉ A (τ ⊙ᵉ σ) (fst w) y (D2.ρD₂ Γ₀ A₀ σ (fst w) (U2.ρU₂ Γ₀ A₀ σ (fst w) (snd w))))
    mL₂ σ w x = fst x , coeᶠ (apᶠ (sndᵉ A (τ ⊙ᵉ σ) (fst w) (fst x)) (symᶠ (U2.ρDρU₂ Γ₀ A₀ σ (fst w) (snd w)))) (snd x)

    hMLU : {k' : Thᵉ N3 (suc d')} {i : Thᵉ N3 (suc d)} (a : i ≡ᵉ τ ⊙ᵉ k') {y : CS N2 Γ₀ i} (l : LvlR.CL (sndᵉ Γ) i y)
           {q₂ : DSk N2 Γ₀ A₀ i y} (z : sndᵉ A i y l q₂)
           (q₁ : DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) k' (trᵉ (λ i → CS N2 Γ₀ i) a y))
           (P : trF {S = λ i → CS N2 Γ₀ i} (λ i c → DSk N2 Γ₀ A₀ i c) a reflᶠ q₂ ≡ᶠ D2.ρD₂ Γ₀ A₀ k' (trᵉ (λ i → CS N2 Γ₀ i) a y) q₁)
           (z' : sndᵉ A (τ ⊙ᵉ k') (trᵉ (λ i → CS N2 Γ₀ i) a y) (Ls.hLB (sndᵉ Γ) a l) (D2.ρD₂ Γ₀ A₀ k' (trᵉ (λ i → CS N2 Γ₀ i) a y) q₁))
         → z' ≡ᶠ U3.hU Γ A a l _ P z
         → (p : _≡ᶠ_ {A = Σ (CS N2 Γ₀ (τ ⊙ᵉ k')) (DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) k')}
                    (mS₂ k' (trᵉ (λ i → Σ (CS N2 Γ₀ i) (DSk N2 Γ₀ A₀ i)) a (y , q₂))) (trᵉ (λ i → CS N2 Γ₀ i) a y , q₁))
         → trF {S = λ i' → Σ (CS N2 Γ₀ (τ ⊙ᵉ i')) (DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) i')} (λ i' c → CLΣ N2 (Rτ₃ Γ) (RτD₃ Γ A) i' c)
               {k'} reflᵉ p (mL₂ k' (trᵉ (λ i → Σ (CS N2 Γ₀ i) (DSk N2 Γ₀ A₀ i)) a (y , q₂)) (Ls.hLB (SigL N2 Γ A) a (l , z)))
           ≡ᶠ (Ls.hLB (sndᵉ Γ) a l , z')
    hMLU {k'} reflᵉ {y} l z q₁ reflᶠ .z reflᶠ p =
      trF-pairSnd {S₂ = λ i' c → DSk N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) i' c} {T = λ i' c → LvlR.CL (sndᵉ Γ) (τ ⊙ᵉ i') c}
                  (λ i' c x r → sndᵉ A (τ ⊙ᵉ i') c x (D2.ρD₂ Γ₀ A₀ i' c r)) p l _
                  (c-inv (c-co (apᶠ (sndᵉ A (τ ⊙ᵉ k') y l) (symᶠ (U2.ρDρU₂ Γ₀ A₀ k' y (D2.ρD₂ Γ₀ A₀ k' y q₁)))) z))

    ι◁₃ : CMap N3 (Rτ₃ (ext N3 Γ A)) (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))
    ι◁₃ = J2.ι◁₂ Γ₀ A₀ ,ᵉ record
      { mS     = λ σ sq → fst sq , U3.ρU₃ Γ A σ (fst sq) (snd sq)
      ; mS-res = λ σ υ sq →
          apᶠ (λ w → fst w , U3.ρU₃ Γ A (σ ⊙ᵉ υ) (fst w) (snd w))
              (trΣ (λ i c → DSk N3 Γ A i c) (⊙ᵉ-assoc τ σ υ) (res N3 Γ (τ ⊙ᵉ σ) υ (fst sq)) (dres N3 Γ A (τ ⊙ᵉ σ) υ (fst sq) (snd sq)))
          ∙ᶠ apᶠ (λ z → (res N3 (Rτ₃ Γ) σ υ (fst sq) , z)) (U3.ρU₃-nat Γ A σ υ (fst sq) (snd sq))
      ; mS-dec = λ σ sq → reflᶠ
      ; mL     = mL₂
      ; mL-lab = λ {m} σ sq υ p →
          hMLU (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) υ)
               (ix {N3} {suc m} {λ u → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u) (res N2 Γ₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                              (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u)
                                              (dres N2 Γ₀ A₀ (τ ⊙ᵉ σ) u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                   (snd (snd sq)) υ)
               _ (U3.Pu Γ A σ υ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
               _
               (ix-tab {N3} {suc m}
                       {λ u → sndᵉ (RτD₃ Γ A) (σ ⊙ᵉ u) (res N2 (Rτ₂ Γ₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                     (LvlR.lab (Ls.RL (sndᵉ Γ)) σ (fst sq) u)
                                     (dres N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ A₀) σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq))
                                           (U2.ρU₂ Γ₀ A₀ σ (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq))))}
                       (λ u → U3.hU Γ A (⊙ᵉ-assoc τ σ u) (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u) _
                                (U3.Pu Γ A σ u (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))
                                (ix {N3} {suc m} {λ u' → sndᵉ A ((τ ⊙ᵉ σ) ⊙ᵉ u') (res N2 Γ₀ (τ ⊙ᵉ σ) u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)))
                                                          (LvlR.lab (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq) u')
                                                          (dres N2 Γ₀ A₀ (τ ⊙ᵉ σ) u' (LvlR.dec (sndᵉ Γ) (τ ⊙ᵉ σ) (fst sq)) (fst (snd sq)))}
                                    (snd (snd sq)) u))
                       υ)
               p }

  ι◁ : (Γ : CTw N3 d) (A : DTw N3 Γ) → CMap N3 (Rτ₃ (ext N3 Γ A)) (ext N3 (Rτ₃ Γ) (RτD₃ Γ A))
  ι◁ Γ A = J3.ι◁₃ Γ A
