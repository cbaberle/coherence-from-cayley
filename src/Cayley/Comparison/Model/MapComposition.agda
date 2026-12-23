{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitutions in the simplicial model: the identity, composition, and
-- lifting under a binder.
--
--   idm k Γ        id : Γ → Γ.  On skeleta s ↦ s, on labels x ↦ x
--                  (idL, by cases on the level only to make the type
--                  judgmental at closed levels); id-S, its skeleton
--                  action; mL-lab by two coercion witnesses (c-same);
--   cm∘ k f g      f ∘ g : Θ → Γ for f : Δ → Γ, g : Θ → Δ.  On skeleta
--                  and labels the composite (∘L by cases, judgmental at
--                  closed levels); mL-lab: both sides are coercions of
--                  f's label map at g's (c-app: a map applied at a point
--                  moved along a path is a coercion of its value);
--   upm k f A      f ↑ : Δ ▷ A[f] → Γ ▷ A, directly as a map of Σ-towers
--                  (not as ⟨f ∘ wk , vz⟩, which would need rx-∘): on
--                  skeleta (s , q) ↦ (f s , φ q), on labels
--                  (x , a) ↦ (mL x , a); mS-res from φ-nat, mL-lab as
--                  pm's (Model.SectionMaps.pmLL) with φL-c in place of t's
--                  label.
------------------------------------------------------------------------

module Cayley.Comparison.Model.MapComposition where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trF-fst)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; labΣ ; fstP)
open import Cayley.Comparison.Model.Reindexing
open import Cayley.Comparison.Model.SectionMaps using (apd2)

------------------------------------------------------------------------
-- A map applied at a point moved along a path is a coercion of its value.

c-app : {I : SSet} {S : I → Set} (F G : (i : I) → S i → Set) {i : I} (h : (c : S i) → F i c → G i c)
        {a b : S i} (p : trᵉ S reflᵉ a ≡ᶠ b) (y : F i a) → CoeOf (h b (trF {S = S} F reflᵉ p y)) (h a y)
c-app F G h reflᶠ y = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- The identity.

mutual
  idm : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) → CMap k Γ Γ
  id-S : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) → cmS k (idm k Γ) σ s ≡ᶠ s
  idL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
      → LvlR.CL (sndᵉ Γ) σ s → LvlR.CL (sndᵉ Γ) σ (cmS k (idm k (fstᵉ Γ)) σ s)
  idLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ)
         (x : LvlR.CL (sndᵉ Γ) σ s) → CoeOf (idL k Γ σ s x) x

  idm zero    Γ = record {}
  idm (suc k) Γ = idm k (fstᵉ Γ) ,ᵉ record
    { mS     = λ σ s → s
    ; mS-res = λ σ τ s → reflᶠ
    ; mS-dec = λ σ s → symᶠ (id-S k (fstᵉ Γ) σ (LvlR.dec (sndᵉ Γ) σ s))
    ; mL     = idL k Γ
    ; mL-lab = λ σ s τ p →
        c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p _)
                    (idLc k Γ (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)))
               (cmk reflᶠ reflᶠ) }

  id-S zero    Γ σ s = reflᶠ
  id-S (suc k) Γ σ s = reflᶠ

  idL zero    Γ σ s x = x
  idL (suc k) Γ σ s x = x

  idLc zero    Γ σ s x = cmk reflᶠ reflᶠ
  idLc (suc k) Γ σ s x = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Composition.

mutual
  cm∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} → CMap k Δ Γ → CMap k Θ Δ → CMap k Θ Γ
  ∘-S : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
        (s : CS k Θ σ) → cmS k (cm∘ k f g) σ s ≡ᶠ cmS k f σ (cmS k g σ s)
  ∘L : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (g : CMap (suc k) Θ Δ)
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ)
     → LvlR.CL (sndᵉ Θ) σ s → LvlR.CL (sndᵉ Γ) σ (cmS k (cm∘ k (fstᵉ f) (fstᵉ g)) σ s)
  ∘Lc : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (g : CMap (suc k) Θ Δ)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
      → CoeOf (∘L k f g σ s x) (LvlM.mL (sndᵉ f) σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x))

  cm∘ zero    f g = record {}
  cm∘ (suc k) {d} {Θ} {Δ} {Γ} f g = cm∘ k (fstᵉ f) (fstᵉ g) ,ᵉ record
    { mS     = λ σ s → F.mS σ (G.mS σ s)
    ; mS-res = λ σ τ s → apᶠ (F.mS (σ ⊙ᵉ τ)) (G.mS-res σ τ s) ∙ᶠ F.mS-res σ τ (G.mS σ s)
    ; mS-dec = λ σ s → F.mS-dec σ (G.mS σ s) ∙ᶠ apᶠ (cmS k (fstᵉ f) σ) (G.mS-dec σ s)
                       ∙ᶠ symᶠ (∘-S k (fstᵉ f) (fstᵉ g) σ (LΘ.dec σ s))
    ; mL     = ∘L k f g
    ; mL-lab = λ σ s τ p →
        c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LΓ.CL i c) reflᵉ p _)
                    (∘Lc k f g (σ ⊙ᵉ τ) (res k (fstᵉ Θ) σ τ (LΘ.dec σ s)) (LΘ.lab σ s τ)))
               (c-eq (symᶠ (F.mL-lab σ (G.mS σ s) τ (pf σ s τ)))
                     (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LΓ.CL i c) reflᵉ (pf σ s τ) _)
                          (c-eq (apᶠ (F.mL (σ ⊙ᵉ τ) (res k (fstᵉ Δ) σ τ (LΔ.dec σ (G.mS σ s))))
                                     (symᶠ (G.mL-lab σ s τ (pg σ s τ))))
                                (c-app {S = λ i → CS k (fstᵉ Δ) i} (λ i c → LΔ.CL i c)
                                       (λ i c → LΓ.CL i (cmS k (fstᵉ f) i c)) (F.mL (σ ⊙ᵉ τ)) (pg σ s τ)
                                       (G.mL (σ ⊙ᵉ τ) (res k (fstᵉ Θ) σ τ (LΘ.dec σ s)) (LΘ.lab σ s τ)))))) }
    where
      module F = LvlM (sndᵉ f)
      module G = LvlM (sndᵉ g)
      module LΘ = LvlR (sndᵉ Θ)
      module LΔ = LvlR (sndᵉ Δ)
      module LΓ = LvlR (sndᵉ Γ)
      pg : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : LΘ.CS' σ) (τ : Thᵉ (suc k) (suc m))
         → cmS k (fstᵉ g) (σ ⊙ᵉ τ) (res k (fstᵉ Θ) σ τ (LΘ.dec σ s)) ≡ᶠ res k (fstᵉ Δ) σ τ (LΔ.dec σ (G.mS σ s))
      pg σ s τ = cmS-res k (fstᵉ g) σ τ (LΘ.dec σ s) ∙ᶠ apᶠ (res k (fstᵉ Δ) σ τ) (symᶠ (G.mS-dec σ s))
      pf : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : LΘ.CS' σ) (τ : Thᵉ (suc k) (suc m))
         → cmS k (fstᵉ f) (σ ⊙ᵉ τ) (res k (fstᵉ Δ) σ τ (LΔ.dec σ (G.mS σ s)))
           ≡ᶠ res k (fstᵉ Γ) σ τ (LΓ.dec σ (F.mS σ (G.mS σ s)))
      pf σ s τ = cmS-res k (fstᵉ f) σ τ (LΔ.dec σ (G.mS σ s)) ∙ᶠ apᶠ (res k (fstᵉ Γ) σ τ) (symᶠ (F.mS-dec σ (G.mS σ s)))

  ∘-S zero    f g σ s = reflᶠ
  ∘-S (suc k) f g σ s = reflᶠ

  ∘L zero    f g σ s x = LvlM.mL (sndᵉ f) σ (cmS zero (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)
  ∘L (suc k) f g σ s x = LvlM.mL (sndᵉ f) σ (cmS (suc k) (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)

  ∘Lc zero    f g σ s x = cmk reflᶠ reflᶠ
  ∘Lc (suc k) f g σ s x = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Lifting: f ↑ : Δ ▷ A[f] → Γ ▷ A.

module UP (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) where

  module R = RxStep k (rx k) (φ k) (φ-nat k) f A
  open R using (Γ₀ ; A₀ ; RX ; QF ; GΓ ; φL ; φL-c)
  module LΔ = LvlR (sndᵉ Δ)
  module LΓ = LvlR (sndᵉ Γ)
  module M = LvlM (sndᵉ f)

  upS : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → Σ (CS (suc k) Δ σ) (DSk (suc k) Δ RX σ) → Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
  upS σ sq = M.mS σ (fst sq) , φ (suc k) f A σ (fst sq) (snd sq)

  upRes : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (sq : Σ (CS (suc k) Δ σ) (DSk (suc k) Δ RX σ))
        → upS (σ ⊙ᵉ τ) (LΔ.res' σ τ (fst sq) , dres (suc k) Δ RX σ τ (fst sq) (snd sq))
          ≡ᶠ (LΓ.res' σ τ (M.mS σ (fst sq)) , dres (suc k) Γ A σ τ (M.mS σ (fst sq)) (φ (suc k) f A σ (fst sq) (snd sq)))
  upRes σ τ sq =
    pairᶠ {B = DSk (suc k) Γ A (σ ⊙ᵉ τ)} (M.mS-res σ τ (fst sq))
          (c-same (c-co (apᶠ (DSk (suc k) Γ A (σ ⊙ᵉ τ)) (M.mS-res σ τ (fst sq)))
                        (φ (suc k) f A (σ ⊙ᵉ τ) (LΔ.res' σ τ (fst sq)) (dres (suc k) Δ RX σ τ (fst sq) (snd sq))))
                  (c-eq (symᶠ (φ-nat (suc k) f A σ τ (fst sq) (snd sq)))
                        (c-trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk (suc k) Γ A i c) reflᵉ (M.mS-res σ τ (fst sq))
                               (φ (suc k) f A (σ ⊙ᵉ τ) (LΔ.res' σ τ (fst sq)) (dres (suc k) Δ RX σ τ (fst sq) (snd sq))))))

  -- The top labels of upS are coercions of the pair's labels.
  upQc : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (sq : Σ (CS (suc k) Δ σ) (DSk (suc k) Δ RX σ)) (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {GΓ σ (M.mS σ (fst sq)) (R.φ₁ σ (fst sq) (fst (snd sq)))} (snd (snd (upS σ sq))) τ)
               (ix {suc k} {suc m} {QF σ (fst sq) (fst (snd sq))} (snd (snd sq)) τ)
  upQc {m} σ sq τ =
    c-eq (ix-tab {suc k} {suc m} {GΓ σ (M.mS σ (fst sq)) (R.φ₁ σ (fst sq) (fst (snd sq)))}
                 (λ τ' → φL σ (fst sq) (fst (snd sq)) τ' (ix {suc k} {suc m} {QF σ (fst sq) (fst (snd sq))} (snd (snd sq)) τ')) τ)
         (φL-c σ (fst sq) (fst (snd sq)) τ (ix {suc k} {suc m} {QF σ (fst sq) (fst (snd sq))} (snd (snd sq)) τ))

mutual
  upm : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) → CMap k (ext k Δ (rx k f A)) (ext k Γ A)
  up-S : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
         (s : CS k Δ σ) (q : DSk k Δ (rx k f A) σ s)
       → cmS k (upm k f A) σ (pairCS k Δ (rx k f A) σ s q) ≡ᶠ pairCS k Γ A σ (cmS k f σ s) (φ k f A σ s q)
  upL : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
        (c : CS k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ)
      → CLΣ k Δ (rx (suc k) f A) σ c → CLΣ k Γ A σ (cmS k (upm k (fstᵉ f) (fstᵉ A)) σ c)
  upLL : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) {m : ℕᵉ}
         (σ : Thᵉ (suc m) (suc d)) (sq : Σ (CS (suc k) Δ σ) (DSk (suc k) Δ (rx (suc k) f A) σ)) (τ : Thᵉ (suc k) (suc m))
         (p : cmS k (upm k (fstᵉ f) (fstᵉ A)) (σ ⊙ᵉ τ)
                  (res k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ τ (decΣ k Δ (rx (suc k) f A) σ sq))
              ≡ᶠ res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ (UP.upS k f A σ sq)))
       → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) reflᵉ p
             (upL k f A (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ τ (decΣ k Δ (rx (suc k) f A) σ sq))
                  (labΣ k Δ (rx (suc k) f A) σ sq τ))
         ≡ᶠ labΣ k Γ A σ (UP.upS k f A σ sq) τ

  upm zero    f A = record {}
  upm (suc k) {d} {Δ} {Γ} f A = upm k (fstᵉ f) (fstᵉ A) ,ᵉ record
    { mS     = UP.upS k f A
    ; mS-res = UP.upRes k f A
    ; mS-dec = λ σ sq →
        apd2 (DSk k (fstᵉ Γ) (fstᵉ A) σ) (pairCS k (fstᵉ Γ) (fstᵉ A) σ) (symᶠ (LvlM.mS-dec (sndᵉ f) σ (fst sq)))
             (φ k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ (fst sq)) (fst (snd sq)))
        ∙ᶠ symᶠ (up-S k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ (fst sq)) (fst (snd sq)))
    ; mL     = upL k f A
    ; mL-lab = upLL k f A }

  up-S zero    f A σ s q = reflᶠ
  up-S (suc k) f A σ s q = reflᶠ

  upL zero    f A σ c x = LvlM.mL (sndᵉ f) σ tt (fst x) , snd x
  upL (suc k) f A σ c x = LvlM.mL (sndᵉ f) σ (fst c) (fst x) , snd x

  upLL zero {d} {Δ} {Γ} f A σ sq τ p =
    pairD {S = λ i → ⊤} {A = λ i c → LvlR.CL (sndᵉ Γ) i tt} {B = λ i c x → sndᵉ A i tt x tt} reflᵉ p
          (LvlM.mL-lab (sndᵉ f) σ (fst sq) τ p)
          (c-same (c-trG {S = λ i → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i tt} {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ A i tt x tt) reflᵉ p
                         (LvlM.mL-lab (sndᵉ f) σ (fst sq) τ p) (trF⊤ {S = λ i → ⊤} reflᵉ p) _)
                  (UP.upQc zero f A σ sq τ))
  upLL (suc k) {d} {Δ} {Γ} f A σ sq τ p =
    pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {A = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
          {B = λ i c x → sndᵉ A i (fst c) x (snd c)} reflᵉ p pa
          (c-same (c-trG {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {T = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)} {U = λ _ _ → ⊤}
                         (λ i c x _ → sndᵉ A i (fst c) x (snd c)) reflᵉ p pa
                         (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} reflᵉ p) _)
                  (UP.upQc (suc k) f A σ sq τ))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      p₁ = fstP {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} reflᵉ p
      pa = trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p p₁
                   (LvlM.mL (sndᵉ f) (σ ⊙ᵉ τ) _ (LvlR.lab (sndᵉ Δ) σ (fst sq) τ))
           ∙ᶠ LvlM.mL-lab (sndᵉ f) σ (fst sq) τ p₁
