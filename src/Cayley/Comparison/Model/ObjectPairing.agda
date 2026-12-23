{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Extension of a substitution by an object, and its lifting under an object
-- binder, in the simplicial model.
--
-- An object over a context is a map into 𝕆 = ε ▷ O (Model.ClausesObjects).
--
--   oB, oL         the O-boundary of a skeleton of 𝕆 and the O-label of
--                  a label of 𝕆, over ε's canonical point (by cases on
--                  the level only to take the pair apart; at both
--                  cases ε's skeleta and labels are ⊤, so eta);
--   oB-pair, oL-lab
--                  both readers at a pair / at a skeleton's own label
--                  return its component (by cases, reflᶠ);
--   tA, tA-dsk     the term of (O [!Γ]) [f] over Δ read off a map
--                  a : Δ → 𝕆: its label at (σ , s , x) is a's O-label at
--                  (σ , a s , mL x), coerced along tA-dsk (φ along f and
--                  !Γ takes tA's boundary to a's O-boundary).
--                  tA-dsk is proved like the other boundary lemmas: pairᶠ of
--                  the lower part (apd2 along mS-dec, induction, mS-dec
--                  of a, oB-pair), then coe-tab / tab-cong / tab-ix with
--                  one c-same per label (a's label naturality mL-lab
--                  through c-app, and oL-lab);
--   pmo, upo       f ,o a := ⟨f , tA f a⟩ (pm) and f ↑o := (f ∘ wko) ,o oz.
------------------------------------------------------------------------

module Cayley.Comparison.Model.ObjectPairing where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; εpt ; ext ; CLΣ ; pairCS ; decΣ ; labΣ ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; LvlM ; CMap ; cmS ; cmS-res ;
                                    rx ; φ ; φ-nat ; module RxStep ; !m ; !pt)
open import Cayley.Comparison.Model.SectionMaps using (pm ; apd2)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (c-app ; cm∘ ; upm)
open import Cayley.Comparison.Model.IdentityTypes using (module SM)

------------------------------------------------------------------------
-- Generic: a family at two (index, point) pairs related along a path.

pathO : {C : Set} (D : C → Set) (G : (c : C) → D c → Set) {a b : C} (P : a ≡ᶠ b) {x : D a} {y : D b}
      → coeᶠ (apᶠ D (symᶠ P)) y ≡ᶠ x → G a x ≡ᶠ G b y
pathO D G reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Readers of 𝕆's skeleta and labels.

oB : (k : ℕᵉ) {d m : ℕᵉ} (O : DTw k (ε k {d})) (σ : Thᵉ (suc m) (suc d))
   → CS k (ext k (ε k) O) σ → DSk k (ε k) O σ (εpt k σ)
oB zero    O σ c = tt
oB (suc k) O σ c = snd c

oB-pair : (k : ℕᵉ) {d m : ℕᵉ} (O : DTw k (ε k {d})) (σ : Thᵉ (suc m) (suc d)) (r : DSk k (ε k) O σ (εpt k σ))
        → oB k O σ (pairCS k (ε k) O σ (εpt k σ) r) ≡ᶠ r
oB-pair zero    O σ r = reflᶠ
oB-pair (suc k) O σ r = reflᶠ

oL : (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) (σ : Thᵉ (suc k) (suc d)) (c : CS k (ext k (ε k) (fstᵉ O)) σ)
   → CLΣ k (ε (suc k)) O σ c → sndᵉ O σ (εpt k σ) tt (oB k (fstᵉ O) σ c)
oL zero    O σ c y = snd y
oL (suc k) O σ c y = snd y

-- O's label family over ε's canonical point.
FO : (k : ℕᵉ) {d m : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) (σ : Thᵉ (suc m) (suc d))
   → DSk k (ε k) (fstᵉ O) σ (εpt k σ) → Thᵉ (suc k) (suc m) → Set
FO k O σ r τ = sndᵉ O (σ ⊙ᵉ τ) (res k (ε k) σ τ (εpt k σ)) tt (dres k (ε k) (fstᵉ O) σ τ (εpt k σ) r)

oL-lab : (k : ℕᵉ) {d m : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) (σ : Thᵉ (suc m) (suc d))
         (c : CS (suc k) (ext (suc k) (ε (suc k)) O) σ) (τ : Thᵉ (suc k) (suc m))
       → CoeOf (ix {suc k} {suc m} {FO k O σ (fst (snd c))} (snd (snd c)) τ)
               (oL k O (σ ⊙ᵉ τ) (res k (ext k (ε k) (fstᵉ O)) σ τ (decΣ k (ε (suc k)) O σ c)) (labΣ k (ε (suc k)) O σ c τ))
oL-lab zero    O σ c τ = cmk reflᶠ reflᶠ
oL-lab (suc k) O σ c τ = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- The term read off a map into 𝕆.

mutual
  tA : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k)) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
     → DSec k Δ (rx k f (rx k (!m k Γ) O))
  tA-dsk : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k)) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
           {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
         → coeᶠ (apᶠ (DSk k (ε k) O σ) (symᶠ (!pt k Γ σ (cmS k f σ s))))
                (φ k (!m k Γ) O σ (cmS k f σ s)
                   (φ k f (rx k (!m k Γ) O) σ s (dsk k Δ (rx k f (rx k (!m k Γ) O)) (tA k O f a) σ s)))
           ≡ᶠ oB k O σ (cmS k a σ s)

  tA zero    O f a = record {}
  tA (suc k) {d} {Δ} {Γ} O f a = tA k (fstᵉ O) (fstᵉ f) (fstᵉ a) ,ᵉ
    (λ σ s x → coeᶠ (pathO (DSk k (ε k) (fstᵉ O) σ) (λ c r → sndᵉ O σ c tt r) (!pt k (fstᵉ Γ) σ (cmS k (fstᵉ f) σ s))
                           (tA-dsk k (fstᵉ O) (fstᵉ f) (fstᵉ a) σ s))
                    (oL k O σ (cmS k (fstᵉ a) σ s) (LvlM.mL (sndᵉ a) σ s x)))

  tA-dsk zero    O f a σ s = reflᶠ
  tA-dsk (suc k) {d} {Δ} {Γ} O f a {m} σ s =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (FO k O σ r)} first
          (coe-tab (FO k O σ) first (λ τ → Rn.φL σ S q₁ τ (ix {suc k} {suc m} {Rn.QF σ S q₁} Q₁ τ))
           ∙ᶠ tab-cong {suc k} {suc m} {FO k O σ (fst (snd C))} _ (ix {suc k} {suc m} {FO k O σ (fst (snd C))} (snd (snd C))) pt
           ∙ᶠ tab-ix {suc k} {suc m} {FO k O σ (fst (snd C))} (snd (snd C)))
    where
      Δ₀ = fstᵉ Δ
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      a₀ = fstᵉ a
      O₀ = fstᵉ O
      B = rx (suc k) (!m (suc k) Γ) O
      B₀ = rx k (!m k Γ₀) O₀
      module Rf = RxStep k (rx k) (φ k) (φ-nat k) f B
      module Rn = RxStep k (rx k) (φ k) (φ-nat k) (!m (suc k) Γ) O
      module Mf = LvlM (sndᵉ f)
      module Ma = LvlM (sndᵉ a)
      module LΔ = LvlR (sndᵉ Δ)
      𝕆₀ = ext k (ε k) O₀
      S = Mf.mS σ s
      C = Ma.mS σ s
      D = dsk (suc k) Δ (rx (suc k) f B) (tA (suc k) O f a) σ s
      q = fst D
      Q = snd D
      q₁ = Rf.φ₁ σ s q
      Q₁ = snd (φ (suc k) f B σ s D)
      G' : (c : CS k Γ₀ σ) → DSk k Γ₀ B₀ σ c → DSk k (ε k) O₀ σ (εpt k σ)
      G' c r = coeᶠ (apᶠ (DSk k (ε k) O₀ σ) (symᶠ (!pt k Γ₀ σ c))) (φ k (!m k Γ₀) O₀ σ c r)
      first : Rn.φ₁ σ S q₁ ≡ᶠ fst (snd C)
      first =  apd2 (DSk k Γ₀ B₀ σ) G' (symᶠ (Mf.mS-dec σ s)) (φ k f₀ B₀ σ (LΔ.dec σ s) q)
            ∙ᶠ tA-dsk k O₀ f₀ a₀ σ (LΔ.dec σ s)
            ∙ᶠ apᶠ (oB k O₀ σ) (symᶠ (Ma.mS-dec σ s))
            ∙ᶠ oB-pair k O₀ σ (fst (snd C))
      pp : (τ : Thᵉ (suc k) (suc m))
         → cmS k a₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) ≡ᶠ res k 𝕆₀ σ τ (decΣ k (ε (suc k)) O σ C)
      pp τ = cmS-res k a₀ σ τ (LΔ.dec σ s) ∙ᶠ apᶠ (res k 𝕆₀ σ τ) (symᶠ (Ma.mS-dec σ s))
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r → FO k O σ r τ) first) (Rn.φL σ S q₁ τ (ix {suc k} {suc m} {Rn.QF σ S q₁} Q₁ τ))
           ≡ᶠ ix {suc k} {suc m} {FO k O σ (fst (snd C))} (snd (snd C)) τ
      pt τ = c-same
        (c-∘ (c-co (apᶠ (λ r → FO k O σ r τ) first) _)
             (c-∘ (Rn.φL-c σ S q₁ τ (ix {suc k} {suc m} {Rn.QF σ S q₁} Q₁ τ))
                  (c-∘ (c-eq (ix-tab {suc k} {suc m} {Rf.GΓ σ S q₁}
                                     (λ τ' → Rf.φL σ s q τ' (ix {suc k} {suc m} {Rf.QF σ s q} Q τ')) τ)
                             (Rf.φL-c σ s q τ (ix {suc k} {suc m} {Rf.QF σ s q} Q τ)))
                       (c-∘ (SM.smQc k Δ (rx (suc k) f B) (tA (suc k) O f a) σ s τ) (c-co _ _)))))
        (c-∘ (oL-lab k O σ C τ)
             (c-eq (apᶠ (oL k O (σ ⊙ᵉ τ) (res k 𝕆₀ σ τ (decΣ k (ε (suc k)) O σ C))) (symᶠ (Ma.mL-lab σ s τ (pp τ))))
                   (c-app {S = λ i → CS k 𝕆₀ i} (λ i c → CLΣ k (ε (suc k)) O i c)
                          (λ i c → sndᵉ O i (εpt k i) tt (oB k O₀ i c)) (oL k O (σ ⊙ᵉ τ)) (pp τ)
                          (Ma.mL (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (LΔ.lab σ s τ)))))

------------------------------------------------------------------------
-- σ ,o a and σ ↑o.

pmo : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k)) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
    → CMap k Δ (ext k Γ (rx k (!m k Γ) O))
pmo k {Γ = Γ} O f a = pm k f (rx k (!m k Γ) O) (tA k O f a)

upo : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k)) (f : CMap k Δ Γ)
    → CMap k (ext k Δ (rx k (!m k Δ) O)) (ext k Γ (rx k (!m k Γ) O))
upo k {Δ = Δ} O f = pmo k O (cm∘ k f (wkm k Δ (rx k (!m k Δ) O))) (upm k (!m k Δ) O)
