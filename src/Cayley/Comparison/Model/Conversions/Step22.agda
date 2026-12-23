{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A conversion A ≈ B induces a map of contexts from Γ ▷ A to Γ ▷ B whose
-- components are given judgmentally.
--
--   χc e           for e : Cv A B, the map Γ ▷ A → Γ ▷ B acting on a
--                  pair of skeleta by s , q ↦ s , cvS e q and on a pair
--                  of labels by x , y ↦ x , (e's label path) y, all
--                  judgmentally at each level (contrast Conversions.Step25's
--                  χm = ⟨wk , coe vz⟩, whose skeleton action χS is a
--                  path).  mS-res is cvS-nat; mS-dec is χcD (reflᶠ by
--                  cases), so that one level down φ along χc is coerced
--                  along symᶠ χcD, as Ψc reads it (Conversions.Step23);
--                  mL-lab by pairD and one c-same, as Model.IdentityTypes's
--                  smLL;
--   smχ            χc e ∘ ⟨t⟩ ≈s ⟨t′⟩ for coe e t ≈t t′.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step22 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trF-fst)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; labΣ ; DSec ; fstP)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; c-trG ; CMap ; cmS)
open import Cayley.Comparison.Model.SectionMaps using (trF-nd)
open import Cayley.Comparison.Model.Substitution using (wkL)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; ∘L)
open import Cayley.Comparison.Model.IdentityTypes using (sm ; trF-K)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; teq-dsk ; TeqH)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; seqΣ)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Step19 using (module CvP)
open import Cayley.Comparison.Model.Conversions.Step21 using (wksmLc ; sndsmLc)

------------------------------------------------------------------------
-- The map.

mutual
  χc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} → Cv k Γ A B → CMap k (ext k Γ A) (ext k Γ B)
  χcD : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
        (s : CS k Γ σ) (q : DSk k Γ A σ s)
      → pairCS k Γ B σ s (cvS k {Γ = Γ} {A} {B} e σ s q) ≡ᶠ cmS k (χc k {Γ = Γ} {A} {B} e) σ (pairCS k Γ A σ s q)
  χcL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (σ : Thᵉ (suc k) (suc d))
        (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ)
      → CLΣ k Γ A σ c → CLΣ k Γ B σ (cmS k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) σ c)
  χcLL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) {m : ℕᵉ}
         (σ : Thᵉ (suc m) (suc d)) (sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)) (τ : Thᵉ (suc k) (suc m))
         (p : cmS k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq))
              ≡ᶠ res k (ext k (fstᵉ Γ) (fstᵉ B)) σ τ (decΣ k Γ B σ (fst sq , cvS (suc k) {Γ = Γ} {A} {B} e σ (fst sq) (snd sq))))
       → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ B)) i} (λ i c → CLΣ k Γ B i c) reflᵉ p
             (χcL k e (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq)) (labΣ k Γ A σ sq τ))
         ≡ᶠ labΣ k Γ B σ (fst sq , cvS (suc k) {Γ = Γ} {A} {B} e σ (fst sq) (snd sq)) τ

  χc zero    e = record {}
  χc (suc k) {Γ = Γ} {A} {B} e = χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) ,ᵉ record
    { mS     = λ σ sq → fst sq , cvS (suc k) {Γ = Γ} {A} {B} e σ (fst sq) (snd sq)
    ; mS-res = λ σ τ sq → apᶠ (λ z → res (suc k) Γ σ τ (fst sq) , z) (cvS-nat (suc k) {Γ = Γ} {A} {B} e σ τ (fst sq) (snd sq))
    ; mS-dec = λ σ sq → χcD k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) σ (LvlR.dec (sndᵉ Γ) σ (fst sq)) (fst (snd sq))
    ; mL     = χcL k e
    ; mL-lab = χcLL k e }

  χcD zero    e σ s q = reflᶠ
  χcD (suc k) e σ s q = reflᶠ

  χcL zero    e σ c y = fst y , coeᶠ (sndᵉ e σ tt (fst y) tt) (snd y)
  χcL (suc k) e σ c y = fst y , coeᶠ (sndᵉ e σ (fst c) (fst y) (snd c)) (snd y)

  χcLL zero {d} {Γ} {A} {B} e {m} σ sq τ p =
    pairD {S = λ i → ⊤} {A = λ i c → LvlR.CL (sndᵉ Γ) i tt} {B = λ i c x → sndᵉ B i tt x tt} reflᵉ p pa
          (c-same (c-trG {S = λ i → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i tt} {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ B i tt x tt) reflᵉ p
                         pa (trF⊤ {S = λ i → ⊤} reflᵉ p) g)
                  (c-∘ (c-eq (ix-tab {suc zero} {suc m} {X.CS.FB' σ (fst sq) tt}
                                     (λ τ' → X.CS.cvL σ (fst sq) tt τ' (ix {suc zero} {suc m} {X.CS.FA' σ (fst sq) tt} Q τ')) τ)
                             (X.CS.cvL-c σ (fst sq) tt τ (ix {suc zero} {suc m} {X.CS.FA' σ (fst sq) tt} Q τ)))
                       (c-inv (c-co _ _))))
    where
      module X = CvP zero {Γ = Γ} {A} {B} e
      pa = trF-nd {S = λ i → ⊤} (λ i → LvlR.CL (sndᵉ Γ) i tt) reflᵉ p (LvlR.lab (sndᵉ Γ) σ (fst sq) τ)
      Q = snd (snd sq)
      g = coeᶠ (sndᵉ e (σ ⊙ᵉ τ) tt (LvlR.lab (sndᵉ Γ) σ (fst sq) τ) tt) (ix {suc zero} {suc m} {X.CS.FA' σ (fst sq) tt} Q τ)
  χcLL (suc k) {d} {Γ} {A} {B} e {m} σ sq τ p =
    pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ B₀ i)} {A = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
          {B = λ i c x → sndᵉ B i (fst c) x (snd c)} reflᵉ p pa
          (c-same (c-trG {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ B₀ i)} {T = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
                         {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ B i (fst c) x (snd c)) reflᵉ p pa
                         (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ B₀ i)} reflᵉ p) g)
                  (c-∘ (c-eq (ix-tab {suc (suc k)} {suc m} {X.CS.FB' σ s q'}
                                     (λ τ' → X.CS.cvL σ s q τ' (ix {suc (suc k)} {suc m} {X.CS.FA' σ s q} Q τ')) τ)
                             (X.CS.cvL-c σ s q τ (ix {suc (suc k)} {suc m} {X.CS.FA' σ s q} Q τ)))
                       (c-inv (c-co _ _))))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      module X = CvP (suc k) {Γ = Γ} {A} {B} e
      s = fst sq
      q = fst (snd sq)
      Q = snd (snd sq)
      q' = cvS (suc k) {Γ = Γ₀} {A₀} {B₀} (fstᵉ e) σ (LvlR.dec (sndᵉ Γ) σ s) q
      p₁ = fstP {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ B₀ i c} reflᵉ p
      pa = trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ B₀ i c} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p p₁
                   (LvlR.lab (sndᵉ Γ) σ s τ)
           ∙ᶠ trF-K {S = λ i → CS (suc k) Γ₀ i} (λ i c → LvlR.CL (sndᵉ Γ) i c) p₁ (LvlR.lab (sndᵉ Γ) σ s τ)
      g = coeᶠ (sndᵉ e (σ ⊙ᵉ τ) (res (suc k) Γ₀ σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                       (dres (suc k) Γ₀ A₀ σ τ (LvlR.dec (sndᵉ Γ) σ s) q))
               (ix {suc (suc k)} {suc m} {X.CS.FA' σ s q} Q τ)

------------------------------------------------------------------------
-- χc e ∘ ⟨t⟩ ≈s ⟨t′⟩, for coe e t ≈t t′.

wkχsmLc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (t : DSec (suc k) Γ A)
          (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
        → CoeOf (wkL k Γ B σ (cmS k (cm∘ k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t))) σ s)
                     (∘L k (χc (suc k) {Γ = Γ} {A} {B} e) (sm (suc k) Γ A t) σ s x))
                x
wkχsmLc zero    e t σ s x = cmk reflᶠ reflᶠ
wkχsmLc (suc k) e t σ s x = cmk reflᶠ reflᶠ

sndχsmLc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (t : DSec (suc k) Γ A)
           (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
         → CoeOf (sndΣ k Γ B σ (cmS k (cm∘ k (χc k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e)) (sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t))) σ s)
                      (∘L k (χc (suc k) {Γ = Γ} {A} {B} e) (sm (suc k) Γ A t) σ s x))
                 (sndᵉ t σ s x)
sndχsmLc zero    e t σ s x = c-co _ _
sndχsmLc (suc k) e t σ s x = c-co _ _

smχ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {t : DSec k Γ A} {t' : DSec k Γ B}
    → TeqH k {Γ = Γ} {A} {B} e t t' → Seq k (cm∘ k (χc k {Γ = Γ} {A} {B} e) (sm k Γ A t)) (sm k Γ B t')
smχ zero    e ht = record {}
smχ (suc k) {Γ = Γ} {A} {B} e {t} {t'} ht =
  seqΣ k (cm∘ (suc k) (χc (suc k) {Γ = Γ} {A} {B} e) (sm (suc k) Γ A t)) (sm (suc k) Γ B t')
    (smχ k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ B} (fstᵉ e) (fstᵉ ht))
    (λ σ s → reflᶠ)
    (λ σ s → c-eq (symᶠ (coeT-dsk (suc k) {Γ = Γ} {A} {B} e t σ s ∙ᶠ teq-dsk (suc k) ht σ s)) (cmk reflᶠ reflᶠ))
    (λ σ s x → c-∘ (wksmLc k Γ B t' σ s x) (c-inv (wkχsmLc k e t σ s x)))
    (λ σ s x → c-∘ (sndsmLc k Γ B t' σ s x)
                   (c-∘ (c-eq (symᶠ (sndᵉ ht σ s x)) (c-co _ _))
                        (c-∘ (coeTc k {Γ = Γ} {A} {B} e t σ s x) (c-inv (sndχsmLc k e t σ s x)))))
