{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into terms respects identity and composition, substitution
-- into types respects conversions, and weakening an extended substitution
-- forgets the added term.
--
-- These are the conversions []≈, [id]t, [∘]t, and wk∘, of the outer
-- language.
--
--   rxCv, rxCv-φ   Syntax.Base's []≈: Cv A B gives Cv (A [f]) (B [f]);
--                  labels by e's label path then rxCv-φ (cvS e ∘ φ f = φ f ∘
--                  cvS), which goes by induction on the level (natCoe moves
--                  cvS e along mS-dec);
--   idt, compt     t [id] ≈[ idT ] t and t [f ∘ g] ≈[ compT ] t [f] [g]:
--                  one c-same per label (c-sec along id-S / ∘-S);
--   wkPm           wk ∘ ⟨f , t⟩ ≈s f (skeleton maps judgmentally equal;
--                  labels by ∘Lc and wkpmLc, by cases).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; ΠTh ; ix ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; c-trF ; LvlM ; CMap ; cmS ;
                                    rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.SectionMaps using (pm ; pmL)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; wkL)
open import Cayley.Comparison.Model.BasedPaths using (c-sec)
open import Cayley.Comparison.Model.MapComposition using (idm ; id-S ; cm∘ ; ∘-S ; ∘Lc)
open import Cayley.Comparison.Model.Conversions.Base
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH)
open import Cayley.Comparison.Model.Conversions.Step01 using (idL-tr ; ∘L-tr ; idT ; compT)

------------------------------------------------------------------------
-- []≈.

mutual
  rxCv : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {A B : DTw k Γ} → Cv k Γ A B → Cv k Δ (rx k f A) (rx k f B)
  rxCv-φ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ}
           (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ) (q : DSk k Δ (rx k f A) σ s)
         → cvS k e σ (cmS k f σ s) (φ k f A σ s q) ≡ᶠ φ k f B σ s (cvS k (rxCv k f e) σ s q)

  rxCv zero    f e = ttᵉ
  rxCv (suc k) f {A} {B} e = rxCv k (fstᵉ f) (fstᵉ e) ,ᵉ
    (λ σ s x q → sndᵉ e σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x) (φ k (fstᵉ f) (fstᵉ A) σ s q)
                 ∙ᶠ apᶠ (sndᵉ B σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x)) (rxCv-φ k (fstᵉ f) (fstᵉ e) σ s q))

  rxCv-φ zero    f e σ s q = reflᶠ
  rxCv-φ (suc k) {d} {Δ} {Γ} f {A} {B} e {m} σ s (q , Q) =
    pairᶠ {B = λ r → ΠTh (suc k) (suc m) (Ce.FB' σ S r)} first
          (coe-tab (Ce.FB' σ S) first (λ τ → Ce.cvL σ S (RA.φ₁ σ s q) τ (ix {suc k} {suc m} {Ce.FA' σ S (RA.φ₁ σ s q)} QA τ))
           ∙ᶠ tab-cong {suc k} {suc m} {Ce.FB' σ S (RB.φ₁ σ s q')} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      f₀ = fstᵉ f
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      e₀ = fstᵉ e
      module M = LvlM (sndᵉ f)
      module LΔ = LvlR (sndᵉ Δ)
      module RA = RxStep k (rx k) (φ k) (φ-nat k) f A
      module RB = RxStep k (rx k) (φ k) (φ-nat k) f B
      module Ce = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B e₀ (sndᵉ e)
      r = rxCv (suc k) {Δ = Δ} {Γ} f {A} {B} e
      module Cr = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Δ} (rx (suc k) f A) (rx (suc k) f B) (fstᵉ r) (sndᵉ r)
      S = M.mS σ s
      QA = snd (φ (suc k) f A σ s (q , Q))
      q' = cvS k (rxCv k f₀ e₀) σ (LΔ.dec σ s) q
      Q' = snd (cvS (suc k) {Γ = Δ} {rx (suc k) f A} {rx (suc k) f B} r σ s (q , Q))
      first : cvS k e₀ σ (LvlR.dec (sndᵉ Γ) σ S) (RA.φ₁ σ s q) ≡ᶠ RB.φ₁ σ s q'
      first =  natCoe (DSk k Γ₀ A₀ σ) (DSk k Γ₀ B₀ σ) (cvS k e₀ σ) (symᶠ (M.mS-dec σ s)) (φ k f₀ A₀ σ (LΔ.dec σ s) q)
            ∙ᶠ apᶠ (coeᶠ (apᶠ (DSk k Γ₀ B₀ σ) (symᶠ (M.mS-dec σ s)))) (rxCv-φ k f₀ e₀ σ (LΔ.dec σ s) q)
      pt : (τ : Thᵉ (suc k) (suc m))
         → coeᶠ (apᶠ (λ r' → Ce.FB' σ S r' τ) first)
                (Ce.cvL σ S (RA.φ₁ σ s q) τ (ix {suc k} {suc m} {Ce.FA' σ S (RA.φ₁ σ s q)} QA τ))
           ≡ᶠ RB.φL σ s q' τ (ix {suc k} {suc m} {RB.QF σ s q'} Q' τ)
      pt τ = c-same
        (c-∘ (c-co _ _)
             (c-∘ (Ce.cvL-c σ S (RA.φ₁ σ s q) τ (ix {suc k} {suc m} {Ce.FA' σ S (RA.φ₁ σ s q)} QA τ))
                  (c-eq (ix-tab {suc k} {suc m} {RA.GΓ σ S (RA.φ₁ σ s q)}
                                (λ τ' → RA.φL σ s q τ' (ix {suc k} {suc m} {RA.QF σ s q} Q τ')) τ)
                        (RA.φL-c σ s q τ (ix {suc k} {suc m} {RA.QF σ s q} Q τ)))))
        (c-∘ (RB.φL-c σ s q' τ (ix {suc k} {suc m} {RB.QF σ s q'} Q' τ))
             (c-eq (ix-tab {suc k} {suc m} {Cr.FB' σ s q'} (λ τ' → Cr.cvL σ s q τ' (ix {suc k} {suc m} {Cr.FA' σ s q} Q τ')) τ)
                   (Cr.cvL-c σ s q τ (ix {suc k} {suc m} {Cr.FA' σ s q} Q τ))))

------------------------------------------------------------------------
-- [id]t and [∘]t.

idt : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (t : DSec k Γ A) → TeqH k (idT k Γ A) (tx k (idm k Γ) A t) t
idt zero    Γ A t = record {}
idt (suc k) Γ A t = idt k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _))))
     (c-sec {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
            (λ i c y → sndᵉ A i c y (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) i c)) (sndᵉ t)
            reflᵉ (id-S k (fstᵉ Γ) σ s) (idL-tr k Γ σ s x)))

compt : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (A : DTw k Γ) (t : DSec k Γ A)
      → TeqH k (compT k f g A) (tx k (cm∘ k f g) A t) (tx k g (rx k f A) (tx k f A t))
compt zero    f g A t = record {}
compt (suc k) {Γ = Γ} f g A t = compt k (fstᵉ f) (fstᵉ g) (fstᵉ A) (fstᵉ t) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _))))
     (c-∘ (c-co _ _) (c-∘ (c-co _ _)
          (c-sec {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
                 (λ i c y → sndᵉ A i c y (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) i c)) (sndᵉ t)
                 reflᵉ (∘-S k (fstᵉ f) (fstᵉ g) σ s) (∘L-tr k f g σ s x)))))

------------------------------------------------------------------------
-- wk ∘ ⟨f , t⟩ ≈s f.

wkpmLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Δ (rx (suc k) f A))
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
       → CoeOf (wkL k Γ A σ (cmS k (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t)) σ s) (pmL k f A t σ s x)) (LvlM.mL (sndᵉ f) σ s x)
wkpmLc zero    f A t σ s x = cmk reflᶠ reflᶠ
wkpmLc (suc k) f A t σ s x = cmk reflᶠ reflᶠ

wkPm : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (t : DSec k Δ (rx k f A))
     → Seq k (cm∘ k (wkm k Γ A) (pm k f A t)) f
wkPm zero    f A t = record {}
wkPm (suc k) {Γ = Γ} f A t = wkPm k (fstᵉ f) (fstᵉ A) (fstᵉ t) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x → c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _)
                                (c-∘ (∘Lc k (wkm (suc k) Γ A) (pm (suc k) f A t) σ s x) (wkpmLc k f A t σ s x)))
                           (cmk reflᶠ reflᶠ) }
