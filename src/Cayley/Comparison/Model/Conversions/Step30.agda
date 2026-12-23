{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Substitution into a Π-type over objects is the Π-type of the substituted
-- codomain, the conversion Πo[].
--
-- Πo B is Π (O [!]) B, so Πo[] is Π[] (Conversions.Step24.ΠSub) followed by
-- ΠC (Conversions.Step25) along dcO:
--
--   dcO O f        O [!] [f] ≈ O [!] : [∘]T⁻¹, then reindexing along
--                  ! ∘ f ≈s ! (εη);
--   hsq O f dc     f ↑ ≈s f ↑o ∘ ⟨ wk , coe ([]≈ dc) vz ⟩, for any dc (in
--                  the codomain's conversion, [≈s]T then [∘]T): ↑-def, then
--                  ,C along a term relation (vzO), then ,o∘ and ,oC along (f
--                  ∘ wko) ∘ χ ≈s f ∘ wk (∘assoc, ∘C, wkPm);
--   vzO O f dc     coe ([∘]T⁻¹) vz ≈ tA (f ∘ wk) (oz ∘ χ): one c-same per
--                  label, both sides coercions of the variable's
--                  A-label (coeTc, vzLs; tAc, oL∘Lc, oLupLc, sndpmLc).
--
--   ΠoSub O f B    Πo[] : Cv ((Πo B) [f]) (Πo (B [f ↑o])).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step30 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; CLΣ ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-same ; LvlM ; CMap ; cmS ; rx ; !m)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Pi using (ΠT)
open import Cayley.Comparison.Model.ObjectPairing using (tA ; upo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; rxEq ; TeqH)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-sym ; seq-trans ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; sndpmLc ; vzLs ; pmC ; upDef ; ∘C ; εη)
open import Cayley.Comparison.Model.Conversions.Step04 using (tAc ; coeTc ; oL∘Lc ; oLupLc ; pmo∘ ; pmoC)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠSub)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm ; ΠC)

------------------------------------------------------------------------
-- O [!] [f] ≈ O [!], and χ := ⟨ wk , coe ([]≈ dcO) vz ⟩.

dcO : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
    → Cv k Δ (rx k f (rx k (!m k Γ) O)) (rx k (!m k Δ) O)
dcO k {Δ = Δ} {Γ} O f =
  cv-trans k {Γ = Δ} {rx k f (rx k (!m k Γ) O)} {rx k (cm∘ k (!m k Γ) f) O} {rx k (!m k Δ) O}
    (cv-sym k {Γ = Δ} {rx k (cm∘ k (!m k Γ) f) O} {rx k f (rx k (!m k Γ) O)} (compT k (!m k Γ) f O))
    (rxEq k (εη k (cm∘ k (!m k Γ) f)) O)

χO : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
   → CMap k (ext k Δ (rx k f (rx k (!m k Γ) O))) (ext k Δ (rx k (!m k Δ) O))
χO k {Δ = Δ} {Γ} O f = χm k {Γ = Δ} {rx k f (rx k (!m k Γ) O)} {rx k (!m k Δ) O} (dcO k O f)

------------------------------------------------------------------------
-- The term relation: coe ([∘]T⁻¹) vz ≈ tA (f ∘ wk) (oz ∘ χ).  Its terms
-- are named in VzD, at every level, so that the goal at a label and the
-- lemmas below share their heads: with where-bound names in their place
-- the checker normalised both sides under sndᵉ (48 s against 0.4 s).

module VzD (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
           (dc : Cv k Δ (rx k f (rx k (!m k Γ) O)) (rx k (!m k Δ) O)) where

  B = rx k (!m k Γ) O
  BΔ = rx k (!m k Δ) O
  Bf = rx k f B
  W = wkm k Δ Bf
  Wf = cm∘ k f W
  V = vz k Δ Bf
  e₁ : Cv k (ext k Δ Bf) (rx k W Bf) (rx k Wf B)
  e₁ = cv-sym k {Γ = ext k Δ Bf} {rx k Wf B} {rx k W Bf} (compT k f W B)
  T₁ : DSec k (ext k Δ Bf) (rx k Wf B)
  T₁ = coeT k {Γ = ext k Δ Bf} {rx k W Bf} {rx k Wf B} e₁ V
  E : Cv k (ext k Δ Bf) (rx k Wf B) (rx k Wf B)
  E = rxEq k (seq-refl k Wf) B
  t : DSec k (ext k Δ Bf) (rx k W BΔ)
  t = coeT k {Γ = ext k Δ Bf} {rx k W Bf} {rx k W BΔ} (rxCv k W {Bf} {BΔ} dc) V
  χ : CMap k (ext k Δ Bf) (ext k Δ BΔ)
  χ = χm k {Γ = Δ} {Bf} {BΔ} dc
  oz : CMap k (ext k Δ BΔ) (ext k (ε k) O)
  oz = upm k (!m k Δ) O
  T' : DSec k (ext k Δ Bf) (rx k Wf B)
  T' = tA k O Wf (cm∘ k oz χ)

-- The two sides of each label, as coercions of the variable's label.
module VzL (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (O : DTw (suc k) (ε (suc k) {d})) (f : CMap (suc k) Δ Γ)
           (dc : Cv (suc k) Δ (rx (suc k) f (rx (suc k) (!m (suc k) Γ) O)) (rx (suc k) (!m (suc k) Δ) O)) where

  open VzD (suc k) {Δ = Δ} {Γ} O f dc

  Lc : (σ : Thᵉ (suc k) (suc d)) (s : CS k (ext k (fstᵉ Δ) (fstᵉ Bf)) σ) (x : CLΣ k Δ Bf σ s)
     → CoeOf (sndᵉ (coeT (suc k) {Γ = ext (suc k) Δ Bf} {rx (suc k) Wf B} {rx (suc k) Wf B} E T₁) σ s x) (sndΣ k Δ Bf σ s x)
  Lc σ s x =
    c-∘ (coeTc k {Γ = ext (suc k) Δ Bf} {rx (suc k) Wf B} {rx (suc k) Wf B} E T₁ σ s x)
        (c-∘ (coeTc k {Γ = ext (suc k) Δ Bf} {rx (suc k) W Bf} {rx (suc k) Wf B} e₁ V σ s x)
             (vzLs k Δ Bf σ s x))

  Rc : (σ : Thᵉ (suc k) (suc d)) (s : CS k (ext k (fstᵉ Δ) (fstᵉ Bf)) σ) (x : CLΣ k Δ Bf σ s)
     → CoeOf (sndᵉ T' σ s x) (sndΣ k Δ Bf σ s x)
  Rc σ s x =
    c-∘ (tAc k O Wf (cm∘ (suc k) oz χ) σ s x)
        (c-∘ (oL∘Lc k O oz χ σ s x)
             (c-∘ (oLupLc k Δ O σ (cmS k (fstᵉ χ) σ s) (LvlM.mL (sndᵉ χ) σ s x))
                  (c-∘ (sndpmLc k W BΔ t σ s x)
                       (c-∘ (coeTc k {Γ = ext (suc k) Δ Bf} {rx (suc k) W Bf} {rx (suc k) W BΔ} (rxCv (suc k) W {Bf} {BΔ} dc) V σ s x)
                            (vzLs k Δ Bf σ s x)))))

vzO : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
      (dc : Cv k Δ (rx k f (rx k (!m k Γ) O)) (rx k (!m k Δ) O))
    → TeqH k {Γ = ext k Δ (VzD.Bf k O f dc)} {rx k (VzD.Wf k O f dc) (VzD.B k O f dc)} {rx k (VzD.Wf k O f dc) (VzD.B k O f dc)}
           (VzD.E k O f dc) (VzD.T₁ k O f dc) (VzD.T' k O f dc)
vzO zero    O f dc = record {}
vzO (suc k) {Δ = Δ} {Γ} O f dc = vzO k (fstᵉ O) (fstᵉ f) (fstᵉ dc) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (VzL.Lc k {Δ = Δ} {Γ} O f dc σ s x)) (VzL.Rc k {Δ = Δ} {Γ} O f dc σ s x))

------------------------------------------------------------------------
-- f ↑ ≈s f ↑o ∘ χ.

hsq : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
      (dc : Cv k Δ (rx k f (rx k (!m k Γ) O)) (rx k (!m k Δ) O))
    → Seq k (upm k f (rx k (!m k Γ) O)) (cm∘ k (upo k O f) (χm k {Γ = Δ} {rx k f (rx k (!m k Γ) O)} {rx k (!m k Δ) O} dc))
hsq k {Δ = Δ} {Γ} O f dc =
  seq-trans k (upDef k f B e₁)
    (seq-trans k (pmC k (seq-refl k Wf) B (vzO k O f dc))
      (seq-sym k (seq-trans k (pmo∘ k O (cm∘ k f wko) oz χ)
                              (pmoC k O (seq-trans k (∘assoc k f wko χ) (∘C k (seq-refl k f) (wkPm k W BΔ t))) (cm∘ k oz χ)))))
  where
    open VzD k {Δ = Δ} {Γ} O f dc
    wko = wkm k Δ BΔ

------------------------------------------------------------------------
-- Πo[].

ΠoSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (B : DTw k (ext k Γ (rx k (!m k Γ) O)))
      → Cv k Δ (rx k f (ΠT k Γ (rx k (!m k Γ) O) B)) (ΠT k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B))
ΠoSub k {Δ = Δ} {Γ} O f B =
  cv-trans k {Γ = Δ} {rx k f (ΠT k Γ BΓ B)} {ΠT k Δ Bf (rx k (upm k f BΓ) B)} {ΠT k Δ BΔ (rx k (upo k O f) B)}
    (ΠSub k f BΓ B)
    (ΠC k {Γ = Δ} {Bf} {BΔ} (rx k (upm k f BΓ) B) (rx k (upo k O f) B) (dcO k O f)
        (cv-trans k {Γ = ext k Δ Bf} {rx k (upm k f BΓ) B} {rx k (cm∘ k (upo k O f) (χO k O f)) B}
                  {rx k (χO k O f) (rx k (upo k O f) B)}
                  (rxEq k (hsq k O f (dcO k O f)) B) (compT k (upo k O f) (χO k O f) B)))
  where
    BΓ = rx k (!m k Γ) O
    BΔ = rx k (!m k Δ) O
    Bf = rx k f BΓ
