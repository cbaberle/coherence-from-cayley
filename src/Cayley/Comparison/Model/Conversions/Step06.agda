{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Extending a substitution by an object respects conversion of the object,
-- and the variable for objects reads the object back.
--
-- Syntax.Base states ,o∘ at the computed object a [τ]o, which the model
-- interprets only up to ≈s of the composite a ∘ τ (objects are maps into 𝕆,
-- Model.ClausesObjects).  So besides Conversions.Step04.pmoC, the congruence
-- of ,o in the map, we need its congruence in the object, and the rule oz ∘
-- (σ ,o a) ≈s a for the object-substitution lemma itself:
--
--   tACo      tA f a ≈t tA f a′ for a ≈s a′: one c-same per label, both
--             sides coercions of a's O-label (tAc; c-app along seq-S,
--             then a's label path mLp);
--   pmoCo     (f ,o a) ≈s (f ,o a′): pmC along seq-refl;
--   ozPmo     oz ∘ (f ,o a) ≈s a, for the interpretation of Syntax.Base's
--             object substitution (⟦x⟧ ∘ ⟦σ⟧ ≈s ⟦x [σ]o⟧, at oz [σ ,o a]o
--             and oz [σ ↑o]o): both sides are rewritten to ⟨!, t⟩ by rules
--             (↑-def, ,∘, εη, ,C; η, id∘), and the two second components
--             are related by one c-same per label (ozRel: both coercions
--             of a's O-label, through vz, ⟨f, tA f a⟩'s second label, and
--             tA's; oLs: oL is the second label of 𝕆, by cases).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; εpt ; ext ; CLΣ ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx ; !m)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz ; tx)
open import Cayley.Comparison.Model.MapComposition using (c-app ; cm∘ ; upm)
open import Cayley.Comparison.Model.ObjectPairing using (oB ; oL ; tA ; pmo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; TeqH ; Seq ; seq-S ; LvlEq ; rxEq ; teq-refl ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-trans ; seq-sym ; id∘)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; vzLs ; sndpmLc ; pmC ; pm∘ ; ηs ; upDef ; ∘C ; εη)
open import Cayley.Comparison.Model.Conversions.Step04 using (tAc ; txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (coe-refl′)

tACo : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
       {a a' : CMap k Δ (ext k (ε k) O)} → Seq k a a'
     → Teq k {Γ = Δ} {rx k f (rx k (!m k Γ) O)} (tA k O f a) (tA k O f a')
tACo zero    O f h = record {}
tACo (suc k) {Δ = Δ} {Γ} O f {a} {a'} h = tACo k (fstᵉ O) (fstᵉ f) (fstᵉ h) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _) (tAc k O f a σ s x))
     (c-∘ (tAc k O f a' σ s x)
          (c-eq (apᶠ (oL k O σ (cmS k (fstᵉ a') σ s)) (symᶠ (LvlEq.mLp (sndᵉ h) σ s x)))
                (c-app {S = λ i → CS k (ext k (ε k) (fstᵉ O)) i} (λ i c → CLΣ k (ε (suc k)) O i c)
                       (λ i c → sndᵉ O i (εpt k i) tt (oB k (fstᵉ O) i c)) (oL k O σ)
                       (seq-S k (fstᵉ h) σ s) (LvlM.mL (sndᵉ a) σ s x)))))

pmoCo : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
        {a a' : CMap k Δ (ext k (ε k) O)} → Seq k a a' → Seq k (pmo k O f a) (pmo k O f a')
pmoCo k {Δ = Δ} {Γ} O f {a} {a'} h =
  pmC k (seq-refl k f) B {tA k O f a} {tA k O f a'}
      (teq-trans k (coe-refl′ k (rxEq k (seq-refl k f) B) (tA k O f a)) (tACo k O f h))
  where B = rx k (!m k Γ) O

------------------------------------------------------------------------
-- oz ∘ (f ,o a) ≈s a.

oLs : (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) (σ : Thᵉ (suc k) (suc d))
      (c : CS k (ext k (ε k) (fstᵉ O)) σ) (y : CLΣ k (ε (suc k)) O σ c)
    → CoeOf (oL k O σ c y) (sndΣ k (ε (suc k)) O σ c y)
oLs zero    O σ c y = cmk reflᶠ reflᶠ
oLs (suc k) O σ c y = cmk reflᶠ reflᶠ

-- The terms, named once.
module OZ (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O)) where
  B = rx k (!m k Γ) O
  W = wkm k Γ B
  mw = cm∘ k (!m k Γ) W
  p = pmo k O f a
  e₁ : Cv k (ext k Γ B) (rx k W B) (rx k mw O)
  e₁ = cv-sym k {Γ = ext k Γ B} {rx k mw O} {rx k W B} (compT k (!m k Γ) W O)
  t₀ : DSec k (ext k Γ B) (rx k mw O)
  t₀ = coeT k {Γ = ext k Γ B} {rx k W B} {rx k mw O} e₁ (vz k Γ B)
  mwp = cm∘ k mw p
  e₂ : Cv k Δ (rx k p (rx k mw O)) (rx k mwp O)
  e₂ = cv-sym k {Γ = Δ} {rx k mwp O} {rx k p (rx k mw O)} (compT k mw p O)
  T₀ = tx k p (rx k mw O) t₀
  t₁ : DSec k Δ (rx k mwp O)
  t₁ = coeT k {Γ = Δ} {rx k p (rx k mw O)} {rx k mwp O} e₂ T₀
  E₄ : Cv k Δ (rx k mwp O) (rx k (!m k Δ) O)
  E₄ = rxEq k (εη k mwp) O
  Wo = wkm k (ε k) O
  V = vz k (ε k) O
  X = tx k a (rx k Wo O) V
  wa = cm∘ k Wo a
  e₃ : Cv k Δ (rx k a (rx k Wo O)) (rx k wa O)
  e₃ = cv-sym k {Γ = Δ} {rx k wa O} {rx k a (rx k Wo O)} (compT k Wo a O)
  X₃ = coeT k {Γ = Δ} {rx k a (rx k Wo O)} {rx k wa O} e₃ X
  E₈ : Cv k Δ (rx k wa O) (rx k (!m k Δ) O)
  E₈ = rxEq k (εη k wa) O
  t₂ : DSec k Δ (rx k (!m k Δ) O)
  t₂ = coeT k {Γ = Δ} {rx k wa O} {rx k (!m k Δ) O} E₈ X₃

module OZL (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (O : DTw (suc k) (ε (suc k) {d})) (f : CMap (suc k) Δ Γ)
           (a : CMap (suc k) Δ (ext (suc k) (ε (suc k)) O))
           (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s) where
  open OZ (suc k) {Δ = Δ} {Γ} O f a
  c = cmS k (fstᵉ p) σ s
  y = LvlM.mL (sndᵉ p) σ s x
  ca = cmS k (fstᵉ a) σ s
  ya = LvlM.mL (sndᵉ a) σ s x

  Lc : CoeOf (sndᵉ (coeT (suc k) {Γ = Δ} {rx (suc k) mwp O} {rx (suc k) (!m (suc k) Δ) O} E₄ t₁) σ s x) (oL k O σ ca ya)
  Lc =
    c-∘ (coeTc k {Γ = Δ} {rx (suc k) mwp O} {rx (suc k) (!m (suc k) Δ) O} E₄ t₁ σ s x)
     (c-∘ (coeTc k {Γ = Δ} {rx (suc k) p (rx (suc k) mw O)} {rx (suc k) mwp O} e₂ T₀ σ s x)
      (c-∘ (txc k p (rx (suc k) mw O) t₀ σ s x)
       (c-∘ (coeTc k {Γ = ext (suc k) Γ B} {rx (suc k) W B} {rx (suc k) mw O} e₁ (vz (suc k) Γ B) σ c y)
        (c-∘ (vzLs k Γ B σ c y)
         (c-∘ (sndpmLc k f B (tA (suc k) O f a) σ s x)
              (tAc k O f a σ s x))))))

  Rc : CoeOf (sndᵉ t₂ σ s x) (oL k O σ ca ya)
  Rc =
    c-∘ (coeTc k {Γ = Δ} {rx (suc k) wa O} {rx (suc k) (!m (suc k) Δ) O} E₈ X₃ σ s x)
     (c-∘ (coeTc k {Γ = Δ} {rx (suc k) a (rx (suc k) Wo O)} {rx (suc k) wa O} e₃ X σ s x)
      (c-∘ (txc k a (rx (suc k) Wo O) V σ s x)
       (c-∘ (vzLs k (ε (suc k)) O σ ca ya)
            (c-inv (oLs k O σ ca ya)))))

ozRel : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
      → TeqH k {Γ = Δ} {rx k (OZ.mwp k O f a) O} {rx k (!m k Δ) O} (OZ.E₄ k O f a) (OZ.t₁ k O f a) (OZ.t₂ k O f a)
ozRel zero    O f a = record {}
ozRel (suc k) {Δ = Δ} {Γ} O f a = ozRel k (fstᵉ O) (fstᵉ f) (fstᵉ a) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (OZL.Lc k {Δ = Δ} {Γ} O f a σ s x)) (OZL.Rc k {Δ = Δ} {Γ} O f a σ s x))

ozPmo : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
      → Seq k (cm∘ k (upm k (!m k Γ) O) (pmo k O f a)) a
ozPmo k {Δ = Δ} {Γ} O f a =
  seq-trans k (∘C k (upDef k (!m k Γ) O e₁) (seq-refl k p))
    (seq-trans k (pm∘ k mw O t₀ p e₂)
      (seq-trans k (pmC k (εη k mwp) O {t₁} {t₂} (ozRel k O f a))
        (seq-sym k
          (seq-trans k (seq-sym k (id∘ k a))
            (seq-trans k (∘C k (ηs k (ε k) O) (seq-refl k a))
              (seq-trans k (pm∘ k Wo O V a e₃)
                (pmC k (εη k wa) O {X₃} {t₂} (teq-refl k t₂))))))))
  where open OZ k {Δ = Δ} {Γ} O f a
