{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversion rules for substitutions extended by an object, and for
-- lifting under an object binder.
--
-- These are the conversions wko∘,o, ,o∘, ηo, ↑o-def, and ,oC of the outer
-- language.  Objects are maps into 𝕆 = ε ▷ O, and σ ,o a = ⟨σ, tA σ a⟩
-- (Model.ObjectPairing), so each rule is a rule of Conversions.Step03 with a
-- term relation for tA:
--
--   tAc, txc, coeTc
--                  the labels of tA σ a, t [f] and coe e t as coercions of
--                  a's O-label, t's label at (f s , mL x), and t's label
--                  (stated, so that chains of them infer; used below and
--                  in Conversions.Step05 and Conversions.Step06);
--   oL∘Lc, oLupLc  by-cases coercion witnesses for oL at ∘L and upL;
--   tAC            tA σ a ≈[ [≈s] ] tA σ' a along σ ≈s σ';
--   tA∘            coe e ((tA σ a) [τ]) ≈ tA (σ ∘ τ) (a ∘ τ);
--   vz-tA          vz ≈ tA wk oz (oz = ! ↑);
--   each one c-same per label, against oL of a's label;
--   wkoPmo, pmoC, pmo∘, ηo, upoDef
--                  the rules: wkPm, pmC, seq-trans of pm∘ and pmC, of ηs
--                  and pmC, and seq-refl (↑o is (σ ∘ wko) ,o oz by
--                  definition).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step04 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; CLΣ ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-same ; LvlM ; CMap ; cmS ; rx ; !m)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; ∘L ; upm ; upL)
open import Cayley.Comparison.Model.ObjectPairing using (oL ; tA ; pmo ; upo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-trans)
open import Cayley.Comparison.Model.Conversions.Step02 using (wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; vzLs ; pmC ; pm∘ ; ηs)

------------------------------------------------------------------------
-- Labels as coercions (stated, so that chains of them infer).

tAc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (O : DTw (suc k) (ε (suc k) {d})) (f : CMap (suc k) Δ Γ)
      (a : CMap (suc k) Δ (ext (suc k) (ε (suc k)) O)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ)
      (x : LvlR.CL (sndᵉ Δ) σ s)
    → CoeOf (sndᵉ (tA (suc k) O f a) σ s x) (oL k O σ (cmS k (fstᵉ a) σ s) (LvlM.mL (sndᵉ a) σ s x))
tAc k O f a σ s x = c-co _ _

txc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A)
      (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
    → CoeOf (sndᵉ (tx (suc k) f A t) σ s x) (sndᵉ t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))
txc k f A t σ s x = c-co _ _

coeTc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A B : DTw (suc k) Γ} (e : Cv (suc k) Γ A B) (t : DSec (suc k) Γ A)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
      → CoeOf (sndᵉ (coeT (suc k) {Γ = Γ} {A} {B} e t) σ s x) (sndᵉ t σ s x)
coeTc k e t σ s x = c-∘ (c-co _ _) (c-co _ _)

------------------------------------------------------------------------
-- oL at composites and lifts, by cases.

oL∘Lc : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ : CTw (suc k) d} (O : DTw (suc k) (ε (suc k) {d}))
        (a : CMap (suc k) Δ (ext (suc k) (ε (suc k)) O)) (g : CMap (suc k) Θ Δ)
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
      → CoeOf (oL k O σ (cmS k (cm∘ k (fstᵉ a) (fstᵉ g)) σ s) (∘L k a g σ s x))
              (oL k O σ (cmS k (fstᵉ a) σ (cmS k (fstᵉ g) σ s)) (LvlM.mL (sndᵉ a) σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)))
oL∘Lc zero    O a g σ s x = cmk reflᶠ reflᶠ
oL∘Lc (suc k) O a g σ s x = cmk reflᶠ reflᶠ

oLupLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (O : DTw (suc k) (ε (suc k) {d})) (σ : Thᵉ (suc k) (suc d))
         (c : CS k (ext k (fstᵉ Γ) (rx k (!m k (fstᵉ Γ)) (fstᵉ O))) σ) (y : CLΣ k Γ (rx (suc k) (!m (suc k) Γ) O) σ c)
       → CoeOf (oL k O σ (cmS k (upm k (!m k (fstᵉ Γ)) (fstᵉ O)) σ c) (upL k (!m (suc k) Γ) O σ c y))
               (sndΣ k Γ (rx (suc k) (!m (suc k) Γ) O) σ c y)
oLupLc zero    Γ O σ c y = cmk reflᶠ reflᶠ
oLupLc (suc k) Γ O σ c y = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Term relations for tA.

tAC : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) {f g : CMap k Δ Γ} (h : Seq k f g)
      (a : CMap k Δ (ext k (ε k) O))
    → TeqH k (rxEq k h (rx k (!m k Γ) O)) (tA k O f a) (tA k O g a)
tAC zero    O h a = record {}
tAC (suc k) O h a = tAC k (fstᵉ O) (fstᵉ h) (fstᵉ a) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _)))) (c-co _ _))

tA∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
      (g : CMap k Θ Δ) (e : Cv k Θ (rx k g (rx k f (rx k (!m k Γ) O))) (rx k (cm∘ k f g) (rx k (!m k Γ) O)))
    → TeqH k (rxEq k (seq-refl k (cm∘ k f g)) (rx k (!m k Γ) O))
             (coeT k e (tx k g (rx k f (rx k (!m k Γ) O)) (tA k O f a))) (tA k O (cm∘ k f g) (cm∘ k a g))
tA∘ zero    O f a g e = record {}
tA∘ (suc k) {Θ = Θ} {Γ = Γ} O f a g e = tA∘ k (fstᵉ O) (fstᵉ f) (fstᵉ a) (fstᵉ g) (fstᵉ e) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _)
                         (c-∘ (coeTc k {Γ = Θ} {Bfg} {Bfg} (rxEq (suc k) (seq-refl (suc k) (cm∘ (suc k) f g)) B) X σ s x)
                              (c-∘ (coeTc k {Γ = Θ} {rx (suc k) g Bf} {Bfg} e T σ s x)
                                   (c-∘ (txc k g Bf (tA (suc k) O f a) σ s x)
                                        (tAc k O f a σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x))))))
                    (c-∘ (tAc k O (cm∘ (suc k) f g) (cm∘ (suc k) a g) σ s x) (oL∘Lc k O a g σ s x)))
  where
    B = rx (suc k) (!m (suc k) Γ) O
    Bf = rx (suc k) f B
    Bfg = rx (suc k) (cm∘ (suc k) f g) B
    T = tx (suc k) g Bf (tA (suc k) O f a)
    X = coeT (suc k) {Γ = Θ} {rx (suc k) g Bf} {Bfg} e T

vz-tA : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (O : DTw k (ε k {d}))
      → TeqH k (rxEq k (seq-refl k (wkm k Γ (rx k (!m k Γ) O))) (rx k (!m k Γ) O))
               (vz k Γ (rx k (!m k Γ) O)) (tA k O (wkm k Γ (rx k (!m k Γ) O)) (upm k (!m k Γ) O))
vz-tA zero    Γ O = record {}
vz-tA (suc k) Γ O = vz-tA k (fstᵉ Γ) (fstᵉ O) ,ᵉ
  (λ σ c y → c-same (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-∘ (c-co _ _) (vzLs k Γ (rx (suc k) (!m (suc k) Γ) O) σ c y))))
                    (c-∘ (c-co _ _) (oLupLc k Γ O σ c y)))

------------------------------------------------------------------------
-- The rules.

-- wko ∘ (σ ,o a) ≈s σ.
wkoPmo : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
       → Seq k (cm∘ k (wkm k Γ (rx k (!m k Γ) O)) (pmo k O f a)) f
wkoPmo k {Γ = Γ} O f a = wkPm k f (rx k (!m k Γ) O) (tA k O f a)

-- ,oC : σ ≈s σ' → (σ ,o a) ≈s (σ' ,o a).
pmoC : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) {f g : CMap k Δ Γ} (h : Seq k f g)
       (a : CMap k Δ (ext k (ε k) O)) → Seq k (pmo k O f a) (pmo k O g a)
pmoC k {Γ = Γ} O h a = pmC k h (rx k (!m k Γ) O) (tAC k O h a)

-- ,o∘ : (σ ,o a) ∘ τ ≈s (σ ∘ τ) ,o (a [ τ ]o).
pmo∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (a : CMap k Δ (ext k (ε k) O))
       (g : CMap k Θ Δ) → Seq k (cm∘ k (pmo k O f a) g) (pmo k O (cm∘ k f g) (cm∘ k a g))
pmo∘ k {Γ = Γ} O f a g =
  seq-trans k (pm∘ k f B (tA k O f a) g e) (pmC k (seq-refl k (cm∘ k f g)) B (tA∘ k O f a g e))
  where
    B = rx k (!m k Γ) O
    e = cv-sym k (compT k f g B)

-- ηo : id ≈s (wko ,o oz).
ηo : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (O : DTw k (ε k {d}))
   → Seq k (idm k (ext k Γ (rx k (!m k Γ) O))) (pmo k O (wkm k Γ (rx k (!m k Γ) O)) (upm k (!m k Γ) O))
ηo k Γ O = seq-trans k (ηs k Γ B) (pmC k (seq-refl k (wkm k Γ B)) B (vz-tA k Γ O))
  where B = rx k (!m k Γ) O

-- ↑o-def : σ ↑o ≈s (σ ∘ wko) ,o oz, by definition.
upoDef : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
       → Seq k (upo k O f) (pmo k O (cm∘ k f (wkm k Δ (rx k (!m k Δ) O))) (upm k (!m k Δ) O))
upoDef k O f = seq-refl k (upo k O f)
