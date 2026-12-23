{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Arrow types commute with substitution and respect conversion of their
-- endpoints, the conversions hom[] and homC.
--
-- Objects are maps into 𝕆 (Model.ClausesObjects.ObjM), a [σ]o is a ∘ σ, and
-- hom a b := H [⟨a , b⟩] over 𝕆 × 𝕆.  So both rules are reindexings of
-- H along related maps:
--
--   c-×            a pair of coercions is a coercion of the pair;
--   pr∘, prLc      ⟨a , b⟩ ∘ g ≈s ⟨a ∘ g , b ∘ g⟩: the skeleton maps agree
--                  judgmentally at every successor level, labels by one
--                  c-same (prLc: both label maps, read by cases on the
--                  level, are the same pair);
--   prC, prCc      ⟨a , b⟩ ≈s ⟨a′ , b′⟩ from a ≈s a′ and b ≈s b′ (labels
--                  by c-× of the two label paths, by cases on the level);
--   homSub         hom[] : Cv (H [⟨a, b⟩] [g]) (H [⟨a ∘ g, b ∘ g⟩]),
--                  the sym of [∘]T then rxEq along pr∘ (cv-trans);
--   homC           homC : Cv (H [⟨a, b⟩]) (H [⟨a′, b′⟩]), rxEq along
--                  prC.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step33 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; reflᶠ ; symᶠ ; ap₂ᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-∘ ; c-eq ; c-same ; c-trF ; LvlM ; CMap ; cmS ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod ; prL ; pr ; prML)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; ∘Lc)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (LvlEq ; Seq ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT)

------------------------------------------------------------------------
-- Pairs of coercions.

c-× : {A A' B B' : Set} {u : A} {u' : A'} {v : B} {v' : B'} → CoeOf u' u → CoeOf v' v
    → CoeOf {A × B} {A' × B'} (u' , v') (u , v)
c-× (cmk reflᶠ e) (cmk reflᶠ e') = cmk reflᶠ (ap₂ᶠ _,_ e e')

------------------------------------------------------------------------
-- ⟨a , b⟩ ∘ g ≈s ⟨a ∘ g , b ∘ g⟩.

prLc : (k : ℕᵉ) {d : ℕᵉ} {Θ Ξ Γ₁ Γ₂ : CTw (suc k) d} (a : CMap (suc k) Ξ Γ₁) (b : CMap (suc k) Ξ Γ₂) (g : CMap (suc k) Θ Ξ)
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
     → CoeOf (prML k (cm∘ (suc k) a g) (cm∘ (suc k) b g) σ s x)
             (prML k a b σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x))
prLc zero    a b g σ s x = cmk reflᶠ reflᶠ
prLc (suc k) a b g σ s x = cmk reflᶠ reflᶠ

pr∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Ξ Γ₁ Γ₂ : CTw k d} (a : CMap k Ξ Γ₁) (b : CMap k Ξ Γ₂) (g : CMap k Θ Ξ)
    → Seq k (cm∘ k (pr k a b) g) (pr k (cm∘ k a g) (cm∘ k b g))
pr∘ zero    a b g = record {}
pr∘ (suc k) {Γ₁ = Γ₁} {Γ₂} a b g = pr∘ k (fstᵉ a) (fstᵉ b) (fstᵉ g) ,ᵉ record
  { mSp = λ σ s → reflᶠ
  ; mLp = λ σ s x → c-same
      (c-∘ (c-trF {S = λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → LvlR.CL (prL k Γ₁ Γ₂) i c) reflᵉ _ _)
           (∘Lc k (pr (suc k) a b) g σ s x))
      (prLc k a b g σ s x) }

------------------------------------------------------------------------
-- ⟨a , b⟩ ≈s ⟨a′ , b′⟩.

prCc : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw (suc k) d} (a a' : CMap (suc k) Ξ Γ₁) (b b' : CMap (suc k) Ξ Γ₂)
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Ξ) σ) (x : LvlR.CL (sndᵉ Ξ) σ s)
     → CoeOf (LvlM.mL (sndᵉ a') σ s x) (LvlM.mL (sndᵉ a) σ s x)
     → CoeOf (LvlM.mL (sndᵉ b') σ s x) (LvlM.mL (sndᵉ b) σ s x)
     → CoeOf (prML k a' b' σ s x) (prML k a b σ s x)
prCc zero    a a' b b' σ s x ca cb = c-× ca cb
prCc (suc k) a a' b b' σ s x ca cb = c-× ca cb

prC : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw k d} {a a' : CMap k Ξ Γ₁} {b b' : CMap k Ξ Γ₂}
    → Seq k a a' → Seq k b b' → Seq k (pr k a b) (pr k a' b')
prC zero    ha hb = record {}
prC (suc k) {Γ₁ = Γ₁} {Γ₂} {a} {a'} {b} {b'} ha hb = prC k (fstᵉ ha) (fstᵉ hb) ,ᵉ record
  { mSp = λ σ s → ap₂ᶠ _,_ (LvlEq.mSp (sndᵉ ha) σ s) (LvlEq.mSp (sndᵉ hb) σ s)
  ; mLp = λ σ s x → c-same
      (c-trF {S = λ i → CS k (prod k (fstᵉ Γ₁) (fstᵉ Γ₂)) i} (λ i c → LvlR.CL (prL k Γ₁ Γ₂) i c) reflᵉ _ _)
      (prCc k a a' b b' σ s x
            (c-eq (symᶠ (LvlEq.mLp (sndᵉ ha) σ s x)) (c-trF {S = λ i → CS k (fstᵉ Γ₁) i} (λ i c → LvlR.CL (sndᵉ Γ₁) i c) reflᵉ _ _))
            (c-eq (symᶠ (LvlEq.mLp (sndᵉ hb) σ s x)) (c-trF {S = λ i → CS k (fstᵉ Γ₂) i} (λ i c → LvlR.CL (sndᵉ Γ₂) i c) reflᵉ _ _))) }

------------------------------------------------------------------------
-- hom[] and its boundary lemma.

homSub : (k : ℕᵉ) {d : ℕᵉ} {Θ Ξ Γ₁ Γ₂ : CTw k d} (H : DTw k (prod k Γ₁ Γ₂))
         (a : CMap k Ξ Γ₁) (b : CMap k Ξ Γ₂) (g : CMap k Θ Ξ)
       → Cv k Θ (rx k g (rx k (pr k a b) H)) (rx k (pr k (cm∘ k a g) (cm∘ k b g)) H)
homSub k {Θ = Θ} H a b g =
  cv-trans k {Γ = Θ} {rx k g (rx k (pr k a b) H)} {rx k (cm∘ k (pr k a b) g) H} {rx k (pr k (cm∘ k a g) (cm∘ k b g)) H}
           (cv-sym k {Γ = Θ} {rx k (cm∘ k (pr k a b) g) H} {rx k g (rx k (pr k a b) H)} (compT k (pr k a b) g H))
           (rxEq k (pr∘ k a b g) H)

------------------------------------------------------------------------
-- homC and its boundary lemma.

homC : (k : ℕᵉ) {d : ℕᵉ} {Ξ Γ₁ Γ₂ : CTw k d} (H : DTw k (prod k Γ₁ Γ₂)) {a a' : CMap k Ξ Γ₁} {b b' : CMap k Ξ Γ₂}
     → Seq k a a' → Seq k b b' → Cv k Ξ (rx k (pr k a b) H) (rx k (pr k a' b') H)
homC k H ha hb = rxEq k (prC k ha hb) H
