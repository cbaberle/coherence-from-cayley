{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Relations between terms of two convertible types compose, invert, and are
-- stable under substitution, whatever the conversions.
--
-- Step52, Step53, and Step79 build their proofs from these.
--
-- The recursion's term relation is TeqH along whatever conversion the type
-- clause gives; every clause here is proved along any conversion with the
-- right ends, by chains of heterogeneous steps:
--
--   hTr     t ≈[ e₁ ] u, u ≈[ e₂ ] v ⊢ t ≈[ e₃ ] v, any e₃ (coe-coe′,
--           coeC′);
--   hTrL    t ≈t u, u ≈[ e ] v ⊢ t ≈[ e ] v;
--   hSym    t ≈[ e ] u ⊢ u ≈[ e′ ] t, any e′ (teqH-flip);
--   hTx     t ≈[ e ] u ⊢ t [f] ≈[ e′ ] u [f], any e′ (coeTx, txC);
--   hUn     t ≈[ e ] u ⊢ t ≈t u, any e : A ≈ A (coe-refl′);
--   vzUC    vz ≈[ E ] vz [f ↑ ∘ χm e], any E: one c-same per label,
--           both sides coercions of the variable's label (coeTc, txc,
--           vzLs, snd∘Lc, sndupLc, sndpmLc), as Conversions.Step05.vzpm;
--   unlamSub′
--           Conversions.Step27.unlamSub with both sides written out, so that
--           its instances meet syntactically.
--
-- Every implicit is given.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step51 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (c-co ; c-∘ ; c-same ; CMap ; rx ; cmS ; LvlM)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.Pi using (ΠT)
open import Cayley.Comparison.Model.Lambda using (unlam)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; TeqH ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step03 using (vzLs ; snd∘Lc ; sndupLc ; sndpmLc)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (coe-refl′ ; coe-coe′ ; coeC′ ; txC ; teqH-flip ; coeTx)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step27 using (unlamSub)

------------------------------------------------------------------------
-- Heterogeneous chains.

hTr : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C : DTw k Γ} (e₁ : Cv k Γ A B) (e₂ : Cv k Γ B C) (e₃ : Cv k Γ A C)
      {a : DSec k Γ A} {b : DSec k Γ B} {c : DSec k Γ C}
    → TeqH k {Γ = Γ} {A} {B} e₁ a b → TeqH k {Γ = Γ} {B} {C} e₂ b c → TeqH k {Γ = Γ} {A} {C} e₃ a c
hTr k {Γ = Γ} {A} {B} {C} e₁ e₂ e₃ {a} {b} {c} h₁ h₂ =
  teq-trans k {Γ = Γ} {C} {coeT k {Γ = Γ} {A} {C} e₃ a} {coeT k {Γ = Γ} {B} {C} e₂ (coeT k {Γ = Γ} {A} {B} e₁ a)} {c}
    (teq-sym k {Γ = Γ} {C} {coeT k {Γ = Γ} {B} {C} e₂ (coeT k {Γ = Γ} {A} {B} e₁ a)} {coeT k {Γ = Γ} {A} {C} e₃ a}
       (coe-coe′ k {Γ = Γ} {A} {B} {C} e₁ e₂ e₃ a))
    (teq-trans k {Γ = Γ} {C} {coeT k {Γ = Γ} {B} {C} e₂ (coeT k {Γ = Γ} {A} {B} e₁ a)} {coeT k {Γ = Γ} {B} {C} e₂ b} {c}
       (coeC′ k {Γ = Γ} {B} {C} e₂ {coeT k {Γ = Γ} {A} {B} e₁ a} {b} h₁) h₂)

hTrL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {a b : DSec k Γ A} {c : DSec k Γ B}
     → Teq k {Γ = Γ} {A} a b → TeqH k {Γ = Γ} {A} {B} e b c → TeqH k {Γ = Γ} {A} {B} e a c
hTrL k {Γ = Γ} {A} {B} e {a} {b} {c} h₁ h₂ =
  teq-trans k {Γ = Γ} {B} {coeT k {Γ = Γ} {A} {B} e a} {coeT k {Γ = Γ} {A} {B} e b} {c} (coeC′ k {Γ = Γ} {A} {B} e {a} {b} h₁) h₂

hSym : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (e' : Cv k Γ B A) {a : DSec k Γ A} {b : DSec k Γ B}
     → TeqH k {Γ = Γ} {A} {B} e a b → TeqH k {Γ = Γ} {B} {A} e' b a
hSym k {Γ = Γ} {A} {B} e e' {a} {b} h =
  teq-sym k {Γ = Γ} {A} {a} {coeT k {Γ = Γ} {B} {A} e' b} (teqH-flip k {Γ = Γ} {A} {B} e e' {a} {b} h)

hTx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {A B : DTw k Γ} (e : Cv k Γ A B)
      (e' : Cv k Δ (rx k f A) (rx k f B)) {a : DSec k Γ A} {b : DSec k Γ B}
    → TeqH k {Γ = Γ} {A} {B} e a b
    → TeqH k {Γ = Δ} {rx k f A} {rx k f B} e' (tx k {Δ = Δ} {Γ = Γ} f A a) (tx k {Δ = Δ} {Γ = Γ} f B b)
hTx k {Δ = Δ} {Γ} f {A} {B} e e' {a} {b} h =
  teq-trans k {Γ = Δ} {rx k f B} {coeT k {Γ = Δ} {rx k f A} {rx k f B} e' (tx k {Δ = Δ} {Γ = Γ} f A a)}
            {tx k {Δ = Δ} {Γ = Γ} f B (coeT k {Γ = Γ} {A} {B} e a)} {tx k {Δ = Δ} {Γ = Γ} f B b}
    (teq-sym k {Γ = Δ} {rx k f B} {tx k {Δ = Δ} {Γ = Γ} f B (coeT k {Γ = Γ} {A} {B} e a)}
             {coeT k {Γ = Δ} {rx k f A} {rx k f B} e' (tx k {Δ = Δ} {Γ = Γ} f A a)} (coeTx k f {A} {B} e a e'))
    (txC k f B {coeT k {Γ = Γ} {A} {B} e a} {b} h)

hUn : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (e : Cv k Γ A A) {a b : DSec k Γ A}
    → TeqH k {Γ = Γ} {A} {A} e a b → Teq k {Γ = Γ} {A} a b
hUn k {Γ = Γ} {A} e {a} {b} h =
  teq-trans k {Γ = Γ} {A} {a} {coeT k {Γ = Γ} {A} {A} e a} {b}
    (teq-sym k {Γ = Γ} {A} {coeT k {Γ = Γ} {A} {A} e a} {a} (coe-refl′ k {Γ = Γ} {A} e a)) h

------------------------------------------------------------------------
-- The variable along a lift and a conversion's map.

vzUC : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (A' : DTw k Δ) (e : Cv k Δ A' (rx k f A))
       (E : Cv k (ext k Δ A') (rx k (wkm k Δ A') A')
               (rx k (cm∘ k {Θ = ext k Δ A'} {Δ = ext k Δ (rx k f A)} {Γ = ext k Γ A} (upm k f A) (χm k {Γ = Δ} {A'} {rx k f A} e))
                   (rx k (wkm k Γ A) A)))
     → TeqH k {Γ = ext k Δ A'} {rx k (wkm k Δ A') A'}
            {rx k (cm∘ k {Θ = ext k Δ A'} {Δ = ext k Δ (rx k f A)} {Γ = ext k Γ A} (upm k f A) (χm k {Γ = Δ} {A'} {rx k f A} e))
                (rx k (wkm k Γ A) A)}
            E (vz k Δ A')
            (tx k {Δ = ext k Δ A'} {Γ = ext k Γ A}
                (cm∘ k {Θ = ext k Δ A'} {Δ = ext k Δ (rx k f A)} {Γ = ext k Γ A} (upm k f A) (χm k {Γ = Δ} {A'} {rx k f A} e))
                (rx k (wkm k Γ A) A) (vz k Γ A))
vzUC zero    f A A' e E = record {}
vzUC (suc k) {Δ = Δ} {Γ} f A A' e E = vzUC k (fstᵉ f) (fstᵉ A) (fstᵉ A') (fstᵉ e) (fstᵉ E) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _)
          (c-∘ (coeTc k {Γ = ext (suc k) Δ A'} {rx (suc k) (wkm (suc k) Δ A') A'} {RT} E (vz (suc k) Δ A') σ s x)
               (vzLs k Δ A' σ s x)))
     (c-∘ (txc k F (rx (suc k) (wkm (suc k) Γ A) A) (vz (suc k) Γ A) σ s x)
     (c-∘ (vzLs k Γ A σ (cmS k (fstᵉ F) σ s) (LvlM.mL (sndᵉ F) σ s x))
     (c-∘ (snd∘Lc k {Θ = ext (suc k) Δ A'} {Δ = ext (suc k) Δ (rx (suc k) f A)} {Γ = Γ} {A = A} U C σ s x)
     (c-∘ (sndupLc k f A σ (cmS k (fstᵉ C) σ s) (LvlM.mL (sndᵉ C) σ s x))
     (c-∘ (sndpmLc k (wkm (suc k) Δ A') (rx (suc k) f A) T σ s x)
     (c-∘ (coeTc k {Γ = ext (suc k) Δ A'} {rx (suc k) (wkm (suc k) Δ A') A'} {rx (suc k) (wkm (suc k) Δ A') (rx (suc k) f A)}
                 (rxCv (suc k) (wkm (suc k) Δ A') {A'} {rx (suc k) f A} e) (vz (suc k) Δ A') σ s x)
          (vzLs k Δ A' σ s x))))))))
  where
    U = upm (suc k) f A
    C = χm (suc k) {Γ = Δ} {A'} {rx (suc k) f A} e
    F = cm∘ (suc k) {Θ = ext (suc k) Δ A'} {Δ = ext (suc k) Δ (rx (suc k) f A)} {Γ = ext (suc k) Γ A} U C
    RT = rx (suc k) F (rx (suc k) (wkm (suc k) Γ A) A)
    T = coeT (suc k) {Γ = ext (suc k) Δ A'} {rx (suc k) (wkm (suc k) Δ A') A'} {rx (suc k) (wkm (suc k) Δ A') (rx (suc k) f A)}
             (rxCv (suc k) (wkm (suc k) Δ A') {A'} {rx (suc k) f A} e) (vz (suc k) Δ A')

------------------------------------------------------------------------
-- unlam[] with both sides written out.

unlamSub′ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (B : DTw k (ext k Γ A))
            (e : Cv k Δ (rx k f (ΠT k Γ A B)) (ΠT k Δ (rx k f A) (rx k (upm k f A) B))) (S : DSec k Γ (ΠT k Γ A B))
          → Teq k {Γ = ext k Δ (rx k f A)} {rx k (upm k f A) B}
                (tx k {Δ = ext k Δ (rx k f A)} {Γ = ext k Γ A} (upm k f A) B (unlam k Γ A B S))
                (unlam k Δ (rx k f A) (rx k (upm k f A) B)
                   (coeT k {Γ = Δ} {rx k f (ΠT k Γ A B)} {ΠT k Δ (rx k f A) (rx k (upm k f A) B)} e
                         (tx k {Δ = Δ} {Γ = Γ} f (ΠT k Γ A B) S)))
unlamSub′ k f A B e S = unlamSub k f A B e S
