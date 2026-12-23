{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversion rules for terms that involve only coercion, substitution,
-- and the variable.
--
-- Each is proved by recursion on the level, with one comparison per label:
-- both sides are coercions of one label of the given terms.  Where
-- Syntax.Base writes coe e, the model takes any conversion with the same
-- ends (conversions act alike, Conversions.Step03.cvS-irr):
--
--   teqL           the label of t′ is a coercion of t's, for t ≈t t′;
--   coeT-irr       coe-irr : coe e t ≈t coe e′ t;
--   coe-refl′      coe-refl : coe e t ≈t t for e : A ≈ A;
--   coe-coe′       coe-coe : coe e′ (coe e t) ≈t coe e″ t;
--   coeC′          coeC : t ≈t t′ → coe e t ≈t coe e t′;
--   txC            []tC : t ≈t t′ → t [f] ≈t t′ [f];
--   teqH-flip, teqH-sym
--                  t ≈[ e ] t′ gives t ≈t coe e′ t′ and t′ ≈t coe e t;
--   tx≈s, txid, tx∘
--                  [≈s]t, [id]t, [∘]t in Syntax.Base's orientation (txEq,
--                  idt, compt, flipped);
--   vzpm           vz[,] : vz [⟨f , t⟩] ≈t coe e t;
--   coeTx          coe[] : (coe e t) [f] ≈t coe e′ (t [f]).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step05 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ ; symᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; CMap ; cmS ; LvlM ; rx)
open import Cayley.Comparison.Model.SectionMaps using (pm ; pmL)
open import Cayley.Comparison.Model.Substitution using (tx ; wkm ; vz)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; TeqH ; Seq ; rxEq ; txEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (idT ; compT)
open import Cayley.Comparison.Model.Conversions.Step02 using (idt ; compt)
open import Cayley.Comparison.Model.Conversions.Step03 using (vzLs ; sndpmLc)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)

------------------------------------------------------------------------
-- Labels of related terms.

teqL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A : DTw (suc k) Γ} {t t' : DSec (suc k) Γ A} → Teq (suc k) {Γ = Γ} {A} t t'
     → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s) → CoeOf (sndᵉ t' σ s x) (sndᵉ t σ s x)
teqL k h σ s x = c-eq (symᶠ (sndᵉ h σ s x)) (c-co _ _)

------------------------------------------------------------------------
-- Coercion rules.

coeT-irr : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e e' : Cv k Γ A B) (t : DSec k Γ A)
         → Teq k (coeT k e t) (coeT k e' t)
coeT-irr zero    e e' t = record {}
coeT-irr (suc k) {Γ = Γ} {A} {B} e e' t = coeT-irr k (fstᵉ e) (fstᵉ e') (fstᵉ t) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (coeTc k {Γ = Γ} {A} {B} e t σ s x)) (coeTc k {Γ = Γ} {A} {B} e' t σ s x))

coe-refl′ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (e : Cv k Γ A A) (t : DSec k Γ A) → Teq k (coeT k e t) t
coe-refl′ zero    e t = record {}
coe-refl′ (suc k) {Γ = Γ} {A} e t = coe-refl′ k (fstᵉ e) (fstᵉ t) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (coeTc k {Γ = Γ} {A} {A} e t σ s x)) (cmk reflᶠ reflᶠ))

coe-coe′ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C : DTw k Γ} (e : Cv k Γ A B) (e' : Cv k Γ B C) (e'' : Cv k Γ A C)
           (t : DSec k Γ A) → Teq k (coeT k e' (coeT k e t)) (coeT k e'' t)
coe-coe′ zero    e e' e'' t = record {}
coe-coe′ (suc k) {Γ = Γ} {A} {B} {C} e e' e'' t = coe-coe′ k (fstᵉ e) (fstᵉ e') (fstᵉ e'') (fstᵉ t) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (c-∘ (coeTc k {Γ = Γ} {B} {C} e' (coeT (suc k) {Γ = Γ} {A} {B} e t) σ s x)
                                         (coeTc k {Γ = Γ} {A} {B} e t σ s x)))
                    (coeTc k {Γ = Γ} {A} {C} e'' t σ s x))

coeC′ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {t t' : DSec k Γ A}
      → Teq k t t' → Teq k (coeT k e t) (coeT k e t')
coeC′ zero    e h = record {}
coeC′ (suc k) {Γ = Γ} {A} {B} e {t} {t'} h = coeC′ k (fstᵉ e) (fstᵉ h) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (coeTc k {Γ = Γ} {A} {B} e t σ s x))
                    (c-∘ (coeTc k {Γ = Γ} {A} {B} e t' σ s x) (teqL k {Γ = Γ} {A} {t} {t'} h σ s x)))

------------------------------------------------------------------------
-- Substitution of related terms.

txC : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {t t' : DSec k Γ A}
    → Teq k t t' → Teq k (tx k f A t) (tx k f A t')
txC zero    f A h = record {}
txC (suc k) {Γ = Γ} f A {t} {t'} h = txC k (fstᵉ f) (fstᵉ A) (fstᵉ h) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (txc k f A t σ s x))
                    (c-∘ (txc k f A t' σ s x) (teqL k {Γ = Γ} {A} {t} {t'} h σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))))

------------------------------------------------------------------------
-- Flipping a heterogeneous relation.

teqH-flip : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (e' : Cv k Γ B A) {t : DSec k Γ A}
            {t' : DSec k Γ B} → TeqH k e t t' → Teq k t (coeT k e' t')
teqH-flip zero    e e' h = record {}
teqH-flip (suc k) {Γ = Γ} {A} {B} e e' {t} {t'} h = teqH-flip k (fstᵉ e) (fstᵉ e') (fstᵉ h) ,ᵉ
  (λ σ s x → c-same (c-co _ _)
                    (c-∘ (coeTc k {Γ = Γ} {B} {A} e' t' σ s x) (c-∘ (teqL k {Γ = Γ} {B} {coeT (suc k) {Γ = Γ} {A} {B} e t} {t'} h σ s x) (coeTc k {Γ = Γ} {A} {B} e t σ s x))))

teqH-sym : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e e' : Cv k Γ A B) {t : DSec k Γ A}
           {t' : DSec k Γ B} → TeqH k e t t' → Teq k t' (coeT k e' t)
teqH-sym zero    e e' h = record {}
teqH-sym (suc k) {Γ = Γ} {A} {B} e e' {t} {t'} h = teqH-sym k (fstᵉ e) (fstᵉ e') (fstᵉ h) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (c-∘ (teqL k {Γ = Γ} {B} {coeT (suc k) {Γ = Γ} {A} {B} e t} {t'} h σ s x) (coeTc k {Γ = Γ} {A} {B} e t σ s x)))
                    (coeTc k {Γ = Γ} {A} {B} e' t σ s x))

-- [≈s]t, [id]t and [∘]t in Syntax.Base's orientation.
tx≈s : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} (h : Seq k f g) (A : DTw k Γ) (t : DSec k Γ A)
       (e : Cv k Δ (rx k g A) (rx k f A)) → Teq k (tx k f A t) (coeT k e (tx k g A t))
tx≈s k h A t e = teqH-flip k (rxEq k h A) e (txEq k h A t)

txid : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (t : DSec k Γ A) (e : Cv k Γ A (rx k (idm k Γ) A))
     → Teq k (tx k (idm k Γ) A t) (coeT k e t)
txid k Γ A t e = teqH-flip k (idT k Γ A) e (idt k Γ A t)

tx∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (A : DTw k Γ) (t : DSec k Γ A)
      (e : Cv k Θ (rx k (cm∘ k f g) A) (rx k g (rx k f A)))
    → Teq k (tx k g (rx k f A) (tx k f A t)) (coeT k e (tx k (cm∘ k f g) A t))
tx∘ k f g A t e = teqH-sym k (compT k f g A) e (compt k f g A t)

------------------------------------------------------------------------
-- vz[,] and coe[].

vzpm : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (t : DSec k Δ (rx k f A))
       (e : Cv k Δ (rx k f A) (rx k (pm k f A t) (rx k (wkm k Γ A) A)))
     → Teq k (tx k (pm k f A t) (rx k (wkm k Γ A) A) (vz k Γ A)) (coeT k e t)
vzpm zero    f A t e = record {}
vzpm (suc k) {Δ = Δ} {Γ} f A t e = vzpm k (fstᵉ f) (fstᵉ A) (fstᵉ t) (fstᵉ e) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _)
                         (c-∘ (txc k (pm (suc k) f A t) (rx (suc k) (wkm (suc k) Γ A) A) (vz (suc k) Γ A) σ s x)
                              (c-∘ (vzLs k Γ A σ (cmS k (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t)) σ s) (pmL k f A t σ s x))
                                   (sndpmLc k f A t σ s x))))
                    (coeTc k {Γ = Δ} {rx (suc k) f A} {rx (suc k) (pm (suc k) f A t) (rx (suc k) (wkm (suc k) Γ A) A)} e t σ s x))

coeTx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {A B : DTw k Γ} (e : Cv k Γ A B) (t : DSec k Γ A)
        (e' : Cv k Δ (rx k f A) (rx k f B)) → Teq k (tx k f B (coeT k e t)) (coeT k e' (tx k f A t))
coeTx zero    f e t e' = record {}
coeTx (suc k) {Δ = Δ} {Γ} f {A} {B} e t e' = coeTx k (fstᵉ f) (fstᵉ e) (fstᵉ t) (fstᵉ e') ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _)
                         (c-∘ (txc k f B (coeT (suc k) {Γ = Γ} {A} {B} e t) σ s x)
                              (coeTc k {Γ = Γ} {A} {B} e t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))))
                    (c-∘ (coeTc k {Γ = Δ} {rx (suc k) f A} {rx (suc k) f B} e' (tx (suc k) f A t) σ s x)
                         (txc k f A t σ s x)))
