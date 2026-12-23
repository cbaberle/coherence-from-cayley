{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversion rules for reflexivity, the β-rule for J, and the model's
-- clauses for coercion along a conversion.
--
--   c-refl         refl at a coercion is a coercion of refl;
--   rfl[]′         rfl[] : (rfl a) [f] ≈t coe e (rfl (a [f])), any e;
--   rflC′          rflC : coe E (rfl u) ≈t rfl u′ for u ≈[ e ] u′, any E;
--   jβ             J's β: (Jt C d′) [reflV a] ≈t d′ (Jβlab, one c-same
--                  per label);
--   ModelC         the model's clauses over Model.ClausesObjects.ModelX:
--                    A ≈ B         ↦ Cv A B,
--                    coe e t       ↦ coeT e t,
--                    Jc C eD d     ↦ Jt C (coeT eD d),
--                  and Jcβ : (Jc C eD d) [reflV a] ≈t coe eD d (jβ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step32 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-same ; CMap ; rx)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.IdentityTypes using (IdT)
open import Cayley.Comparison.Model.Reflexivity using (reflT ; reflV)
open import Cayley.Comparison.Model.J using (Jt ; Jβlab)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; TeqH ; Seq)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (teqL)

------------------------------------------------------------------------
-- refl.

c-refl : {A B : Set} {y : A} {y' : B} → CoeOf y' y → CoeOf (refl {x = y'}) (refl {x = y})
c-refl (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

rfl[]′ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (a : DSec k Γ A)
         (e : Cv k Δ (IdT k Δ (rx k f A) (tx k f A a) (tx k f A a)) (rx k f (IdT k Γ A a a)))
       → Teq k (tx k f (IdT k Γ A a a) (reflT k Γ A a)) (coeT k e (reflT k Δ (rx k f A) (tx k f A a)))
rfl[]′ zero    f A a e = record {}
rfl[]′ (suc k) {Δ = Δ} {Γ} f A a e = rfl[]′ k (fstᵉ f) (fstᵉ A) (fstᵉ a) (fstᵉ e) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _) (c-∘ (txc k f (IdT (suc k) Γ A a a) (reflT (suc k) Γ A a) σ s x) (c-co _ _)))
                    (c-∘ (coeTc k {Γ = Δ} {IdT (suc k) Δ (rx (suc k) f A) (tx (suc k) f A a) (tx (suc k) f A a)}
                                {rx (suc k) f (IdT (suc k) Γ A a a)} e (reflT (suc k) Δ (rx (suc k) f A) (tx (suc k) f A a)) σ s x)
                         (c-∘ (c-co _ _) (c-refl (txc k f A a σ s x)))))

rflC′ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} {u : DSec k Γ A} {u' : DSec k Γ B} (e : Cv k Γ A B)
        (E : Cv k Γ (IdT k Γ A u u) (IdT k Γ B u' u')) → TeqH k e u u' → Teq k (coeT k E (reflT k Γ A u)) (reflT k Γ B u')
rflC′ zero    e E hu = record {}
rflC′ (suc k) {Γ = Γ} {A} {B} {u} {u'} e E hu = rflC′ k (fstᵉ e) (fstᵉ E) (fstᵉ hu) ,ᵉ
  (λ σ s x → c-same (c-∘ (c-co _ _)
                         (c-∘ (coeTc k {Γ = Γ} {IdT (suc k) Γ A u u} {IdT (suc k) Γ B u' u'} E (reflT (suc k) Γ A u) σ s x)
                              (c-co _ _)))
                    (c-∘ (c-co _ _)
                         (c-refl (c-∘ (teqL k {Γ = Γ} {B} {coeT (suc k) {Γ = Γ} {A} {B} e u} {u'} hu σ s x)
                                      (coeTc k {Γ = Γ} {A} {B} e u σ s x)))))

------------------------------------------------------------------------
-- J's β.

jβ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) (C : DTw k (ext k (ext k Γ A) (P k Γ A a)))
     (d' : DSec k Γ (rx k (reflV k Γ A a) C))
   → Teq k {Γ = Γ} {rx k (reflV k Γ A a) C} (tx k (reflV k Γ A a) C (Jt k Γ A a C d')) d'
jβ zero    Γ A a C d' = record {}
jβ (suc k) Γ A a C d' = jβ k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d') ,ᵉ
  (λ σ s γ → c-same (c-∘ (c-co _ _) (c-∘ (txc k (reflV (suc k) Γ A a) C (Jt (suc k) Γ A a C d') σ s γ)
                                         (Jβlab k Γ A a C d' σ s γ)))
                    (cmk reflᶠ reflᶠ))

------------------------------------------------------------------------
-- The model's clauses for conversions, coe and Jc.

module ModelC {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) where

  open ModelX O H public

  _≈ᴹ_ : {Γ : Conᴹ} → Tyᴹ Γ → Tyᴹ Γ → SSet₁
  _≈ᴹ_ {Γ} A B = Cv K Γ A B

  _≈sᴹ_ : {Δ Γ : Conᴹ} → Subᴹ Δ Γ → Subᴹ Δ Γ → SSet
  f ≈sᴹ g = Seq K f g

  _≈tᴹ_ : {Γ : Conᴹ} {A : Tyᴹ Γ} → Tmᴹ Γ A → Tmᴹ Γ A → SSet
  _≈tᴹ_ {Γ} {A} t t' = Teq K {Γ = Γ} {A} t t'

  coeᴹ : {Γ : Conᴹ} {A B : Tyᴹ Γ} → A ≈ᴹ B → Tmᴹ Γ A → Tmᴹ Γ B
  coeᴹ {Γ} {A} {B} e t = coeT K {Γ = Γ} {A} {B} e t

  Jcᴹ′ : {Γ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} (C : Tyᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)) {D : Tyᴹ Γ}
       → D ≈ᴹ (C [ reflVᴹ a ]Tᴹ) → Tmᴹ Γ D → Tmᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a) C
  Jcᴹ′ {Γ} {A} {a} C {D} eD d = Jcᴹ C (coeᴹ {Γ} {D} {C [ reflVᴹ a ]Tᴹ} eD d)

  Jcβᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} (C : Tyᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)) {D : Tyᴹ Γ}
         (eD : D ≈ᴹ (C [ reflVᴹ a ]Tᴹ)) (d : Tmᴹ Γ D)
       → _≈tᴹ_ {Γ} {C [ reflVᴹ a ]Tᴹ} ((Jcᴹ′ C eD d) [ reflVᴹ a ]tᴹ) (coeᴹ {Γ} {D} {C [ reflVᴹ a ]Tᴹ} eD d)
  Jcβᴹ {Γ} {A} {a} C {D} eD d = jβ K Γ A a C (coeᴹ {Γ} {D} {C [ reflVᴹ a ]Tᴹ} eD d)
