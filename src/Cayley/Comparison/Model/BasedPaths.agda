{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Based path types in the simplicial model, with their reflexive points and
-- the J rule at every face of the simplex.
--
-- Over a face of dimension d the based path type is a diagram of path types,
-- one for each subface.  J is proved one dimension at a time, so that the
-- paths need never be assembled into a single one.
--
-- Over a context Γ, a type A : DTw k Γ, and a term a of A, by one outer
-- recursion on k:
--
--   P k Γ A a      IdV A a : DTw k (Γ ▷ A).  Its level-k label family
--                  (Plab) is by cases on k: the
--                  hybrid layers of Model.IdentityLayers at levels 0–2 (PL0:
--                  a's label ≡ y; PF1s: NatI's PathOver2 of A's edge
--                  relation; PF2s: NatTri's PO3, opaque), and the sequential
--                  Reedy J PF above: at a k-face σ over (s , q) with label
--                  (γ , y) and lower P-diagram r,
--                    PF … := JD (λ q' r' → A-label at q' → Set)
--                              (λ y' → a's label ≡ y') q r y;
--   reflD          the reflexive diagram over (s , dsk a s);
--   dres-refl      its restriction is the reflexive diagram at the
--                  restricted closure, along any path of closures
--                  (lower part by dres-refl below and apdCoe along
--                  dec-res; each top label a coercion of refl, CoeOf);
--   JD, JD-β       J over a based-path diagram at any face σ over any
--                  closure s of Γ, sequentially: JD one level down, then
--                  JΠᶠ (JFY) on the top layer, whose label types are
--                  identity types up to the outer equalities E.  JD only
--                  needs E, so it runs over the hybrid lower layers;
--   E              by cases: zero reflᶠ; one from JDat and pathCoe; two
--                  the same with β2s (the triangle layer at the
--                  reflexive diagram); ≥ 3 from dres-refl, dres-dsk,
--                  JD-β, pathCoe.  JFY is J over a tuple of based paths
--                  (Model.JOnTuples.JΠℓ) whose label family depends on the
--                  whole tuple Y (the top layer reads A's labels through
--                  labΣ, stuck at a variable k).
--
-- FA and xs are Model.IdentityLayers's, re-exported.  The type Id A s t is
-- IdV A s [⟨t⟩], in Model.IdentityTypes.
------------------------------------------------------------------------

module Cayley.Comparison.Model.BasedPaths where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix ; coe-sym′)
open import Cayley.Comparison.Model.JUpToEquality using (reflΠ)
open import Cayley.Comparison.Model.JOnTuples using (coeℓ ; coeℓ-tr ; coeℓ-loop ; JΠℓ ; JΠℓ-β ; JDat ; pathCoe ; happ ; reflΠ-ix ; RC ; reflCoe)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; decresΣ ; labΣ ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; dlab-c)
open import Cayley.Comparison.Model.Pi using (rp)
open import Cayley.Comparison.Model.IdentityLayers using (PL0 ; PF1s ; PF2s ; β2s)
open Cayley.Comparison.Model.IdentityLayers public using (FA ; xs)

------------------------------------------------------------------------
-- Generic outer lemmas.

-- A coercion of a pair along a path of base points, componentwise.
coeΣ : {S : Set} {D₁ : S → Set} {D₂ : (s : S) → D₁ s → Set} {s s' : S} (p : s ≡ᶠ s') {u : D₁ s} {u' : D₁ s'}
       (pu : coeᶠ (apᶠ D₁ p) u ≡ᶠ u') {v : D₂ s u} {v' : D₂ s' u'} (c : D₂ s u ≡ᶠ D₂ s' u') → coeᶠ c v ≡ᶠ v'
     → coeᶠ (apᶠ (λ s → Σ (D₁ s) (D₂ s)) p) (u , v) ≡ᶠ (u' , v')
coeΣ reflᶠ reflᶠ c pv = apᶠ (λ z → (_ , z)) (coe-irrᶠ reflᶠ c _ ∙ᶠ pv)

-- A section's values at related (index, point, label) triples are
-- coercions of each other (outer K).
c-sec : {I : SSet} {S : I → Set} {T : (i : I) → S i → Set} (F : (i : I) (c : S i) → T i c → Set)
        (x : (i : I) (c : S i) (y : T i c) → F i c y) {i₁ i₂ : I} (e : i₁ ≡ᵉ i₂) {c₁ : S i₁} {c₂ : S i₂}
        (p : trᵉ S e c₁ ≡ᶠ c₂) {y₁ : T i₁ c₁} {y₂ : T i₂ c₂} (py : trF T e p y₁ ≡ᶠ y₂)
      → CoeOf (x i₂ c₂ y₂) (x i₁ c₁ y₁)
c-sec F x reflᵉ reflᶠ reflᶠ = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- J over a tuple of based paths whose label types depend on the whole
-- tuple, and are identity types up to outer equalities E.

module JFY {a b : ℕᵉ} {F : Thᵉ a b → Set} (x : (τ : Thᵉ a b) → F τ) (T : ΠTh a b F → Thᵉ a b → Set)
           (E : (Y : ΠTh a b F) (τ : Thᵉ a b) → T Y τ ≡ᶠ (x τ ≡ ix {a} {b} {F} Y τ)) where

  TQ : ΠTh a b F → Set
  TQ Y = ΠTh a b (T Y)

  RQ : ΠTh a b F → Set
  RQ Y = ΠTh a b (λ τ → x τ ≡ ix {a} {b} {F} Y τ)

  fromR : (Y : ΠTh a b F) → RQ Y → TQ Y
  fromR Y R = tab {a} {b} {T Y} (λ τ → coeᶠ (symᶠ (E Y τ)) (ix {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ} R τ))

  toR : (Y : ΠTh a b F) → TQ Y → RQ Y
  toR Y Q = tab {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ} (λ τ → coeᶠ (E Y τ) (ix {a} {b} {T Y} Q τ))

  fixQ : (Y : ΠTh a b F) (Q : TQ Y) → fromR Y (toR Y Q) ≡ᶠ Q
  fixQ Y Q =
    trᶠ (tab-cong {a} {b} {T Y} _ _
                  (λ τ → trᶠ (apᶠ (coeᶠ (symᶠ (E Y τ)))
                                  (ix-tab {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ}
                                          (λ τ → coeᶠ (E Y τ) (ix {a} {b} {T Y} Q τ)) τ))
                             (coe-sym′ (E Y τ) (ix {a} {b} {T Y} Q τ))))
        (tab-ix {a} {b} {T Y} Q)

  fixR : (Y : ΠTh a b F) (R : RQ Y) → toR Y (fromR Y R) ≡ᶠ R
  fixR Y R =
    trᶠ (tab-cong {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ} _ _
                  (λ τ → trᶠ (apᶠ (coeᶠ (E Y τ))
                                  (ix-tab {a} {b} {T Y}
                                          (λ τ → coeᶠ (symᶠ (E Y τ)) (ix {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ} R τ)) τ))
                             (coe-sym″ (E Y τ) (ix {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ} R τ))))
        (tab-ix {a} {b} {λ τ → x τ ≡ ix {a} {b} {F} Y τ} R)
    where coe-sym″ : {A B : Set} (e : A ≡ᶠ B) (z : B) → coeᶠ e (coeᶠ (symᶠ e) z) ≡ᶠ z
          coe-sym″ reflᶠ z = reflᶠ

  JΠᶠ : {lv : Level} (C : (Y : ΠTh a b F) → TQ Y → Set lv) → C (tab x) (fromR (tab x) (reflΠ x))
      → (Y : ΠTh a b F) (Q : TQ Y) → C Y Q
  JΠᶠ C c Y Q = coeℓ (apᶠ (C Y) (fixQ Y Q)) (JΠℓ x (λ Y R → C Y (fromR Y R)) c Y (toR Y Q))

  JΠ-at : {lv : Level} (C : (Y : ΠTh a b F) → TQ Y → Set lv) (c : C (tab x) (fromR (tab x) (reflΠ x)))
          (R' : RQ (tab x)) (ρ : R' ≡ᶠ reflΠ x)
        → JΠℓ x (λ Y R → C Y (fromR Y R)) c (tab x) R'
          ≡ᶠ coeℓ (apᶠ (λ R → C (tab x) (fromR (tab x) R)) (symᶠ ρ)) (JΠℓ x (λ Y R → C Y (fromR Y R)) c (tab x) (reflΠ x))
  JΠ-at C c R' reflᶠ = reflᶠ

  JΠᶠ-β : {lv : Level} (C : (Y : ΠTh a b F) → TQ Y → Set lv) (c : C (tab x) (fromR (tab x) (reflΠ x)))
        → JΠᶠ C c (tab x) (fromR (tab x) (reflΠ x)) ≡ᶠ c
  JΠᶠ-β C c =
    trᶠ (apᶠ (coeℓ (apᶠ (C (tab x)) (fixQ (tab x) (fromR (tab x) (reflΠ x)))))
             (trᶠ (JΠ-at C c (toR (tab x) (fromR (tab x) (reflΠ x))) (fixR (tab x) (reflΠ x)))
                  (apᶠ (coeℓ (apᶠ (λ R → C (tab x) (fromR (tab x) R)) (symᶠ (fixR (tab x) (reflΠ x)))))
                       (JΠℓ-β x (λ Y R → C Y (fromR Y R)) c))))
        (trᶠ (coeℓ-tr (apᶠ (λ R → C (tab x) (fromR (tab x) R)) (symᶠ (fixR (tab x) (reflΠ x))))
                      (apᶠ (C (tab x)) (fixQ (tab x) (fromR (tab x) (reflΠ x)))) c)
             (coeℓ-loop (trᶠ (apᶠ (λ R → C (tab x) (fromR (tab x) R)) (symᶠ (fixR (tab x) (reflΠ x))))
                             (apᶠ (C (tab x)) (fixQ (tab x) (fromR (tab x) (reflΠ x))))) c))

------------------------------------------------------------------------
-- refl at a base point (xs) is a coercion of refl at a's label.
crefl : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) {m : ℕᵉ}
        (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (w : Thᵉ (suc k) (suc m))
      → CoeOf (ix {suc k} {suc m} {λ u → xs k Γ A a σ s u
                                         ≡ ix {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))}
                                              (tab (xs k Γ A a σ s)) u}
                  (reflΠ (xs k Γ A a σ s)) w)
              (refl {x = sndᵉ a (σ ⊙ᵉ w) (res k (fstᵉ Γ) σ w (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s w)})
crefl k Γ A a {m} σ s w =
  c-∘ (c-eq (reflΠ-ix (xs k Γ A a σ s) w)
            (c-co (apᶠ (λ v → xs k Γ A a σ s w ≡ v)
                       (symᶠ (ix-tab {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))}
                                     (xs k Γ A a σ s) w)))
                  refl))
      (c-eq (reflCoe cA z) (c-co (RC cA z) refl))
  where
    z = sndᵉ a (σ ⊙ᵉ w) (res k (fstᵉ Γ) σ w (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s w)
    cA = apᶠ (sndᵉ A (σ ⊙ᵉ w) (res k (fstᵉ Γ) σ w (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s w))
             (symᶠ (dres-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ w (LvlR.dec (sndᵉ Γ) σ s)))

------------------------------------------------------------------------
-- IdV, its reflexive diagram, and J.

mutual
  P : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → DSec k Γ A → DTw k (ext k Γ A)
  -- The label relation, at an uncurried point.
  PF : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) (σ : Thᵉ (suc k) (suc d))
       (s : CS k (fstᵉ Γ) σ) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
     → DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) → Set
  -- The level-k label family of P (suc k), by cases on k.
  Plab : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) (σ : Thᵉ (suc k) (suc d))
         (s : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) → CLΣ k Γ A σ s
       → DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ s → Set
  -- The top layer's label types over a lower diagram (q , r).
  TG : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) {m : ℕᵉ}
       (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s))
     → DSk k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q)
     → ΠTh (suc k) (suc m) (FA k Γ A σ s q) → Thᵉ (suc k) (suc m) → Set
  reflD : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
        → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s (dsk k Γ A a σ s))
  JD : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
       {lv : Level} (C : (q : DSk k Γ A σ s) → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q) → Set lv)
     → C (dsk k Γ A a σ s) (reflD k Γ A a σ s)
     → (q : DSk k Γ A σ s) (r : DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q)) → C q r
  JD-β : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
         {lv : Level} (C : (q : DSk k Γ A σ s) → DSk k (ext k Γ A) (P k Γ A a) σ (pairCS k Γ A σ s q) → Set lv)
         (c : C (dsk k Γ A a σ s) (reflD k Γ A a σ s))
       → JD k Γ A a σ s C c (dsk k Γ A a σ s) (reflD k Γ A a σ s) ≡ᶠ c
  dres-refl : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
              (τ : Thᵉ (suc l) (suc m)) (s : CS k Γ σ)
              (p : res k (ext k Γ A) σ τ (pairCS k Γ A σ s (dsk k Γ A a σ s))
                   ≡ᶠ pairCS k Γ A (σ ⊙ᵉ τ) (res k Γ σ τ s) (dsk k Γ A a (σ ⊙ᵉ τ) (res k Γ σ τ s)))
            → coeᶠ (apᶠ (DSk k (ext k Γ A) (P k Γ A a) (σ ⊙ᵉ τ)) p)
                   (dres k (ext k Γ A) (P k Γ A a) σ τ (pairCS k Γ A σ s (dsk k Γ A a σ s)) (reflD k Γ A a σ s))
              ≡ᶠ reflD k Γ A a (σ ⊙ᵉ τ) (res k Γ σ τ s)
  E : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) {m : ℕᵉ}
      (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ)
      (Y : ΠTh (suc k) (suc m) (FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)))) (τ : Thᵉ (suc k) (suc m))
    → TG k Γ A a σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))
                     (reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)) Y τ
      ≡ᶠ (xs k Γ A a σ s τ ≡ ix {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))} Y τ)

  P zero    Γ A a = ttᵉ
  P (suc k) Γ A a = P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) ,ᵉ Plab k Γ A a

  PF k Γ A a σ s q γ y r =
    JD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (λ q' r' → sndᵉ A σ s γ q' → Set) (λ y' → sndᵉ a σ s γ ≡ y') q r y

  Plab zero          Γ A a σ s x r = PL0 Γ A a σ s x r
  Plab (suc zero)    Γ A a σ s x r = PF1s Γ A a σ (fst s) (snd s) (fst x) (snd x) r
  Plab (suc (suc zero)) Γ A a σ s x r = PF2s Γ A a σ (fst s) (snd s) (fst x) (snd x) r
  Plab (suc (suc (suc k))) Γ A a σ s x r = PF (suc (suc (suc k))) Γ A a σ (fst s) (snd s) (fst x) (snd x) r

  TG k Γ A a σ s q r Y τ =
    Plab k Γ A a (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q))
         (labΣ k Γ A σ (s , (q , Y)) τ)
         (dres k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ τ (pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) q) r)

  reflD zero    Γ A a σ s = tt
  reflD (suc k) Γ A a {m} σ s =
      reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)
    , JFY.fromR {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))}
                (xs k Γ A a σ s)
                (TG k Γ A a σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))
                                (reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)))
                (E k Γ A a σ s) (tab (xs k Γ A a σ s)) (reflΠ (xs k Γ A a σ s))

  JD zero    Γ A a σ s C c q r = c
  JD (suc k) Γ A a {m} σ s C c qQ rR =
    JD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)
       (λ q' r' → (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q')) (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q'))
                → C (q' , Q') (r' , R'))
       (λ Q' R' → JFY.JΠᶠ {suc k} {suc m} {FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))}
                          (xs k Γ A a σ s)
                          (TG k Γ A a σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s))
                                          (reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)))
                          (E k Γ A a σ s)
                          (λ Q'' R'' → C (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s) , Q'')
                                         (reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s) , R''))
                          c Q' R')
       (fst qQ) (fst rR) (snd qQ) (snd rR)

  JD-β zero    Γ A a σ s C c = reflᶠ
  JD-β (suc k) Γ A a {m} σ s C c =
    trᶠ (happ (happ (JD-β k Γ₀ A₀ a₀ σ s₀ M lay) (tab (xs k Γ A a σ s))) (snd (reflD (suc k) Γ A a σ s)))
        (JFY.JΠᶠ-β {suc k} {suc m} {FA k Γ A σ s d₀} (xs k Γ A a σ s) (TG k Γ A a σ s d₀ r₀) (E k Γ A a σ s)
                   (λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')) c)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      s₀ = LvlR.dec (sndᵉ Γ) σ s
      d₀ = dsk k Γ₀ A₀ a₀ σ s₀
      r₀ = reflD k Γ₀ A₀ a₀ σ s₀
      M : (q' : DSk k Γ₀ A₀ σ s₀) → DSk k (ext k Γ₀ A₀) (P k Γ₀ A₀ a₀) σ (pairCS k Γ₀ A₀ σ s₀ q') → Set _
      M q' r' = (Q' : ΠTh (suc k) (suc m) (FA k Γ A σ s q')) (R' : ΠTh (suc k) (suc m) (TG k Γ A a σ s q' r' Q'))
              → C (q' , Q') (r' , R')
      lay : M d₀ r₀
      lay Q' R' = JFY.JΠᶠ {suc k} {suc m} {FA k Γ A σ s d₀} (xs k Γ A a σ s) (TG k Γ A a σ s d₀ r₀) (E k Γ A a σ s)
                          (λ Q'' R'' → C (d₀ , Q'') (r₀ , R'')) c Q' R'

  dres-refl zero    Γ A a σ τ s p = reflᶠ
  dres-refl (suc k) {d} Γ A a {m} {l} σ τ s p =
    coeΣ {S = Σ (CS (suc k) Γ (σ ⊙ᵉ τ)) (DSk (suc k) Γ A (σ ⊙ᵉ τ))} {D₁ = D₁} {D₂ = λ c r → ΠTh (suc k) (suc l) (Gυ (c , r))}
         p pu (apᶠ (λ z → ΠTh (suc k) (suc l) (Gυ z)) ρ)
         (coe-tab Gυ ρ dl ∙ᶠ tab-cong {suc k} {suc l} {Gυ ((s' , D') , reflD k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) (dec (σ ⊙ᵉ τ) s'))} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      P₀ = P k Γ₀ A₀ a₀
      open LvlR (sndᵉ Γ) using (dec ; dec-res ; lab ; lab-res ; res')
      s₀ = dec σ s
      s' = res' σ τ s
      D = dsk (suc k) Γ A a σ s
      D' = dsk (suc k) Γ A a (σ ⊙ᵉ τ) s'
      d₀ = dsk k Γ₀ A₀ a₀ σ s₀
      r₀ = reflD k Γ₀ A₀ a₀ σ s₀
      xσ = xs k Γ A a σ s
      xτ = xs k Γ A a (σ ⊙ᵉ τ) s'
      S : Set
      S = Σ (CS (suc k) Γ (σ ⊙ᵉ τ)) (DSk (suc k) Γ A (σ ⊙ᵉ τ))
      D₁ : S → Set
      D₁ c = DSk k (ext k Γ₀ A₀) P₀ (σ ⊙ᵉ τ) (decΣ k Γ A (σ ⊙ᵉ τ) c)
      Gυ : Σ S D₁ → Thᵉ (suc k) (suc l) → Set
      Gυ z υ = Plab k Γ A a ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (ext k Γ₀ A₀) (σ ⊙ᵉ τ) υ (decΣ k Γ A (σ ⊙ᵉ τ) (fst z)))
                    (labΣ k Γ A (σ ⊙ᵉ τ) (fst z) υ)
                    (dres k (ext k Γ₀ A₀) P₀ (σ ⊙ᵉ τ) υ (decΣ k Γ A (σ ⊙ᵉ τ) (fst z)) (snd z))
      -- The lower part.
      W = dres k (ext k Γ₀ A₀) P₀ σ τ (pairCS k Γ₀ A₀ σ s₀ d₀) r₀
      p' : res k (ext k Γ₀ A₀) σ τ (pairCS k Γ₀ A₀ σ s₀ d₀)
           ≡ᶠ pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀) (dsk k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀))
      p' = symᶠ (rp k Γ₀ A₀ σ τ s₀ d₀) ∙ᶠ apᶠ (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀)) (dres-dsk k Γ₀ A₀ a₀ σ τ s₀)
      F' : CS k Γ₀ (σ ⊙ᵉ τ) → Set
      F' c = DSk k (ext k Γ₀ A₀) P₀ (σ ⊙ᵉ τ) (pairCS k Γ₀ A₀ (σ ⊙ᵉ τ) c (dsk k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) c))
      pu : coeᶠ (apᶠ D₁ p) (dq₁ k (ext (suc k) Γ A) P₀ σ τ (s , D) r₀) ≡ᶠ reflD k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) (dec (σ ⊙ᵉ τ) s')
      pu = c-same
        (c-∘ (c-co (apᶠ D₁ p) (dq₁ k (ext (suc k) Γ A) P₀ σ τ (s , D) r₀))
             (c-co (apᶠ (DSk k (ext k Γ₀ A₀) P₀ (σ ⊙ᵉ τ)) (symᶠ (decresΣ k Γ A σ τ (s , D)))) W))
        (c-∘ (c-eq (symᶠ (apdCoe F' (λ c → reflD k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) c) (symᶠ (dec-res σ τ s))))
                   (c-co (apᶠ F' (symᶠ (dec-res σ τ s))) (reflD k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ s₀))))
             (c-eq (symᶠ (dres-refl k Γ₀ A₀ a₀ σ τ s₀ p'))
                   (c-co (apᶠ (DSk k (ext k Γ₀ A₀) P₀ (σ ⊙ᵉ τ)) p') W)))
      ρ : _≡ᶠ_ {A = Σ S D₁} ((s' , dres (suc k) Γ A σ τ s D) , dq₁ k (ext (suc k) Γ A) P₀ σ τ (s , D) r₀)
                           ((s' , D') , reflD k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) (dec (σ ⊙ᵉ τ) s'))
      ρ = pairᶠ {B = D₁} p pu
      -- The top labels.
      R = snd (reflD (suc k) Γ A a σ s)
      dl : (υ : Thᵉ (suc k) (suc l)) → Gυ ((s' , dres (suc k) Γ A σ τ s D) , dq₁ k (ext (suc k) Γ A) P₀ σ τ (s , D) r₀) υ
      dl υ = dlab k (ext (suc k) Γ A) P₀ (Plab k Γ A a) σ τ υ (s , D) r₀
                  (ix {suc k} {suc m} {TG k Γ A a σ s d₀ r₀ (tab xσ)} R (τ ⊙ᵉ υ))
      Eσ : (w : Thᵉ (suc k) (suc m)) → _
      Eσ w = E k Γ A a σ s (tab xσ) w
      Eτ : (υ : Thᵉ (suc k) (suc l)) → _
      Eτ υ = E k Γ A a (σ ⊙ᵉ τ) s' (tab xτ) υ
      pt : (υ : Thᵉ (suc k) (suc l))
         → coeᶠ (apᶠ (λ z → Gυ z υ) ρ) (dl υ)
           ≡ᶠ coeᶠ (symᶠ (Eτ υ)) (ix {suc k} {suc l} {λ u → xτ u ≡ ix {suc k} {suc l} {FA k Γ A (σ ⊙ᵉ τ) s' (dsk k Γ₀ A₀ a₀ (σ ⊙ᵉ τ) (dec (σ ⊙ᵉ τ) s'))} (tab xτ) u}
                                         (reflΠ xτ) υ)
      pt υ = c-same
        (c-∘ (c-co (apᶠ (λ z → Gυ z υ) ρ) (dl υ))
         (c-∘ (dlab-c k (ext (suc k) Γ A) P₀ (Plab k Γ A a) σ τ υ (s , D) r₀ (ix {suc k} {suc m} {TG k Γ A a σ s d₀ r₀ (tab xσ)} R (τ ⊙ᵉ υ)))
          (c-eq (ix-tab {suc k} {suc m} {TG k Γ A a σ s d₀ r₀ (tab xσ)}
                        (λ w → coeᶠ (symᶠ (Eσ w)) (ix {suc k} {suc m} {λ u → xσ u ≡ ix {suc k} {suc m} {FA k Γ A σ s d₀} (tab xσ) u}
                                                      (reflΠ xσ) w))
                        (τ ⊙ᵉ υ))
           (c-∘ (c-co (symᶠ (Eσ (τ ⊙ᵉ υ))) _) (crefl k Γ A a σ s (τ ⊙ᵉ υ))))))
        (c-∘ (c-∘ (c-co (symᶠ (Eτ υ)) _) (crefl k Γ A a (σ ⊙ᵉ τ) s' υ))
             (c-sec {S = λ i → CS k Γ₀ i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c}
                    (λ i c γ → sndᵉ a i c γ ≡ sndᵉ a i c γ) (λ i c γ → refl)
                    (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (lab-res σ τ υ s (Pth k Γ σ τ υ s))))

  E zero    Γ A a σ s Y τ = reflᶠ

  E (suc zero) Γ A a {m} σ s Y τ =
    let Γ₀ = fstᵉ Γ
        A₀ = fstᵉ A
        a₀ = fstᵉ a
        s₀ = LvlR.dec (sndᵉ Γ) σ s
        s* = res (suc zero) Γ₀ σ τ s₀
        d₀ = dsk (suc zero) Γ₀ A₀ a₀ σ s₀
        γ = LvlR.lab (sndᵉ Γ) σ s τ
        y = ix {suc (suc zero)} {suc m} {FA (suc zero) Γ A σ s d₀} Y τ
        V : DSk (suc zero) Γ₀ A₀ (σ ⊙ᵉ τ) s* → Set
        V = sndᵉ A (σ ⊙ᵉ τ) s* γ
        Dq : DSk (suc zero) Γ₀ A₀ (σ ⊙ᵉ τ) s* → Set
        Dq q = DSk (suc zero) (ext (suc zero) Γ₀ A₀) (P (suc zero) Γ₀ A₀ a₀) (σ ⊙ᵉ τ) (pairCS (suc zero) Γ₀ A₀ (σ ⊙ᵉ τ) s* q)
        f : (q : DSk (suc zero) Γ₀ A₀ (σ ⊙ᵉ τ) s*) → Dq q → V q → Set
        f q r y' = PF1s Γ A a (σ ⊙ᵉ τ) s* q γ y' r
        e₁ = dres-dsk (suc zero) Γ₀ A₀ a₀ σ τ s₀
        pp = apᶠ (pairCS (suc zero) Γ₀ A₀ (σ ⊙ᵉ τ) s*) e₁
        hr : coeᶠ (apᶠ Dq e₁) (dres (suc zero) (ext (suc zero) Γ₀ A₀) (P (suc zero) Γ₀ A₀ a₀) σ τ (pairCS (suc zero) Γ₀ A₀ σ s₀ d₀)
                                    (reflD (suc zero) Γ₀ A₀ a₀ σ s₀))
             ≡ᶠ reflD (suc zero) Γ₀ A₀ a₀ (σ ⊙ᵉ τ) s*
        hr = coe-irrᶠ (apᶠ Dq e₁) (apᶠ (DSk (suc zero) (ext (suc zero) Γ₀ A₀) (P (suc zero) Γ₀ A₀ a₀) (σ ⊙ᵉ τ)) pp) _
             ∙ᶠ dres-refl (suc zero) Γ₀ A₀ a₀ σ τ s₀ pp
    in trᶠ (JDat {D = Dq} {V = V} f e₁ hr y) (pathCoe V e₁ (sndᵉ a (σ ⊙ᵉ τ) s* γ) y)
  E (suc (suc zero)) Γ A a {m} σ s Y τ =
    let Γ₀ = fstᵉ Γ
        A₀ = fstᵉ A
        a₀ = fstᵉ a
        s₀ = LvlR.dec (sndᵉ Γ) σ s
        s* = res (suc (suc zero)) Γ₀ σ τ s₀
        d₀ = dsk (suc (suc zero)) Γ₀ A₀ a₀ σ s₀
        γ = LvlR.lab (sndᵉ Γ) σ s τ
        y = ix {suc (suc (suc zero))} {suc m} {FA (suc (suc zero)) Γ A σ s d₀} Y τ
        V : DSk (suc (suc zero)) Γ₀ A₀ (σ ⊙ᵉ τ) s* → Set
        V = sndᵉ A (σ ⊙ᵉ τ) s* γ
        Dq : DSk (suc (suc zero)) Γ₀ A₀ (σ ⊙ᵉ τ) s* → Set
        Dq q = DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) (P (suc (suc zero)) Γ₀ A₀ a₀) (σ ⊙ᵉ τ) (pairCS (suc (suc zero)) Γ₀ A₀ (σ ⊙ᵉ τ) s* q)
        f : (q : DSk (suc (suc zero)) Γ₀ A₀ (σ ⊙ᵉ τ) s*) → Dq q → V q → Set
        f q r y' = PF2s Γ A a (σ ⊙ᵉ τ) s* q γ y' r
        e₁ = dres-dsk (suc (suc zero)) Γ₀ A₀ a₀ σ τ s₀
        pp = apᶠ (pairCS (suc (suc zero)) Γ₀ A₀ (σ ⊙ᵉ τ) s*) e₁
        hr : coeᶠ (apᶠ Dq e₁) (dres (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) (P (suc (suc zero)) Γ₀ A₀ a₀) σ τ (pairCS (suc (suc zero)) Γ₀ A₀ σ s₀ d₀)
                                    (reflD (suc (suc zero)) Γ₀ A₀ a₀ σ s₀))
             ≡ᶠ reflD (suc (suc zero)) Γ₀ A₀ a₀ (σ ⊙ᵉ τ) s*
        hr = coe-irrᶠ (apᶠ Dq e₁) (apᶠ (DSk (suc (suc zero)) (ext (suc (suc zero)) Γ₀ A₀) (P (suc (suc zero)) Γ₀ A₀ a₀) (σ ⊙ᵉ τ)) pp) _
             ∙ᶠ dres-refl (suc (suc zero)) Γ₀ A₀ a₀ σ τ s₀ pp
    in trᶠ (JDat {D = Dq} {V = V} f e₁ hr y)
           (trᶠ (β2s Γ A a (σ ⊙ᵉ τ) s* γ (coeᶠ (apᶠ V e₁) y) _ _ _) (pathCoe V e₁ (sndᵉ a (σ ⊙ᵉ τ) s* γ) y))
  E (suc (suc (suc k))) Γ A a {m} σ s Y τ =
    let Γ₀ = fstᵉ Γ
        A₀ = fstᵉ A
        a₀ = fstᵉ a
        s₀ = LvlR.dec (sndᵉ Γ) σ s
        s* = res (suc (suc (suc k))) Γ₀ σ τ s₀
        d₀ = dsk (suc (suc (suc k))) Γ₀ A₀ a₀ σ s₀
        γ = LvlR.lab (sndᵉ Γ) σ s τ
        y = ix {suc (suc (suc (suc k)))} {suc m} {FA (suc (suc (suc k))) Γ A σ s d₀} Y τ
        V : DSk (suc (suc (suc k))) Γ₀ A₀ (σ ⊙ᵉ τ) s* → Set
        V = sndᵉ A (σ ⊙ᵉ τ) s* γ
        Dq : DSk (suc (suc (suc k))) Γ₀ A₀ (σ ⊙ᵉ τ) s* → Set
        Dq q = DSk (suc (suc (suc k))) (ext (suc (suc (suc k))) Γ₀ A₀) (P (suc (suc (suc k))) Γ₀ A₀ a₀) (σ ⊙ᵉ τ) (pairCS (suc (suc (suc k))) Γ₀ A₀ (σ ⊙ᵉ τ) s* q)
        M : (q : DSk (suc (suc (suc k))) Γ₀ A₀ (σ ⊙ᵉ τ) s*) → Dq q → Set₁
        M q r = V q → Set
        b : V (dsk (suc (suc (suc k))) Γ₀ A₀ a₀ (σ ⊙ᵉ τ) s*) → Set
        b y' = sndᵉ a (σ ⊙ᵉ τ) s* γ ≡ y'
        f : (q : DSk (suc (suc (suc k))) Γ₀ A₀ (σ ⊙ᵉ τ) s*) → Dq q → V q → Set
        f q r y' = JD (suc (suc (suc k))) Γ₀ A₀ a₀ (σ ⊙ᵉ τ) s* M b q r y'
        e₁ = dres-dsk (suc (suc (suc k))) Γ₀ A₀ a₀ σ τ s₀
        pp = apᶠ (pairCS (suc (suc (suc k))) Γ₀ A₀ (σ ⊙ᵉ τ) s*) e₁
        hr : coeᶠ (apᶠ Dq e₁) (dres (suc (suc (suc k))) (ext (suc (suc (suc k))) Γ₀ A₀) (P (suc (suc (suc k))) Γ₀ A₀ a₀) σ τ (pairCS (suc (suc (suc k))) Γ₀ A₀ σ s₀ d₀)
                                    (reflD (suc (suc (suc k))) Γ₀ A₀ a₀ σ s₀))
             ≡ᶠ reflD (suc (suc (suc k))) Γ₀ A₀ a₀ (σ ⊙ᵉ τ) s*
        hr = coe-irrᶠ (apᶠ Dq e₁) (apᶠ (DSk (suc (suc (suc k))) (ext (suc (suc (suc k))) Γ₀ A₀) (P (suc (suc (suc k))) Γ₀ A₀ a₀) (σ ⊙ᵉ τ)) pp) _
             ∙ᶠ dres-refl (suc (suc (suc k))) Γ₀ A₀ a₀ σ τ s₀ pp
    in trᶠ (JDat {D = Dq} {V = V} f e₁ hr y)
        (trᶠ (happ (JD-β (suc (suc (suc k))) Γ₀ A₀ a₀ (σ ⊙ᵉ τ) s* M b) (coeᶠ (apᶠ V e₁) y))
             (pathCoe V e₁ (sndᵉ a (σ ⊙ᵉ τ) s* γ) y))
