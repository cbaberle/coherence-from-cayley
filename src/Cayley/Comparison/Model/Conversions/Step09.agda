{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Two boundaries over different contexts and types can be related level by
-- level by coercions; between boundaries of one type this is equality.
--
-- J at one based path is then compared along such relations.  The lemmas are
-- for the rule JN, J along a morphism of based path spaces.
--
--   DCo k u v      u and v are dependent skeleta over possibly different
--                  contexts, towers and closures, related levelwise: the
--                  lower parts by DCo, and every top label of u a
--                  coercion of v's (CoeOf);
--   dco-refl, dco-inv, dco-∘, dco-eq, dco-coe
--                  the relation is an equivalence, and holds along paths
--                  of skeleta and of closures;
--   dco-same       two skeleta of one type related to the same skeleton
--                  are equal (pair≡ and c-tup per level): the relation
--                  is functional where the types agree;
--   dco-φ, dco-cvS, dco-dres
--                  φ f, the action of a conversion, and restriction are
--                  levelwise coercions (φL-c, cvL-c, dlab-c);
--   Jb-rel, Jᶠ-rel
--                  Model.JUpToEquality's Jb and Jᶠ along coercions of the
--                  type, the base point, the motive, the base and the
--                  arguments (as Conversions.Step08.Jb0-rel: Jb is stuck
--                  on the path only, so its motive is compared by funextᴺ).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; dlab-c ; CMap ; cmS ; LvlM ; rx ; φ ; φ-nat ;
                                    module RxStep)
open import Cayley.Comparison.Model.JUpToEquality using (Jb ; Jᶠ)
open import Cayley.Comparison.Model.BasedPaths using (FA)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.Conversions.Step07 using (funextᴺ)
open import Cayley.Comparison.Model.Conversions.Step08 using (c-tup ; pair≡)

------------------------------------------------------------------------
-- Levelwise coercions of skeleta.

DCo : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
      {s : CS k Γ σ} {s' : CS k Δ σ} → DSk k Γ A σ s → DSk k Δ B σ s' → SSet₁
DCo zero    u v = ⊤ᵉ₁
DCo (suc k) {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v =
  Σᵉ (DCo k {Γ = fstᵉ Γ} {fstᵉ Δ} {fstᵉ A} {fstᵉ B} {m} {σ} {LvlR.dec (sndᵉ Γ) σ s} {LvlR.dec (sndᵉ Δ) σ s'} (fst u) (fst v))
     (λ _ → (τ : Thᵉ (suc k) (suc m)) → CoeOf (ix {suc k} {suc m} {FA k Γ A σ s (fst u)} (snd u) τ)
                                              (ix {suc k} {suc m} {FA k Δ B σ s' (fst v)} (snd v) τ))

dco-refl : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)} {s : CS k Γ σ}
           (u : DSk k Γ A σ s) → DCo k {Γ = Γ} {Γ} {A} {A} {m} {σ} {s} {s} u u
dco-refl zero    u       = ttᵉ
dco-refl (suc k) (u , U) = dco-refl k u ,ᵉ (λ τ → cmk reflᶠ reflᶠ)

dco-inv : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
          {s : CS k Γ σ} {s' : CS k Δ σ} (u : DSk k Γ A σ s) (v : DSk k Δ B σ s')
        → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v → DCo k {Γ = Δ} {Γ} {B} {A} {m} {σ} {s'} {s} v u
dco-inv zero    u       v       h          = ttᵉ
dco-inv (suc k) (u , U) (v , V) (h ,ᵉ H) = dco-inv k u v h ,ᵉ (λ τ → c-inv (H τ))

dco-∘ : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ Θ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {C : DTw k Θ} {m : ℕᵉ}
        {σ : Thᵉ (suc m) (suc d)} {s : CS k Γ σ} {s' : CS k Δ σ} {s'' : CS k Θ σ}
        (u : DSk k Γ A σ s) (v : DSk k Δ B σ s') (w : DSk k Θ C σ s'')
      → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v → DCo k {Γ = Δ} {Θ} {B} {C} {m} {σ} {s'} {s''} v w
      → DCo k {Γ = Γ} {Θ} {A} {C} {m} {σ} {s} {s''} u w
dco-∘ zero    u       v       w       h          h'           = ttᵉ
dco-∘ (suc k) (u , U) (v , V) (w , W) (h ,ᵉ H) (h' ,ᵉ H') = dco-∘ k u v w h h' ,ᵉ (λ τ → c-∘ (H τ) (H' τ))

-- Along a path of skeleta.
dco-eq : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
         {s : CS k Γ σ} {s' : CS k Δ σ} {u u' : DSk k Γ A σ s} (v : DSk k Δ B σ s') → u' ≡ᶠ u
       → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u' v
dco-eq k v reflᶠ h = h

-- Along a path of closures.
dco-coe : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)} {s s' : CS k Γ σ}
          (p : s ≡ᶠ s') (u : DSk k Γ A σ s)
        → DCo k {Γ = Γ} {Γ} {A} {A} {m} {σ} {s'} {s} (coeᶠ (apᶠ (DSk k Γ A σ) p) u) u
dco-coe k reflᶠ u = dco-refl k u

-- Related to the same skeleton, two skeleta of one type are equal.
dco-same : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m : ℕᵉ} {σ : Thᵉ (suc m) (suc d)}
           {s : CS k Γ σ} {s' : CS k Δ σ} (u v : DSk k Γ A σ s) (w : DSk k Δ B σ s')
         → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u w → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} v w → u ≡ᶠ v
dco-same zero    u       v       w       hu         hv         = reflᶠ
dco-same (suc k) {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} (u , U) (v , V) (w , W) (hu ,ᵉ HU) (hv ,ᵉ HV) =
  pair≡ {V = λ z → ΠTh (suc k) (suc m) (FA k Γ A σ s z)} (dco-same k u v w hu hv)
        (c-tup (suc k) (suc m) {FA k Γ A σ s u} {FA k Γ A σ s v} U V (λ τ → c-∘ (HV τ) (c-inv (HU τ))))

------------------------------------------------------------------------
-- φ, conversions and restriction act by levelwise coercions.

dco-φ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
        (q : DSk k Δ (rx k f A) σ s)
      → DCo k {Γ = Γ} {Δ} {A} {rx k f A} {m} {σ} {cmS k f σ s} {s} (φ k f A σ s q) q
dco-φ zero    f A σ s q = ttᵉ
dco-φ (suc k) {Δ = Δ} {Γ} f A {m} σ s (q , Q) =
  dco-∘ k (R.φ₁ σ s q) (φ k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) q) q
        (dco-coe k (symᶠ (LvlM.mS-dec (sndᵉ f) σ s)) (φ k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) q))
        (dco-φ k (fstᵉ f) (fstᵉ A) σ (LvlR.dec (sndᵉ Δ) σ s) q)
  ,ᵉ (λ τ → c-eq (ix-tab {suc k} {suc m} {R.GΓ σ (LvlM.mS (sndᵉ f) σ s) (R.φ₁ σ s q)}
                         (λ τ' → R.φL σ s q τ' (ix {suc k} {suc m} {R.QF σ s q} Q τ')) τ)
                 (R.φL-c σ s q τ (ix {suc k} {suc m} {R.QF σ s q} Q τ)))
  where module R = RxStep k (rx k) (φ k) (φ-nat k) f A

dco-cvS : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
          (q : DSk k Γ A σ s)
        → DCo k {Γ = Γ} {Γ} {B} {A} {m} {σ} {s} {s} (cvS k {Γ = Γ} {A} {B} e σ s q) q
dco-cvS zero    e σ s q = ttᵉ
dco-cvS (suc k) {Γ = Γ} {A} {B} e {m} σ s (q , Q) =
  dco-cvS k (fstᵉ e) σ (LvlR.dec (sndᵉ Γ) σ s) q
  ,ᵉ (λ τ → c-eq (ix-tab {suc k} {suc m} {CS.FB' σ s (cvS k (fstᵉ e) σ (LvlR.dec (sndᵉ Γ) σ s) q)}
                         (λ τ' → CS.cvL σ s q τ' (ix {suc k} {suc m} {CS.FA' σ s q} Q τ')) τ)
                 (CS.cvL-c σ s q τ (ix {suc k} {suc m} {CS.FA' σ s q} Q τ)))
  where module CS = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e) (sndᵉ e)

dco-dres : (k : ℕᵉ) {d : ℕᵉ} {Γ Δ : CTw k d} {A : DTw k Γ} {B : DTw k Δ} {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
           (τ : Thᵉ (suc l) (suc m)) (s : CS k Γ σ) (s' : CS k Δ σ) (u : DSk k Γ A σ s) (v : DSk k Δ B σ s')
         → DCo k {Γ = Γ} {Δ} {A} {B} {m} {σ} {s} {s'} u v
         → DCo k {Γ = Γ} {Δ} {A} {B} {l} {σ ⊙ᵉ τ} {res k Γ σ τ s} {res k Δ σ τ s'} (dres k Γ A σ τ s u) (dres k Δ B σ τ s' v)
dco-dres zero    σ τ s s' u v h = ttᵉ
dco-dres (suc k) {Γ = Γ} {Δ} {A} {B} {m} {l} σ τ s s' (u , U) (v , V) (h ,ᵉ H) =
  dco-∘ k (dq₁ k Γ (fstᵉ A) σ τ s u) (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) u) (dq₁ k Δ (fstᵉ B) σ τ s' v)
        (dco-coe k (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s)) (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) u))
        (dco-∘ k (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) u)
                 (dres k (fstᵉ Δ) (fstᵉ B) σ τ (LvlR.dec (sndᵉ Δ) σ s') v) (dq₁ k Δ (fstᵉ B) σ τ s' v)
                 (dco-dres k σ τ (LvlR.dec (sndᵉ Γ) σ s) (LvlR.dec (sndᵉ Δ) σ s') u v h)
                 (dco-inv k (dq₁ k Δ (fstᵉ B) σ τ s' v) (dres k (fstᵉ Δ) (fstᵉ B) σ τ (LvlR.dec (sndᵉ Δ) σ s') v)
                          (dco-coe k (symᶠ (LvlR.dec-res (sndᵉ Δ) σ τ s')) (dres k (fstᵉ Δ) (fstᵉ B) σ τ (LvlR.dec (sndᵉ Δ) σ s') v))))
  ,ᵉ (λ υ → c-eq (ix-tab {suc k} {suc l} {FA k Γ A (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s) (dq₁ k Γ (fstᵉ A) σ τ s u)}
                         (λ υ' → dlab k Γ (fstᵉ A) (sndᵉ A) σ τ υ' s u (ix {suc k} {suc m} {FA k Γ A σ s u} U (τ ⊙ᵉ υ'))) υ)
                 (c-∘ (dlab-c k Γ (fstᵉ A) (sndᵉ A) σ τ υ s u (ix {suc k} {suc m} {FA k Γ A σ s u} U (τ ⊙ᵉ υ)))
                      (c-∘ (H (τ ⊙ᵉ υ))
                           (c-inv (c-eq (ix-tab {suc k} {suc l} {FA k Δ B (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Δ) σ τ s') (dq₁ k Δ (fstᵉ B) σ τ s' v)}
                                                (λ υ' → dlab k Δ (fstᵉ B) (sndᵉ B) σ τ υ' s' v
                                                             (ix {suc k} {suc m} {FA k Δ B σ s' v} V (τ ⊙ᵉ υ'))) υ)
                                        (dlab-c k Δ (fstᵉ B) (sndᵉ B) σ τ υ s' v (ix {suc k} {suc m} {FA k Δ B σ s' v} V (τ ⊙ᵉ υ))))))))

------------------------------------------------------------------------
-- Model.JUpToEquality's Jb and Jᶠ along coercions.

private
  Jb-fin : {A : Set} {u : A} {C' C : (y : A) → u ≡ y → Set} → C' ≡ᶠ C
         → {c' : C' u refl} {c : C u refl} → CoeOf c' c → (y : A) (p : u ≡ y) → CoeOf (Jb C' c' y p) (Jb C c y p)
  Jb-fin {u = u} {C = C} reflᶠ {c'} {c} (cmk reflᶠ reflᶠ) y p = cmk reflᶠ reflᶠ

Jb-rel : {A' A : Set} {u' : A'} {u : A} → CoeOf u u'
       → {C' : (y : A') → u' ≡ y → Set} {C : (y : A) → u ≡ y → Set}
       → ((y' : A') (p' : u' ≡ y') (y : A) (p : u ≡ y) → CoeOf y y' → CoeOf p p' → C' y' p' ≡ᶠ C y p)
       → {c' : C' u' refl} {c : C u refl} → CoeOf c' c
       → (y' : A') (p' : u' ≡ y') (y : A) (p : u ≡ y) → CoeOf y y' → CoeOf p p' → CoeOf (Jb C' c' y' p') (Jb C c y p)
Jb-rel (cmk reflᶠ reflᶠ) {C'} {C} hC hc y' p' .y' .p' (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) =
  Jb-fin (funextᴺ (λ y → funextᴺ (λ p → hC y p y p (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)))) hc y' p'

Jᶠ-rel : {A' A : Set} {u' : A'} {u : A} → CoeOf u u'
       → (T' : A' → Set) (T : A → Set) (E' : (y : A') → (u' ≡ y) ≡ᶠ T' y) (E : (y : A) → (u ≡ y) ≡ᶠ T y)
       → {C' : (y : A') → T' y → Set} {C : (y : A) → T y → Set}
       → ((y' : A') (q' : T' y') (y : A) (q : T y) → CoeOf y y' → CoeOf q q' → C' y' q' ≡ᶠ C y q)
       → {c' : C' u' (coeᶠ (E' u') refl)} {c : C u (coeᶠ (E u) refl)} → CoeOf c' c
       → (y' : A') (q' : T' y') (y : A) (q : T y) → CoeOf y y' → CoeOf q q' → CoeOf (Jᶠ T' E' C' c' y' q') (Jᶠ T E C c y q)
Jᶠ-rel hu T' T E' E {C'} {C} hC hc y' q' y q hy hq =
  c-∘ (c-co _ _)
      (c-∘ (Jb-rel hu {C' = λ z p → C' z (coeᶠ (E' z) p)} {C = λ z p → C z (coeᶠ (E z) p)}
                   (λ z' p' z p hz hp → hC z' (coeᶠ (E' z') p') z (coeᶠ (E z) p) hz (c-∘ (c-co (E z) p) (c-∘ hp (c-inv (c-co (E' z') p')))))
                   hc y' (coeᶠ (symᶠ (E' y')) q') y (coeᶠ (symᶠ (E y)) q) hy
                   (c-∘ (c-co (symᶠ (E y)) q) (c-∘ hq (c-inv (c-co (symᶠ (E' y')) q')))))
           (c-inv (c-co _ _)))
