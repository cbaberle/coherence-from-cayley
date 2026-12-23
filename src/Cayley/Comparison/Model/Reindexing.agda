{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Maps of contexts in the simplicial model, and substitution into types
-- along them.
--
--   CoeOf, c-…     y is a coercion of x; two coercions of one point
--                  agree (outer K).  Naturality proofs below build one
--                  CoeOf per side and compare them once (c-same);
--   LvlM, CMap     a map of context towers, one level at a time: the
--                  skeleton map mS with its naturality (mS-res), its
--                  compatibility with dec (mS-dec), the label map mL,
--                  and its compatibility with lab (mL-lab, for any
--                  path);  cmS, cmS-res read it;
--   rx, φ, φ-nat   reindexing A[f] of A : DTw k Γ along f : Δ → Γ: its
--                  label at σ over (s, x, q) is A's label at
--                  (f s, mL x, φ q); φ moves boundaries (the first
--                  layer along mS-dec, each label along the triple
--                  (pp, mL-lab, pq) by trG at reflᵉ), and φ-nat is its
--                  naturality.  The successor level is a module over
--                  the level below (RxStep), so no signature in the
--                  knot needs to unfold a sibling;
--   !m             the terminal map Γ → ε (weakening of closed towers).
--
-- At closed levels every path of a constructed map reduces to reflᶠ, so
-- substitution computes.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Reindexing where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ;
                               Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trF≡ ; trF-coe ; trG ; trG≡ ; trG-coe ; _∙ᶠ_ ; coe-trᶠ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trG-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (⊤ₒ ; ε ; εpt)

------------------------------------------------------------------------
-- Coercion witnesses.

record CoeOf {A B : Set} (y : B) (x : A) : SSet₁ where
  constructor cmk
  field
    cp : A ≡ᶠ B
    ce : y ≡ᶠ coeᶠ cp x

c-co : {A B : Set} (c : A ≡ᶠ B) (x : A) → CoeOf (coeᶠ c x) x
c-co c x = cmk c reflᶠ

c-∘ : {A B C : Set} {w : A} {x : B} {y : C} → CoeOf y x → CoeOf x w → CoeOf y w
c-∘ {w = w} (cmk p e) (cmk p' e') = cmk (trᶠ p' p) (e ∙ᶠ apᶠ (coeᶠ p) e' ∙ᶠ coe-trᶠ p' p w)

c-eq : {A B : Set} {x : A} {y y' : B} → y' ≡ᶠ y → CoeOf y x → CoeOf y' x
c-eq h (cmk p e) = cmk p (h ∙ᶠ e)

coe-inv : {A B : Set} (p : A ≡ᶠ B) {x : A} {y : B} → y ≡ᶠ coeᶠ p x → x ≡ᶠ coeᶠ (symᶠ p) y
coe-inv reflᶠ h = symᶠ h

c-inv : {A B : Set} {x : A} {y : B} → CoeOf y x → CoeOf x y
c-inv (cmk p e) = cmk (symᶠ p) (coe-inv p e)

c-same : {A B : Set} {w : A} {y y' : B} → CoeOf y w → CoeOf y' w → y ≡ᶠ y'
c-same {w = w} (cmk p e) (cmk p' e') = e ∙ᶠ coe-irrᶠ p p' w ∙ᶠ symᶠ e'

c-trF : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
        (p : trᵉ S e s ≡ᶠ t) (x : F i s) → CoeOf (trF F e p x) x
c-trF F e p x = cmk (trF≡ F e p) (trF-coe F e p x)

c-trG : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
        {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p : trᵉ S e s ≡ᶠ t)
        {x : T i s} {x' : T j t} (px : trF T e p x ≡ᶠ x') {u : U i s} {u' : U j t} (pu : trF U e p u ≡ᶠ u')
        (g : G i s x u) → CoeOf (trG G e p px pu g) g
c-trG G e p px pu g = cmk (trG≡ G e p px pu) (trG-coe G e p px pu g)

-- dlab is a coercion.
dlab-c : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ))
         (Yk : (σ₀ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk k (fstᵉ Γ) Y₀ σ₀ s₀ → Set)
         {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ)
         (q : DSk k (fstᵉ Γ) Y₀ σ (LvlR.dec (sndᵉ Γ) σ s))
         (z : Yk (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res k (fstᵉ Γ) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s (τ ⊙ᵉ υ))
                 (dres k (fstᵉ Γ) Y₀ σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s) q))
       → CoeOf (dlab k Γ Y₀ Yk σ τ υ s q z) z
dlab-c k Γ Y₀ Yk σ τ υ s q z =
  c-trG {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) Y₀ i c} Yk
        (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (LvlR.lab-res (sndᵉ Γ) σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ Y₀ σ τ υ s q) z

------------------------------------------------------------------------
-- Maps of context towers.

record LvlM (k : ℕᵉ) {d : ℕᵉ} {S₁ S₂ : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set}
            {r₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) → S₁ σ → S₁ (σ ⊙ᵉ τ)}
            {r₂ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) → S₂ σ → S₂ (σ ⊙ᵉ τ)}
            (f : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → S₁ σ → S₂ σ)
            (L₁ : LvlR k S₁ r₁) (L₂ : LvlR k S₂ r₂) : SSet where
  field
    mS     : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → LvlR.CS' L₁ σ → LvlR.CS' L₂ σ
    mS-res : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : LvlR.CS' L₁ σ)
           → mS (σ ⊙ᵉ τ) (LvlR.res' L₁ σ τ s) ≡ᶠ LvlR.res' L₂ σ τ (mS σ s)
    mS-dec : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : LvlR.CS' L₁ σ) → LvlR.dec L₂ σ (mS σ s) ≡ᶠ f σ (LvlR.dec L₁ σ s)
    mL     : (σ : Thᵉ (suc k) (suc d)) (s : S₁ σ) → LvlR.CL L₁ σ s → LvlR.CL L₂ σ (f σ s)
    mL-lab : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : LvlR.CS' L₁ σ) (τ : Thᵉ (suc k) (suc m))
             (p : trᵉ (λ i → S₂ i) reflᵉ (f (σ ⊙ᵉ τ) (r₁ σ τ (LvlR.dec L₁ σ s))) ≡ᶠ r₂ σ τ (LvlR.dec L₂ σ (mS σ s)))
           → trF {S = λ i → S₂ i} (λ i c → LvlR.CL L₂ i c) reflᵉ p (mL (σ ⊙ᵉ τ) (r₁ σ τ (LvlR.dec L₁ σ s)) (LvlR.lab L₁ σ s τ))
             ≡ᶠ LvlR.lab L₂ σ (mS σ s) τ

mutual
  CMap : (k : ℕᵉ) {d : ℕᵉ} → CTw k d → CTw k d → SSet
  cmS : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} → CMap k Δ Γ → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k Δ σ → CS k Γ σ

  CMap zero    Δ Γ = ⊤ₒ
  CMap (suc k) Δ Γ = Σᵉ (CMap k (fstᵉ Δ) (fstᵉ Γ)) (λ f → LvlM k (cmS k f) (sndᵉ Δ) (sndᵉ Γ))

  cmS zero    f σ s = tt
  cmS (suc k) f σ s = LvlM.mS (sndᵉ f) σ s

cmS-res : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
          (s : CS k Δ σ) → cmS k f (σ ⊙ᵉ τ) (res k Δ σ τ s) ≡ᶠ res k Γ σ τ (cmS k f σ s)
cmS-res zero    f σ τ s = reflᶠ
cmS-res (suc k) f σ τ s = LvlM.mS-res (sndᵉ f) σ τ s

------------------------------------------------------------------------
-- Reindexing: the successor level, over the level below.

module RxStep (k : ℕᵉ) {d : ℕᵉ}
  (rxk : {Δ Γ : CTw k d} → CMap k Δ Γ → DTw k Γ → DTw k Δ)
  (φk : {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
      → DSk k Δ (rxk f A) σ s → DSk k Γ A σ (cmS k f σ s))
  (φnk : {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
         (s : CS k Δ σ) (q : DSk k Δ (rxk f A) σ s)
       → trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (cmS-res k f σ τ s)
             (φk f A (σ ⊙ᵉ τ) (res k Δ σ τ s) (dres k Δ (rxk f A) σ τ s q))
         ≡ᶠ dres k Γ A σ τ (cmS k f σ s) (φk f A σ s q))
  {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) where

  Δ₀ = fstᵉ Δ
  Γ₀ = fstᵉ Γ
  f₀ = fstᵉ f
  A₀ = fstᵉ A
  Ak = sndᵉ A
  R₀ = rxk f₀ A₀
  module LΔ = LvlR (sndᵉ Δ)
  module LΓ = LvlR (sndᵉ Γ)
  module M = LvlM (sndᵉ f)

  rxF : (σ : Thᵉ (suc k) (suc d)) (s : CS k Δ₀ σ) → LΔ.CL σ s → DSk k Δ₀ R₀ σ s → Set
  rxF σ s x q = Ak σ (cmS k f₀ σ s) (M.mL σ s x) (φk f₀ A₀ σ s q)

  RX : DTw (suc k) Δ
  RX = R₀ ,ᵉ rxF

  φ₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → DSk k Δ₀ R₀ σ (LΔ.dec σ s) → DSk k Γ₀ A₀ σ (LΓ.dec σ (M.mS σ s))
  φ₁ σ s q = coeᶠ (apᶠ (DSk k Γ₀ A₀ σ) (symᶠ (M.mS-dec σ s))) (φk f₀ A₀ σ (LΔ.dec σ s) q)

  pp : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (τ : Thᵉ (suc k) (suc m))
     → cmS k f₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) ≡ᶠ res k Γ₀ σ τ (LΓ.dec σ (M.mS σ s))
  pp σ s τ = cmS-res k f₀ σ τ (LΔ.dec σ s) ∙ᶠ apᶠ (res k Γ₀ σ τ) (symᶠ (M.mS-dec σ s))

  pq : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (q : DSk k Δ₀ R₀ σ (LΔ.dec σ s)) (τ : Thᵉ (suc k) (suc m))
     → trF {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ A₀ i c) reflᵉ (pp σ s τ)
           (φk f₀ A₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (dres k Δ₀ R₀ σ τ (LΔ.dec σ s) q))
       ≡ᶠ dres k Γ₀ A₀ σ τ (LΓ.dec σ (M.mS σ s)) (φ₁ σ s q)
  pq σ s q τ =
       trF-∙ap {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ A₀ i c) reflᵉ (res k Γ₀ σ τ) (cmS-res k f₀ σ τ (LΔ.dec σ s))
               (symᶠ (M.mS-dec σ s)) (φk f₀ A₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (dres k Δ₀ R₀ σ τ (LΔ.dec σ s) q))
    ∙ᶠ apᶠ (coeᶠ (apᶠ (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ c)) (symᶠ (M.mS-dec σ s)))) (φnk f₀ A₀ σ τ (LΔ.dec σ s) q)
    ∙ᶠ symᶠ (natCoe (DSk k Γ₀ A₀ σ) (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ c)) (λ c → dres k Γ₀ A₀ σ τ c)
                    (symᶠ (M.mS-dec σ s)) (φk f₀ A₀ σ (LΔ.dec σ s) q))

  GΓ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (c : CS (suc k) Γ σ) → DSk k Γ₀ A₀ σ (LΓ.dec σ c) → Thᵉ (suc k) (suc m) → Set
  GΓ σ c r τ = Ak (σ ⊙ᵉ τ) (res k Γ₀ σ τ (LΓ.dec σ c)) (LΓ.lab σ c τ) (dres k Γ₀ A₀ σ τ (LΓ.dec σ c) r)

  QF : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → DSk k Δ₀ R₀ σ (LΔ.dec σ s) → Thᵉ (suc k) (suc m) → Set
  QF σ s q τ = rxF (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) (LΔ.lab σ s τ) (dres k Δ₀ R₀ σ τ (LΔ.dec σ s) q)

  φL : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (q : DSk k Δ₀ R₀ σ (LΔ.dec σ s)) (τ : Thᵉ (suc k) (suc m))
     → QF σ s q τ → GΓ σ (M.mS σ s) (φ₁ σ s q) τ
  φL σ s q τ = trG {S = λ i → CS k Γ₀ i} {T = λ i c → LΓ.CL i c} {U = λ i c → DSk k Γ₀ A₀ i c} Ak reflᵉ (pp σ s τ)
                   (M.mL-lab σ s τ (pp σ s τ)) (pq σ s q τ)

  φL-c : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) (q : DSk k Δ₀ R₀ σ (LΔ.dec σ s)) (τ : Thᵉ (suc k) (suc m))
         (z : QF σ s q τ) → CoeOf (φL σ s q τ z) z
  φL-c σ s q τ z = c-trG {S = λ i → CS k Γ₀ i} {T = λ i c → LΓ.CL i c} {U = λ i c → DSk k Γ₀ A₀ i c} Ak reflᵉ (pp σ s τ)
                         (M.mL-lab σ s τ (pp σ s τ)) (pq σ s q τ) z

  φS : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → DSk (suc k) Δ RX σ s → DSk (suc k) Γ A σ (M.mS σ s)
  φS {m} σ s (q , Q) =
    φ₁ σ s q , tab {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s q)} (λ τ → φL σ s q τ (ix {suc k} {suc m} {QF σ s q} Q τ))

  φnS : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : CS (suc k) Δ σ) (q : DSk (suc k) Δ RX σ s)
      → trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk (suc k) Γ A i c) reflᵉ (M.mS-res σ τ s)
            (φS (σ ⊙ᵉ τ) (LΔ.res' σ τ s) (dres (suc k) Δ RX σ τ s q))
        ≡ᶠ dres (suc k) Γ A σ τ (M.mS σ s) (φS σ s q)
  φnS {m} {l} σ τ s (q , Q) =
    pairD {S = λ i → CS (suc k) Γ i} {A = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} {B = λ i c r → ΠTh (suc k) (suc l) (GΓ i c r)}
          reflᵉ (M.mS-res σ τ s) pa
          (trG-tab {S = λ i → CS (suc k) Γ i} {T = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} GΓ reflᵉ (M.mS-res σ τ s) pa
                   (λ υ → φL (σ ⊙ᵉ τ) s' q' υ (ix {suc k} {suc l} {QF (σ ⊙ᵉ τ) s' q'} Q' υ))
           ∙ᶠ tab-cong {suc k} {suc l} {GΓ (σ ⊙ᵉ τ) (LΓ.res' σ τ (M.mS σ s)) (dq₁ k Γ A₀ σ τ (M.mS σ s) (φ₁ σ s q))} _ _ pt)
    where
      s' = LΔ.res' σ τ s
      q' = dq₁ k Δ R₀ σ τ s q
      Q' = snd (dres (suc k) Δ RX σ τ s (q , Q))
      D = dres k Δ₀ R₀ σ τ (LΔ.dec σ s) q
      W = dres k Γ₀ A₀ σ τ (cmS k f₀ σ (LΔ.dec σ s)) (φk f₀ A₀ σ (LΔ.dec σ s) q)
      pa : trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)) reflᵉ (M.mS-res σ τ s) (φ₁ (σ ⊙ᵉ τ) s' q')
           ≡ᶠ dq₁ k Γ A₀ σ τ (M.mS σ s) (φ₁ σ s q)
      pa = c-same
        (c-∘ (c-trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)) reflᵉ (M.mS-res σ τ s) (φ₁ (σ ⊙ᵉ τ) s' q'))
         (c-∘ (c-co (apᶠ (DSk k Γ₀ A₀ (σ ⊙ᵉ τ)) (symᶠ (M.mS-dec (σ ⊙ᵉ τ) s'))) (φk f₀ A₀ (σ ⊙ᵉ τ) (LΔ.dec (σ ⊙ᵉ τ) s') q'))
          (c-eq (natCoe (DSk k Δ₀ R₀ (σ ⊙ᵉ τ)) (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (cmS k f₀ (σ ⊙ᵉ τ) c)) (λ c → φk f₀ A₀ (σ ⊙ᵉ τ) c)
                        (symᶠ (LΔ.dec-res σ τ s)) D)
           (c-∘ (c-co (apᶠ (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (cmS k f₀ (σ ⊙ᵉ τ) c)) (symᶠ (LΔ.dec-res σ τ s)))
                      (φk f₀ A₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) D))
                (c-inv (c-eq (symᶠ (φnk f₀ A₀ σ τ (LΔ.dec σ s) q))
                             (c-trF {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ A₀ i c) reflᵉ (cmS-res k f₀ σ τ (LΔ.dec σ s))
                                    (φk f₀ A₀ (σ ⊙ᵉ τ) (res k Δ₀ σ τ (LΔ.dec σ s)) D))))))))
        (c-∘ (c-co (apᶠ (DSk k Γ₀ A₀ (σ ⊙ᵉ τ)) (symᶠ (LΓ.dec-res σ τ (M.mS σ s)))) (dres k Γ₀ A₀ σ τ (LΓ.dec σ (M.mS σ s)) (φ₁ σ s q)))
         (c-eq (natCoe (DSk k Γ₀ A₀ σ) (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ c)) (λ c → dres k Γ₀ A₀ σ τ c)
                       (symᶠ (M.mS-dec σ s)) (φk f₀ A₀ σ (LΔ.dec σ s) q))
               (c-co (apᶠ (λ c → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (res k Γ₀ σ τ c)) (symᶠ (M.mS-dec σ s))) W)))
      pt : (υ : Thᵉ (suc k) (suc l))
         → trG {S = λ i → CS (suc k) Γ i} {T = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} {U = λ _ _ → ⊤} (λ i c r _ → GΓ i c r υ)
               reflᵉ (M.mS-res σ τ s) pa (trF⊤ {S = λ i → CS (suc k) Γ i} reflᵉ (M.mS-res σ τ s))
               (φL (σ ⊙ᵉ τ) s' q' υ (ix {suc k} {suc l} {QF (σ ⊙ᵉ τ) s' q'} Q' υ))
           ≡ᶠ dlab k Γ A₀ Ak σ τ υ (M.mS σ s) (φ₁ σ s q)
                   (ix {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s q)}
                       (tab {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s q)} (λ τ' → φL σ s q τ' (ix {suc k} {suc m} {QF σ s q} Q τ')))
                       (τ ⊙ᵉ υ))
      pt υ = c-same
        (c-∘ (c-trG {S = λ i → CS (suc k) Γ i} {T = λ i c → DSk k Γ₀ A₀ i (LΓ.dec i c)} {U = λ _ _ → ⊤} (λ i c r _ → GΓ i c r υ)
                    reflᵉ (M.mS-res σ τ s) pa (trF⊤ {S = λ i → CS (suc k) Γ i} reflᵉ (M.mS-res σ τ s))
                    (φL (σ ⊙ᵉ τ) s' q' υ (ix {suc k} {suc l} {QF (σ ⊙ᵉ τ) s' q'} Q' υ)))
         (c-∘ (φL-c (σ ⊙ᵉ τ) s' q' υ (ix {suc k} {suc l} {QF (σ ⊙ᵉ τ) s' q'} Q' υ))
          (c-eq (ix-tab {suc k} {suc l} {QF (σ ⊙ᵉ τ) s' q'}
                        (λ υ' → dlab k Δ R₀ rxF σ τ υ' s q (ix {suc k} {suc m} {QF σ s q} Q (τ ⊙ᵉ υ'))) υ)
                (dlab-c k Δ R₀ rxF σ τ υ s q (ix {suc k} {suc m} {QF σ s q} Q (τ ⊙ᵉ υ))))))
        (c-∘ (dlab-c k Γ A₀ Ak σ τ υ (M.mS σ s) (φ₁ σ s q)
                     (ix {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s q)}
                         (tab {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s q)} (λ τ' → φL σ s q τ' (ix {suc k} {suc m} {QF σ s q} Q τ')))
                         (τ ⊙ᵉ υ)))
         (c-eq (ix-tab {suc k} {suc m} {GΓ σ (M.mS σ s) (φ₁ σ s q)} (λ τ' → φL σ s q τ' (ix {suc k} {suc m} {QF σ s q} Q τ')) (τ ⊙ᵉ υ))
               (φL-c σ s q (τ ⊙ᵉ υ) (ix {suc k} {suc m} {QF σ s q} Q (τ ⊙ᵉ υ)))))

------------------------------------------------------------------------
-- Reindexing.

mutual
  rx : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} → CMap k Δ Γ → DTw k Γ → DTw k Δ
  φ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Δ σ)
    → DSk k Δ (rx k f A) σ s → DSk k Γ A σ (cmS k f σ s)
  φ-nat : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (τ : Thᵉ (suc l) (suc m)) (s : CS k Δ σ) (q : DSk k Δ (rx k f A) σ s)
        → trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (cmS-res k f σ τ s)
              (φ k f A (σ ⊙ᵉ τ) (res k Δ σ τ s) (dres k Δ (rx k f A) σ τ s q))
          ≡ᶠ dres k Γ A σ τ (cmS k f σ s) (φ k f A σ s q)

  rx zero    f A = ttᵉ
  rx (suc k) f A = RxStep.RX k (rx k) (φ k) (φ-nat k) f A

  φ zero    f A σ s q = tt
  φ (suc k) f A σ s q = RxStep.φS k (rx k) (φ k) (φ-nat k) f A σ s q

  φ-nat zero    f A σ τ s q = reflᶠ
  φ-nat (suc k) f A σ τ s q = RxStep.φnS k (rx k) (φ k) (φ-nat k) f A σ τ s q

------------------------------------------------------------------------
-- The terminal map.

mutual
  !m : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) → CMap k Γ (ε k)
  !pt : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) → εpt k σ ≡ᶠ cmS k (!m k Γ) σ s

  !m zero    Γ = record {}
  !m (suc k) Γ = !m k (fstᵉ Γ) ,ᵉ record
    { mS     = λ σ s → tt
    ; mS-res = λ σ τ s → reflᶠ
    ; mS-dec = λ σ s → !pt k (fstᵉ Γ) σ (LvlR.dec (sndᵉ Γ) σ s)
    ; mL     = λ σ s x → tt
    ; mL-lab = λ σ s τ p → trF⊤ {S = λ i → CS k (ε k) i} reflᵉ p }

  !pt zero    Γ σ s = reflᶠ
  !pt (suc k) Γ σ s = reflᶠ
