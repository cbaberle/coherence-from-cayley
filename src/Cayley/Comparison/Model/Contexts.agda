{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Contexts and types of the simplicial model: towers of label types over the
-- faces of a simplex Δ^d, built up by the dimension of the faces.
--
-- A context gives a type of labels at each face, which depends on the labels
-- at the proper faces, its boundary.  The labels at all faces of dimension
-- < j together are its j-skeleton.  The type of skeleta is kept abstract at
-- each level (LvlR), so that a context extension Γ ▷ A can take pairs of
-- skeleta as its own, judgmentally.
--
--   CTw k d        k levels; level j gives the label family CL at the
--                  j-faces over the j-skeleton CS j, the (j+1)-skeleton
--                  CS' with its restriction and functoriality, and the
--                  decomposition of CS' into CS j (dec) and the labels at
--                  j-faces (lab), natural up to outer equality (dec-res,
--                  lab-res; lab-res for any path, by outer K);
--   DTw, DSk, dres, dres-⊙
--                  dependent towers (types over a context), their skeleta,
--                  and restriction along a face, with its functoriality;
--                  dres carries the coercion along dec-res.
--
-- In Model.Terms, Γ ▷ A is a CTw whose (k+1)-skeleton is, judgmentally at
-- every level, Σ (CS (k+1) Γ) (DSk (k+1) A).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Contexts where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ;
                               Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trF≡ ; trF-coe ; trG ; trG≡ ; trG-coe ; _∙ᶠ_ ; coe-trᶠ ; agreeC)
open import Cayley.Comparison.Model.OuterSigma using (⊤ᵉ₁ ; Σᵉ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trG-tab)

------------------------------------------------------------------------
-- Generic outer lemmas.

trT : {I : SSet} {i j : I} (e : i ≡ᵉ j) → trᵉ (λ _ → ⊤) e tt ≡ᶠ tt
trT reflᵉ = reflᶠ

-- trF along a composite path.
trF-∙ap : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {S' : Set}
          (g : S' → S j) {a b : S'} (p : trᵉ S e s ≡ᶠ g a) (q : a ≡ᶠ b) (x : F i s)
        → trF F e (p ∙ᶠ apᶠ g q) x ≡ᶠ coeᶠ (apᶠ (λ c → F j (g c)) q) (trF F e p x)
trF-∙ap F reflᵉ g reflᶠ reflᶠ x = reflᶠ

trG-irr : {I : SSet} {S : I → Set} {T U : (i : I) → S i → Set} (G : (i : I) (s : S i) → T i s → U i s → Set)
          {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j} (p p' : trᵉ S e s ≡ᶠ t)
          {x : T i s} {x' : T j t} (px : trF T e p x ≡ᶠ x') (px' : trF T e p' x ≡ᶠ x')
          {u : U i s} {u' : U j t} (pu : trF U e p u ≡ᶠ u') (pu' : trF U e p' u ≡ᶠ u') (g : G i s x u)
        → trG G e p px pu g ≡ᶠ trG G e p' px' pu' g
trG-irr G reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ g = reflᶠ

-- A map of families commutes with coercion along a path of indices.
natCoe : {C : Set} (D₁ D₂ : C → Set) (f : (c : C) → D₁ c → D₂ c) {a b : C} (P : a ≡ᶠ b) (z : D₁ a)
       → f b (coeᶠ (apᶠ D₁ P) z) ≡ᶠ coeᶠ (apᶠ D₂ P) (f a z)
natCoe D₁ D₂ f reflᶠ z = reflᶠ

apdCoe : {C : Set} (D : C → Set) (f : (c : C) → D c) {a b : C} (P : a ≡ᶠ b) → coeᶠ (apᶠ D P) (f a) ≡ᶠ f b
apdCoe D f reflᶠ = reflᶠ

coe-cancel : {C : Set} (D : C → Set) {a b : C} (P : a ≡ᶠ b) (z : D b) → coeᶠ (apᶠ D P) (coeᶠ (apᶠ D (symᶠ P)) z) ≡ᶠ z
coe-cancel D reflᶠ z = reflᶠ

------------------------------------------------------------------------
-- One level of a context tower, over an abstract lower skeleton S with
-- restriction r.

record LvlR (k : ℕᵉ) {d : ℕᵉ} (S : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set)
            (r : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) → S σ → S (σ ⊙ᵉ τ)) : SSet₁ where
  field
    CL      : (σ : Thᵉ (suc k) (suc d)) → S σ → Set
    CS'     : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set
    res'    : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) → CS' σ → CS' (σ ⊙ᵉ τ)
    res'-⊙  : {m l n : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc n) (suc l)) (s : CS' σ)
            → trᵉ (λ i → CS' i) (symᵉ (⊙ᵉ-assoc σ τ υ)) (res' σ (τ ⊙ᵉ υ) s) ≡ᶠ res' (σ ⊙ᵉ τ) υ (res' σ τ s)
    dec     : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS' σ → S σ
    dec-res : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (s : CS' σ)
            → dec (σ ⊙ᵉ τ) (res' σ τ s) ≡ᶠ r σ τ (dec σ s)
    lab     : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS' σ) (τ : Thᵉ (suc k) (suc m)) → CL (σ ⊙ᵉ τ) (r σ τ (dec σ s))
    lab-res : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc k) (suc l)) (s : CS' σ)
              (p : trᵉ (λ i → S i) (symᵉ (⊙ᵉ-assoc σ τ υ)) (r σ (τ ⊙ᵉ υ) (dec σ s)) ≡ᶠ r (σ ⊙ᵉ τ) υ (dec (σ ⊙ᵉ τ) (res' σ τ s)))
            → trF {S = λ i → S i} (λ i c → CL i c) (symᵉ (⊙ᵉ-assoc σ τ υ)) p (lab σ s (τ ⊙ᵉ υ)) ≡ᶠ lab (σ ⊙ᵉ τ) (res' σ τ s) υ

------------------------------------------------------------------------
-- Context towers.

mutual
  CTw : ℕᵉ → ℕᵉ → SSet₁
  CS : (k : ℕᵉ) {d : ℕᵉ} → CTw k d → {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set
  res : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
      → CS k Γ σ → CS k Γ (σ ⊙ᵉ τ)

  CTw zero    d = ⊤ᵉ₁
  CTw (suc k) d = Σᵉ (CTw k d) (λ Γ → LvlR k (CS k Γ) (res k Γ))

  CS zero    Γ σ = ⊤
  CS (suc k) Γ σ = LvlR.CS' (sndᵉ Γ) σ

  res zero    Γ σ τ s = tt
  res (suc k) Γ σ τ s = LvlR.res' (sndᵉ Γ) σ τ s

res-⊙ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) {m l n : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
        (υ : Thᵉ (suc n) (suc l)) (s : CS k Γ σ)
      → trᵉ (λ i → CS k Γ i) (symᵉ (⊙ᵉ-assoc σ τ υ)) (res k Γ σ (τ ⊙ᵉ υ) s) ≡ᶠ res k Γ (σ ⊙ᵉ τ) υ (res k Γ σ τ s)
res-⊙ zero    Γ σ τ υ s = trT (symᵉ (⊙ᵉ-assoc σ τ υ))
res-⊙ (suc k) Γ σ τ υ s = LvlR.res'-⊙ (sndᵉ Γ) σ τ υ s

-- The path along which the top layer of a dependent skeleton restricts.
Pth : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
      (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ)
    → trᵉ (λ i → CS k (fstᵉ Γ) i) (symᵉ (⊙ᵉ-assoc σ τ υ)) (res k (fstᵉ Γ) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s))
      ≡ᶠ res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s))
Pth k Γ σ τ υ s =
  res-⊙ k (fstᵉ Γ) σ τ υ (LvlR.dec (sndᵉ Γ) σ s) ∙ᶠ apᶠ (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ) (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s))

------------------------------------------------------------------------
-- Dependent towers over a context tower.

mutual
  DTw : (k : ℕᵉ) {d : ℕᵉ} → CTw k d → SSet₁
  DSk : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) → DTw k Γ → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k Γ σ → Set
  dres : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (Y : DTw k Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
         (s : CS k Γ σ) → DSk k Γ Y σ s → DSk k Γ Y (σ ⊙ᵉ τ) (res k Γ σ τ s)
  dres-⊙ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (Y : DTw k Γ) {m l n : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
           (υ : Thᵉ (suc n) (suc l)) (s : CS k Γ σ) (q : DSk k Γ Y σ s)
         → trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ Y i c) (symᵉ (⊙ᵉ-assoc σ τ υ)) (res-⊙ k Γ σ τ υ s) (dres k Γ Y σ (τ ⊙ᵉ υ) s q)
           ≡ᶠ dres k Γ Y (σ ⊙ᵉ τ) υ (res k Γ σ τ s) (dres k Γ Y σ τ s q)
  -- The lower part of the restriction at level k+1, along dec-res.
  dq₁ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ)) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
        (s : CS (suc k) Γ σ) → DSk k (fstᵉ Γ) (Y₀) σ (LvlR.dec (sndᵉ Γ) σ s)
      → DSk k (fstᵉ Γ) (Y₀) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s))
  -- The restricted lower part over Pth.
  dpu : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ)) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
        (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ) (q : DSk k (fstᵉ Γ) (Y₀) σ (LvlR.dec (sndᵉ Γ) σ s))
      → trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → DSk k (fstᵉ Γ) (Y₀) i c) (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s)
            (dres k (fstᵉ Γ) (Y₀) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s) q)
        ≡ᶠ dres k (fstᵉ Γ) (Y₀) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)) (dq₁ k Γ Y₀ σ τ s q)
  -- The restriction of a top-layer label.
  dlab : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (Y₀ : DTw k (fstᵉ Γ)) (Yk : (σ₀ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ₀) → LvlR.CL (sndᵉ Γ) σ₀ s₀ → DSk k (fstᵉ Γ) Y₀ σ₀ s₀ → Set) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
         (υ : Thᵉ (suc k) (suc l)) (s : CS (suc k) Γ σ) (q : DSk k (fstᵉ Γ) (Y₀) σ (LvlR.dec (sndᵉ Γ) σ s))
       → Yk (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res k (fstᵉ Γ) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s (τ ⊙ᵉ υ))
                (dres k (fstᵉ Γ) (Y₀) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s) q)
       → Yk ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)))
                (LvlR.lab (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s) υ)
                (dres k (fstᵉ Γ) (Y₀) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)) (dq₁ k Γ Y₀ σ τ s q))

  DTw zero    Γ = ⊤ᵉ₁
  DTw (suc k) {d} Γ =
    Σᵉ (DTw k (fstᵉ Γ)) (λ Y → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) → LvlR.CL (sndᵉ Γ) σ s → DSk k (fstᵉ Γ) Y σ s → Set)

  DSk zero    Γ Y σ s = ⊤
  DSk (suc k) Γ Y {m} σ s =
    Σ (DSk k (fstᵉ Γ) (fstᵉ Y) σ (LvlR.dec (sndᵉ Γ) σ s)) (λ q → ΠTh (suc k) (suc m) (λ τ →
      sndᵉ Y (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
             (dres k (fstᵉ Γ) (fstᵉ Y) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)))

  dres zero    Γ Y σ τ s q = tt
  dres (suc k) Γ Y {m} {l} σ τ s (q , Q) =
      dq₁ k Γ (fstᵉ Y) σ τ s q
    , tab {suc k} {suc l} {λ υ → sndᵉ Y ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s)))
                                      (LvlR.lab (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s) υ)
                                      (dres k (fstᵉ Γ) (fstᵉ Y) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ s))
                                            (dq₁ k Γ (fstᵉ Y) σ τ s q))}
          (λ υ → dlab k Γ (fstᵉ Y) (sndᵉ Y) σ τ υ s q
                   (ix {suc k} {suc m} {λ u → sndᵉ Y (σ ⊙ᵉ u) (res k (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u)
                                                  (dres k (fstᵉ Γ) (fstᵉ Y) σ u (LvlR.dec (sndᵉ Γ) σ s) q)} Q (τ ⊙ᵉ υ)))

  dq₁ k Γ Y₀ σ τ s q =
    coeᶠ (apᶠ (DSk k (fstᵉ Γ) Y₀ (σ ⊙ᵉ τ)) (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s)))
         (dres k (fstᵉ Γ) Y₀ σ τ (LvlR.dec (sndᵉ Γ) σ s) q)

  dpu k Γ Y₀ σ τ υ s q =
       trF-∙ap {S = λ i → CS k (fstᵉ Γ) i} (λ i c → DSk k (fstᵉ Γ) (Y₀) i c) (symᵉ (⊙ᵉ-assoc σ τ υ))
               (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ) (res-⊙ k (fstᵉ Γ) σ τ υ (LvlR.dec (sndᵉ Γ) σ s))
               (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s)) (dres k (fstᵉ Γ) (Y₀) σ (τ ⊙ᵉ υ) (LvlR.dec (sndᵉ Γ) σ s) q)
    ∙ᶠ apᶠ (coeᶠ (apᶠ (λ c → DSk k (fstᵉ Γ) (Y₀) ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ c)) (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s))))
           (dres-⊙ k (fstᵉ Γ) (Y₀) σ τ υ (LvlR.dec (sndᵉ Γ) σ s) q)
    ∙ᶠ symᶠ (natCoe (λ c → DSk k (fstᵉ Γ) (Y₀) (σ ⊙ᵉ τ) c)
                    (λ c → DSk k (fstᵉ Γ) (Y₀) ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k (fstᵉ Γ) (σ ⊙ᵉ τ) υ c))
                    (λ c → dres k (fstᵉ Γ) (Y₀) (σ ⊙ᵉ τ) υ c) (symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s))
                    (dres k (fstᵉ Γ) (Y₀) σ τ (LvlR.dec (sndᵉ Γ) σ s) q))

  dlab k Γ Y₀ Yk σ τ υ s q z =
    trG {S = λ i → CS k (fstᵉ Γ) i} {T = λ i c → LvlR.CL (sndᵉ Γ) i c} {U = λ i c → DSk k (fstᵉ Γ) (Y₀) i c} Yk
        (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (LvlR.lab-res (sndᵉ Γ) σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ Y₀ σ τ υ s q) z

  dres-⊙ zero    Γ Y σ τ υ s q = trF⊤ {S = λ i → CS zero Γ i} (symᵉ (⊙ᵉ-assoc σ τ υ)) (res-⊙ zero Γ σ τ υ s)
  dres-⊙ (suc k) {d} Γ Y {m} {l} {n} σ τ υ s (q , Q) =
    pairD {S = λ i → CS (suc k) Γ i} {A = A'} {B = λ i c r → ΠTh (suc k) (suc n) (Gw i c r)} e R pa
          (trG-tab {S = λ i → CS (suc k) Γ i} {T = A'} Gw e R pa (λ w → dlab k Γ (fstᵉ Y) (sndᵉ Y) σ (τ ⊙ᵉ υ) w s q (ix {suc k} {suc m} {F₀} Q ((τ ⊙ᵉ υ) ⊙ᵉ w)))
           ∙ᶠ tab-cong {suc k} {suc n} {Gw ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res' (σ ⊙ᵉ τ) υ (res' σ τ s)) (dq₁ k Γ (fstᵉ Y) (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q))}
                       (λ w → g₀ w (dlab k Γ (fstᵉ Y) (sndᵉ Y) σ (τ ⊙ᵉ υ) w s q (ix {suc k} {suc m} {F₀} Q ((τ ⊙ᵉ υ) ⊙ᵉ w))))
                       (λ w → dlab k Γ (fstᵉ Y) (sndᵉ Y) (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)
                                 (ix {suc k} {suc l} {F₁} (tab {suc k} {suc l} {F₁} f₃) (υ ⊙ᵉ w)))
                       lab')
    where
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      Yk = sndᵉ Y
      open LvlR (sndᵉ Γ)
      e = symᵉ (⊙ᵉ-assoc σ τ υ)
      R = res'-⊙ σ τ υ s
      A' : (i : Thᵉ (suc n) (suc d)) → CS (suc k) Γ i → Set
      A' i c = DSk k Γ₀ Y₀ i (dec i c)
      Gw : (i : Thᵉ (suc n) (suc d)) (c : CS (suc k) Γ i) → A' i c → Thᵉ (suc k) (suc n) → Set
      Gw i c r w = Yk (i ⊙ᵉ w) (res k Γ₀ i w (dec i c)) (lab i c w) (dres k Γ₀ Y₀ i w (dec i c) r)
      F₀ : Thᵉ (suc k) (suc m) → Set
      F₀ u = Yk (σ ⊙ᵉ u) (res k Γ₀ σ u (dec σ s)) (lab σ s u) (dres k Γ₀ Y₀ σ u (dec σ s) q)
      F₁ : Thᵉ (suc k) (suc l) → Set
      F₁ u = Yk ((σ ⊙ᵉ τ) ⊙ᵉ u) (res k Γ₀ (σ ⊙ᵉ τ) u (dec (σ ⊙ᵉ τ) (res' σ τ s))) (lab (σ ⊙ᵉ τ) (res' σ τ s) u)
                (dres k Γ₀ Y₀ (σ ⊙ᵉ τ) u (dec (σ ⊙ᵉ τ) (res' σ τ s)) (dq₁ k Γ (fstᵉ Y) σ τ s q))
      f₃ : (u : Thᵉ (suc k) (suc l)) → F₁ u
      f₃ u = dlab k Γ (fstᵉ Y) (sndᵉ Y) σ τ u s q (ix {suc k} {suc m} {F₀} Q (τ ⊙ᵉ u))
      -- The lower part.
      D₁ = dres k Γ₀ Y₀ σ (τ ⊙ᵉ υ) (dec σ s) q
      D₂ = dres k Γ₀ Y₀ σ τ (dec σ s) q
      c₁ = apᶠ (DSk k Γ₀ Y₀ (σ ⊙ᵉ (τ ⊙ᵉ υ))) (symᶠ (dec-res σ (τ ⊙ᵉ υ) s))
      c₂' = apᶠ (λ c → DSk k Γ₀ Y₀ ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ c)) (symᶠ (dec-res σ τ s))
      c₃ = apᶠ (DSk k Γ₀ Y₀ ((σ ⊙ᵉ τ) ⊙ᵉ υ)) (symᶠ (dec-res (σ ⊙ᵉ τ) υ (res' σ τ s)))
      c₄ = trF≡ {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ Y₀ i c) e (res-⊙ k Γ₀ σ τ υ (dec σ s))
      cA = trF≡ {S = λ i → CS (suc k) Γ i} A' e R
      pa : trF {S = λ i → CS (suc k) Γ i} A' e R (dq₁ k Γ (fstᵉ Y) σ (τ ⊙ᵉ υ) s q)
           ≡ᶠ dq₁ k Γ (fstᵉ Y) (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)
      pa =   trF-coe {S = λ i → CS (suc k) Γ i} A' e R (coeᶠ c₁ D₁)
          ∙ᶠ coe-trᶠ c₁ cA D₁
          ∙ᶠ coe-irrᶠ (trᶠ c₁ cA) (trᶠ c₄ (trᶠ c₂' c₃)) D₁
          ∙ᶠ symᶠ (coe-trᶠ c₄ (trᶠ c₂' c₃) D₁)
          ∙ᶠ symᶠ (coe-trᶠ c₂' c₃ (coeᶠ c₄ D₁))
          ∙ᶠ apᶠ (λ z → coeᶠ c₃ (coeᶠ c₂' z))
                 (symᶠ (trF-coe {S = λ i → CS k Γ₀ i} (λ i c → DSk k Γ₀ Y₀ i c) e (res-⊙ k Γ₀ σ τ υ (dec σ s)) D₁)
                  ∙ᶠ dres-⊙ k Γ₀ Y₀ σ τ υ (dec σ s) q)
          ∙ᶠ apᶠ (coeᶠ c₃) (symᶠ (natCoe (λ c → DSk k Γ₀ Y₀ (σ ⊙ᵉ τ) c)
                                          (λ c → DSk k Γ₀ Y₀ ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ c))
                                          (λ c → dres k Γ₀ Y₀ (σ ⊙ᵉ τ) υ c) (symᶠ (dec-res σ τ s)) D₂))
      -- The labels: every side is a coercion of Q at an index.
      dl≡ : {m' l' : ℕᵉ} (σ' : Thᵉ (suc m') (suc d)) (τ' : Thᵉ (suc l') (suc m')) (υ' : Thᵉ (suc k) (suc l'))
            (s' : CS (suc k) Γ σ') (q' : DSk k Γ₀ Y₀ σ' (dec σ' s'))
          → Yk (σ' ⊙ᵉ (τ' ⊙ᵉ υ')) (res k Γ₀ σ' (τ' ⊙ᵉ υ') (dec σ' s')) (lab σ' s' (τ' ⊙ᵉ υ')) (dres k Γ₀ Y₀ σ' (τ' ⊙ᵉ υ') (dec σ' s') q')
            ≡ᶠ Yk ((σ' ⊙ᵉ τ') ⊙ᵉ υ') (res k Γ₀ (σ' ⊙ᵉ τ') υ' (dec (σ' ⊙ᵉ τ') (res' σ' τ' s'))) (lab (σ' ⊙ᵉ τ') (res' σ' τ' s') υ')
                  (dres k Γ₀ Y₀ (σ' ⊙ᵉ τ') υ' (dec (σ' ⊙ᵉ τ') (res' σ' τ' s')) (dq₁ k Γ (fstᵉ Y) σ' τ' s' q'))
      dl≡ σ' τ' υ' s' q' =
        trG≡ {S = λ i → CS k Γ₀ i} {T = λ i c → CL i c} {U = λ i c → DSk k Γ₀ Y₀ i c} Yk (symᵉ (⊙ᵉ-assoc σ' τ' υ'))
             (Pth k Γ σ' τ' υ' s') (lab-res σ' τ' υ' s' (Pth k Γ σ' τ' υ' s')) (dpu k Γ (fstᵉ Y) σ' τ' υ' s' q')
      dl-coe : {m' l' : ℕᵉ} (σ' : Thᵉ (suc m') (suc d)) (τ' : Thᵉ (suc l') (suc m')) (υ' : Thᵉ (suc k) (suc l'))
               (s' : CS (suc k) Γ σ') (q' : DSk k Γ₀ Y₀ σ' (dec σ' s'))
               (z : Yk (σ' ⊙ᵉ (τ' ⊙ᵉ υ')) (res k Γ₀ σ' (τ' ⊙ᵉ υ') (dec σ' s')) (lab σ' s' (τ' ⊙ᵉ υ')) (dres k Γ₀ Y₀ σ' (τ' ⊙ᵉ υ') (dec σ' s') q'))
             → dlab k Γ (fstᵉ Y) (sndᵉ Y) σ' τ' υ' s' q' z ≡ᶠ coeᶠ (dl≡ σ' τ' υ' s' q') z
      dl-coe σ' τ' υ' s' q' z =
        trG-coe {S = λ i → CS k Γ₀ i} {T = λ i c → CL i c} {U = λ i c → DSk k Γ₀ Y₀ i c} Yk (symᵉ (⊙ᵉ-assoc σ' τ' υ'))
                (Pth k Γ σ' τ' υ' s') (lab-res σ' τ' υ' s' (Pth k Γ σ' τ' υ' s')) (dpu k Γ (fstᵉ Y) σ' τ' υ' s' q') z
      g₀ : (w : Thᵉ (suc k) (suc n))
         → Gw (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res' σ (τ ⊙ᵉ υ) s) (dq₁ k Γ (fstᵉ Y) σ (τ ⊙ᵉ υ) s q) w
         → Gw ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res' (σ ⊙ᵉ τ) υ (res' σ τ s)) (dq₁ k Γ (fstᵉ Y) (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)) w
      g₀ w = trG {S = λ i → CS (suc k) Γ i} {T = A'} {U = λ _ _ → ⊤} (λ i c r _ → Gw i c r w) e R pa
                 (trF⊤ {S = λ i → CS (suc k) Γ i} e R)
      g₀≡ : (w : Thᵉ (suc k) (suc n))
          → Gw (σ ⊙ᵉ (τ ⊙ᵉ υ)) (res' σ (τ ⊙ᵉ υ) s) (dq₁ k Γ (fstᵉ Y) σ (τ ⊙ᵉ υ) s q) w
            ≡ᶠ Gw ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res' (σ ⊙ᵉ τ) υ (res' σ τ s)) (dq₁ k Γ (fstᵉ Y) (σ ⊙ᵉ τ) υ (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)) w
      g₀≡ w = trG≡ {S = λ i → CS (suc k) Γ i} {T = A'} {U = λ _ _ → ⊤} (λ i c r _ → Gw i c r w) e R pa
                   (trF⊤ {S = λ i → CS (suc k) Γ i} e R)
      lab' : (w : Thᵉ (suc k) (suc n))
           → g₀ w (dlab k Γ (fstᵉ Y) (sndᵉ Y) σ (τ ⊙ᵉ υ) w s q (ix {suc k} {suc m} {F₀} Q ((τ ⊙ᵉ υ) ⊙ᵉ w)))
             ≡ᶠ dlab k Γ (fstᵉ Y) (sndᵉ Y) (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q) (ix {suc k} {suc l} {F₁} (tab {suc k} {suc l} {F₁} f₃) (υ ⊙ᵉ w))
      lab' w =
        agreeC F₀ (ix {suc k} {suc m} {F₀} Q) (⊙ᵉ-assoc τ υ w)
               (λ z → g₀ w (dlab k Γ (fstᵉ Y) (sndᵉ Y) σ (τ ⊙ᵉ υ) w s q z))
               (λ z → dlab k Γ (fstᵉ Y) (sndᵉ Y) (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q) (dlab k Γ (fstᵉ Y) (sndᵉ Y) σ τ (υ ⊙ᵉ w) s q z))
               (trᶠ (dl≡ σ (τ ⊙ᵉ υ) w s q) (g₀≡ w))
               (trᶠ (dl≡ σ τ (υ ⊙ᵉ w) s q) (dl≡ (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)))
               (λ z → apᶠ (g₀ w) (dl-coe σ (τ ⊙ᵉ υ) w s q z)
                      ∙ᶠ trG-coe {S = λ i → CS (suc k) Γ i} {T = A'} {U = λ _ _ → ⊤} (λ i c r _ → Gw i c r w) e R pa
                                 (trF⊤ {S = λ i → CS (suc k) Γ i} e R) (coeᶠ (dl≡ σ (τ ⊙ᵉ υ) w s q) z)
                      ∙ᶠ coe-trᶠ (dl≡ σ (τ ⊙ᵉ υ) w s q) (g₀≡ w) z)
               (λ z → apᶠ (dlab k Γ (fstᵉ Y) (sndᵉ Y) (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)) (dl-coe σ τ (υ ⊙ᵉ w) s q z)
                      ∙ᶠ dl-coe (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q) (coeᶠ (dl≡ σ τ (υ ⊙ᵉ w) s q) z)
                      ∙ᶠ coe-trᶠ (dl≡ σ τ (υ ⊙ᵉ w) s q) (dl≡ (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)) z)
        ∙ᶠ apᶠ (dlab k Γ (fstᵉ Y) (sndᵉ Y) (σ ⊙ᵉ τ) υ w (res' σ τ s) (dq₁ k Γ (fstᵉ Y) σ τ s q)) (symᶠ (ix-tab {suc k} {suc l} {F₁} f₃ (υ ⊙ᵉ w)))
