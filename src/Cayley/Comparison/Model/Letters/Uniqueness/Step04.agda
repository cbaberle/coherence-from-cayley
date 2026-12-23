{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For any type in the model, a section over a face is determined at the
-- first vertex if, at each face through that vertex, boundary and label
-- together are.
--
-- Nothing here is about arrows; Graphs.Step04 applies it to them.  It works
-- for a face of any dimension and at every level above that dimension.
--
--   Vx, vx        the label of a full section at a vertex v of σ, and
--                 the projection to it;
--   Br            a projection p' is an equivalence after p (p' w ≡ E (p w)
--                 with E an equivalence); br-to, br-from;
--   vx-dres       the first vertex of a restriction along τ is the vertex
--                 τ ⊙ ν₀ of the section, along an equivalence (dlab at
--                 level 0; a coercion along dec-res, natCoe, above);
--   vx-path       along an outer path of vertices (J);
--   FC0Σ          first-vertex FC at a face σ' over a closure (s', l'):
--                 (lower section , label) ↦ its first vertex is an
--                 equivalence;
--   HypFC0        FC0Σ at every face and closure, at every level of a
--                 tower (recursively over its truncations);
--   AtFace σ      at a face σ of dimension n+1:
--     HypCone     FC0Σ at σ's cone faces only (from HypFC0 by cone-hyp),
--                 for instances where FC holds only at some faces;
--     mainAt      the full sections at level K ≥ n+2 project to the first
--                 vertex by an equivalence: the top cone face (topT, an
--                 equivalence) followed by FC0Σ at σ ⊙ top, then vx-dres
--                 and vx-path; above, the levels are units (ΠTh-contr);
--     fcBelow     FCrec at every level from mainAt and FC0Σ at the cone
--                 faces: at the vertex by vx-path, at a cone face keep τ₁
--                 of dimension k+1 by 2-out-of-3 with FC0Σ there, vx-dres
--                 and vx-path (cone0); no top-face case and no dimension
--                 bound (above dim σ there are no cone faces);
--     fcAt, fcAtC FCid at every level K ≥ n+2 (from HypFC0, HypCone);
--   fib-fc0       FC0Σ for labels in fibre form Σ u. ψ u ≡ r, when
--                 u ↦ v (ψ u) is an equivalence.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Uniqueness.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; apᵉ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; _⊙ᵉ_ ; ix ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (⊤ₒ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀ ; none-⊙ ; coe-equiv)
open import Cayley.Comparison.Model.JOnTuples using (topᵉ)
open import Cayley.Comparison.Model.Uniqueness.Step01 using (isEquiv-htpy)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv-cancelˡ)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (dlab-equiv ; cρ' ; FCrec)
open import Cayley.Comparison.Model.Uniqueness.Step06 using (FCid)
open import Cayley.Foundations.Equivalences using (Σ-contr-fib)
open import Cayley.Comparison.Model.Nerve.Uniqueness using (none-uniq ; fib-pr)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step02 using (Ge ; ge-refl ; ge-suc ; ge-leq ; s≤ ; ΠTh-contr ; topT ; topT-equiv)

------------------------------------------------------------------------
-- Vertex labels of a full section.

Vx : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
     (s : CS (suc k) Γ σ) (v : Thᵉ (suc zero) (suc m)) → Set
Vx zero    Γ A σ s v = sndᵉ A (σ ⊙ᵉ v) (res zero (fstᵉ Γ) σ v (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s v) tt
Vx (suc k) Γ A σ s v = Vx k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) v

vx : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
     (s : CS (suc k) Γ σ) (v : Thᵉ (suc zero) (suc m)) → DSk (suc k) Γ A σ s → Vx k Γ A σ s v
vx zero    Γ A {m} σ s v w =
  ix {suc zero} {suc m} {λ u → sndᵉ A (σ ⊙ᵉ u) (res zero (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u) tt}
     (snd w) v
vx (suc k) Γ A σ s v w = vx k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) v (fst w)

-- Along an outer path of vertices.
vx-path : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (s : CS (suc k) Γ σ) {v v' : Thᵉ (suc zero) (suc m)} → v ≡ᵉ v'
        → {Y : Set} (f : Y → DSk (suc k) Γ A σ s)
        → isEquiv (λ y → vx k Γ A σ s v (f y)) → isEquiv (λ y → vx k Γ A σ s v' (f y))
vx-path k Γ A σ s reflᵉ f e = e

------------------------------------------------------------------------
-- Projections related by an equivalence.

Br : {W V V' : Set} (p : W → V) (p' : W → V') → Set
Br {W} {V} {V'} p p' = Σ (V → V') (λ E → isEquiv E × ((w : W) → p' w ≡ E (p w)))

br-to : {W V V' Y : Set} {p : W → V} {p' : W → V'} → Br p p' → (f : Y → W)
      → isEquiv (λ y → p (f y)) → isEquiv (λ y → p' (f y))
br-to {p = p} (E , eE , h) f e = isEquiv-htpy _ (λ y → E (p (f y))) (λ y → h (f y)) (equiv-∘ (λ y → p (f y)) E e eE)

br-from : {W V V' Y : Set} {p : W → V} {p' : W → V'} → Br p p' → (f : Y → W)
        → isEquiv (λ y → p' (f y)) → isEquiv (λ y → p (f y))
br-from {p = p} {p'} (E , eE , h) f e =
  equiv-cancelˡ (λ y → p (f y)) E eE (isEquiv-htpy (λ y → E (p (f y))) (λ y → p' (f y)) (λ y → sym (h (f y))) e)

-- The first vertex of a restriction.
vx-dres : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (τ : Thᵉ (suc l) (suc m)) (s : CS (suc k) Γ σ)
        → Br (vx k Γ A σ s (τ ⊙ᵉ ν₀ l))
             (λ w → vx k Γ A (σ ⊙ᵉ τ) (res (suc k) Γ σ τ s) (ν₀ l) (dres (suc k) Γ A σ τ s w))
vx-dres zero Γ A {m} {l} σ τ s =
    dlab zero Γ (fstᵉ A) (sndᵉ A) σ τ (ν₀ l) s tt
  , dlab-equiv zero Γ (fstᵉ A) (sndᵉ A) σ τ (ν₀ l) s tt
  , λ w → inn (ix-tab (λ υ → dlab zero Γ (fstᵉ A) (sndᵉ A) σ τ υ s tt
                               (ix {suc zero} {suc m}
                                   {λ u → sndᵉ A (σ ⊙ᵉ u) (res zero (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s u) tt}
                                   (snd w) (τ ⊙ᵉ υ)))
                      (ν₀ l))
vx-dres (suc k) Γ A {m} {l} σ τ s =
    (λ z → coeᶠ (apᶠ D₂ P) (fst IH z))
  , equiv-∘ (fst IH) (coeᶠ (apᶠ D₂ P)) (fst (snd IH)) (coe-equiv (apᶠ D₂ P))
  , λ w → inn (natCoe D₁ D₂ (λ c → vx k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ) c (ν₀ l)) P
                      (dres (suc k) (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) (fst w)))
          ∙ ap (coeᶠ (apᶠ D₂ P)) (snd (snd IH) (fst w))
  where
    IH = vx-dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s)
    P = symᶠ (LvlR.dec-res (sndᵉ Γ) σ τ s)
    D₁ = DSk (suc k) (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ)
    D₂ = λ c → Vx k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ) c (ν₀ l)

-- The first vertex of a cone face, and the vertex of a 0-face.
cone0 : {n k : ℕᵉ} (τ₁ : Thᵉ k (suc n)) → keep τ₁ ⊙ᵉ ν₀ k ≡ᵉ ν₀ (suc n)
cone0 τ₁ = apᵉ keep (none-⊙ τ₁)

vtx0 : {n : ℕᵉ} (τ₁ : Thᵉ zero (suc n)) → ν₀ (suc n) ≡ᵉ keep τ₁
vtx0 τ₁ = apᵉ keep (none-uniq τ₁)

------------------------------------------------------------------------
-- First-vertex FC at a face of dimension k+1, over a closure (s , l).

FC0Σ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc (suc k)) d) (A : DTw (suc (suc k)) Γ) (σ : Thᵉ (suc (suc k)) (suc d))
       (s : CS (suc k) (fstᵉ Γ) σ) (l : LvlR.CL (sndᵉ Γ) σ s) → Set
FC0Σ k Γ A σ s l =
  isEquiv (λ (w : Σ (DSk (suc k) (fstᵉ Γ) (fstᵉ A) σ s) (sndᵉ A σ s l)) → vx k (fstᵉ Γ) (fstᵉ A) σ s (ν₀ (suc k)) (fst w))

-- FC0Σ at every face and closure, at every level.
HypFC0 : (K : ℕᵉ) {d : ℕᵉ} (Γ : CTw K d) (A : DTw K Γ) → SSet
HypFC0 zero          Γ A = ⊤ₒ
HypFC0 (suc zero)    Γ A = ⊤ₒ
HypFC0 (suc (suc k)) {d} Γ A =
  Σᵉ (HypFC0 (suc k) (fstᵉ Γ) (fstᵉ A))
     (λ _ → (σ : Thᵉ (suc (suc k)) (suc d)) (s : CS (suc k) (fstᵉ Γ) σ) (l : LvlR.CL (sndᵉ Γ) σ s) → FC0Σ k Γ A σ s l)

------------------------------------------------------------------------
-- At a face σ of dimension n+1.

module AtFace {d n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) where

  -- FC0Σ at the cone faces of σ, at every level.
  HypCone : (K : ℕᵉ) (Γ : CTw K d) (A : DTw K Γ) → SSet
  HypCone zero          Γ A = ⊤ₒ
  HypCone (suc zero)    Γ A = ⊤ₒ
  HypCone (suc (suc k)) Γ A =
    Σᵉ (HypCone (suc k) (fstᵉ Γ) (fstᵉ A))
       (λ _ → (τ₁ : Thᵉ (suc k) (suc n)) (s : CS (suc k) (fstᵉ Γ) (σ ⊙ᵉ keep τ₁)) (l : LvlR.CL (sndᵉ Γ) (σ ⊙ᵉ keep τ₁) s)
            → FC0Σ k Γ A (σ ⊙ᵉ keep τ₁) s l)

  cone-hyp : (K : ℕᵉ) (Γ : CTw K d) (A : DTw K Γ) → HypFC0 K Γ A → HypCone K Γ A
  cone-hyp zero          Γ A h = record {}
  cone-hyp (suc zero)    Γ A h = record {}
  cone-hyp (suc (suc k)) Γ A h = cone-hyp (suc k) (fstᵉ Γ) (fstᵉ A) (fstᵉ h) ,ᵉ λ τ₁ → sndᵉ h (σ ⊙ᵉ keep τ₁)

  -- The first vertex at every level ≥ n+2.
  mainAt : (k : ℕᵉ) (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (γ : CS (suc k) Γ σ) → Ge (suc n) k → HypCone (suc k) Γ A
         → isEquiv (vx k Γ A σ γ (ν₀ (suc n)))
  mainAt k Γ A γ ge-refl h =
    vx-path n (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ) (cone0 (topᵉ (suc n))) fst
      (br-from (vx-dres n (fstᵉ Γ) (fstᵉ A) σ (topᵉ (suc (suc n))) (LvlR.dec (sndᵉ Γ) σ γ)) fst
        (equiv-∘ (topT (suc n) Γ A σ γ)
                 (λ z → vx n (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ topᵉ (suc (suc n)))
                           (res (suc n) (fstᵉ Γ) σ (topᵉ (suc (suc n))) (LvlR.dec (sndᵉ Γ) σ γ)) (ν₀ (suc n)) (fst z))
                 (topT-equiv (suc n) Γ A σ γ)
                 (sndᵉ h (topᵉ (suc n)) (res (suc n) (fstᵉ Γ) σ (topᵉ (suc (suc n))) (LvlR.dec (sndᵉ Γ) σ γ))
                         (LvlR.lab (sndᵉ Γ) σ γ (topᵉ (suc (suc n)))))))
  mainAt (suc k) Γ A γ (ge-suc g) h =
    equiv-∘ fst (vx k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ) (ν₀ (suc n)))
            (snd (Σ-contr-fib (λ q → ΠTh-contr _ (s≤ (ge-leq g)))))
            (mainAt k (fstᵉ Γ) (fstᵉ A) (LvlR.dec (sndᵉ Γ) σ γ) g (fstᵉ h))

  Main : (k : ℕᵉ) (Γ : CTw k d) (A : DTw k Γ) (γ : CS k Γ σ) (X : Set) (c : X → DSk k Γ A σ γ) → Set
  Main zero    Γ A γ X c = ⊤
  Main (suc k) Γ A γ X c = isEquiv (λ x → vx k Γ A σ γ (ν₀ (suc n)) (c x))

  -- FCrec at every level, from the first vertex and FC0Σ at the cone faces.
  fcBelow : (k : ℕᵉ) (Γ : CTw k d) (A : DTw k Γ) (γ : CS k Γ σ) (X : Set) (c : X → DSk k Γ A σ γ)
          → Main k Γ A γ X c → HypCone k Γ A → FCrec k Γ A σ γ X c
  fcBelow zero Γ A γ X c mn h = record {}
  fcBelow (suc zero) Γ A γ X c mn h =
    record {} ,ᵉ λ τ₁ → equiv-∘ (λ x → vx zero Γ A σ γ (keep τ₁) (c x)) (λ y → tt , y)
                                (vx-path zero Γ A σ γ (vtx0 τ₁) c mn) (qinv→isEquiv snd (λ _ → refl) (λ _ → refl))
  fcBelow (suc (suc k)) Γ A γ X c mn h =
       fcBelow (suc k) (fstᵉ Γ) (fstᵉ A) (LvlR.dec (sndᵉ Γ) σ γ) X (λ x → fst (c x)) mn (fstᵉ h)
    ,ᵉ λ τ₁ → equiv-cancelˡ (cρ' (suc k) Γ A σ γ X c τ₁)
                (λ z → vx k (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ keep τ₁) (res (suc k) (fstᵉ Γ) σ (keep τ₁) (LvlR.dec (sndᵉ Γ) σ γ))
                          (ν₀ (suc k)) (fst z))
                (sndᵉ h τ₁ (res (suc k) (fstᵉ Γ) σ (keep τ₁) (LvlR.dec (sndᵉ Γ) σ γ)) (LvlR.lab (sndᵉ Γ) σ γ (keep τ₁)))
                (br-to (vx-dres k (fstᵉ Γ) (fstᵉ A) σ (keep τ₁) (LvlR.dec (sndᵉ Γ) σ γ)) (λ x → fst (c x))
                       (vx-path k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ γ) (symᵉ (cone0 τ₁)) (λ x → fst (c x)) mn))

  -- FC in the form FCid, at every level ≥ n+2.
  fcAtC : (k : ℕᵉ) (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (γ : CS (suc k) Γ σ) → Ge (suc n) k → HypCone (suc k) Γ A
        → FCid (suc k) Γ A σ γ
  fcAtC k Γ A γ g h = fcBelow (suc k) Γ A γ (DSk (suc k) Γ A σ γ) (λ w → w) (mainAt k Γ A γ g h) h

  fcAt : (k : ℕᵉ) (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (γ : CS (suc k) Γ σ) → Ge (suc n) k → HypFC0 (suc k) Γ A
       → FCid (suc k) Γ A σ γ
  fcAt k Γ A γ g h = fcAtC k Γ A γ g (cone-hyp (suc k) Γ A h)

------------------------------------------------------------------------
-- The fibre form.

fib-fc0 : {R U V : Set} (v : R → V) (ψ : U → R) → isEquiv (λ u → v (ψ u))
        → isEquiv (λ (w : Σ R (λ r → Σ U (λ u → ψ u ≡ r))) → v (fst w))
fib-fc0 v ψ e =
  isEquiv-htpy _ (λ w → v (ψ (fst (snd w)))) (λ w → ap v (sym (snd (snd w))))
               (equiv-∘ (λ w → fst (snd w)) (λ u → v (ψ u)) (fib-pr ψ) e)
