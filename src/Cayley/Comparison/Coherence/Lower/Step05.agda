{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A polymorphic map of table cones that agrees with a restriction on the
-- faces of one dimension is that restriction.
--
-- This is Step04 with fewer faces to check, moved from the dependent side to
-- the table cones.
--
--   ext          a face τ of [b] of dimension a factors through a face
--                of any dimension c with a ≤ c ≤ b (outer recursion);
--   Top.result   Lower.Step04.emb with the paths given only at the
--                k-faces of [m] (k ≤ m): the faces of lower dimension are
--                reached through ext, res-⊙ and the outer equality;
--   Top⁺.result  the same over Dep< (suc k) with the cones of the lower
--                levels (the next family is not seen: famConst, S = ⊥);
--   AtTables     the transfer to cones CS over data C with e : C ≃ Δ, eS L :
--                CS L n ≃ Sk k (π (e L)) n and a restriction compatible with
--                DependentSide.Tower.res up to inner paths: a polymorphic
--                map of table cones with polymorphic paths restr σ (g
--                c) ≡ restr σ (restr ψ c) at the k-faces σ is restr ψ.  The
--                map is moved to DependentSide.Tower's cones along inv φ and
--                inv-ε (J on the path, Loops.Step05's way), the result read
--                back along inv-η; no coherence of φ is used;
--   EmbTab⁺      the instance Δ = Dep< (suc k), π = fst: the data one level
--                up, as Transfer.Step04.AtState has them.
--
-- PA enters only through Lower.Step04 (Loops.Step01, Loops.Step04).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤s ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ)
open import Cayley.Comparison.Model.OuterSigma using (Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Letters.Transfer.Step11 using (idᵉ ; ⊙ᵉ-idl)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam)
open import Cayley.Comparison.Coherence.Lower.Step04 using (I ; emb)

------------------------------------------------------------------------
-- Factorisation through a face of a given dimension.

≤sucᵉ : {a b : ℕᵉ} → a ≤ᵉ b → suc a ≤ᵉ suc b
≤sucᵉ ≤r     = ≤r
≤sucᵉ (≤s h) = ≤s (≤sucᵉ h)

Ext : {a b : ℕᵉ} (c : ℕᵉ) → Thᵉ a b → SSet
Ext {a} {b} c τ = Σᵉ (Thᵉ c b) (λ σ → Σᵉ (Thᵉ a c) (λ τ' → σ ⊙ᵉ τ' ≡ᵉ τ))

ext : {a c b : ℕᵉ} → a ≤ᵉ c → c ≤ᵉ b → (τ : Thᵉ a b) → Ext c τ
ext {b = b} hac ≤r τ = idᵉ b ,ᵉ (τ ,ᵉ ⊙ᵉ-idl τ)
ext hac (≤s hcb) (skip τ) with ext hac hcb τ
... | σ ,ᵉ (τ' ,ᵉ e) = skip σ ,ᵉ (τ' ,ᵉ apᵉ skip e)
ext ≤r (≤s hcb) (keep τ) with ext ≤r (≤p hcb) τ
... | σ ,ᵉ (τ' ,ᵉ e) = keep σ ,ᵉ (keep τ' ,ᵉ apᵉ keep e)
ext (≤s hac) (≤s hcb) (keep τ) with ext (≤p hac) (≤p hcb) τ
... | σ ,ᵉ (τ' ,ᵉ e) = keep σ ,ᵉ (keep τ' ,ᵉ apᵉ keep e)

------------------------------------------------------------------------
-- Emb from the k-faces.

resEq : (k : ℕᵉ) (D : Dep< k) {a b : ℕᵉ} {s t : Thᵉ (suc a) (suc b)} → s ≡ᵉ t → (y : Sk k D b) → res k D s y ≡ᶠ res k D t y
resEq k D reflᵉ y = reflᶠ

-- res along τ, through a factorisation
resE : (k : ℕᵉ) (D : Dep< k) {d c m : ℕᵉ} {τ : Thᵉ (suc d) (suc m)} (E : Ext (suc c) τ) (y : Sk k D m)
     → res k D τ y ≡ res k D (fstᵉ (sndᵉ E)) (res k D (fstᵉ E) y)
resE k D (σ ,ᵉ (τ' ,ᵉ e)) y = ≡ᶠ→≡ (trᶠ (resEq k D (symᵉ e) y) (res-⊙ k D τ' σ y))

module Top (k : ℕᵉ) {m n : ℕᵉ} (hkm : k ≤ᵉ m) (ψ : Thᵉ (suc m) (suc n))
  (g : (x : I k n) → Sk k (fst x) m)
  (P : (σ : Thᵉ (suc k) (suc m)) (x : I k n) → res k (fst x) σ (g x) ≡ res k (fst x) σ (res k (fst x) ψ (snd x)))
  where

  PE : {d : ℕᵉ} {τ : Thᵉ (suc d) (suc m)} (E : Ext (suc k) τ) (x : I k n)
     → res k (fst x) τ (g x) ≡ res k (fst x) τ (res k (fst x) ψ (snd x))
  PE E x = resE k (fst x) E (g x)
         ∙ ap (res k (fst x) (fstᵉ (sndᵉ E))) (P (fstᵉ E) x)
         ∙ sym (resE k (fst x) E (res k (fst x) ψ (snd x)))

  Pall : {d : ℕᵉ} → suc d ≤ᵉ k → (τ : Thᵉ (suc d) (suc m)) (x : I k n)
       → res k (fst x) τ (g x) ≡ res k (fst x) τ (res k (fst x) ψ (snd x))
  Pall h τ = PE (ext (≤s h) (≤sucᵉ hkm) τ)

  result : (x : I k n) → g x ≡ res k (fst x) ψ (snd x)
  result = emb k ψ g Pall

-- Over Dep< (suc k), at the cones of the lower levels.
module Top⁺ (k : ℕᵉ) {m n : ℕᵉ} (hkm : k ≤ᵉ m) (ψ : Thᵉ (suc m) (suc n))
  (g : (x : Σ (Dep< (suc k)) (λ D → Sk k (fst D) n)) → Sk k (fst (fst x)) m)
  (P : (σ : Thᵉ (suc k) (suc m)) (x : Σ (Dep< (suc k)) (λ D → Sk k (fst D) n))
     → res k (fst (fst x)) σ (g x) ≡ res k (fst (fst x)) σ (res k (fst (fst x)) ψ (snd x)))
  where

  R⊥ : (D : Dep< k) → Sk k D k → Set
  R⊥ D = FreeFam.Rep {W = Sk k D k} {S = ⊥} ⊥-elim

  g₀ : (y : I k n) → Sk k (fst y) m
  g₀ y = g ((fst y , R⊥ (fst y)) , snd y)

  P₀ : (σ : Thᵉ (suc k) (suc m)) (y : I k n) → res k (fst y) σ (g₀ y) ≡ res k (fst y) σ (res k (fst y) ψ (snd y))
  P₀ σ y = P σ ((fst y , R⊥ (fst y)) , snd y)

  result : (x : Σ (Dep< (suc k)) (λ D → Sk k (fst D) n)) → g x ≡ res k (fst (fst x)) ψ (snd x)
  result ((D , X) , ℓ) =
      FreeFam.famConst {W = Sk k D k} {S = ⊥} ⊥-elim (λ A _ → g ((D , A) , ℓ)) X (λ s → ⊥-elim s)
    ∙ Top.result k hkm ψ g₀ P₀ (D , ℓ)

------------------------------------------------------------------------
-- At the table cones.

module AtTables (k : ℕᵉ) {Δ : Set₁} (π : Δ → Dep< k) {C : Set₁} (e : C ≃ Δ)
  (CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (π (fst e L)) n)
  (restr : (L : C) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
  (compat : (L : C) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
           → res k (π (fst e L)) θ (fst (eS L n hn) c) ≡ fst (eS L m hm) (restr L θ hm hn c))
  {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
  -- Emb at DependentSide.Tower's cones, from the k-faces
  (embΔ : (g' : (x' : Σ Δ (λ D → Sk k (π D) n)) → Sk k (π (fst x')) m)
        → ((σ : Thᵉ (suc k) (suc m)) (x' : Σ Δ (λ D → Sk k (π D) n))
           → res k (π (fst x')) σ (g' x') ≡ res k (π (fst x')) σ (res k (π (fst x')) ψ (snd x')))
        → (x' : Σ Δ (λ D → Sk k (π D) n)) → g' x' ≡ res k (π (fst x')) ψ (snd x'))
  where

  Ix : Set₁
  Ix = Σ C (λ L → CS L n hn)

  Ix' : Set₁
  Ix' = Σ Δ (λ D → Sk k (π D) n)

  φ : Ix ≃ Ix'
  φ = Σ-fib (λ L → eS L n hn) ● Σ-base e (λ D → Sk k (π D) n)

  F : Ix' → Set
  F x' = Sk k (π (fst x')) m

  module _ (g : (x : Ix) → CS (fst x) m hm)
           (P : (σ : Thᵉ (suc k) (suc m)) (x : Ix)
              → restr (fst x) σ ≤r hm (g x) ≡ restr (fst x) σ ≤r hm (restr (fst x) ψ hm hn (snd x)))
    where

    -- the map, moved to DependentSide.Tower's cones
    g' : (x' : Ix') → F x'
    g' x' = tr F (inv-ε φ x') (fst (eS (fst (inv φ x')) m hm) (g (inv φ x')))

    -- the paths at the k-faces, at the source point
    P₁ : (σ : Thᵉ (suc k) (suc m)) (x : Ix)
       → res k (π (fst e (fst x))) σ (fst (eS (fst x) m hm) (g x))
       ≡ res k (π (fst e (fst x))) σ (res k (π (fst e (fst x))) ψ (fst (eS (fst x) n hn) (snd x)))
    P₁ σ (L , c) =
        compat L σ ≤r hm (g (L , c))
      ∙ ap (fst (eS L k ≤r)) (P σ (L , c))
      ∙ sym (compat L σ ≤r hm (restr L ψ hm hn c))
      ∙ sym (ap (res k (π (fst e L)) σ) (compat L ψ hm hn c))

    PJ : (σ : Thᵉ (suc k) (suc m)) (x : Ix) {y : Ix'} (p : fst φ x ≡ y)
       → res k (π (fst y)) σ (tr F p (fst (eS (fst x) m hm) (g x))) ≡ res k (π (fst y)) σ (res k (π (fst y)) ψ (snd y))
    PJ σ x refl = P₁ σ x

    P' : (σ : Thᵉ (suc k) (suc m)) (x' : Ix') → res k (π (fst x')) σ (g' x') ≡ res k (π (fst x')) σ (res k (π (fst x')) ψ (snd x'))
    P' σ x' = PJ σ (inv φ x') (inv-ε φ x')

    -- reading the result back
    RJ : (x : Ix) {y : Ix'} (p : fst φ x ≡ y)
       → tr F p (fst (eS (fst x) m hm) (g x)) ≡ res k (π (fst y)) ψ (snd y)
       → fst (eS (fst x) m hm) (g x) ≡ res k (π (fst e (fst x))) ψ (fst (eS (fst x) n hn) (snd x))
    RJ x refl h = h

    back : (x : Ix) → fst (eS (fst x) m hm) (g x) ≡ res k (π (fst e (fst x))) ψ (fst (eS (fst x) n hn) (snd x))
         → g x ≡ restr (fst x) ψ hm hn (snd x)
    back (L , c) R =
        sym (inv-η (eS L m hm) (g (L , c)))
      ∙ ap (inv (eS L m hm)) (R ∙ compat L ψ hm hn c)
      ∙ inv-η (eS L m hm) (restr L ψ hm hn c)

    result : (x : Ix) → g x ≡ restr (fst x) ψ hm hn (snd x)
    result x =
      tr (λ z → g z ≡ restr (fst z) ψ hm hn (snd z)) (inv-η φ x)
         (back (inv φ (fst φ x)) (RJ (inv φ (fst φ x)) (inv-ε φ (fst φ x)) (embΔ g' P' (fst φ x))))

-- The data one level up, the cones of the lower levels
-- (Coherence.Transfer.Step04's form).
module EmbTab⁺ (k : ℕᵉ) {C' : Set₁} (e' : C' ≃ Dep< (suc k)) (CS : C' → (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (L' : C') (n : ℕᵉ) (h : k ≤ᵉ n) → CS L' n h ≃ Sk k (fst (fst e' L')) n)
  (restr : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L' n hn → CS L' m hm)
  (compat : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L' n hn)
           → res k (fst (fst e' L')) θ (fst (eS L' n hn) c) ≡ fst (eS L' m hm) (restr L' θ hm hn c))
  {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
  where

  open AtTables k fst e' CS eS restr compat ψ hm hn (λ g' P' → Top⁺.result k hm ψ g' P') public
