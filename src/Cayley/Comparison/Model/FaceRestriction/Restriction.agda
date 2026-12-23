{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Restriction of contexts, types, and maps of the simplicial model along a
-- face of the simplex.
--
-- Notation for the whole folder: for a face τ, Rτ Γ, RτD A, and Rτm f are
-- the restrictions of a context, a type, and a map, and RτS t that of a term
-- (Step06); ρD sends a boundary of the restricted type to a boundary of the
-- type.  Results are stated up to the model's own relations: conversion of
-- types (Cv), equality of maps (Seq, ≈s), and equality of terms (Teq, ≈t).
-- The hard point is that a restricted type is not one of the smaller simplex
-- on the nose, because its boundaries move along the associativity of faces.
--
-- For a face τ : Δ^{d'} → Δ^d (any outer d, d', τ; a closed 2-face of
-- Δ³ is the case d = 3, d' = 2):
--
--   Restr.Ls, L0   one level of a context tower restricted along τ:
--                  CS' σ := CS' (τ ⊙ σ), CL σ := CL (τ ⊙ σ), dec as
--                  given; res' and lab moved along ⊙ᵉ-assoc τ σ υ (trᵉ,
--                  hLB); the coherences (res'-⊙, dec-res, lab-res) by
--                  helpers that match only the outer paths, so that at
--                  closed faces (every ⊙ᵉ-assoc reflᵉ) they are the
--                  given ones (lab-res up to trFτ, the change of index
--                  type of its trF);
--   Rτ₁ Rτ₂ Rτ₃    context towers, K = 1, 2, 3: CS k (Rτ Γ) σ is
--                  CS k Γ (τ ⊙ σ) judgmentally, for every σ (CSRτ₃);
--   Ms, M0, Rτm₁₋₃ maps of context towers (CMap), level by level;
--   RτD₁₋₃, ρD₁, ρD₁-nat, ρD₂
--                  dependent towers.  The label at σ of RτD Y over
--                  (s, x, q) is Y's label at τ ⊙ σ over (s, x, ρD q),
--                  where ρD : DSk (Rτ Γ) (RτD Y) σ s → DSk Γ Y (τ ⊙ σ) s.
--                  ρD₁ moves each vertex label along ⊙ᵉ-assoc (hY: the
--                  identity at closed faces, by η for ΠTh).  ρD₂ moves
--                  each edge label along ⊙ᵉ-assoc and along ρD₁-nat, the
--                  naturality of ρD₁ with dres: both sides are coercions
--                  of one vertex label (dlab-c, hY-c, c-same).  ρD₂ is
--                  not the identity at closed faces over abstract
--                  towers: the simplicial model's dres at level ≥ 1
--                  transports along the tower's own coherence paths (dlab's
--                  trG), indexed by the faces of Δ^d, and the restricted
--                  tower's dres by those of Δ^{d'}.  Over towers whose paths
--                  are closed it reduces to the identity.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Restriction where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; _∙ᶠ_ ; trF-tab)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres ; dlab)
open import Cayley.Comparison.Model.Reindexing using (LvlM ; CMap ; CoeOf ; c-co ; c-∘ ; c-eq ; c-same ; c-trF ; dlab-c)

------------------------------------------------------------------------
-- Two transports along parallel outer paths agree (outer K).

trirr : {I : SSet} (F : I → Set) {i j : I} (a c : i ≡ᵉ j) {z z' : F i} → z ≡ᶠ z' → trᵉ F a z ≡ᶠ trᵉ F c z'
trirr F reflᵉ reflᵉ h = h

-- A transport of a pair with a ⊤ first component.
trF-⊤Σ : {I : SSet} {S : I → Set} (B : (i : I) → S i → Set) {i j : I} (e : i ≡ᵉ j) {s : S i} {t : S j}
         (p : trᵉ S e s ≡ᶠ t) (u : ⊤) (b : B i s)
       → trF {S = S} (λ i c → Σ ⊤ (λ _ → B i c)) e p (u , b) ≡ᶠ (tt , trF {S = S} B e p b)
trF-⊤Σ B reflᵉ reflᶠ u b = reflᶠ

module Restr {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where

  ----------------------------------------------------------------------
  -- One level k ≥ 1, over a lower skeleton S with restriction r.

  module Ls {k : ℕᵉ} {S : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set}
            {r : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (υ : Thᵉ (suc l) (suc m)) → S σ → S (σ ⊙ᵉ υ)}
            (L : LvlR k S r) where
    open LvlR L

    Sᴿ : {m : ℕᵉ} → Thᵉ (suc m) (suc d') → Set
    Sᴿ σ = S (τ ⊙ᵉ σ)

    rᴿ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) → Sᴿ σ → Sᴿ (σ ⊙ᵉ υ)
    rᴿ σ υ x = trᵉ (λ i → S i) (⊙ᵉ-assoc τ σ υ) (r (τ ⊙ᵉ σ) υ x)

    hRO : {n l : ℕᵉ} (w : Thᵉ (suc n) (suc l)) {X Y : Thᵉ (suc n) (suc d')} (a₂ : X ≡ᵉ Y)
          {B B' : Thᵉ (suc l) (suc d)} {P : Thᵉ (suc n) (suc d)} (a₁ : P ≡ᵉ τ ⊙ᵉ X) (b : B ≡ᵉ B')
          (c : B' ⊙ᵉ w ≡ᵉ τ ⊙ᵉ Y) (o : P ≡ᵉ B ⊙ᵉ w) {z : CS' P} {y : CS' B}
        → trᵉ (λ i → CS' i) o z ≡ᶠ res' B w y
        → trᵉ (λ i → CS' (τ ⊙ᵉ i)) a₂ (trᵉ (λ i → CS' i) a₁ z) ≡ᶠ trᵉ (λ i → CS' i) c (res' B' w (trᵉ (λ i → CS' i) b y))
    hRO w reflᵉ a₁ reflᵉ c reflᵉ h = trirr (λ i → CS' i) a₁ c h

    hDR : {l : ℕᵉ} {i j : Thᵉ (suc l) (suc d)} (a : i ≡ᵉ j) {x : CS' i} {y : S i}
        → dec i x ≡ᶠ y → dec j (trᵉ (λ i → CS' i) a x) ≡ᶠ trᵉ (λ i → S i) a y
    hDR reflᵉ h = h

    hLB : {i j : Thᵉ (suc k) (suc d)} (a : i ≡ᵉ j) {x : S i} → CL i x → CL j (trᵉ (λ i → S i) a x)
    hLB reflᵉ z = z

    trFτ : {X : Thᵉ (suc k) (suc d')} {u₁ u₂ : S (τ ⊙ᵉ X)} (p : u₁ ≡ᶠ u₂) (z : CL (τ ⊙ᵉ X) u₁)
         → trF {S = λ i → S (τ ⊙ᵉ i)} (λ i x → CL (τ ⊙ᵉ i) x) {X} reflᵉ p z ≡ᶠ trF {S = λ i → S i} (λ i x → CL i x) {τ ⊙ᵉ X} reflᵉ p z
    trFτ reflᶠ z = reflᶠ

    hLR' : {U : Thᵉ (suc k) (suc d)} {X : Thᵉ (suc k) (suc d')} (a₁ c : U ≡ᵉ τ ⊙ᵉ X) {u₁ u₂ : S U}
           (z₁ : CL U u₁) (z₂ : CL U u₂) → ((p₀ : u₁ ≡ᶠ u₂) → trF {S = λ i → S i} (λ i x → CL i x) reflᵉ p₀ z₁ ≡ᶠ z₂)
         → (p : trᵉ (λ i → S i) a₁ u₁ ≡ᶠ trᵉ (λ i → S i) c u₂)
         → trF {S = λ i → S (τ ⊙ᵉ i)} (λ i x → CL (τ ⊙ᵉ i) x) {X} reflᵉ p (hLB a₁ z₁) ≡ᶠ hLB c z₂
    hLR' reflᵉ reflᵉ z₁ z₂ h p = trFτ p z₁ ∙ᶠ h p

    hLR : {l : ℕᵉ} (w : Thᵉ (suc k) (suc l)) {X Y : Thᵉ (suc k) (suc d')} (a₂ : X ≡ᵉ Y)
          {B B' : Thᵉ (suc l) (suc d)} {P : Thᵉ (suc k) (suc d)} (a₁ : P ≡ᵉ τ ⊙ᵉ X) (b : B ≡ᵉ B')
          (c : B' ⊙ᵉ w ≡ᵉ τ ⊙ᵉ Y) (o : P ≡ᵉ B ⊙ᵉ w) {u : S P} {y : CS' B} (z : CL P u)
        → ((p₀ : trᵉ (λ i → S i) o u ≡ᶠ r B w (dec B y)) → trF {S = λ i → S i} (λ i x → CL i x) o p₀ z ≡ᶠ lab B y w)
        → (p : trᵉ (λ i → S (τ ⊙ᵉ i)) a₂ (trᵉ (λ i → S i) a₁ u) ≡ᶠ trᵉ (λ i → S i) c (r B' w (dec B' (trᵉ (λ i → CS' i) b y))))
        → trF {S = λ i → S (τ ⊙ᵉ i)} (λ i x → CL (τ ⊙ᵉ i) x) a₂ p (hLB a₁ z) ≡ᶠ hLB c (lab B' (trᵉ (λ i → CS' i) b y) w)
    hLR w reflᵉ a₁ reflᵉ c reflᵉ {y = y} z h p = hLR' a₁ c z (lab _ y w) h p

    RL : LvlR k Sᴿ rᴿ
    RL = record
      { CL      = λ σ s → CL (τ ⊙ᵉ σ) s
      ; CS'     = λ σ → CS' (τ ⊙ᵉ σ)
      ; res'    = λ σ υ s → trᵉ (λ i → CS' i) (⊙ᵉ-assoc τ σ υ) (res' (τ ⊙ᵉ σ) υ s)
      ; res'-⊙  = λ σ υ w s → hRO w (symᵉ (⊙ᵉ-assoc σ υ w)) (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (⊙ᵉ-assoc τ σ υ)
                                   (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (symᵉ (⊙ᵉ-assoc (τ ⊙ᵉ σ) υ w)) (res'-⊙ (τ ⊙ᵉ σ) υ w s)
      ; dec     = λ σ s → dec (τ ⊙ᵉ σ) s
      ; dec-res = λ σ υ s → hDR (⊙ᵉ-assoc τ σ υ) (dec-res (τ ⊙ᵉ σ) υ s)
      ; lab     = λ σ s υ → hLB (⊙ᵉ-assoc τ σ υ) (lab (τ ⊙ᵉ σ) s υ)
      ; lab-res = λ σ υ w s p → hLR w (symᵉ (⊙ᵉ-assoc σ υ w)) (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (⊙ᵉ-assoc τ σ υ)
                                     (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (symᵉ (⊙ᵉ-assoc (τ ⊙ᵉ σ) υ w)) (lab (τ ⊙ᵉ σ) s (υ ⊙ᵉ w))
                                     (lab-res (τ ⊙ᵉ σ) υ w s) p }

  ----------------------------------------------------------------------
  -- Level 0 (the lower skeleton is ⊤).

  module L0 (L : LvlR zero {d} (λ _ → ⊤) (λ _ _ _ → tt)) where
    open LvlR L

    hRO : {n l : ℕᵉ} (w : Thᵉ (suc n) (suc l)) {X Y : Thᵉ (suc n) (suc d')} (a₂ : X ≡ᵉ Y)
          {B B' : Thᵉ (suc l) (suc d)} {P : Thᵉ (suc n) (suc d)} (a₁ : P ≡ᵉ τ ⊙ᵉ X) (b : B ≡ᵉ B')
          (c : B' ⊙ᵉ w ≡ᵉ τ ⊙ᵉ Y) (o : P ≡ᵉ B ⊙ᵉ w) {z : CS' P} {y : CS' B}
        → trᵉ (λ i → CS' i) o z ≡ᶠ res' B w y
        → trᵉ (λ i → CS' (τ ⊙ᵉ i)) a₂ (trᵉ (λ i → CS' i) a₁ z) ≡ᶠ trᵉ (λ i → CS' i) c (res' B' w (trᵉ (λ i → CS' i) b y))
    hRO w reflᵉ a₁ reflᵉ c reflᵉ h = trirr (λ i → CS' i) a₁ c h

    hDR : {l : ℕᵉ} {i j : Thᵉ (suc l) (suc d)} (a : i ≡ᵉ j) {x : CS' i}
        → dec i x ≡ᶠ tt → dec j (trᵉ (λ i → CS' i) a x) ≡ᶠ tt
    hDR reflᵉ h = h

    hLB : {i j : Thᵉ (suc zero) (suc d)} (a : i ≡ᵉ j) → CL i tt → CL j tt
    hLB reflᵉ z = z

    trFτ : {X : Thᵉ (suc zero) (suc d')} (p : tt ≡ᶠ tt) (z : CL (τ ⊙ᵉ X) tt)
         → trF {S = λ _ → ⊤} (λ i x → CL (τ ⊙ᵉ i) x) {X} reflᵉ p z ≡ᶠ trF {S = λ _ → ⊤} (λ i x → CL i x) {τ ⊙ᵉ X} reflᵉ p z
    trFτ reflᶠ z = reflᶠ

    hLR' : {U : Thᵉ (suc zero) (suc d)} {X : Thᵉ (suc zero) (suc d')} (a₁ c : U ≡ᵉ τ ⊙ᵉ X)
           (z₁ z₂ : CL U tt) → ((p₀ : tt ≡ᶠ tt) → trF {S = λ _ → ⊤} (λ i x → CL i x) reflᵉ p₀ z₁ ≡ᶠ z₂)
         → (p : tt ≡ᶠ tt) → trF {S = λ _ → ⊤} (λ i x → CL (τ ⊙ᵉ i) x) {X} reflᵉ p (hLB a₁ z₁) ≡ᶠ hLB c z₂
    hLR' reflᵉ reflᵉ z₁ z₂ h p = trFτ p z₁ ∙ᶠ h p

    hLR : {l : ℕᵉ} (w : Thᵉ (suc zero) (suc l)) {X Y : Thᵉ (suc zero) (suc d')} (a₂ : X ≡ᵉ Y)
          {B B' : Thᵉ (suc l) (suc d)} {P : Thᵉ (suc zero) (suc d)} (a₁ : P ≡ᵉ τ ⊙ᵉ X) (b : B ≡ᵉ B')
          (c : B' ⊙ᵉ w ≡ᵉ τ ⊙ᵉ Y) (o : P ≡ᵉ B ⊙ᵉ w) {y : CS' B} (z : CL P tt)
        → ((p₀ : trᵉ (λ _ → ⊤) o tt ≡ᶠ tt) → trF {S = λ _ → ⊤} (λ i x → CL i x) o p₀ z ≡ᶠ lab B y w)
        → (p : trᵉ (λ _ → ⊤) a₂ tt ≡ᶠ tt)
        → trF {S = λ _ → ⊤} (λ i x → CL (τ ⊙ᵉ i) x) a₂ p (hLB a₁ z) ≡ᶠ hLB c (lab B' (trᵉ (λ i → CS' i) b y) w)
    hLR w reflᵉ a₁ reflᵉ c reflᵉ {y = y} z h p = hLR' a₁ c z (lab _ y w) h p

    RL : LvlR zero {d'} (λ _ → ⊤) (λ _ _ _ → tt)
    RL = record
      { CL      = λ σ s → CL (τ ⊙ᵉ σ) s
      ; CS'     = λ σ → CS' (τ ⊙ᵉ σ)
      ; res'    = λ σ υ s → trᵉ (λ i → CS' i) (⊙ᵉ-assoc τ σ υ) (res' (τ ⊙ᵉ σ) υ s)
      ; res'-⊙  = λ σ υ w s → hRO w (symᵉ (⊙ᵉ-assoc σ υ w)) (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (⊙ᵉ-assoc τ σ υ)
                                   (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (symᵉ (⊙ᵉ-assoc (τ ⊙ᵉ σ) υ w)) (res'-⊙ (τ ⊙ᵉ σ) υ w s)
      ; dec     = λ σ s → dec (τ ⊙ᵉ σ) s
      ; dec-res = λ σ υ s → hDR (⊙ᵉ-assoc τ σ υ) {x = res' (τ ⊙ᵉ σ) υ s} (dec-res (τ ⊙ᵉ σ) υ s)
      ; lab     = λ σ s υ → hLB (⊙ᵉ-assoc τ σ υ) (lab (τ ⊙ᵉ σ) s υ)
      ; lab-res = λ σ υ w s p → hLR w (symᵉ (⊙ᵉ-assoc σ υ w)) (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (⊙ᵉ-assoc τ σ υ)
                                     (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (symᵉ (⊙ᵉ-assoc (τ ⊙ᵉ σ) υ w)) (lab (τ ⊙ᵉ σ) s (υ ⊙ᵉ w))
                                     (lab-res (τ ⊙ᵉ σ) υ w s) p }

  ----------------------------------------------------------------------
  -- Context towers, K = 1, 2, 3.

  Rτ₁ : CTw (suc zero) d → CTw (suc zero) d'
  Rτ₁ Γ = ttᵉ ,ᵉ L0.RL (sndᵉ Γ)

  Rτ₂ : CTw (suc (suc zero)) d → CTw (suc (suc zero)) d'
  Rτ₂ Γ = Rτ₁ (fstᵉ Γ) ,ᵉ Ls.RL (sndᵉ Γ)

  Rτ₃ : CTw (suc (suc (suc zero))) d → CTw (suc (suc (suc zero))) d'
  Rτ₃ Γ = Rτ₂ (fstᵉ Γ) ,ᵉ Ls.RL (sndᵉ Γ)

  ----------------------------------------------------------------------
  -- Maps of context towers, level by level.

  module Ms {k : ℕᵉ} {S₁ S₂ : {m : ℕᵉ} → Thᵉ (suc m) (suc d) → Set}
            {r₁ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (υ : Thᵉ (suc l) (suc m)) → S₁ σ → S₁ (σ ⊙ᵉ υ)}
            {r₂ : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (υ : Thᵉ (suc l) (suc m)) → S₂ σ → S₂ (σ ⊙ᵉ υ)}
            {f : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → S₁ σ → S₂ σ}
            {L₁ : LvlR k S₁ r₁} {L₂ : LvlR k S₂ r₂} (M : LvlM k f L₁ L₂) where
    private
      module A = LvlR L₁
      module B = LvlR L₂
    open LvlM M

    hMR : {l : ℕᵉ} {i j : Thᵉ (suc l) (suc d)} (a : i ≡ᵉ j) {x : A.CS' i} {y : B.CS' i}
        → mS i x ≡ᶠ y → mS j (trᵉ (λ i → A.CS' i) a x) ≡ᶠ trᵉ (λ i → B.CS' i) a y
    hMR reflᵉ h = h

    hML : {i j : Thᵉ (suc k) (suc d)} (a : i ≡ᵉ j) {u : S₁ i} {v : S₂ i} (l₁ : A.CL i u) (l₂ : B.CL i v)
        → ((p₀ : f i u ≡ᶠ v) → trF {S = λ i → S₂ i} (λ i c → B.CL i c) reflᵉ p₀ (mL i u l₁) ≡ᶠ l₂)
        → (p : f j (trᵉ (λ i → S₁ i) a u) ≡ᶠ trᵉ (λ i → S₂ i) a v)
        → trF {S = λ i → S₂ i} (λ i c → B.CL i c) reflᵉ p (mL j (trᵉ (λ i → S₁ i) a u) (Ls.hLB L₁ a l₁)) ≡ᶠ Ls.hLB L₂ a l₂
    hML reflᵉ l₁ l₂ h p = h p

    RM : LvlM k (λ σ → f (τ ⊙ᵉ σ)) (Ls.RL L₁) (Ls.RL L₂)
    RM = record
      { mS     = λ σ s → mS (τ ⊙ᵉ σ) s
      ; mS-res = λ σ υ s → hMR (⊙ᵉ-assoc τ σ υ) (mS-res (τ ⊙ᵉ σ) υ s)
      ; mS-dec = λ σ s → mS-dec (τ ⊙ᵉ σ) s
      ; mL     = λ σ s x → mL (τ ⊙ᵉ σ) s x
      ; mL-lab = λ σ s υ p → Ls.trFτ L₂ p _
                              ∙ᶠ hML (⊙ᵉ-assoc τ σ υ) (A.lab (τ ⊙ᵉ σ) s υ) (B.lab (τ ⊙ᵉ σ) (mS (τ ⊙ᵉ σ) s) υ)
                                     (mL-lab (τ ⊙ᵉ σ) s υ) p }

  module M0 {L₁ L₂ : LvlR zero {d} (λ _ → ⊤) (λ _ _ _ → tt)} (M : LvlM zero (λ _ _ → tt) L₁ L₂) where
    private
      module A = LvlR L₁
      module B = LvlR L₂
    open LvlM M

    hMR : {l : ℕᵉ} {i j : Thᵉ (suc l) (suc d)} (a : i ≡ᵉ j) {x : A.CS' i} {y : B.CS' i}
        → mS i x ≡ᶠ y → mS j (trᵉ (λ i → A.CS' i) a x) ≡ᶠ trᵉ (λ i → B.CS' i) a y
    hMR reflᵉ h = h

    hML : {i j : Thᵉ (suc zero) (suc d)} (a : i ≡ᵉ j) (l₁ : A.CL i tt) (l₂ : B.CL i tt)
        → ((p₀ : tt ≡ᶠ tt) → trF {S = λ _ → ⊤} (λ i c → B.CL i c) reflᵉ p₀ (mL i tt l₁) ≡ᶠ l₂)
        → (p : tt ≡ᶠ tt)
        → trF {S = λ _ → ⊤} (λ i c → B.CL i c) reflᵉ p (mL j tt (L0.hLB L₁ a l₁)) ≡ᶠ L0.hLB L₂ a l₂
    hML reflᵉ l₁ l₂ h p = h p

    RM : LvlM zero (λ _ _ → tt) (L0.RL L₁) (L0.RL L₂)
    RM = record
      { mS     = λ σ s → mS (τ ⊙ᵉ σ) s
      ; mS-res = λ σ υ s → hMR (⊙ᵉ-assoc τ σ υ) (mS-res (τ ⊙ᵉ σ) υ s)
      ; mS-dec = λ σ s → mS-dec (τ ⊙ᵉ σ) s
      ; mL     = λ σ s x → mL (τ ⊙ᵉ σ) s x
      ; mL-lab = λ σ s υ p → L0.trFτ L₂ p _
                              ∙ᶠ hML (⊙ᵉ-assoc τ σ υ) (A.lab (τ ⊙ᵉ σ) s υ) (B.lab (τ ⊙ᵉ σ) (mS (τ ⊙ᵉ σ) s) υ)
                                     (mL-lab (τ ⊙ᵉ σ) s υ) p }

  Rτm₁ : {Δ Γ : CTw (suc zero) d} → CMap (suc zero) Δ Γ → CMap (suc zero) (Rτ₁ Δ) (Rτ₁ Γ)
  Rτm₁ f = record {} ,ᵉ M0.RM (sndᵉ f)

  Rτm₂ : {Δ Γ : CTw (suc (suc zero)) d} → CMap (suc (suc zero)) Δ Γ → CMap (suc (suc zero)) (Rτ₂ Δ) (Rτ₂ Γ)
  Rτm₂ f = Rτm₁ (fstᵉ f) ,ᵉ Ms.RM (sndᵉ f)

  Rτm₃ : {Δ Γ : CTw (suc (suc (suc zero))) d} → CMap (suc (suc (suc zero))) Δ Γ
       → CMap (suc (suc (suc zero))) (Rτ₃ Δ) (Rτ₃ Γ)
  Rτm₃ f = Rτm₂ (fstᵉ f) ,ᵉ Ms.RM (sndᵉ f)

  ----------------------------------------------------------------------
  -- Dependent towers.

  RτD₁ : (Γ : CTw (suc zero) d) → DTw (suc zero) Γ → DTw (suc zero) (Rτ₁ Γ)
  RτD₁ Γ Y = ttᵉ ,ᵉ (λ σ s x q → sndᵉ Y (τ ⊙ᵉ σ) s x q)

  module D1 (Γ : CTw (suc zero) d) (Y : DTw (suc zero) Γ) where
    private
      module G = LvlR (sndᵉ Γ)
      Y₀ = sndᵉ Y

    hY : {i j : Thᵉ (suc zero) (suc d)} (a : i ≡ᵉ j) (l : G.CL i tt) → Y₀ j tt (L0.hLB (sndᵉ Γ) a l) tt → Y₀ i tt l tt
    hY reflᵉ l z = z

    hY-c : {i j : Thᵉ (suc zero) (suc d)} (a : i ≡ᵉ j) (l : G.CL i tt) (z : Y₀ j tt (L0.hLB (sndᵉ Γ) a l) tt)
         → CoeOf (hY a l z) z
    hY-c reflᵉ l z = c-co reflᶠ z

    ρD₁ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS (suc zero) (Rτ₁ Γ) σ)
        → DSk (suc zero) (Rτ₁ Γ) (RτD₁ Γ Y) σ s → DSk (suc zero) Γ Y (τ ⊙ᵉ σ) s
    ρD₁ {m} σ s (q , Q) =
      q , tab {suc zero} {suc m} {λ υ → Y₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ) tt (G.lab (τ ⊙ᵉ σ) s υ) tt}
              (λ υ → hY (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ)
                        (ix {suc zero} {suc m} {λ υ' → Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ')) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ') (G.lab (τ ⊙ᵉ σ) s υ')) tt}
                            Q υ))

    -- ρD₁ is natural in dres: both sides are coercions of one vertex label.
    ρD₁-nat : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS (suc zero) (Rτ₁ Γ) σ)
              (q : DSk (suc zero) (Rτ₁ Γ) (RτD₁ Γ Y) σ s)
            → trF {S = λ i → CS (suc zero) Γ i} (λ i c → DSk (suc zero) Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
                  (dres (suc zero) Γ Y (τ ⊙ᵉ σ) υ s (ρD₁ σ s q))
              ≡ᶠ ρD₁ (σ ⊙ᵉ υ) (res (suc zero) (Rτ₁ Γ) σ υ s) (dres (suc zero) (Rτ₁ Γ) (RτD₁ Γ Y) σ υ s q)
    ρD₁-nat {m} {l} σ υ s (q , Q) =
         trF-⊤Σ {S = λ i → CS (suc zero) Γ i} (λ i c → ΠTh (suc zero) (suc l) (λ w → Y₀ (i ⊙ᵉ w) tt (G.lab i c w) tt))
                (⊙ᵉ-assoc τ σ υ) reflᶠ _ _
      ∙ᶠ apᶠ (λ t → (tt , t))
             (trF-tab {S = λ i → CS (suc zero) Γ i} (λ i c w → Y₀ (i ⊙ᵉ w) tt (G.lab i c w) tt) (⊙ᵉ-assoc τ σ υ) reflᶠ
                      (λ w → dlab zero Γ ttᵉ Y₀ (τ ⊙ᵉ σ) υ w s tt (ix {suc zero} {suc m} {F} Q' (υ ⊙ᵉ w)))
              ∙ᶠ tab-cong {suc zero} {suc l} _ _ pt)
      where
        Q' = tab {suc zero} {suc m} {λ υ' → Y₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ') tt (G.lab (τ ⊙ᵉ σ) s υ') tt}
                 (λ υ' → hY (⊙ᵉ-assoc τ σ υ') (G.lab (τ ⊙ᵉ σ) s υ')
                           (ix {suc zero} {suc m} {λ υ'' → Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ'')) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ'') (G.lab (τ ⊙ᵉ σ) s υ'')) tt}
                               Q υ'))
        Fᴿ : Thᵉ (suc zero) (suc m) → Set
        Fᴿ υ' = Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ')) tt (L0.hLB (sndᵉ Γ) (⊙ᵉ-assoc τ σ υ') (G.lab (τ ⊙ᵉ σ) s υ')) tt
        F : Thᵉ (suc zero) (suc m) → Set
        F υ' = Y₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ') tt (G.lab (τ ⊙ᵉ σ) s υ') tt
        z : (w : Thᵉ (suc zero) (suc l)) → Fᴿ (υ ⊙ᵉ w)
        z w = ix {suc zero} {suc m} {Fᴿ} Q (υ ⊙ᵉ w)
        pt = λ (w : Thᵉ (suc zero) (suc l)) → c-same
          (c-∘ (c-trF {S = λ i → CS (suc zero) Γ i} (λ i c → Y₀ (i ⊙ᵉ w) tt (G.lab i c w) tt) (⊙ᵉ-assoc τ σ υ) reflᶠ
                      (dlab zero Γ ttᵉ Y₀ (τ ⊙ᵉ σ) υ w s tt (ix {suc zero} {suc m} {F} Q' (υ ⊙ᵉ w))))
           (c-∘ (dlab-c zero Γ ttᵉ Y₀ (τ ⊙ᵉ σ) υ w s tt (ix {suc zero} {suc m} {F} Q' (υ ⊙ᵉ w)))
            (c-eq (ix-tab {suc zero} {suc m} {F} (λ υ' → hY (⊙ᵉ-assoc τ σ υ') (G.lab (τ ⊙ᵉ σ) s υ') (ix {suc zero} {suc m} {Fᴿ} Q υ'))
                          (υ ⊙ᵉ w))
                  (hY-c (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (G.lab (τ ⊙ᵉ σ) s (υ ⊙ᵉ w)) (z w)))))
          (c-∘ (hY-c (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (G.lab (τ ⊙ᵉ (σ ⊙ᵉ υ)) (LvlR.res' (L0.RL (sndᵉ Γ)) σ υ s) w) _)
           (c-eq (ix-tab {suc zero} {suc l} (λ w' → dlab zero (Rτ₁ Γ) ttᵉ (sndᵉ (RτD₁ Γ Y)) σ υ w' s tt
                                                     (ix {suc zero} {suc m} {Fᴿ} Q (υ ⊙ᵉ w'))) w)
                 (dlab-c zero (Rτ₁ Γ) ttᵉ (sndᵉ (RτD₁ Γ Y)) σ υ w s tt (z w))))

  RτD₂ : (Γ : CTw (suc (suc zero)) d) → DTw (suc (suc zero)) Γ → DTw (suc (suc zero)) (Rτ₂ Γ)
  RτD₂ Γ Y = RτD₁ (fstᵉ Γ) (fstᵉ Y) ,ᵉ (λ σ s x q → sndᵉ Y (τ ⊙ᵉ σ) s x (D1.ρD₁ (fstᵉ Γ) (fstᵉ Y) σ s q))

  module D2 (Γ : CTw (suc (suc zero)) d) (Y : DTw (suc (suc zero)) Γ) where
    private
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      Y₁ = sndᵉ Y
      module G = LvlR (sndᵉ Γ)

    hY : {i j : Thᵉ (suc (suc zero)) (suc d)} (a : i ≡ᵉ j) {x : CS (suc zero) Γ₀ i} (l : G.CL i x)
         {q₂ : DSk (suc zero) Γ₀ Y₀ i x} (q₁ : DSk (suc zero) Γ₀ Y₀ j (trᵉ (λ i → CS (suc zero) Γ₀ i) a x))
       → trF {S = λ i → CS (suc zero) Γ₀ i} (λ i c → DSk (suc zero) Γ₀ Y₀ i c) a reflᶠ q₂ ≡ᶠ q₁
       → Y₁ j (trᵉ (λ i → CS (suc zero) Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁ → Y₁ i x l q₂
    hY reflᵉ l q₁ reflᶠ z = z

    ρD₂ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS (suc (suc zero)) (Rτ₂ Γ) σ)
        → DSk (suc (suc zero)) (Rτ₂ Γ) (RτD₂ Γ Y) σ s → DSk (suc (suc zero)) Γ Y (τ ⊙ᵉ σ) s
    ρD₂ {m} σ s (q , Q) =
      D1.ρD₁ Γ₀ Y₀ σ (G.dec (τ ⊙ᵉ σ) s) q ,
      tab {suc (suc zero)} {suc m}
          {λ υ → Y₁ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res (suc zero) Γ₀ (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s)) (G.lab (τ ⊙ᵉ σ) s υ)
                    (dres (suc zero) Γ₀ Y₀ (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s) (D1.ρD₁ Γ₀ Y₀ σ (G.dec (τ ⊙ᵉ σ) s) q))}
          (λ υ → hY (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _
                    (D1.ρD₁-nat Γ₀ Y₀ σ υ (G.dec (τ ⊙ᵉ σ) s) q)
                    (ix {suc (suc zero)} {suc m} {Pᴿ} Q υ))
      where
        Pᴿ : Thᵉ (suc (suc zero)) (suc m) → Set
        Pᴿ υ = sndᵉ (RτD₂ Γ Y) (σ ⊙ᵉ υ) (res (suc zero) (Rτ₁ Γ₀) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                     (dres (suc zero) (Rτ₁ Γ₀) (RτD₁ Γ₀ Y₀) σ υ (G.dec (τ ⊙ᵉ σ) s) q)

  RτD₃ : (Γ : CTw (suc (suc (suc zero))) d) → DTw (suc (suc (suc zero))) Γ → DTw (suc (suc (suc zero))) (Rτ₃ Γ)
  RτD₃ Γ Y = RτD₂ (fstᵉ Γ) (fstᵉ Y) ,ᵉ (λ σ s x q → sndᵉ Y (τ ⊙ᵉ σ) s x (D2.ρD₂ (fstᵉ Γ) (fstᵉ Y) σ s q))
