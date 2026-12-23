{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The interface of the induction holds in dimensions 0 and 1, for explicit
-- data of vertices and edges, with every hypothesis proved.
--
-- The tower of all degrees starts from these two steps (T₂, in
-- Assembly.Joint.Tower).
--
--   P₀, S₀   dimension 0: vertex labellings of [n]; nothing through a
--            vertex but its label; (H1), (R2), (C) trivial;
--   P₁, S₁   dimension 1: an edge face θ of [n] is labelled by an edge t
--            with paths from its two vertex faces to the vertex labels
--            at θ (one layer, the cone of t: its two vertices);
--              (H1) based path spaces of functions (pathsContr),
--              (R2) by refl (the data through θ reads t through its
--                   boundary only),
--              (C)  compat: DependentSide.Tower's restriction of the
--                   comparison of a vertex labelling is the comparison of
--                   its restriction (ΠTh-ext, ix-ΠTh-fib,
--                   DependentSide.ThinningProducts.ΠE-ix, ⌜⊙⌝, and the face
--                   step at dimension 0, which does not depend on the face:
--                   faceIndep, by refl);
--   Data₂    the explicit data of degrees ≤ 2: triangles with their
--            boundary cones.
--
-- In degrees ≤ 2 there are no cells, so the hypotheses concern labels and
-- paths only.  Dimension 1 shows how (C) is proved: it is stated with the
-- comparison built so far, and with DependentSide.Tower's restriction.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Degrees01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; happlyE)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝)
open import Cayley.Comparison.Assembly.Interface
open import Cayley.Comparison.Assembly.Peeling using (Σ⊤)

------------------------------------------------------------------------
-- Generic lemmas.

-- Based path spaces of functions.
pathsContr : {A B : Set} (f : A → B) → isContr (Σ (A → B) (λ b → (a : A) → b a ≡ f a))
pathsContr f = contr-≃ (Σ-fib (λ b → ≃-sym happlyE)) ((f , refl) , (λ { (b , refl) → refl }))

------------------------------------------------------------------------
-- Dimension 0.

T₀ : Tower zero
T₀ = ttᵉ

P₀ : StepP zero ⊤₁ (λ _ _ _ → ⊤)
P₀ = record { C'   = Set
            ; peel = (λ X → tt₁ , X , (λ _ → tt))
                   , qinv→isEquiv (λ z → fst (snd z)) (λ _ → refl) (λ _ → refl) }

S₀ : StepSᵀ zero (T₀ ,ᵉ P₀)
S₀ = record
  { CS'    = λ X n h → Th 1 ⌈ suc n ⌉ → X
  ; D      = λ X n h θ c t → ⊤
  ; split  = λ X n h → (λ v → tt , (λ θ → v θ , tt))
                   , qinv→isEquiv (λ z θ → fst (snd z θ)) (λ _ → refl) (λ _ → refl)
  ; nL     = λ _ → zero
  ; TL     = λ _ → tt₁
  ; lay    = λ _ → ≃-refl
  ; K      = λ _ _ _ _ _ → tt₁
  ; ffl    = λ _ _ _ _ _ → tt
  ; dE     = λ _ _ _ _ _ _ → ≃-refl
  ; centre = λ _ _ _ _ _ → tt }

T₁ : Tower (suc zero)
T₁ = (T₀ ,ᵉ P₀) ,ᵉ S₀

------------------------------------------------------------------------
-- Dimension 1.

-- Vertices, and edges with their boundary (the vertex faces of [1]).
Data₁ : Set₁
Data₁ = Σ Set (λ X₀ → Σ Set (λ X₁ → X₁ → Th 1 2 → X₀))

P₁ : StepP (suc zero) (Cᵀ (suc zero) T₁) (CSᵀ (suc zero) T₁)
P₁ = record { C' = Data₁ ; peel = ≃-refl }

private
  e₁ : Set ≃ Dep< (suc zero)
  e₁ = e< (suc zero) T₁

  eS₁ : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) → (Th 1 ⌈ suc n ⌉ → X₀) ≃ Sk (suc zero) (fst e₁ X₀) n
  eS₁ = eSk (suc zero) T₁

  face₀ : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (θ : Thᵉ (suc zero) (suc n))
        → Σ X₀ (λ _ → ⊤) ≃ Face.Qf zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ tt
  face₀ X₀ n h θ = Face.face zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ n h θ tt

  -- The face step at dimension 0 does not depend on the face.
  faceIndep : (X₀ : Set) (n n' : ℕᵉ) (h : suc zero ≤ᵉ n) (h' : suc zero ≤ᵉ n') (θ : Thᵉ (suc zero) (suc n))
              (θ' : Thᵉ (suc zero) (suc n')) (x : X₀)
            → fst (face₀ X₀ n h θ) (x , tt) ≡ fst (face₀ X₀ n' h' θ') (x , tt)
  faceIndep X₀ n n' h h' θ θ' x = refl

  -- The new level's family at dimension 0 (constant: Sk 0 is the unit).
  Q₀ : (X₀ : Set) → Set
  Q₀ X₀ = Face.Qf zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ tt

  -- The comparison of a vertex labelling, looked up at a face.
  ixE : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (c : Th 1 ⌈ suc n ⌉ → X₀) (θ : Thᵉ (suc zero) (suc n))
      → ix {suc zero} {suc n} {λ _ → Q₀ X₀} (snd (fst (eS₁ X₀ n h) c)) θ ≡ fst (face₀ X₀ n h θ) (c ⌜ θ ⌝ , tt)
  ixE X₀ n h c θ =
    Face.coneE-ix zero (e< zero T₀) (eSk zero T₀) (StepP.pL P₀) (StepP.pX P₀) (StepP.pC P₀) S₀ X₀ n h tt
                  (λ θ → c θ , tt) θ

  -- (C) at dimension 1: DependentSide.Tower's restriction commutes with the
  -- comparison.
  compat : (X₀ : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (θ : Thᵉ (suc (suc zero)) (suc n)) (c : Th 1 ⌈ suc n ⌉ → X₀)
         → res (suc zero) (fst e₁ X₀) θ (fst (eS₁ X₀ n h) c) ≡ fst (eS₁ X₀ (suc zero) ≤r) (λ σ → c (⌜ θ ⌝ ⊙ σ))
  compat X₀ n h θ c =
    ap (λ z → tt , z)
       (ΠTh-ext (suc zero) (suc (suc zero)) {λ _ → Q₀ X₀} _ _ (λ τ →
            ≡ᶠ→≡ (ix-tab {suc zero} {suc (suc zero)} {λ _ → Q₀ X₀}
                         (λ τ → ix {suc zero} {suc n} {λ _ → Q₀ X₀} (snd (fst (eS₁ X₀ n h) c)) (θ ⊙ᵉ τ)) τ)
          ∙ ixE X₀ n h c (θ ⊙ᵉ τ)
          ∙ ap (λ v → fst (face₀ X₀ n h (θ ⊙ᵉ τ)) (c v , tt)) (⌜⊙⌝ θ τ)
          ∙ faceIndep X₀ n (suc zero) h ≤r (θ ⊙ᵉ τ) τ (c (⌜ θ ⌝ ⊙ ⌜ τ ⌝))
          ∙ sym (ixE X₀ (suc zero) ≤r (λ σ → c (⌜ θ ⌝ ⊙ σ)) τ)))

  centre₁ : (L' : Data₁) (n : ℕᵉ) (h : suc (suc zero) ≤ᵉ n) (θ : Thᵉ (suc (suc zero)) (suc n)) (c : Th 1 ⌈ suc n ⌉ → fst L')
          → Σ ((σ : Th 1 2) → inv (eS₁ (fst L') (suc zero) ≤r)
                                  (res (suc zero) (fst e₁ (fst L')) θ (fst (eS₁ (fst L') n (≤p h)) c)) σ
                              ≡ c (⌜ θ ⌝ ⊙ σ))
              (λ _ → ⊤)
  centre₁ L' n h θ c =
      happly (ap (inv (eS₁ (fst L') (suc zero) ≤r)) (compat (fst L') n (≤p h) θ c)
              ∙ inv-η (eS₁ (fst L') (suc zero) ≤r) (λ σ → c (⌜ θ ⌝ ⊙ σ)))
    , tt

S₁ : StepSᵀ (suc zero) (T₁ ,ᵉ P₁)
S₁ = record
  { CS'    = λ L' n h → Σ (Th 1 ⌈ suc n ⌉ → fst L') (λ v →
                        (θ : Th 2 ⌈ suc n ⌉) → Σ (fst (snd L')) (λ t → (σ : Th 1 2) → snd (snd L') t σ ≡ v (θ ⊙ σ)))
  ; D      = λ L' n h θ c t → (σ : Th 1 2) → snd (snd L') t σ ≡ c (θ ⊙ σ)
  ; split  = λ L' n h → ≃-refl
  ; nL     = λ _ → suc zero
  ; TL     = λ X₀ → (Th 1 2 → X₀) , (λ _ → tt₁)
  ; lay    = λ X₀ → ≃-sym Σ⊤
  ; K      = λ L' n h θ c → (λ b → (σ : Th 1 2) → b σ ≡ c (θ ⊙ σ)) , (λ _ _ → tt₁)
  ; ffl    = λ L' n h θ c → pathsContr (λ σ → c (θ ⊙ σ)) , (λ _ _ → tt)
  ; dE     = λ L' n h θ c t → ≃-sym Σ⊤
  ; centre = centre₁ }

T₂ : Tower (suc (suc zero))
T₂ = (T₁ ,ᵉ P₁) ,ᵉ S₁

------------------------------------------------------------------------
-- Degree 2: triangles with their boundary cones.

Data₂ : Set₁
Data₂ = Σ Data₁ (λ L → Σ Set (λ X₂ → X₂ → StepS.CS' S₁ L (suc (suc zero)) ≤r))
