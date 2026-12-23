{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restricting a labelling of vertices to an edge of a triangle in one step
-- or in two gives the same comparison: the square of paths commutes.
--
-- At a vertex labelling v of [n], a face θ of dimension 2 and an edge τ of
-- [2], the two ways from res (θ ⊙ τ) of v's comparison to the comparison
-- of v restricted along θ ⊙ τ agree:
--
--   sq τ   compatG (θ ⊙ τ) ∙ ap eS₁ (κ τ)
--            ≡ (res-⊙ ∙ ap (res τ) (compatG θ)) ∙ compatG τ
--
-- Paths in Sk 1 at [1] are compared at their two vertices (path2).  At a
-- vertex σ every lookup is a chain of compatG's shape (lk); the opaque
-- lookups ixE cancel (coh'), leaving
--   H1-gen  the outer paths, by outer J on ⊙ᵉ-assoc and outer K;
--   H2-gen  naturality of ixE along κ (J);
--   H3-gen  an equation of images of paths in the set Th 1 N (Th-isSet).
-- τ and σ stay variables: the lookups ix-tab are carried as outer paths.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ap-∙)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_ ; ⊙-assoc ; Th-isSet)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Assembly.Joint.Step03 using (Q₀ ; face₀ ; ixE ; compatG ; e₁ ; eS₁)
open import Cayley.Comparison.Assembly.Joint.Step06 using (ix-ext ; ap-≡ᶠ ; apᵉᶠ)

------------------------------------------------------------------------
-- Generic path algebra.

ap₂∙ : {A : Set} {x y z : A} {p p' : x ≡ y} {q q' : y ≡ z} → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
ap₂∙ refl refl = refl

-- Paths in Σ ⊤ (A × (B × ⊤)) by their two components.
private
  pair2 : {A B : Set} {a a' : A} {b b' : B} → a ≡ a' → b ≡ b'
        → _≡_ {A = Σ ⊤ (λ _ → A × (B × ⊤))} (tt , a , b , tt) (tt , a' , b' , tt)
  pair2 refl refl = refl

  pair2-η : {A B : Set} {x y : Σ ⊤ (λ _ → A × (B × ⊤))} (p : x ≡ y)
          → p ≡ pair2 (ap (λ z → fst (snd z)) p) (ap (λ z → fst (snd (snd z))) p)
  pair2-η refl = refl

  pair2-ap : {A B : Set} {a a' : A} {b b' : B} {p p' : a ≡ a'} {q q' : b ≡ b'} → p ≡ p' → q ≡ q'
           → pair2 p q ≡ pair2 p' q'
  pair2-ap refl refl = refl

path2 : {A B : Set} {x y : Σ ⊤ (λ _ → A × (B × ⊤))} (p q : x ≡ y)
      → ap (λ z → fst (snd z)) p ≡ ap (λ z → fst (snd z)) q
      → ap (λ z → fst (snd (snd z))) p ≡ ap (λ z → fst (snd (snd z))) q
      → p ≡ q
path2 p q e₁ e₂ = pair2-η p ∙ pair2-ap e₁ e₂ ∙ sym (pair2-η q)

private
  rinv : {B : Set} {u w : B} (q : u ≡ w) → q ∙ (refl ∙ sym q) ≡ refl
  rinv refl = refl

-- Naturality of a homotopy.
natH : {A B : Set} (f g : A → B) (H : (a : A) → f a ≡ g a) {x y : A} (p : x ≡ y)
     → ap f p ≡ H x ∙ (ap g p ∙ sym (H y))
natH f g H {x} refl = sym (rinv (H x))

-- H1: the outer lookups and the opaque ones, along an outer path.
H1-gen : {A : SSet} {B Q : Set} (I : A → Q) (g : A → B) (F : B → Q) (i : (a : A) → I a ≡ F (g a))
         {a₁ a₂ : A} (e : a₁ ≡ᵉ a₂) {x₀ x₁ x₂ : Q} (r : x₀ ≡ᶠ x₁) (h : x₁ ≡ᶠ x₂) (t : x₂ ≡ᶠ I a₂) (t₁ : x₀ ≡ᶠ I a₁)
       → ≡ᶠ→≡ r ∙ (≡ᶠ→≡ h ∙ (≡ᶠ→≡ t ∙ i a₂)) ≡ ≡ᶠ→≡ t₁ ∙ (i a₁ ∙ ap F (apᵉᶠ g e))
H1-gen I g F i {a} reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ = sym (∙-unitʳ (i a))

-- H2: naturality of the lookups along a path of labellings.
H2-gen : {U Q : Set} (I M : U → Q) (j : (u : U) → I u ≡ M u) {u₁ u₂ : U} (κ : u₁ ≡ u₂)
       → ap I κ ≡ j u₁ ∙ (ap M κ ∙ sym (j u₂))
H2-gen I M j {u} refl = sym (rinv (j u))

-- H3: images of paths in a set.
private
  ap-ev : {A' B' Q : Set} (G : B' → Q) {f g : A' → B'} (p : f ≡ g) (s : A')
        → ap (λ u → G (u s)) p ≡ ap G (happly p s)
  ap-ev G refl s = refl

  set3 : {T Q : Set} (sT : (x y : T) (p q : x ≡ y) → p ≡ q) (F : T → Q) {x₀ x₁ x₂ x₃ y₁ y₂ : T}
         (p₁ : x₀ ≡ x₁) (q₁ : x₁ ≡ x₂) (q₂ : x₂ ≡ x₃) (q₃ : x₀ ≡ y₁) (p₂ : y₁ ≡ y₂) (q₄ : y₂ ≡ x₃)
       → ap F p₁ ∙ (ap F q₁ ∙ ap F q₂) ≡ ap F q₃ ∙ (ap F p₂ ∙ ap F q₄)
  set3 sT F refl refl refl refl refl q₄ = ap (ap F) (sT _ _ refl q₄)

H3-gen : {K M N : ℕ} {Y Q : Set} (G : Y → Q) (v : Th 1 N → Y) (f₃ : Th 1 K → Th 1 N) (w : Th 1 M → Th 1 K)
         {t₀ t₂ : Th 1 N} {t₃ : Th 1 K} {φ₀ φ₁ : Th M N} (s : Th 1 M)
         (p₁ : t₀ ≡ φ₀ ⊙ s) (e : φ₀ ≡ φ₁) (A : (s' : Th 1 M) → φ₁ ⊙ s' ≡ f₃ (w s'))
         (pb : t₀ ≡ t₂) (p₂ : t₂ ≡ f₃ t₃) (p₃ : t₃ ≡ w s)
       → ap (λ t → G (v t)) p₁ ∙ ap (λ u → G (u s)) (ap (λ φ s' → v (φ ⊙ s')) e ∙ funext (λ s' → ap v (A s')))
       ≡ ap (λ t → G (v t)) pb ∙ (ap (λ t → G (v t)) p₂ ∙ ap (λ t → G (v (f₃ t))) p₃)
H3-gen {K} {M} {N} G v f₃ w s p₁ refl A pb p₂ p₃ =
    ap (λ z → ap (λ t → G (v t)) p₁ ∙ z)
       (ap-ev G (funext (λ s' → ap v (A s'))) s
      ∙ ap (λ H → ap G (H s)) (happly-funext (λ s' → ap v (A s')))
      ∙ sym (ap-∘ v G (A s))
      ∙ sym (∙-unitʳ (ap (λ t → G (v t)) (A s))))
  ∙ set3 (Th-isSet {1} {N}) (λ t → G (v t)) p₁ (A s) refl pb p₂ (ap f₃ p₃)
  ∙ ap (λ z → ap (λ t → G (v t)) pb ∙ (ap (λ t → G (v t)) p₂ ∙ z)) (sym (ap-∘ f₃ (λ t → G (v t)) p₃))

-- The cancellation of the opaque lookups at one vertex.
coh' : {Q : Set} {I₁ I₁' y₁ y₁' J₁ J₂ Ir Ih I₂ y₂ y₂' Mh M y₃ : Q}
       {T₁ : I₁ ≡ I₁'} {i₁ : I₁' ≡ y₁} {a₁ : y₁ ≡ y₁'} {j₁ : J₁ ≡ y₁'} {K : J₁ ≡ J₂}
       {r : I₁ ≡ Ir} {H₁ : Ir ≡ Ih} {T_P : Ih ≡ I₂} {i₂ : I₂ ≡ y₂} {a₂ : y₂ ≡ y₂'} {m₂ : M ≡ y₂'} {H₂ : Mh ≡ M}
       {a₃ : y₂' ≡ y₃} {j₂ : J₂ ≡ y₃} {b : y₁ ≡ y₂} {k : y₁' ≡ y₃}
     → r ∙ (H₁ ∙ (T_P ∙ i₂)) ≡ T₁ ∙ (i₁ ∙ b)
     → K ≡ j₁ ∙ (k ∙ sym j₂)
     → a₁ ∙ k ≡ b ∙ (a₂ ∙ a₃)
     → (T₁ ∙ (i₁ ∙ (a₁ ∙ (refl ∙ sym j₁)))) ∙ K
     ≡ (r ∙ (H₁ ∙ ((T_P ∙ (i₂ ∙ (a₂ ∙ (refl ∙ sym m₂)))) ∙ sym H₂))) ∙ (H₂ ∙ (m₂ ∙ (a₃ ∙ (refl ∙ sym j₂))))
coh' {T₁ = refl} {i₁ = refl} {j₁ = refl} {r = refl} {H₁ = refl} {T_P = refl} {i₂ = refl} {a₂ = refl} {m₂ = refl}
     {H₂ = refl} {a₃ = refl} {j₂ = refl} {k = refl} refl refl h3 = ap (λ z → z ∙ refl) h3

------------------------------------------------------------------------
-- A lookup of compatG at a vertex.

lk : (X : Set) (n : ℕᵉ) (h : suc zero ≤ᵉ n) (m : ℕᵉ) (h' : suc zero ≤ᵉ m) (θ : Thᵉ (suc m) (suc n))
     (c : Th 1 ⌈ suc n ⌉ → X) (σ : Thᵉ (suc zero) (suc m))
   → ap (λ z → ix {suc zero} {suc m} {λ _ → Q₀ X} (snd z) σ) (compatG X n h m h' θ c)
   ≡ ≡ᶠ→≡ (ix-tab {suc zero} {suc m} {λ _ → Q₀ X}
                  (λ τ → ix {suc zero} {suc n} {λ _ → Q₀ X} (snd (fst (eS₁ X n h) c)) (θ ⊙ᵉ τ)) σ)
     ∙ ixE X n h c (θ ⊙ᵉ σ)
     ∙ ap (λ u → fst (face₀ X n h (θ ⊙ᵉ σ)) (c u , tt)) (⌜⊙⌝ θ σ)
     ∙ refl
     ∙ sym (ixE X m h' (λ σ' → c (⌜ θ ⌝ ⊙ σ')) σ)
lk X n h m h' θ c σ =
    sym (ap-∘ (λ z → tt , z) (λ z → ix {suc zero} {suc m} {λ _ → Q₀ X} (snd z) σ) _)
  ∙ ix-ext (suc zero) (suc m) {λ _ → Q₀ X} _ _
           (λ τ → ≡ᶠ→≡ (ix-tab {suc zero} {suc m} {λ _ → Q₀ X}
                               (λ τ → ix {suc zero} {suc n} {λ _ → Q₀ X} (snd (fst (eS₁ X n h) c)) (θ ⊙ᵉ τ)) τ)
                  ∙ ixE X n h c (θ ⊙ᵉ τ)
                  ∙ ap (λ u → fst (face₀ X n h (θ ⊙ᵉ τ)) (c u , tt)) (⌜⊙⌝ θ τ)
                  ∙ refl
                  ∙ sym (ixE X m h' (λ σ' → c (⌜ θ ⌝ ⊙ σ')) τ))
           σ

------------------------------------------------------------------------
-- The square.

module Sq (X : Set) (n : ℕᵉ) (hn : suc zero ≤ᵉ n) (θ : Thᵉ (suc (suc (suc zero))) (suc n))
          (v : Th 1 ⌈ suc n ⌉ → X) where

  G : X → Q₀ X
  G x = x , refl

  κ : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
    → (λ σ → v (⌜ θ ⊙ᵉ τ ⌝ ⊙ σ)) ≡ (λ σ → v (⌜ θ ⌝ ⊙ (⌜ τ ⌝ ⊙ σ)))
  κ τ = ap (λ φ σ → v (φ ⊙ σ)) (⌜⊙⌝ θ τ) ∙ funext (λ σ → ap v (⊙-assoc ⌜ θ ⌝ ⌜ τ ⌝ σ))

  compσ : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) (σ : Thᵉ (suc zero) (suc (suc zero)))
        → ap (λ z → ix {suc zero} {suc (suc zero)} {λ _ → Q₀ X} (snd z) σ)
             (compatG X n hn (suc zero) ≤r (θ ⊙ᵉ τ) v ∙ ap (fst (eS₁ X (suc zero) ≤r)) (κ τ))
        ≡ ap (λ z → ix {suc zero} {suc (suc zero)} {λ _ → Q₀ X} (snd z) σ)
             ((≡ᶠ→≡ (res-⊙ (suc zero) (fst e₁ X) τ θ (fst (eS₁ X n hn) v))
               ∙ ap (res (suc zero) (fst e₁ X) τ) (compatG X n hn (suc (suc zero)) (≤p ≤r) θ v))
              ∙ compatG X (suc (suc zero)) (≤p ≤r) (suc zero) ≤r τ (λ σ' → v (⌜ θ ⌝ ⊙ σ')))
  compσ τ σ =
      ap-∙ f (compatG X n hn (suc zero) ≤r (θ ⊙ᵉ τ) v) (ap (fst (eS₁ X (suc zero) ≤r)) (κ τ))
    ∙ ap₂∙ (lk X n hn (suc zero) ≤r (θ ⊙ᵉ τ) v σ) (sym (ap-∘ (fst (eS₁ X (suc zero) ≤r)) f (κ τ)))
    ∙ coh' h1 h2 h3
    ∙ sym ( ap-∙ f (≡ᶠ→≡ (res-⊙ (suc zero) (fst e₁ X) τ θ ℓn) ∙ ap (res (suc zero) (fst e₁ X) τ) P₁v)
                   (compatG X (suc (suc zero)) (≤p ≤r) (suc zero) ≤r τ (λ σ' → v (⌜ θ ⌝ ⊙ σ')))
          ∙ ap₂∙ (ap-∙ f (≡ᶠ→≡ (res-⊙ (suc zero) (fst e₁ X) τ θ ℓn)) (ap (res (suc zero) (fst e₁ X) τ) P₁v)
                  ∙ ap₂∙ (ap-≡ᶠ f (res-⊙ (suc zero) (fst e₁ X) τ θ ℓn))
                         (sym (ap-∘ (res (suc zero) (fst e₁ X) τ) f P₁v)
                          ∙ natH (λ ℓ → f (res (suc zero) (fst e₁ X) τ ℓ))
                                 (λ ℓ → ix {suc zero} {suc (suc (suc zero))} {λ _ → Q₀ X} (snd ℓ) (τ ⊙ᵉ σ))
                                 Hτ P₁v
                          ∙ ap (λ z → Hτ (res (suc zero) (fst e₁ X) θ ℓn) ∙ (z ∙ sym (Hτ ℓ2)))
                               (lk X n hn (suc (suc zero)) (≤p ≤r) θ v (τ ⊙ᵉ σ))))
                 (lk X (suc (suc zero)) (≤p ≤r) (suc zero) ≤r τ (λ σ' → v (⌜ θ ⌝ ⊙ σ')) σ))
    where
      f : Sk (suc zero) (fst e₁ X) (suc zero) → Q₀ X
      f z = ix {suc zero} {suc (suc zero)} {λ _ → Q₀ X} (snd z) σ

      ℓn : Sk (suc zero) (fst e₁ X) n
      ℓn = fst (eS₁ X n hn) v

      ℓ2 : Sk (suc zero) (fst e₁ X) (suc (suc zero))
      ℓ2 = fst (eS₁ X (suc (suc zero)) (≤p ≤r)) (λ σ' → v (⌜ θ ⌝ ⊙ σ'))

      P₁v : res (suc zero) (fst e₁ X) θ ℓn ≡ ℓ2
      P₁v = compatG X n hn (suc (suc zero)) (≤p ≤r) θ v

      Hτ : (ℓ : Sk (suc zero) (fst e₁ X) (suc (suc zero)))
         → f (res (suc zero) (fst e₁ X) τ ℓ) ≡ ix {suc zero} {suc (suc (suc zero))} {λ _ → Q₀ X} (snd ℓ) (τ ⊙ᵉ σ)
      Hτ ℓ = ≡ᶠ→≡ (ix-tab {suc zero} {suc (suc zero)} {λ _ → Q₀ X}
                          (λ τ' → ix {suc zero} {suc (suc (suc zero))} {λ _ → Q₀ X} (snd ℓ) (τ ⊙ᵉ τ')) σ)

      h1 : _
      h1 = H1-gen (λ ψ → ix {suc zero} {suc n} {λ _ → Q₀ X} (snd ℓn) ψ) ⌜_⌝ (λ t → G (v t)) (λ ψ → ixE X n hn v ψ)
                  (⊙ᵉ-assoc θ τ σ) (apᶠ f (res-⊙ (suc zero) (fst e₁ X) τ θ ℓn))
                  (ix-tab {suc zero} {suc (suc zero)} {λ _ → Q₀ X}
                          (λ τ' → ix {suc zero} {suc (suc (suc zero))} {λ _ → Q₀ X} (snd (res (suc zero) (fst e₁ X) θ ℓn)) (τ ⊙ᵉ τ')) σ)
                  (ix-tab {suc zero} {suc (suc (suc zero))} {λ _ → Q₀ X}
                          (λ τ' → ix {suc zero} {suc n} {λ _ → Q₀ X} (snd ℓn) (θ ⊙ᵉ τ')) (τ ⊙ᵉ σ))
                  (ix-tab {suc zero} {suc (suc zero)} {λ _ → Q₀ X}
                          (λ τ' → ix {suc zero} {suc n} {λ _ → Q₀ X} (snd ℓn) ((θ ⊙ᵉ τ) ⊙ᵉ τ')) σ)

      h2 : _
      h2 = H2-gen (λ u → f (fst (eS₁ X (suc zero) ≤r) u)) (λ u → G (u ⌜ σ ⌝)) (λ u → ixE X (suc zero) ≤r u σ) (κ τ)

      h3 : _
      h3 = H3-gen G v (λ t → ⌜ θ ⌝ ⊙ t) (λ s → ⌜ τ ⌝ ⊙ s) ⌜ σ ⌝ (⌜⊙⌝ (θ ⊙ᵉ τ) σ) (⌜⊙⌝ θ τ)
                  (λ s → ⊙-assoc ⌜ θ ⌝ ⌜ τ ⌝ s) (apᵉᶠ ⌜_⌝ (⊙ᵉ-assoc θ τ σ)) (⌜⊙⌝ θ (τ ⊙ᵉ σ)) (⌜⊙⌝ τ σ)

  sq : (τ : Thᵉ (suc (suc zero)) (suc (suc (suc zero))))
     → compatG X n hn (suc zero) ≤r (θ ⊙ᵉ τ) v ∙ ap (fst (eS₁ X (suc zero) ≤r)) (κ τ)
     ≡ (≡ᶠ→≡ (res-⊙ (suc zero) (fst e₁ X) τ θ (fst (eS₁ X n hn) v))
        ∙ ap (res (suc zero) (fst e₁ X) τ) (compatG X n hn (suc (suc zero)) (≤p ≤r) θ v))
       ∙ compatG X (suc (suc zero)) (≤p ≤r) (suc zero) ≤r τ (λ σ' → v (⌜ θ ⌝ ⊙ σ'))
  sq τ = path2 _ _ (compσ τ (keep (skip done))) (compσ τ (skip (keep done)))
