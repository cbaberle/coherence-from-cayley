{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Truncated semi-simplicial data with a square for every composable triple,
-- and their decomposition by top degree.
--
-- For a triple h : x → a, f : a → b, g : b → d, the square relates the
-- two composite witnesses of F((g ∘ f) ∘ h) = F g ∘ F f ∘ F h, along the
-- associativity of composition of thinnings (assocH):
--
--   φ (g∘f) h ∙ φ g f       ≡  ap F (assoc) ∙ (φ g (f∘h) ∙ ap (F g) (φ f h))
--
-- This is the hexagon of homomorphism level 1 with a strict target,
-- evaluated at a point (Degree3.CayleySide derives it from the hom
-- operator).
--
--   tower1 : Σ (L : Data1 N). Σ (X : Set). (X → Cone1Of L)  ≃  Data1 (suc N)
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.TruncatedData1 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData

------------------------------------------------------------------------
-- Associativity of composition of homs.

assocH : {N : ℕ} {a b c d : Ob N} (g : Hm N c d) (f : Hm N b c) (h : Hm N a b)
       → cmpH {N} {a} {b} {d} (cmpH {N} {b} {c} {d} g f) h ≡ cmpH {N} {a} {c} {d} g (cmpH {N} {a} {b} {c} f h)
assocH (s₁ , p₁) (s₂ , p₂) (s₃ , p₃) = ×-path (sym (⊙-assoc s₃ s₂ s₁)) (<-isProp _ _)

------------------------------------------------------------------------
-- Squares.

Sq : (N : ℕ) {Xs : Fam N} (F : ThForm N Xs) → Fn N F → Set
Sq N {Xs} F φ =
  (a b d x : Ob N) (g : Hm N b d) (f : Hm N a b) (h : Hm N x a) (y : lookup Xs x)
  → φ x a d (cmpH {N} {a} {b} {d} g f) h y ∙ φ a b d g f (F x a h y)
  ≡ ap (λ k → F x d k y) (assocH {N} {x} {a} {b} {d} g f h)
    ∙ (φ x b d g (cmpH {N} {x} {a} {b} f h) y ∙ ap (F b d g) (φ x a b f h y))

Data1 : ℕ → Set₁
Data1 N = Σ (Fam N) (λ Xs → Σ (ThForm N Xs) (λ F → Σ (Fn N F) (Sq N F)))

------------------------------------------------------------------------
-- Cones with squares.

module _ {N : ℕ} (Xs : Fam N) (G : ThForm N Xs) (Ψ : Fn N G) where

  ConeSq : (c : ConeMaps Xs G) → ConeLaw Xs G c → Set
  ConeSq c Λ =
    (a b d : Ob N) (g : Hm N b d) (f : Hm N a b) (h : Up N a)
    → Λ a d (cmpH {N} {a} {b} {d} g f) h ∙ Ψ a b d g f (c a h)
    ≡ ap (c d) (assocH {suc N} {fzero} {fsuc a} {fsuc b} {fsuc d} g f h)
      ∙ (Λ b d g (cmpH {suc N} {fzero} {fsuc a} {fsuc b} f h) ∙ ap (G b d g) (Λ a b f h))

  Cone1 : Set
  Cone1 = Σ (ConeMaps Xs G) (λ c → Σ (ConeLaw Xs G c) (ConeSq c))

Cone1Of : {N : ℕ} → Data1 N → Set
Cone1Of (Xs , G , Ψ , Θ) = Cone1 Xs G Ψ

------------------------------------------------------------------------
-- The top-degree decomposition.

module _ {N : ℕ} {Xt : Set} {Xl : Fam N} where

  private
    Xs : Fam (suc N)
    Xs = Xt , Xl

  module _ (C : CMaps {N} {Xt} {Xl}) (G : ThForm N Xl) (Λ : CLaw C G) (Ψ : Fn N G) where

    CSq : Set
    CSq = (a b d : Ob N) (g : Hm N b d) (f : Hm N a b) (h : Up N a) (y : Xt)
        → Λ a d (cmpH {N} {a} {b} {d} g f) h y ∙ Ψ a b d g f (C a h y)
        ≡ ap (λ k → C d k y) (assocH {suc N} {fzero} {fsuc a} {fsuc b} {fsuc d} g f h)
          ∙ (Λ b d g (cmpH {suc N} {fzero} {fsuc a} {fsuc b} f h) y ∙ ap (G b d g) (Λ a b f h y))

    private
      F : ThForm (suc N) Xs
      F = assembleF (C , G)

      φ : Fn (suc N) F
      φ = assembleΦ C G (Λ , Ψ)

    assembleΘ : CSq × Sq N G Ψ → Sq (suc N) F φ
    assembleΘ Θs fzero    b        d        fzero    g f h y = ⊥-elim (Hm-top (suc N) h)
    assembleΘ Θs fzero    b        d        (fsuc x) g f h y = ⊥-elim (Hm-up N x h)
    assembleΘ Θs (fsuc a) fzero    d        x        g f h y = ⊥-elim (Hm-up N a f)
    assembleΘ Θs (fsuc a) (fsuc b) fzero    x        g f h y = ⊥-elim (Hm-up N b g)
    assembleΘ (Θc , Θ) (fsuc a) (fsuc b) (fsuc d) fzero    g f h y = Θc a b d g f h y
    assembleΘ (Θc , Θ) (fsuc a) (fsuc b) (fsuc d) (fsuc x) g f h y = Θ a b d x g f h y

    restrictΘ : Sq (suc N) F φ → CSq × Sq N G Ψ
    restrictΘ Θ' = (λ a b d g f h y → Θ' (fsuc a) (fsuc b) (fsuc d) fzero g f h y)
                 , (λ a b d x g f h y → Θ' (fsuc a) (fsuc b) (fsuc d) (fsuc x) g f h y)

    assembleΘ-equiv : (CSq × Sq N G Ψ) ≃ Sq (suc N) F φ
    assembleΘ-equiv =
      assembleΘ , qinv→isEquiv restrictΘ (λ _ → refl)
        (λ Θ' → funext (λ a → funext (λ b → funext (λ d → funext (λ x → funext (λ g → funext (λ f →
                  funext (λ h → funext (lem Θ' a b d x g f h)))))))))
      where
        lem : (Θ' : Sq (suc N) F φ) (a b d x : Ob (suc N)) (g : Hm (suc N) b d) (f : Hm (suc N) a b)
              (h : Hm (suc N) x a) (y : lookup Xs x)
            → assembleΘ (restrictΘ Θ') a b d x g f h y ≡ Θ' a b d x g f h y
        lem Θ' fzero    b        d        fzero    g f h y = ⊥-elim (Hm-top (suc N) h)
        lem Θ' fzero    b        d        (fsuc x) g f h y = ⊥-elim (Hm-up N x h)
        lem Θ' (fsuc a) fzero    d        x        g f h y = ⊥-elim (Hm-up N a f)
        lem Θ' (fsuc a) (fsuc b) fzero    x        g f h y = ⊥-elim (Hm-up N b g)
        lem Θ' (fsuc a) (fsuc b) (fsuc d) fzero    g f h y = refl
        lem Θ' (fsuc a) (fsuc b) (fsuc d) (fsuc x) g f h y = refl

  split1-equiv : Σ (CMaps {N} {Xt} {Xl} × ThForm N Xl) (λ CG →
                   Σ (CLaw (fst CG) (snd CG) × Fn N (snd CG)) (λ ΛΨ →
                     CSq (fst CG) (snd CG) (fst ΛΨ) (snd ΛΨ) × Sq N (snd CG) (snd ΛΨ)))
               ≃ Σ (ThForm (suc N) Xs) (λ F → Σ (Fn (suc N) F) (Sq (suc N) F))
  split1-equiv =
      Σ-fib (λ CG →
          Σ-fib (λ ΛΨ → assembleΘ-equiv (fst CG) (snd CG) (fst ΛΨ) (snd ΛΨ))
        ● Σ-base (assembleΦ-equiv (fst CG) (snd CG)) (Sq (suc N) (assembleF CG)))
    ● Σ-base assembleF-equiv (λ F → Σ (Fn (suc N) F) (Sq (suc N) F))

tower1 : (N : ℕ) → Σ (Data1 N) (λ L → Σ Set (λ X → X → Cone1Of L)) ≃ Data1 (suc N)
tower1 N =
    reorder
  ● Σ-fib (λ Xs → split1-equiv {N} {fst Xs} {snd Xs})
  where
    reorder : Σ (Data1 N) (λ L → Σ Set (λ X → X → Cone1Of L))
            ≃ Σ (Fam (suc N)) (λ Xs →
                Σ (CMaps {N} {fst Xs} {snd Xs} × ThForm N (snd Xs)) (λ CG →
                  Σ (CLaw {N} {fst Xs} {snd Xs} (fst CG) (snd CG) × Fn N (snd CG)) (λ ΛΨ →
                    CSq {N} {fst Xs} {snd Xs} (fst CG) (snd CG) (fst ΛΨ) (snd ΛΨ) × Sq N (snd CG) (snd ΛΨ))))
    reorder =
        (λ { ((Xl , G , Ψ , Θ) , Xt , k) →
               (Xt , Xl)
             , ((λ b f x → fst (k x) b f) , G)
             , ((λ b b' g f x → fst (snd (k x)) b b' g f) , Ψ)
             , ((λ a b d g f h y → snd (snd (k y)) a b d g f h) , Θ) })
      , qinv→isEquiv
          (λ { ((Xt , Xl) , (C , G) , (Λ , Ψ) , (Θc , Θ)) →
                 (Xl , G , Ψ , Θ) , Xt
               , (λ y → (λ b f → C b f y) , (λ b b' g f → Λ b b' g f y) , (λ a b d g f h → Θc a b d g f h y)) })
          (λ _ → refl) (λ _ → refl)
