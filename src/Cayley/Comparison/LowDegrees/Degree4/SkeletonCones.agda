{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- A cone over the faces of a simplex of degree ≤ M + 1 is a cone over those
-- of degree ≤ M with, at each face of degree M + 1, a simplex and a path to
-- its boundary.
--
-- For level-1 data L in degrees ≤ M (LowDegrees.TruncatedData1) and n > M,
-- SkCone M n L is the type of cones over the faces of [n] of degree ≤ M: an
-- element of X_b for each face of [n] of degree deg b, a path for each face
-- of a face, and a square for each chain of three.  For n = M + 1 it is the
-- type of cones over the boundary of the (M+1)-simplex
-- (LowDegrees.TruncatedData1.Cone1).
--
-- If L is assembled from lower data L' and a top type Xt with its cone maps
-- C and laws Λ' (LowDegrees.TruncatedData1.tower1), a cone over the faces of
-- degree ≤ M+1 splits into a cone over the faces of degree ≤ M and, for each
-- face ρ of [n] of the top degree, a point t of Xt with paths from the
-- labels of the faces of ρ to the faces of t, and squares:
--
--   SkSplit : SkCone (suc M) n L ≃ Σ (lo : SkCone M n L').
--                                    (ρ : top face) → Top lo ρ
--
-- The components of Top are those of a path between two cones over the
-- boundary of ρ: the restriction of lo to ρ, and the cone of t.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.SkeletonCones where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; <-trans ; fzero ; fsuc)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1

------------------------------------------------------------------------
-- Faces of [n] in the degrees of Ob M.

Fc : (M n : ℕ) → Ob M → Set
Fc M n b = Th (suc (deg M b)) (suc n) × (deg M b < n)

cmpF : {M n : ℕ} {b b' : Ob M} → Hm M b b' → Fc M n b → Fc M n b'
cmpF (s , p) (t , q) = t ⊙ s , <-trans p q

assocF : {M n : ℕ} {a b d : Ob M} (g : Hm M b d) (f : Hm M a b) (h : Fc M n a)
       → cmpF {M} {n} {a} {d} (cmpH {M} {a} {b} {d} g f) h ≡ cmpF {M} {n} {b} {d} g (cmpF {M} {n} {a} {b} f h)
assocF (s₁ , p₁) (s₂ , p₂) (s₃ , p₃) = ×-path (sym (⊙-assoc s₃ s₂ s₁)) (<-isProp _ _)

------------------------------------------------------------------------
-- Cones over the faces of [n] of degree ≤ M.

module _ {M : ℕ} (n : ℕ) (Xs : Fam M) (G : ThForm M Xs) where

  SkMaps : Set
  SkMaps = (b : Ob M) → Fc M n b → lookup Xs b

  SkLawAt : SkMaps → (b b' : Ob M) → Hm M b b' → Fc M n b → Set
  SkLawAt c b b' g f = c b' (cmpF {M} {n} {b} {b'} g f) ≡ G b b' g (c b f)

  SkLaw : SkMaps → Set
  SkLaw c = (b b' : Ob M) (g : Hm M b b') (f : Fc M n b) → SkLawAt c b b' g f

  module _ (Ψ : Fn M G) where

    SkSqAt : (c : SkMaps) → SkLaw c → (a b d : Ob M) → Hm M b d → Hm M a b → Fc M n a → Set
    SkSqAt c Λ a b d g f h =
        Λ a d (cmpH {M} {a} {b} {d} g f) h ∙ Ψ a b d g f (c a h)
      ≡ ap (c d) (assocF {M} {n} {a} {b} {d} g f h)
        ∙ (Λ b d g (cmpF {M} {n} {a} {b} f h) ∙ ap (G b d g) (Λ a b f h))

    SkSq : (c : SkMaps) → SkLaw c → Set
    SkSq c Λ = (a b d : Ob M) (g : Hm M b d) (f : Hm M a b) (h : Fc M n a) → SkSqAt c Λ a b d g f h

    SkCone : Set
    SkCone = Σ SkMaps (λ c → Σ (SkLaw c) (SkSq c))

SkConeOf : {M : ℕ} (n : ℕ) → Data1 M → Set
SkConeOf n (Xs , G , Ψ , Θ) = SkCone n Xs G Ψ

------------------------------------------------------------------------
-- The decomposition by top degree.

module _ {M : ℕ} (n : ℕ) {Xt : Set} {Xl : Fam M} (C : CMaps {M} {Xt} {Xl}) (G' : ThForm M Xl)
         (Λ' : CLaw {M} {Xt} {Xl} C G') (Ψ' : Fn M G') where

  private
    Xs : Fam (suc M)
    Xs = Xt , Xl
    G : ThForm (suc M) Xs
    G = assembleF (C , G')
    Ψ : Fn (suc M) G
    Ψ = assembleΦ C G' (Λ' , Ψ')

  -- The top faces of [n].
  TopF : Set
  TopF = Fc (suc M) n fzero

  -- The data at a top face ρ, over a lower cone.
  TopMapsAt : SkMaps n Xl G' → TopF → Xt → (b : Ob M) → Hm (suc M) fzero (fsuc b) → Set
  TopMapsAt cl ρ t b g = cl b (cmpF {suc M} {n} {fzero} {fsuc b} g ρ) ≡ C b g t

  TopMaps : SkMaps n Xl G' → TopF → Xt → Set
  TopMaps cl ρ t = (b : Ob M) (g : Hm (suc M) fzero (fsuc b)) → TopMapsAt cl ρ t b g

  TopSqAt : (cl : SkMaps n Xl G') → SkLaw n Xl G' cl → (ρ : TopF) (t : Xt) → TopMaps cl ρ t
          → (b d : Ob M) → Hm M b d → Hm (suc M) fzero (fsuc b) → Set
  TopSqAt cl Λl ρ t ω b d g f =
      ω d (cmpH {suc M} {fzero} {fsuc b} {fsuc d} g f) ∙ Λ' b d g f t
    ≡ ap (cl d) (assocF {suc M} {n} {fzero} {fsuc b} {fsuc d} g f ρ)
      ∙ (Λl b d g (cmpF {suc M} {n} {fzero} {fsuc b} f ρ) ∙ ap (G' b d g) (ω b f))

  TopSq : (cl : SkMaps n Xl G') → SkLaw n Xl G' cl → (ρ : TopF) (t : Xt) → TopMaps cl ρ t → Set
  TopSq cl Λl ρ t ω =
    (b d : Ob M) (g : Hm M b d) (f : Hm (suc M) fzero (fsuc b)) → TopSqAt cl Λl ρ t ω b d g f

  Top : (lo : SkCone n Xl G' Ψ') → TopF → Set
  Top (cl , Λl , Θl) ρ = Σ Xt (λ t → Σ (TopMaps cl ρ t) (TopSq cl Λl ρ t))

  -- Maps.
  asmM : (TopF → Xt) → SkMaps n Xl G' → SkMaps n Xs G
  asmM ct cl fzero    = ct
  asmM ct cl (fsuc b) = cl b

  private
    mapsE : ((TopF → Xt) × SkMaps n Xl G') ≃ SkMaps n Xs G
    mapsE = (λ { (ct , cl) → asmM ct cl })
          , qinv→isEquiv (λ c → c fzero , (λ b → c (fsuc b))) (λ _ → refl)
                         (λ c → funext (λ b → funext (lem c b)))
      where
        lem : (c : SkMaps n Xs G) (b : Ob (suc M)) (h : Fc (suc M) n b)
            → asmM (c fzero) (λ b → c (fsuc b)) b h ≡ c b h
        lem c fzero    h = refl
        lem c (fsuc b) h = refl

  -- Laws.
  module _ (ct : TopF → Xt) (cl : SkMaps n Xl G') where

    asmL : ((ρ : TopF) → TopMaps cl ρ (ct ρ)) → SkLaw n Xl G' cl → SkLaw n Xs G (asmM ct cl)
    asmL ω Λl fzero    fzero     g f = ⊥-elim (Hm-top (suc M) g)
    asmL ω Λl fzero    (fsuc b') g f = ω f b' g
    asmL ω Λl (fsuc b) fzero     g f = ⊥-elim (Hm-up M b g)
    asmL ω Λl (fsuc b) (fsuc b') g f = Λl b b' g f

    private
      lawsE : (((ρ : TopF) → TopMaps cl ρ (ct ρ)) × SkLaw n Xl G' cl) ≃ SkLaw n Xs G (asmM ct cl)
      lawsE = (λ { (ω , Λl) → asmL ω Λl })
            , qinv→isEquiv (λ Λ → (λ ρ b' g → Λ fzero (fsuc b') g ρ) , (λ b b' g f → Λ (fsuc b) (fsuc b') g f))
                (λ _ → refl)
                (λ Λ → funext λ b → funext λ b' → funext λ g → funext λ f → lem Λ b b' g f)
        where
          lem : (Λ : SkLaw n Xs G (asmM ct cl)) (b b' : Ob (suc M)) (g : Hm (suc M) b b') (f : Fc (suc M) n b)
              → asmL (λ ρ b' g → Λ fzero (fsuc b') g ρ) (λ b b' g f → Λ (fsuc b) (fsuc b') g f) b b' g f ≡ Λ b b' g f
          lem Λ fzero    fzero     g f = ⊥-elim (Hm-top (suc M) g)
          lem Λ fzero    (fsuc b') g f = refl
          lem Λ (fsuc b) fzero     g f = ⊥-elim (Hm-up M b g)
          lem Λ (fsuc b) (fsuc b') g f = refl

    -- Squares.
    module _ (ω : (ρ : TopF) → TopMaps cl ρ (ct ρ)) (Λl : SkLaw n Xl G' cl) where

      asmS : ((ρ : TopF) → TopSq cl Λl ρ (ct ρ) (ω ρ)) → SkSq n Xl G' Ψ' cl Λl
           → SkSq n Xs G Ψ (asmM ct cl) (asmL ω Λl)
      asmS μ Θl fzero    fzero    d        g f h = ⊥-elim (Hm-top (suc M) f)
      asmS μ Θl fzero    (fsuc b) fzero    g f h = ⊥-elim (Hm-up M b g)
      asmS μ Θl fzero    (fsuc b) (fsuc d) g f h = μ h b d g f
      asmS μ Θl (fsuc a) fzero    d        g f h = ⊥-elim (Hm-up M a f)
      asmS μ Θl (fsuc a) (fsuc b) fzero    g f h = ⊥-elim (Hm-up M b g)
      asmS μ Θl (fsuc a) (fsuc b) (fsuc d) g f h = Θl a b d g f h

      sqsE : (((ρ : TopF) → TopSq cl Λl ρ (ct ρ) (ω ρ)) × SkSq n Xl G' Ψ' cl Λl)
           ≃ SkSq n Xs G Ψ (asmM ct cl) (asmL ω Λl)
      sqsE = (λ { (μ , Θl) → asmS μ Θl })
           , qinv→isEquiv
               (λ Θ → (λ ρ b d g f → Θ fzero (fsuc b) (fsuc d) g f ρ) , (λ a b d g f h → Θ (fsuc a) (fsuc b) (fsuc d) g f h))
               (λ _ → refl)
               (λ Θ → funext λ a → funext λ b → funext λ d → funext λ g → funext λ f → funext λ h → lem Θ a b d g f h)
        where
          lem : (Θ : SkSq n Xs G Ψ (asmM ct cl) (asmL ω Λl)) (a b d : Ob (suc M))
                (g : Hm (suc M) b d) (f : Hm (suc M) a b) (h : Fc (suc M) n a)
              → asmS (λ ρ b d g f → Θ fzero (fsuc b) (fsuc d) g f ρ) (λ a b d g f h → Θ (fsuc a) (fsuc b) (fsuc d) g f h)
                     a b d g f h
              ≡ Θ a b d g f h
          lem Θ fzero    fzero    d        g f h = ⊥-elim (Hm-top (suc M) f)
          lem Θ fzero    (fsuc b) fzero    g f h = ⊥-elim (Hm-up M b g)
          lem Θ fzero    (fsuc b) (fsuc d) g f h = refl
          lem Θ (fsuc a) fzero    d        g f h = ⊥-elim (Hm-up M a f)
          lem Θ (fsuc a) (fsuc b) fzero    g f h = ⊥-elim (Hm-up M b g)
          lem Θ (fsuc a) (fsuc b) (fsuc d) g f h = refl

    lawsSqsE : Σ (((ρ : TopF) → TopMaps cl ρ (ct ρ)) × SkLaw n Xl G' cl)
                 (λ ωΛ → ((ρ : TopF) → TopSq cl (snd ωΛ) ρ (ct ρ) (fst ωΛ ρ)) × SkSq n Xl G' Ψ' cl (snd ωΛ))
             ≃ Σ (SkLaw n Xs G (asmM ct cl)) (SkSq n Xs G Ψ (asmM ct cl))
    lawsSqsE =
        Σ-fib (λ ωΛ → sqsE (fst ωΛ) (snd ωΛ))
      ● Σ-base lawsE (SkSq n Xs G Ψ (asmM ct cl))

  -- The decomposition.
  SkSplit : SkCone n Xs G Ψ ≃ Σ (SkCone n Xl G' Ψ') (λ lo → (ρ : TopF) → Top lo ρ)
  SkSplit = ≃-sym (reorder ● Σ-fib (λ c → lawsSqsE (fst c) (snd c)) ● Σ-base mapsE (λ c → Σ (SkLaw n Xs G c) (SkSq n Xs G Ψ c)))
    where
      reorder : Σ (SkCone n Xl G' Ψ') (λ lo → (ρ : TopF) → Top lo ρ)
              ≃ Σ ((TopF → Xt) × SkMaps n Xl G') (λ c →
                  Σ (((ρ : TopF) → TopMaps (snd c) ρ (fst c ρ)) × SkLaw n Xl G' (snd c))
                    (λ ωΛ → ((ρ : TopF) → TopSq (snd c) (snd ωΛ) ρ (fst c ρ) (fst ωΛ ρ))
                          × SkSq n Xl G' Ψ' (snd c) (snd ωΛ)))
      reorder =
          (λ { ((cl , Λl , Θl) , tp) →
                 ((λ ρ → fst (tp ρ)) , cl) , ((λ ρ → fst (snd (tp ρ))) , Λl) , ((λ ρ → snd (snd (tp ρ))) , Θl) })
        , qinv→isEquiv
            (λ { ((ct , cl) , (ω , Λl) , (μ , Θl)) → (cl , Λl , Θl) , (λ ρ → ct ρ , ω ρ , μ ρ) })
            (λ _ → refl) (λ _ → refl)
