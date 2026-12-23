{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A map between cones of the dependent side that is polymorphic in the data
-- and agrees with a restriction on every face of lower dimension is that
-- restriction.
--
-- This uses the parametricity axiom.
--
--   EmbAt k ψ   for g : (D : Dep< k) (ℓ : Sk k D n) → Sk k D m and, at
--               every face τ of [m] of dimension d < k, paths
--               P τ : res τ (g ℓ) ≡ res τ (res ψ ℓ), all polymorphic in
--               (D , ℓ), g ℓ ≡ res ψ ℓ;
--   emb k       EmbAt k ψ for every ψ, by outer recursion on k.
--
-- The step (module Step), at Sk (suc k) = Σ (lower part) (labels):
--   B           the lower part of g does not see the top family and its
--               labels (FreeFam.famConst over the k-faces, an inner index,
--               Loops.Step03.lw), so it is its value at the representable
--               family, polymorphic in (D, ℓ): emb k, with P projected;
--   Λ τ         at a top face τ, P τ read at the identity face of [k] is
--               a path of (boundary, label) pairs (πres: the label of
--               res τ (u, v) at id is v's at τ, by outer equalities);
--   L, L-refl   its base path and ap (res τ) B are two polymorphic paths
--               between the same points; their difference is a loop at res τ
--               (res ψ ℓ), polymorphic in (D, ℓ) after famConst, so refl
--               (Loops.Step04.PLSk);
--   main        hence the labels agree over B, componentwise (tabPath).
--
-- The index of a face enters only in the hypothesis P (at the top faces, the
-- label part of P τ).  Without such paths the statement fails (a restriction
-- along another face is polymorphic too).
--
-- PA enters only through Loops.Step01 and Loops.Step04.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤s ; ≡ᶠ→≡)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam ; snd≡)
open import Cayley.Comparison.Coherence.Loops.Step03 using (lw ; toΠ ; fromΠ ; from-to)
open import Cayley.Comparison.Coherence.Loops.Step04 using (PLSk)
open import Cayley.Comparison.Coherence.Relations.Step01 using (tabPath ; tabix)
open import Cayley.Comparison.Model.Letters.Transfer.Step11 using (idᵉ ; ⊙ᵉ-idr)

------------------------------------------------------------------------
-- Generic lemmas.

-- A pair with a coerced second component, moved back.
pairBack : {W : Set} (X : W → Set) {a b : W} (E : a ≡ᶠ b) (v : X a)
         → _≡ᶠ_ {A = Σ W X} (b , coeᶠ (apᶠ X E) v) (a , v)
pairBack X reflᶠ v = reflᶠ

trAp : {A W : Set} (X : W → Set) (f : A → W) {x y : A} (p : x ≡ y) (v : X (f x))
     → tr (λ u → X (f u)) p v ≡ tr X (ap f p) v
trAp X f refl v = refl

symL : {A : Set} {x y : A} (p q : x ≡ y) → sym p ∙ q ≡ refl → q ≡ p
symL refl q e = e

-- Transport of a table is the table of transports.
ixTr : {A : Set} {a b : ℕᵉ} (F : A → Thᵉ a b → Set) (τ : Thᵉ a b) {x y : A} (p : x ≡ y) (v : ΠTh a b (F x))
     → ix {a} {b} {F y} (tr (λ u → ΠTh a b (F u)) p v) τ ≡ tr (λ u → F u τ) p (ix {a} {b} {F x} v τ)
ixTr F τ refl v = refl

------------------------------------------------------------------------
-- The statement.

I : (k n : ℕᵉ) → Set₁
I k n = Σ (Dep< k) (λ D → Sk k D n)

EmbAt : (k : ℕᵉ) {m n : ℕᵉ} → Thᵉ (suc m) (suc n) → SSet₁
EmbAt k {m} {n} ψ =
    (g : (x : I k n) → Sk k (fst x) m)
    (P : {d : ℕᵉ} → suc d ≤ᵉ k → (τ : Thᵉ (suc d) (suc m)) (x : I k n)
       → res k (fst x) τ (g x) ≡ res k (fst x) τ (res k (fst x) ψ (snd x)))
    (x : I k n) → g x ≡ res k (fst x) ψ (snd x)

EmbK : ℕᵉ → SSet₁
EmbK k = {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) → EmbAt k ψ

------------------------------------------------------------------------
-- The step.

module Step (k : ℕᵉ) (ih : EmbK k) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n))
  (g : (x : I (suc k) n) → Sk (suc k) (fst x) m)
  (P : {d : ℕᵉ} → suc d ≤ᵉ suc k → (τ : Thᵉ (suc d) (suc m)) (x : I (suc k) n)
     → res (suc k) (fst x) τ (g x) ≡ res (suc k) (fst x) τ (res (suc k) (fst x) ψ (snd x)))
  where

  -- the k-faces of [n], as an inner set
  Fc : Set
  Fc = Th (suc ⌈ k ⌉) (suc ⌈ n ⌉)

  module A0 (D : Dep< k) (ℓ : Sk k D n) where

    w' : Thᵉ (suc k) (suc n) → Sk k D k
    w' σ = res k D σ ℓ

    w : Fc → Sk k D k
    w = lw (suc k) (suc n) w'

    module FF = FreeFam {W = Sk k D k} {S = Fc} w

    lab : (X : Sk k D k → Set) → FF.Pts X → ΠTh (suc k) (suc n) (λ σ → X (res k D σ ℓ))
    lab X a = fromΠ (suc k) (suc n) X w' a

    xx : (X : Sk k D k → Set) → FF.Pts X → I (suc k) n
    xx X a = (D , X) , (ℓ , lab X a)

    g₀ : (X : Sk k D k → Set) → FF.Pts X → Sk k D m
    g₀ X a = fst (g (xx X a))

  -- the lower part, at the representable family
  G : (y : I k n) → Sk k (fst y) m
  G y = A0.g₀ (fst y) (snd y) (A0.FF.Rep (fst y) (snd y)) (A0.FF.rep (fst y) (snd y))

  P↓ : {d : ℕᵉ} → suc d ≤ᵉ k → (τ : Thᵉ (suc d) (suc m)) (y : I k n)
     → res k (fst y) τ (G y) ≡ res k (fst y) τ (res k (fst y) ψ (snd y))
  P↓ h τ y = ap fst (P (≤s h) τ (A0.xx (fst y) (snd y) (A0.FF.Rep (fst y) (snd y)) (A0.FF.rep (fst y) (snd y))))

  B₀ : (y : I k n) → G y ≡ res k (fst y) ψ (snd y)
  B₀ = ih ψ G P↓

  -- read a cone on [k] at its top face
  module Rd (D : Dep< k) (X : Sk k D k → Set) where

    π : Sk (suc k) (D , X) k → Σ (Sk k D k) X
    π y = res k D (idᵉ (suc k)) (fst y) , ix {suc k} {suc k} {λ θ → X (res k D θ (fst y))} (snd y) (idᵉ (suc k))

    pairIx : {l : ℕᵉ} (u : Sk k D l) (v : ΠTh (suc k) (suc l) (λ θ → X (res k D θ u))) {s t : Thᵉ (suc k) (suc l)} → s ≡ᵉ t
           → _≡ᶠ_ {A = Σ (Sk k D k) X} (res k D s u , ix {suc k} {suc l} {λ θ → X (res k D θ u)} v s)
                                      (res k D t u , ix {suc k} {suc l} {λ θ → X (res k D θ u)} v t)
    pairIx u v reflᵉ = reflᶠ

    -- the label of res τ (u , v) at the top face is v's at τ
    πres : {l : ℕᵉ} (τ : Thᵉ (suc k) (suc l)) (u : Sk k D l) (v : ΠTh (suc k) (suc l) (λ θ → X (res k D θ u)))
         → π (res (suc k) (D , X) τ (u , v)) ≡ᶠ (res k D τ u , ix {suc k} {suc l} {λ θ → X (res k D θ u)} v τ)
    πres {l} τ u v =
      trᶠ (apᶠ (λ z → res k D (idᵉ (suc k)) (res k D τ u) , z)
               (ix-tab {suc k} {suc k} {λ τ' → X (res k D τ' (res k D τ u))}
                       (λ τ' → coeᶠ (apᶠ X (res-⊙ k D τ' τ u)) (ix {suc k} {suc l} {λ θ → X (res k D θ u)} v (τ ⊙ᵉ τ')))
                       (idᵉ (suc k))))
          (trᶠ (pairBack X (res-⊙ k D (idᵉ (suc k)) τ u) (ix {suc k} {suc l} {λ θ → X (res k D θ u)} v (τ ⊙ᵉ idᵉ (suc k))))
               (pairIx u v (⊙ᵉ-idr τ)))

  module A1 (D : Dep< k) (ℓ : Sk k D n) where
    open A0 D ℓ

    B : (X : Sk k D k → Set) (a : FF.Pts X) → g₀ X a ≡ res k D ψ ℓ
    B X a = FF.famConst (λ A b → g₀ A b) X a ∙ B₀ (D , ℓ)

    -- the target's labels
    tgt : (X : Sk k D k → Set) (a : FF.Pts X) → Sk (suc k) (D , X) m
    tgt X a = res (suc k) (D , X) ψ (ℓ , lab X a)

    -- at a top face: the path of (boundary, label) pairs
    Λ : (τ : Thᵉ (suc k) (suc m)) (X : Sk k D k → Set) (a : FF.Pts X)
      → _≡_ {A = Σ (Sk k D k) X}
            (res k D τ (g₀ X a) , ix {suc k} {suc m} {λ θ → X (res k D θ (g₀ X a))} (snd (g (xx X a))) τ)
            (res k D τ (res k D ψ ℓ) , ix {suc k} {suc m} {λ θ → X (res k D θ (res k D ψ ℓ))} (snd (tgt X a)) τ)
    Λ τ X a =
        ≡ᶠ→≡ (symᶠ (Rd.πres D X τ (g₀ X a) (snd (g (xx X a)))))
      ∙ ap (Rd.π D X) (P ≤r τ (xx X a))
      ∙ ≡ᶠ→≡ (Rd.πres D X τ (res k D ψ ℓ) (snd (tgt X a)))

    -- the two base paths differ by a loop at res τ (res ψ ℓ)
    L : (τ : Thᵉ (suc k) (suc m)) (X : Sk k D k → Set) (a : FF.Pts X)
      → res k D τ (res k D ψ ℓ) ≡ res k D τ (res k D ψ ℓ)
    L τ X a = sym (ap (res k D τ) (B X a)) ∙ ap fst (Λ τ X a)

  -- PL: the loop is refl
  L-refl : (τ : Thᵉ (suc k) (suc m)) (D : Dep< k) (ℓ : Sk k D n) (X : Sk k D k → Set) (a : A0.FF.Pts D ℓ X)
         → A1.L D ℓ τ X a ≡ refl
  L-refl τ D ℓ X a =
      A0.FF.famConst D ℓ (λ A b → A1.L D ℓ τ A b) X a
    ∙ PLSk k ψ τ (λ y → A1.L (fst y) (snd y) τ (A0.FF.Rep (fst y) (snd y)) (A0.FF.rep (fst y) (snd y))) (D , ℓ)

  module A2 (D : Dep< k) (ℓ : Sk k D n) where
    open A0 D ℓ
    open A1 D ℓ

    comp : (X : Sk k D k → Set) (a : FF.Pts X) (τ : Thᵉ (suc k) (suc m))
         → tr (λ u → X (res k D τ u)) (B X a) (ix {suc k} {suc m} {λ θ → X (res k D θ (g₀ X a))} (snd (g (xx X a))) τ)
         ≡ ix {suc k} {suc m} {λ θ → X (res k D θ (res k D ψ ℓ))} (snd (tgt X a)) τ
    comp X a τ =
        trAp X (res k D τ) (B X a) _
      ∙ ap (λ q → tr X q (ix {suc k} {suc m} {λ θ → X (res k D θ (g₀ X a))} (snd (g (xx X a))) τ))
           (sym (symL (ap (res k D τ) (B X a)) (ap fst (Λ τ X a)) (L-refl τ D ℓ X a)))
      ∙ snd≡ (Λ τ X a)

    main : (X : Sk k D k → Set) (a : FF.Pts X) → g (xx X a) ≡ tgt X a
    main X a =
      Σ-path (B X a)
        (sym (tabix {suc k} {suc m} {λ θ → X (res k D θ (res k D ψ ℓ))} _)
         ∙ tabPath {suc k} {suc m} {λ θ → X (res k D θ (res k D ψ ℓ))}
             (λ τ → ixTr (λ u θ → X (res k D θ u)) τ (B X a) (snd (g (xx X a))) ∙ comp X a τ)
         ∙ tabix {suc k} {suc m} {λ θ → X (res k D θ (res k D ψ ℓ))} (snd (tgt X a)))

  -- at every cone: the labels in ΠTh form come back along from-to
  result : (x : I (suc k) n) → g x ≡ res (suc k) (fst x) ψ (snd x)
  result ((D , X) , (ℓ , p)) =
    tr (λ p' → g ((D , X) , (ℓ , p')) ≡ res (suc k) (D , X) ψ (ℓ , p'))
       (from-to (suc k) (suc n) X (A0.w' D ℓ) p)
       (A2.main D ℓ X (toΠ (suc k) (suc n) X (A0.w' D ℓ) p))

------------------------------------------------------------------------
-- At every outer k.

emb : (k : ℕᵉ) → EmbK k
emb zero    ψ g P x = ⊤-isProp (g x) tt
emb (suc k) ψ g P x = Step.result k (emb k) ψ g P x
