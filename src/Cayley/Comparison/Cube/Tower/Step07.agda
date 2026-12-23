{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In the big cone, a letter from the top to a simplex is a face with that
-- simplex as label, so a product over both is a product over faces.
--
-- At T′ the letter top → (sec, ŝ) is a face θ′ with a path from its label t′
-- fzero θ′ to ŝ.  A Π over ŝ and over that letter is therefore a Π over θ′,
-- evaluated at any point of a contractible type; here at the label x_θ′ of
-- θ′, so that the word in T′ is, on the nose, the image under ι_θ′ of the
-- word in the model at θ′ (Setup.FaceEvaluation).
--
--   evS        a Π over a singleton is its value at any point (forward
--              map: evaluation, by definition);
--   shuffleP   Π s Π (i, e : f i ≡ s) K ≃ Π i K (g i) (i, q i), for q : f ~
--              g;
--   shuffleM   the same with a letter D s and a label U in between (the
--              Top2 leaf of the inner words: Π ŝ Π h Π u Π l);
--   shuffleZ   the same with the four binders b c g f in between (the
--              Top2 words of level 0, whose root a is sec);
--   leafShS, leafShZ
--              shuffleM, shuffleZ at T′: f = t′ fzero, g = x_·, q = pθ·;
--              their values are given by refl.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
import Cayley.Comparison.Cube.Setup.FaceEvaluation as CQTh

------------------------------------------------------------------------
-- Generic.

-- A Π over a singleton, as evaluation at any of its points.
evS : {A : Set} {a : A} (P : Σ A (λ s → a ≡ s) → Set) {b : A} (q : a ≡ b)
    → ((c : Σ A (λ s → a ≡ s)) → P c) ≃ P (b , q)
evS {A} {a} P {b} q = (λ φ → φ (b , q)) , isEq q
  where
    isEq : {b : A} (q : a ≡ b) → isEquiv (λ (φ : (c : Σ A (λ s → a ≡ s)) → P c) → φ (b , q))
    isEq refl = qinv→isEquiv bwd ηS (λ _ → refl)
      where
        bwd : P (a , refl) → (c : Σ A (λ s → a ≡ s)) → P c
        bwd ψ (.a , refl) = ψ

        η₁ : (φ : (c : Σ A (λ s → a ≡ s)) → P c) (c : Σ A (λ s → a ≡ s)) → bwd (φ (a , refl)) c ≡ φ c
        η₁ φ (.a , refl) = refl

        ηS : (φ : (c : Σ A (λ s → a ≡ s)) → P c) → bwd (φ (a , refl)) ≡ φ
        ηS φ = funext (η₁ φ)

-- A Π over a label and a letter into it, as a Π over the letter's face,
-- the label and path evaluated at (g i , q i).
shuffleP : {I A : Set} (f g : I → A) (q : (i : I) → f i ≡ g i) (K : (s : A) → Σ I (λ i → f i ≡ s) → Set)
         → ((s : A) (l : Σ I (λ i → f i ≡ s)) → K s l) ≃ ((i : I) → K (g i) (i , q i))
shuffleP {I} {A} f g q K = reord ● Π-fib (λ i → evS (λ c → K (fst c) (i , snd c)) (q i))
  where
    reord : ((s : A) (l : Σ I (λ i → f i ≡ s)) → K s l) ≃ ((i : I) (c : Σ A (λ s → f i ≡ s)) → K (fst c) (i , snd c))
    reord = (λ φ i c → φ (fst c) (i , snd c)) , qinv→isEquiv (λ ψ s l → ψ (fst l) (s , snd l)) (λ _ → refl) (λ _ → refl)

-- With a letter and a label in between.
shuffleM : {I A U : Set} (f g : I → A) (q : (i : I) → f i ≡ g i) (D : A → Set)
           (K : (s : A) → D s → U → Σ I (λ i → f i ≡ s) → Set)
         → ((s : A) (h : D s) (u : U) (l : Σ I (λ i → f i ≡ s)) → K s h u l)
         ≃ ((i : I) (h : D (g i)) (u : U) → K (g i) h u (i , q i))
shuffleM {I} {A} {U} f g q D K = reord ● shuffleP f g q (λ s l → (h : D s) (u : U) → K s h u l)
  where
    reord : ((s : A) (h : D s) (u : U) (l : Σ I (λ i → f i ≡ s)) → K s h u l)
          ≃ ((s : A) (l : Σ I (λ i → f i ≡ s)) (h : D s) (u : U) → K s h u l)
    reord = (λ φ s l h u → φ s h u l) , qinv→isEquiv (λ ψ s h u l → ψ s l h u) (λ _ → refl) (λ _ → refl)

-- With the binders b c g f of a word of length zero in between.
shuffleZ : {I A U O : Set} (f g : I → A) (q : (i : I) → f i ≡ g i) (G : O → O → Set) (D : A → O → Set)
           (K : (s : A) (b c : O) → G b c → D s b → U → Σ I (λ i → f i ≡ s) → Set)
         → ((s : A) (b c : O) (gg : G b c) (ff : D s b) (u : U) (l : Σ I (λ i → f i ≡ s)) → K s b c gg ff u l)
         ≃ ((i : I) (b c : O) (gg : G b c) (ff : D (g i) b) (u : U) → K (g i) b c gg ff u (i , q i))
shuffleZ {I} {A} {U} {O} f g q G D K =
  reord ● shuffleP f g q (λ s l → (b c : O) (gg : G b c) (ff : D s b) (u : U) → K s b c gg ff u l)
  where
    reord : ((s : A) (b c : O) (gg : G b c) (ff : D s b) (u : U) (l : Σ I (λ i → f i ≡ s)) → K s b c gg ff u l)
          ≃ ((s : A) (l : Σ I (λ i → f i ≡ s)) (b c : O) (gg : G b c) (ff : D s b) (u : U) → K s b c gg ff u l)
    reord = (λ φ s l b c gg ff u → φ s b c gg ff u l)
          , qinv→isEquiv (λ ψ s b c gg ff u l → ψ s l b c gg ff u) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- At T′.

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtW (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- T′ (SqH's XT), by name.
      ObT' : Set
      ObT' = SqH.Sp.AtD.AtL.XT.T.Mb.∫Ob k n hn' X' F' φ' hM t p w nIc nIT

      HT' : ObT' → ObT' → Set
      HT' = SqH.Sp.AtD.AtL.XT.T.Mb.∫H k n hn' X' F' φ' hM t p w nIc nIT

      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = SqH.Sp.AtD.AtL.XT.T.Mb.∫m k n hn' X' F' φ' hM t p w nIc nIT

      module I₃ = Interp HT' mT'

      -- The faces' labels, the evaluation points, and the paths.
      tf : Δ₊ (suc M) n → X' fzero
      tf θ′ = SqH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT fzero θ′

      xf : Δ₊ (suc M) n → X' fzero
      xf θ′ = fst (w θ′)

      pf : (θ′ : Δ₊ (suc M) n) → tf θ′ ≡ xf θ′
      pf θ′ = CQTh.Sp.AtD.AtL.pθ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT

      -- The Top2 leaf of the inner words (root sec after the top).
      leafShS : (j : ℕᵉ) {Γ : Con} (K : I₃.⟦ Γ ▷W suc (suc j) ⟧C → Set) (δ : I₃.⟦ Γ ▷W j ⟧C)
              → ((ŝ : X' fzero) (h : HT' (fsuc fzero , ŝ) (I₃.⟦ fstW j ⟧o δ)) (u : ⊤)
                 (l : HT' (fzero , u) (fsuc fzero , ŝ)) → K ((((δ , (fsuc fzero , ŝ)) , h) , (fzero , u)) , l))
              ≃ ((θ′ : Δ₊ (suc M) n) (h : HT' (fsuc fzero , xf θ′) (I₃.⟦ fstW j ⟧o δ)) (u : ⊤)
                 → K ((((δ , (fsuc fzero , xf θ′)) , h) , (fzero , u)) , (θ′ , pf θ′)))
      leafShS j K δ =
        shuffleM tf xf pf (λ s → HT' (fsuc fzero , s) (I₃.⟦ fstW j ⟧o δ))
                 (λ s h u l → K ((((δ , (fsuc fzero , s)) , h) , (fzero , u)) , l))

      -- The Top2 words of level 0 (root a = sec, then the top).
      leafShZ : {Γ : Con} (K : I₃.⟦ Γ ▷W suc zero ⟧C → Set) (γ : I₃.⟦ Γ ⟧C)
              → ((ŝ : X' fzero) (b c : ObT') (gg : HT' b c) (ff : HT' (fsuc fzero , ŝ) b) (u : ⊤)
                 (l : HT' (fzero , u) (fsuc fzero , ŝ))
                 → K ((((((((γ , (fsuc fzero , ŝ)) , b) , c) , gg) , ff) , (fzero , u)) , l)))
              ≃ ((θ′ : Δ₊ (suc M) n) (b c : ObT') (gg : HT' b c) (ff : HT' (fsuc fzero , xf θ′) b) (u : ⊤)
                 → K ((((((((γ , (fsuc fzero , xf θ′)) , b) , c) , gg) , ff) , (fzero , u)) , (θ′ , pf θ′))))
      leafShZ K γ =
        shuffleZ tf xf pf HT' (λ s b → HT' (fsuc fzero , s) b)
                 (λ s b c gg ff u l → K ((((((((γ , (fsuc fzero , s)) , b) , c) , gg) , ff) , (fzero , u)) , l)))
