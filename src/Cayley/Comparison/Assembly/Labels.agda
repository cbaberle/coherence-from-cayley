{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The labels and paths of a cone split by the dimension of the faces: those
-- of the smaller cone and, at each new face, a label with its paths.
--
-- The big cone over Gr (M+1) n (Assembly.PeelingInstance.TopModel (suc M) n,
-- data X', F', φ' of degrees ≤ M + 1) has labels t' (faces of [n] of
-- dimension ≤ M+1) and paths p'.  Split by the degree of the face (a Π over
-- Fin):
--
--   t'   the labels of the faces θ of dimension M + 1 (x θ : X' fzero),
--        and the small cone's labels t (dimension ≤ M, on the nose);
--   p'   at a face θ of dimension M + 1, the paths from the labels of
--        its faces to the values of the face maps at x θ (Qθ: layer 0
--        of the data through θ); below, the small cone's paths p; and
--        the empty cases (no letter into the top degree), contractible.
--
--   labE : Σ t. Σ p. ((θ : Δ₊ (M+1) n) → Σ (x : X' fzero). Qθ θ t x)
--            ≃ Σ t'. p'
--
-- The inverse reassembles by cases, so the restrictions of the reassembled
-- labels compute.  Also the faces as thinnings: Th (M+2) (n+1) ≃ Δ₊ (M+1) n
-- (DependentSide.Thinnings.ΔE at a fixed proof).  Plain HoTT.
------------------------------------------------------------------------

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Fin ; fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo

module Cayley.Comparison.Assembly.Labels (M n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-fib ; ×-equiv)
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.CayleySide.TruncatedData using (deg-bound ; <-irrefl)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; ΔE)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module TopModel)

------------------------------------------------------------------------
-- Generic: a Π over Fin (suc m), and a Π over an empty type.

ΠFin : {m : ℕ} {P : Fin (suc m) → Set} → ((b : Fin (suc m)) → P b) ≃ (P fzero × ((b : Fin m) → P (fsuc b)))
ΠFin {m} {P} = (λ f → f fzero , (λ b → f (fsuc b))) , qinv→isEquiv from (λ f → funext (η f)) (λ _ → refl)
  where
    from : P fzero × ((b : Fin m) → P (fsuc b)) → (b : Fin (suc m)) → P b
    from (a , g) fzero    = a
    from (a , g) (fsuc b) = g b

    η : (f : (b : Fin (suc m)) → P b) (b : Fin (suc m)) → from (f fzero , (λ b → f (fsuc b))) b ≡ f b
    η f fzero    = refl
    η f (fsuc b) = refl

Π⊥⊤ : {A : Set} {P : A → Set} → (A → ⊥) → ((a : A) → P a) ≃ ⊤
Π⊥⊤ e = (λ _ → tt) , qinv→isEquiv (λ _ a → ⊥-elim (e a)) (λ f → funext (λ a → ⊥-elim (e a))) (λ _ → refl)

⊤× : {A : Set} → (⊤ × A) ≃ A
⊤× = snd , qinv→isEquiv (λ a → tt , a) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The small data, and the two cones' top models.

X : Ob M → Set
X a = X' (fsuc a)

F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b
F a b f = F' (fsuc a) (fsuc b) f

φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
  → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f)
φ a b c g f = φ' (fsuc a) (fsuc b) (fsuc c) g f

hn : M < n
hn = lowerLt hn'
  where
    lowerLt : {m k : ℕ} → suc m < k → m < k
    lowerLt (s<s z<s)     = z<s
    lowerLt (s<s (s<s p)) = s<s (lowerLt (s<s p))

module TB = TopModel (suc M) n hn' X' F' φ'
module TS = TopModel M n hn X F φ
module G1 = ConeGraphs M (suc M)

-- Layer 0 of the data through a face θ of dimension M + 1 with label x:
-- paths from the labels of θ's faces to the values of the face maps at x.
Qθ : Δ₊ (suc M) n → TS.Ftop → X' fzero → Set
Qθ θ t x = (c : Ob M) (g : G1.Gr fzero (fsuc c)) → t c (Δ₊-comp θ g) ≡ F' fzero (fsuc c) g tt x

LabS : Set
LabS = Σ TS.Ftop (λ t → Σ (TS.φtop t) (λ p → (θ : Δ₊ (suc M) n) → Σ (X' fzero) (Qθ θ t)))

------------------------------------------------------------------------
-- The split.

private
  -- No letter of Δ≤ (M+1) into the top degree.
  noTop : (b : Ob (suc M)) → SL.Δ≤ (suc M) b fzero → ⊥
  noTop b h = <-irrefl (lt-le' (snd (snd h)) (deg-bound (suc M) b))
    where
      lt-le' : {k d m : ℕ} → k < d → d < suc m → k < m
      lt-le' z<s     (s<s z<s)     = z<s
      lt-le' z<s     (s<s (s<s r)) = z<s
      lt-le' (s<s r) (s<s (s<s q)) = s<s (lt-le' r (s<s q))

  -- The labels.
  eT : ((Δ₊ (suc M) n → X' fzero) × TS.Ftop) ≃ TB.Ftop
  eT = ≃-sym ΠFin

  -- The paths at split labels.  At b, the case c = fzero is empty.
  Pc : (x : Δ₊ (suc M) n → X' fzero) (t : TS.Ftop) (b : Ob (suc M)) (c : Ob (suc M)) → Set
  Pc x t b c = (g : SL.Δ≤ (suc M) b c) (f : ConeGraphs.Gr (suc M) n fzero (fsuc b))
             → fst eT (x , t) c (ConeGraphs.Gr-comp (suc M) n fzero (fsuc b) (fsuc c) g f)
             ≡ F' b c g tt (fst eT (x , t) b f)

  atB : (x : Δ₊ (suc M) n → X' fzero) (t : TS.Ftop) (b : Ob (suc M))
      → ((c : Ob (suc M)) → Pc x t b c) ≃ ((c : Ob M) → Pc x t b (fsuc c))
  atB x t b = ΠFin ● ×-equiv (Π⊥⊤ (λ g → noTop b g)) ≃-refl ● ⊤×

  eP : (x : Δ₊ (suc M) n → X' fzero) (t : TS.Ftop)
     → TB.φtop (fst eT (x , t)) ≃ (((θ : Δ₊ (suc M) n) → Qθ θ t (x θ)) × TS.φtop t)
  eP x t =
      Π-fib (atB x t)
    ● ΠFin
    ● ×-equiv swap0 ≃-refl
    where
      swap0 : ((c : Ob M) (g : SL.Δ≤ (suc M) fzero (fsuc c)) (θ : Δ₊ (suc M) n)
               → t c (Δ₊-comp θ g) ≡ F' fzero (fsuc c) g tt (x θ))
            ≃ ((θ : Δ₊ (suc M) n) → Qθ θ t (x θ))
      swap0 = (λ f θ c g → f c g θ) , qinv→isEquiv (λ f c g θ → f θ c g) (λ _ → refl) (λ _ → refl)

  -- Rearranged: the labels x θ with their paths, outermost over θ.
  eR : Σ ((Δ₊ (suc M) n → X' fzero) × TS.Ftop) (λ xt → ((θ : Δ₊ (suc M) n) → Qθ θ (snd xt) (fst xt θ)) × TS.φtop (snd xt))
     ≃ LabS
  eR = (λ { ((x , t) , (q , p)) → t , p , (λ θ → x θ , q θ) })
     , qinv→isEquiv (λ { (t , p , w) → ((λ θ → fst (w θ)) , t) , ((λ θ → snd (w θ)) , p) }) (λ _ → refl) (λ _ → refl)

-- Opaque: used through its type (unfolded under the cells, the
-- composite ran without bound in Assembly.ConeSplit).
opaque
  labE : LabS ≃ Σ TB.Ftop TB.φtop
  labE = ≃-sym eR ● ≃-sym (Σ-fib (λ xt → eP (fst xt) (snd xt))) ● Σ-base eT TB.φtop

------------------------------------------------------------------------
-- The faces of dimension M + 1 as thinnings.

ThΔ : Th (suc (suc M)) (suc n) ≃ Δ₊ (suc M) n
ThΔ = withProof ● ΔE
  where
    withProof : Th (suc (suc M)) (suc n) ≃ (Th (suc (suc M)) (suc n) × (suc M < n))
    withProof = (λ θ → θ , hn') , qinv→isEquiv fst (λ _ → refl) (λ { (θ , p) → ap (λ q → θ , q) (<-isProp hn' p) })
