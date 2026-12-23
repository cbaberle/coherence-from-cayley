{-# OPTIONS --without-K #-}
open import Agda.Builtin.Nat using () renaming (Nat to ℕ)

------------------------------------------------------------------------
-- Truncated semi-simplicial types may be computed over the graph of
-- thinnings, where composites of closed face inclusions compute.
--
-- The truncated semi-simplex graph Δ≤ N of CayleySide.TruncatedTypes is
-- equivalent, as a graph with composition, to the graph TH of thinnings
-- (homs Hm N a b, composition cmpH).  SST≤ depends only on the graph with
-- its composition (the ∞-semicategory structure is the unique extension), so
-- transporting along the univalence path gives
--
--   SST≤≃TH : SST≤ ≃ SST≤TH
--
-- Over TH, composites of closed thinnings compute and associativity
-- holds by refl on closed thinnings, which Degree3.CayleySide uses.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.ThinningGraph (N : ℕ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (<-isProp)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1 using (assocH)
import Cayley.Recursion.Structures (Ob N) as R
open import Cayley.LowLevels.Level1 (Ob N) using (Assoc ; S₀ ; conj ; tr-Comp-ua)
open import Cayley.Instances.SetValuedGraphs (Ob N) using (isSetG ; SC-on ; SC-contr ; Σ-isSet ; Σ-isProp ; prop→set)
open import Cayley.Comparison.CayleySide.TruncatedTypes N using (Δ≤ ; Δ≤-comp ; Δ≤-isSet ; Δ≤-assoc ; δ≤ ; C≤[_] ; SST≤)
import Cayley.Recursion.UniformUniverse as U
open import Cayley.Recursion.TowerUniqueness using (module AtOb)
open AtOb (Ob N) using (Words)
open import Cayley.Recursion.Cutoffs using (module Cor)
open Cor (Ob N) using (NoLong)
open import Agda.Builtin.Nat using (_+_)

------------------------------------------------------------------------
-- The graph of thinnings.

TH : R.Graph
TH a b = Hm N a b

TH-comp : R.Comp TH
TH-comp a b c g f = cmpH {N} {a} {b} {c} g f

TH-isSet : isSetG TH
TH-isSet a b = Σ-isSet Th-isSet (λ _ → prop→set <-isProp)

TH-assoc : Assoc TH-comp
TH-assoc a b c g f x h = assocH {N} {x} {a} {b} {c} g f h

δTH : Σ (R.SC TH) (λ δ → lower (fst δ 0) ≡ TH-comp)
δTH = SC-on TH-isSet TH-comp TH-assoc

------------------------------------------------------------------------
-- SST≤ as a function of the graph with its composition (and its unique
-- ∞-semicategory structure, carried along so that SST≤ is an instance
-- on the nose).

Tail : (G : R.Graph) → R.Comp G → Set₁
Tail G c = Σ (isSetG G) (λ _ → Σ (Assoc c) (λ _ → Σ (R.SC G) (λ δ → lower (fst δ 0) ≡ c)))

Str5 : R.Graph → Set₁
Str5 G = Σ (R.Comp G) (Tail G)

T5 : Σ R.Graph Str5 → Set₁
T5 (G , c , hG , α , δ) =
  Σ (Ob N → Set) (λ X →
    Σ (R.GMap G C≤[ X ]) (λ F → R.Fun∞ F (fst δ) (R.canSC (λ a _ → X a))))

SST≤TH : Set₁
SST≤TH = T5 (TH , TH-comp , TH-isSet , TH-assoc , δTH)

private
  isSetG-isProp : (G : R.Graph) → isProp (isSetG G)
  isSetG-isProp G = isProp-Π (λ a → isProp-Π (λ b → isProp-Π (λ x → isProp-Π (λ y → isProp-isProp))))

  Assoc-isProp : {G : R.Graph} → isSetG G → (c : R.Comp G) → isProp (Assoc c)
  Assoc-isProp hG c =
    isProp-Π λ a → isProp-Π λ b → isProp-Π λ d → isProp-Π λ g → isProp-Π λ f → isProp-Π λ x → isProp-Π λ h →
      hG x d _ _

  Tail-isProp : (G : R.Graph) (c : R.Comp G) → isProp (Tail G c)
  Tail-isProp G c =
    Σ-isProp (isSetG-isProp G) (λ hG →
      Σ-isProp (Assoc-isProp hG c) (λ α → isContr→isProp (SC-contr hG c α)))

  Str5-path : {G : R.Graph} (s s' : Str5 G) → fst s ≡ fst s' → s ≡ s'
  Str5-path {G} (c , w) (c' , w') q = Σ-path q (Tail-isProp G c' _ _)

  trComp : {G G' : R.Graph} (p : G ≡ G') (c : R.Comp G) → tr R.Comp p c ≡ lower (tr S₀ p (lift c))
  trComp refl c = refl

  ap₂ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
  ap₂ f refl refl = refl

-- The graph equivalence.
E : (a b : Ob N) → TH a b ≃ Δ≤ a b
E a b = ΔE {deg N b} {deg N a}

compPath : tr R.Comp (R.graph-ua E) TH-comp ≡ Δ≤-comp
compPath =
    trComp (R.graph-ua E) TH-comp
  ∙ ap lower (tr-Comp-ua E TH-comp)
  ∙ funext (λ a → funext (λ b → funext (λ d → funext (λ g → funext (λ f → pt a b d g f)))))
  where
    pt : (a b d : Ob N) (g : Δ≤ b d) (f : Δ≤ a b) → conj E TH-comp a b d g f ≡ Δ≤-comp a b d g f
    pt a b d g f =
        ΔE-comp (fst (inv (E a b) f)) (snd (inv (E a b) f)) (fst (inv (E b d) g)) (snd (inv (E b d) g))
      ∙ ap₂ Δ₊-comp (inv-ε (E a b) f) (inv-ε (E b d) g)

structPath : _≡_ {A = Σ R.Graph Str5} (TH , TH-comp , TH-isSet , TH-assoc , δTH)
                                     (Δ≤ , Δ≤-comp , Δ≤-isSet , Δ≤-assoc , δ≤)
structPath =
  Σ-path (R.graph-ua E)
    (Str5-path _ _
      (tr-fst {B = R.Comp} {C = Tail} (R.graph-ua E) (TH-comp , TH-isSet , TH-assoc , δTH)
       ∙ compPath))

SST≤≃TH : SST≤ ≃ SST≤TH
SST≤≃TH = ≃-sym (trE T5 structPath)

------------------------------------------------------------------------
-- No composable words in TH longer than N.

private
  s<s-inv : {m n : ℕ} → suc m < suc n → m < n
  s<s-inv (s<s p) = p

  le-lt : {k b a : ℕ} → k < suc b → b < a → k < a
  le-lt {zero}  p       z<s     = z<s
  le-lt {zero}  p       (s<s q) = z<s
  le-lt {suc k} (s<s ()) z<s
  le-lt {suc k} (s<s p) (s<s q) = s<s (le-lt p q)

  lt-le : {k d n : ℕ} → k < d → d < suc n → k < n
  lt-le z<s     (s<s z<s)     = z<s
  lt-le z<s     (s<s (s<s q)) = z<s
  lt-le (s<s p) (s<s (s<s q)) = s<s (lt-le p (s<s q))

  +-not-< : (L j : ℕ) → (L + j) < L → ⊥
  +-not-< (suc L) j (s<s p) = +-not-< L j p

chainTH : (k : ℕ) (x : U.Fin (suc k) → Ob N) → Words TH k x → k < suc (deg N (x U.fz))
chainTH zero    x w = z<s
chainTH (suc k) x w =
  s<s (le-lt (chainTH k (λ i → x (U.fs i)) (λ i → w (U.fs i))) (snd (w U.fz)))

noLongTH : (L : ℕ) → N < suc L → NoLong L TH
noLongTH L hN j x w =
  +-not-< L j (lt-le (lt-le (s<s-inv (chainTH (suc (L + j)) x w)) (deg-bound N (x U.fz))) hN)
