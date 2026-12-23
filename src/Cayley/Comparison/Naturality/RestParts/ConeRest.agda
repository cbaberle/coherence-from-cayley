{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At its last level, the part of the big cone that avoids the faces of top
-- dimension M + 1 is contractible, because no word of arrows is long enough.
--
-- This is a hypothesis of Assembly.ConeSplit, where the big cone is split by
-- the faces of dimension M + 1:
--
--   cX : Assembly.ConeSplit.AtD.In.Hyps1.CXT
--
-- for all parameters.  The proof is a rank argument, as in
-- RestParts.LastLevel, but for the split by the second object
-- (Assembly.SecondObject, Sec.TopR) instead of the split by the root:
--
--   RPc     a word of the inner length J rooted at y needs rk y ≥ ⌈J⌉ + 2
--           letters (RestParts.LastLevel.Contr.SrcL-contr, generic in J, so
--           that J = Lvl.m (tower k) may stay stuck);
--   RPtop   at y = top, every leaf (Assembly.PeelingLevel's FibLeaf) is a Π
--           over a letter from the top to the top: none;
--   restC   TopR (suc k): the second object is the top (RPtop), the
--           faces of dimension M + 1 (excluded), or of degree ≤ M
--           (RPc: rank ≤ M = 2 + ⌈k⌉ < ⌈k⌉ + 3).
--
-- It reads no cells, so it needs no coherence between peels.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.ConeRest where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl ; deg-bound)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Naturality.RestParts.LastLevel using (module Contr ; levJ-⌈⌉)
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module RootP ; module Sec)
open import Cayley.Comparison.Assembly.PeelingLevel using () renaming (module Peel to B1P)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeSplit as ConeSplit

------------------------------------------------------------------------
-- Arithmetic.

private
  lt1 : {x y z : ℕ} → x < y → y < z → suc zero < z
  lt1 z<s     (s<s z<s)     = s<s z<s
  lt1 z<s     (s<s (s<s q)) = s<s z<s
  lt1 (s<s p) (s<s (s<s q)) = s<s z<s

  no2 : {y : ℕ} → suc zero < y → y < suc (suc zero) → ⊥
  no2 (s<s z<s) (s<s (s<s ()))

  absurd3 : (a : ℕ) {x y : ℕ} → suc a < x → x < y → y < suc (suc (suc a)) → ⊥
  absurd3 zero    (s<s z<s) (s<s (s<s z<s)) (s<s (s<s (s<s ())))
  absurd3 zero    (s<s z<s) (s<s (s<s (s<s q))) (s<s (s<s (s<s ())))
  absurd3 (suc a) (s<s p) (s<s q) (s<s r) = absurd3 a p q r

------------------------------------------------------------------------
-- The rest of the second-object split at the last level, generically:
-- a graph on Fin (n₀ + 2) whose letters lower a rank, with no letter
-- from the top to itself, and the objects below the second of rank at
-- most 2 + ⌈k⌉.

module TopRC {n₀ : ℕ} (H : Fin (suc (suc n₀)) → Fin (suc (suc n₀)) → Set)
             (m : (a b c : Fin (suc (suc n₀))) → H b c → H a b → H a c)
             (Q : Fin (suc (suc n₀)) → ⊤ → Set)
             (F : (a b : Fin (suc (suc n₀))) → H a b → RCo.Fam (Fin (suc (suc n₀))) Q a b)
             (φ : (a b c : Fin (suc (suc n₀))) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n₀))) Q a b c (F b c g) (F a b f))
             (rk : Fin (suc (suc n₀)) → ℕ) (rk< : (a b : Fin (suc (suc n₀))) → H a b → rk b < rk a)
             (noTT : H fzero fzero → ⊥) where

  open PtWords H m Q F φ using (Leaf)
  open Roots H m Q F φ using (RootLeaf)
  open RootP H m Q F φ using (RP)
  open Contr H m Q F φ rk rk< using (SrcL-contr)
  open Sec (Fin (suc (suc n₀))) H m Q F φ finDec fzero (fsuc fzero) using (TopR ; BodyS)
  module I₁ = Interp H m

  -- Words rooted at an object of small rank: none.
  RPc : (J : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W J)) (K : Leaf J B) {γ₁ : _} {γ₂ : _} (γᵣ : _) (L₀ : Set) (ext₀ : _)
        (c₁ : I₁.⟦ ΠW J B ⟧T γ₁) (y : Fin (suc (suc n₀)))
      → rk y < suc (suc ⌈ J ⌉) → isContr (RP J B K {γ₁} {γ₂} γᵣ L₀ ext₀ c₁ y)
  RPc zero    B K γᵣ L₀ ext₀ c₁ y hy =
    Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f → ⊥-elim (no2 (lt1 (rk< b c g) (rk< y b f)) hy)
  RPc (suc j) B K γᵣ L₀ ext₀ c₁ y hy =
    SrcL-contr j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K y)
      (λ w₁ w₂ wᵣ L ext d₁ p → Π⊥-contr (λ h → absurd3 ⌈ j ⌉ p (rk< y _ h) hy))
      γᵣ L₀ ext₀ c₁

  -- Words rooted at y whose leaves are contractible there.
  RPtop : (J : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W J)) (K : Leaf J B) {γ₁ : _} {γ₂ : _} (γᵣ : _) (L₀ : Set) (ext₀ : _)
          (c₁ : I₁.⟦ ΠW J B ⟧T γ₁) (y : Fin (suc (suc n₀)))
        → ((w₁ : I₁.⟦ Γ ▷W J ⟧C) (w₂ : _) (wᵣ : _) (L : Set) (ext : _) (d₁ : I₁.⟦ B ⟧T w₁)
           → I₁.⟦ fstW J ⟧o w₁ ≡ y → isContr (K w₁ w₂ wᵣ L ext d₁))
        → isContr (RP J B K {γ₁} {γ₂} γᵣ L₀ ext₀ c₁ y)
  RPtop zero    B K γᵣ L₀ ext₀ c₁ y hK =
    Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f → hK _ _ _ _ _ _ refl
  RPtop (suc j) B K γᵣ L₀ ext₀ c₁ y hK =
    SrcL-contr j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K y)
      (λ w₁ w₂ wᵣ L ext d₁ p → Π-isContr (λ h → hK _ _ _ _ _ _ refl))
      γᵣ L₀ ext₀ c₁

  module AtLevel (k : ℕᵉ) (rkB : (a : Fin n₀) → rk (fsuc (fsuc a)) < suc (suc (suc ⌈ k ⌉))) where

    private
      Bₒ : Ty (_ ▷W Lvl.m (tower k))
      Bₒ = Πo (Π (hom oz (oso (fstW (Lvl.m (tower k))))) (Lvl.B (tower (suc k))))

      KX : Q fzero tt → Leaf (Lvl.m (tower k)) Bₒ
      KX x = B1P.FibLeaf H m Q F φ finDec fzero (Lvl.m (tower k)) (Lvl.B (tower (suc k))) (NC.bodyTw (suc k)) x

    body : (g : _) (π : _) (x : Q fzero tt) (y : Fin (suc (suc n₀))) → (y ≡ fsuc fzero → ⊥) → isContr (BodyS k g π x y)
    body g π x fzero           ne =
      RPtop (Lvl.m (tower k)) Bₒ (KX x) _ _ _ _ fzero
            (λ w₁ w₂ wᵣ L ext d₁ e → Π⊥-contr (λ θ₁ → noTT (tr (H fzero) e θ₁)))
    body g π x (fsuc fzero)    ne = ⊥-elim (ne refl)
    body g π x (fsuc (fsuc a)) ne =
      RPc (Lvl.m (tower k)) Bₒ (KX x) _ _ _ _ (fsuc (fsuc a))
          (tr (λ z → rk (fsuc (fsuc a)) < suc (suc z)) (sym (levJ-⌈⌉ (suc k))) (rkB a))

    restC : (g : _) (π : _) → isContr (TopR (suc k) g π)
    restC g π = Π-isContr λ x → Π-isContr λ y → Π-isContr λ ne → body g π x y ne

------------------------------------------------------------------------
-- The instance: Assembly.ConeSplit's cX, at every parameter of In and Hyps1.

module CX (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module SD = ConeSplit.AtD k n hn' X' F' φ' hM
    module BD = ConePeeling.AtData k n hn' X' F' φ' hM

    private
      noTT : ConeGraphs.Gr (suc M) n fzero fzero → ⊥
      noTT h = <-irrefl (snd (snd h))

      rkB : (a : Ob M) → ConeGraphs.rank (suc M) n (fsuc (fsuc a)) < suc (suc (suc ⌈ k ⌉))
      rkB a = deg-bound M a

    module R (t' : BD.Bg.Ftop) (p' : BD.Bg.φtop t') =
      TopRC (ConeGraphs.Gr (suc M) n) (ConeGraphs.Gr-comp (suc M) n) BD.Bg.Q⊤ (BD.Bg.FT t') (BD.Bg.φT t' p')
            (ConeGraphs.rank (suc M) n) (ConeGraphs.NoLongs.rank-< (suc M) n hn') noTT

    cX : {λb : _} {λs : _} {ρ : _} {ρ' : _} {ρu : _} {μx : _} {hT : _} {h⊤ : _} {r⊤ : _}
       → SD.In.Hyps1.CXT λb λs ρ ρ' ρu μx hT h⊤ r⊤
    cX {λb} {λs} {ρ} {ρ'} {ρu} {μx} t p w π =
      R.AtLevel.restC (SD.In.W.t' λb λs ρ ρ' ρu μx t p w) (SD.In.W.p' λb λs ρ ρ' ρu μx t p w) k rkB
        (fst (SD.In.W.Big.top λb λs ρ ρ' ρu μx t p w))
        (SD.In.W.Big.pt λb λs ρ ρ' ρu μx t p w (suc k) (SD.In.W.Big.top λb λs ρ ρ' ρu μx t p w) π)
