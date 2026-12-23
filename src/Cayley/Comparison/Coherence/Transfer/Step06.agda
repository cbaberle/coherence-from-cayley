{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- By the parametricity axiom, the relation of the next level depends on a
-- datum only through its lower part, given the same for the data through a
-- face.
--
--   FibConst   over a peel C'' ≃ Σ (L' : Λ). Σ X. (X → Zc L'), the
--              homotopy fibre of pL'' over L'₀ is ≃ (Zc L'₀ → Set)
--              (Σ-base, singleton contraction, famMapInv), so every map
--              from it into a small type is constant (Loops.Step01's
--              FreeFam.famConst with no points);
--   RepFac     if a family DG on the data C'' (over cones c, z over
--              pL'' L'') is DGfix (pL'' L'') at a small value
--              v L'' c z : V (pL'' L''), then DG moves along any path
--              q : pL'' L''₁ ≡ pL'' L''₂ (the value, moved into the
--              fibre over pL'' L''₂, is constant there);
--   LFfac      the relation of level j+1, given separately at the label
--              faces and above them (Keep.Step01.At.LFK.LF.Inv), moves along
--              such paths, if its label-face family DG does and InvH is
--              built over pL'' (by cases, as
--              Relations.Step03.LabelFaces.Inv; J for the restriction, toA'
--              and the outer index transport).
--
-- So what remains is to represent DG: a small value v and a family DGfix
-- over the lower data, with DG ≡ DGfix ∘ v (Step07, from Step03).  PA enters
-- only through Loops.Step01.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base)
open import Cayley.Comparison.LowDegrees.Degree2 using (famMapInv)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; StepSᵀ ; Tower ; Cᵀ ; CSᵀ ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; _,ᵉ_)
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam)
import Cayley.Comparison.Coherence.Relations.Step03 as IdG
import Cayley.Comparison.Coherence.Keep.Step01 as Kp0

tr2 : {A A' : Set} (B : A → A' → Set) {a a' : A} {b b' : A'} → a ≡ a' → b ≡ b' → B a b → B a' b'
tr2 B refl refl u = u

trη : {A : Set₁} (P : A → Set) {x y : A} (p : x ≡ y) (u : P x) → tr P (sym p) (tr P p u) ≡ u
trη P refl u = refl

------------------------------------------------------------------------
-- The fibres of a peel are families, so maps out of them into small
-- types are constant.

module FibConst {Λ C'' : Set₁} {Zc : Λ → Set} (peel : C'' ≃ Σ Λ (λ L' → Σ Set (λ X → X → Zc L'))) where

  pL'' : C'' → Λ
  pL'' L'' = fst (fst peel L'')

  F : Λ → Set₁
  F L' = Σ Set (λ X → X → Zc L')

  Fib : Λ → Set₁
  Fib L'₀ = Σ C'' (λ L'' → pL'' L'' ≡ L'₀)

  sing : (L'₀ : Λ) → Σ (Σ Λ F) (λ w → fst w ≡ L'₀) ≃ F L'₀
  sing L'₀ = to , qinv→isEquiv from η (λ _ → refl)
    where
      to : Σ (Σ Λ F) (λ w → fst w ≡ L'₀) → F L'₀
      to ((L' , f) , e) = tr F e f
      from : F L'₀ → Σ (Σ Λ F) (λ w → fst w ≡ L'₀)
      from f = (L'₀ , f) , refl
      η : (u : Σ (Σ Λ F) (λ w → fst w ≡ L'₀)) → from (to u) ≡ u
      η ((L' , f) , refl) = refl

  fibE : (L'₀ : Λ) → Fib L'₀ ≃ (Zc L'₀ → Set)
  fibE L'₀ = Σ-base peel (λ w → fst w ≡ L'₀) ● sing L'₀ ● ≃-sym famMapInv

  module FF (L'₀ : Λ) = FreeFam {W = Zc L'₀} {S = ⊥} (λ ())

  const : (L'₀ : Λ) {V : Set} (g : Fib L'₀ → V) (u u' : Fib L'₀) → g u ≡ g u'
  const L'₀ g u u' =
      sym (ap g (inv-η (fibE L'₀) u))
    ∙ FF.famConst L'₀ t (fst (fibE L'₀) u) (λ ())
    ∙ sym (FF.famConst L'₀ t (fst (fibE L'₀) u') (λ ()))
    ∙ ap g (inv-η (fibE L'₀) u')
    where
      t : (A : Zc L'₀ → Set) → FreeFam.Pts {W = Zc L'₀} {S = ⊥} (λ ()) A → _
      t A _ = g (inv (fibE L'₀) A)

------------------------------------------------------------------------
-- A family represented by small values moves along paths of pL''.

module RepFac {Λ C'' : Set₁} {Zc : Λ → Set} (peel : C'' ≃ Σ Λ (λ L' → Σ Set (λ X → X → Zc L')))
  (Cc Cz : Λ → Set)
  (DG : (L'' : C'') → Cc (fst (fst peel L'')) → Cz (fst (fst peel L'')) → Set)
  (V : Λ → Set) (DGfix : (L' : Λ) → V L' → Set)
  (v : (L'' : C'') → Cc (fst (fst peel L'')) → Cz (fst (fst peel L'')) → V (fst (fst peel L'')))
  (rep : (L'' : C'') (c : Cc (fst (fst peel L''))) (z : Cz (fst (fst peel L''))) → DG L'' c z ≡ DGfix (fst (fst peel L'')) (v L'' c z))
  where

  open FibConst peel

  g : (L'₀ : Λ) (c₀ : Cc L'₀) (z₀ : Cz L'₀) → Fib L'₀ → V L'₀
  g L'₀ c₀ z₀ (L'' , e) = tr V e (v L'' (tr Cc (sym e) c₀) (tr Cz (sym e) z₀))

  Deq : (L'₀ : Λ) (c₀ : Cc L'₀) (z₀ : Cz L'₀) (L'' : C'') (e : pL'' L'' ≡ L'₀)
      → DG L'' (tr Cc (sym e) c₀) (tr Cz (sym e) z₀) ≡ DGfix L'₀ (g L'₀ c₀ z₀ (L'' , e))
  Deq .(pL'' L'') c₀ z₀ L'' refl = rep L'' c₀ z₀

  fac : (L''₁ L''₂ : C'') (q : pL'' L''₁ ≡ pL'' L''₂) (c : Cc (pL'' L''₁)) (z : Cz (pL'' L''₁))
      → DG L''₁ c z → DG L''₂ (tr Cc q c) (tr Cz q z)
  fac L''₁ L''₂ q c z d =
    tr (λ X → X) (sym (Deq (pL'' L''₂) (tr Cc q c) (tr Cz q z) L''₂ refl))
       (tr (DGfix (pL'' L''₂)) (const (pL'' L''₂) (g (pL'' L''₂) (tr Cc q c) (tr Cz q z)) (L''₁ , q) (L''₂ , refl))
           (tr (λ X → X) (Deq (pL'' L''₂) (tr Cc q c) (tr Cz q z) L''₁ q)
               (tr2 (DG L''₁) (sym (trη Cc q c)) (sym (trη Cz q z)) d)))

------------------------------------------------------------------------
-- The simplicial model at level j+1 in the label-face presentation moves
-- along paths of pL'', if DG does and InvH is built over pL''.

module LFfac (k : ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) (S : StepSᵀ k (T ,ᵉ P)) (st : State k T)
  (C'' : Set₁) (pL' : C'' → StepP.C' P)
  (DG : (L'' : C'') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
      → StepS.CS' S (pL' L'') n (≤p h) → StepS.CS' S (pL' L'') (suc k) ≤r → Set)
  (InvH₀ : (L' : StepP.C' P) {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
         → Kp0.At.CS₊ k T P S st L' n hn → Kp0.At.CS₊ k T P S st L' (suc m) (≤s hm) → Set)
  (dgFac : (L''₁ L''₂ : C'') (q : pL' L''₁ ≡ pL' L''₂) (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
           (c : StepS.CS' S (pL' L''₁) n (≤p h)) (z : StepS.CS' S (pL' L''₁) (suc k) ≤r)
         → DG L''₁ n h θ c z
         → DG L''₂ n h θ (tr (λ L' → StepS.CS' S L' n (≤p h)) q c) (tr (λ L' → StepS.CS' S L' (suc k) ≤r) q z))
  where

  open StepP P using () renaming (C' to Λ)

  CS₊ : Λ → (n : ℕᵉ) → suc k ≤ᵉ n → Set
  CS₊ = Kp0.At.CS₊ k T P S st

  CSt : Λ → (n : ℕᵉ) → suc k ≤ᵉ n → Set
  CSt = StepS.CS' S

  toA' : (L' : Λ) (n : ℕᵉ) (h : suc k ≤ᵉ n) → CSt L' n h ≃ CS₊ L' n h
  toA' = Kp0.At.toA' k T P S st

  restr' : (L' : Λ) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) → CS₊ L' n hn → CS₊ L' m hm
  restr' = Ph2.O.restr' k T P S st

  InvLF : (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
        → CS₊ (pL' L'') n hn → CS₊ (pL' L'') m hm → Set
  InvLF = Kp0.At.LFK.LF.Inv k T P S st C'' pL' DG (λ L'' → InvH₀ (pL' L''))

  -- J-lemmas, outer arguments first.
  restrTr : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) {L'₁ L'₂ : Λ} (q : L'₁ ≡ L'₂)
            (y : CS₊ L'₁ n hn) (y' : CS₊ L'₁ m hm)
          → restr' L'₁ ψ hm hn y ≡ y' → restr' L'₂ ψ hm hn (tr (λ L' → CS₊ L' n hn) q y) ≡ tr (λ L' → CS₊ L' m hm) q y'
  restrTr ψ hm hn refl y y' e = e

  invTr : {n : ℕᵉ} (h : suc k ≤ᵉ n) {L'₁ L'₂ : Λ} (q : L'₁ ≡ L'₂) (y : CS₊ L'₁ n h)
        → tr (λ L' → CSt L' n h) q (inv (toA' L'₁ n h) y) ≡ inv (toA' L'₂ n h) (tr (λ L' → CS₊ L' n h) q y)
  invTr h refl y = refl

  trsTr : {n : ℕᵉ} {a b : suc k ≤ᵉ n} (r : a IdG.≡ˢ b) {L'₁ L'₂ : Λ} (q : L'₁ ≡ L'₂) (y : CS₊ L'₁ n a)
        → tr (λ L' → CS₊ L' n b) q (IdG.trˢ (CS₊ L'₁ n) r y) ≡ IdG.trˢ (CS₊ L'₂ n) r (tr (λ L' → CS₊ L' n a) q y)
  trsTr r refl y = refl

  invHTr : {m n : ℕᵉ} (ψ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) {L'₁ L'₂ : Λ} (q : L'₁ ≡ L'₂)
           (y : CS₊ L'₁ n hn) (y' : CS₊ L'₁ (suc m) (≤s hm))
         → InvH₀ L'₁ ψ hm hn y y' → InvH₀ L'₂ ψ hm hn (tr (λ L' → CS₊ L' n hn) q y) (tr (λ L' → CS₊ L' (suc m) (≤s hm)) q y')
  invHTr ψ hm hn refl y y' u = u

  -- (P1) in Coherence.Transfer.Step05's form.
  fac : (L''₁ L''₂ : C'') (q : pL' L''₁ ≡ pL' L''₂) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
        (y : CS₊ (pL' L''₁) n hn) (y' : CS₊ (pL' L''₁) m hm)
      → InvLF L''₁ ψ hm hn y y' → InvLF L''₂ ψ hm hn (tr (λ L' → CS₊ L' n hn) q y) (tr (λ L' → CS₊ L' m hm) q y')
  fac L''₁ L''₂ q ψ ≤r ≤r y y' e = restrTr ψ ≤r ≤r q y y' e
  fac L''₁ L''₂ q {n = suc n} ψ ≤r (≤s hn) y y' d =
    tr2 (DG L''₂ (suc n) (IdG.up hn) ψ)
        (invTr (≤p (IdG.up hn)) q (IdG.trˢ (CS₊ (pL' L''₁) (suc n)) (IdG.pu hn) y)
         ∙ ap (inv (toA' (pL' L''₂) (suc n) (≤p (IdG.up hn)))) (trsTr (IdG.pu hn) q y))
        (invTr ≤r q y')
        (dgFac L''₁ L''₂ q (suc n) (IdG.up hn) ψ
               (inv (toA' (pL' L''₁) (suc n) (≤p (IdG.up hn))) (IdG.trˢ (CS₊ (pL' L''₁) (suc n)) (IdG.pu hn) y))
               (inv (toA' (pL' L''₁) (suc k) ≤r) y') d)
  fac L''₁ L''₂ q ψ (≤s hm) hn y y' u = invHTr ψ hm hn q y y' u
