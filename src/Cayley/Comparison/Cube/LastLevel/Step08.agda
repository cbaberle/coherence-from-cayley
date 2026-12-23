{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Lemmas for the last level: long words can start only at the top object,
-- and the inverse of the last peel returns the rest part it was given.
--
--   finCase  case split on a Fin (suc N), keeping the equation;
--   LowRoot.lowAbs   no word of length Lvl.m (tower k) over a graph mapping
--            into Assembly.ConeGraphs.Gr M n (M = 2 + ⌈ k ⌉) is rooted at an
--            object over fsuc: the root's rank exceeds ⌈ Lvl.m (tower k)
--            ⌉ + 1 = M (Lower.Step03.RootRank), while the objects over fsuc
--            have rank deg M y ≤ M (RestParts.LastLevel.restContr's argument
--            at Squares.Division's uncurried words);
--   relocTr  a relation moved along a path of partner pairs (u ≡ v in a
--            Σ-type, as SecondPeel.BigTower.TowerX.relRB moves it) carries a
--            function F of it to the transport of F along the path's
--            first component (path induction);
--   trSnd, TailLast.lastTop   the last peel's inverse read back: the small
--            side's last level snd μ is the last relation r at the big
--            cell's rest part, moved along the small half of the peel's ε';
--            lastTopᵒ is the same with an opaque ε'.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.LastLevel.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Fin ; fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; deg ; deg-bound)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.Squares.Division as Dv
open import Cayley.Comparison.Coherence.Lower.Step03 using (module RootRank ; noBetween)
open import Cayley.Comparison.Naturality.RestParts.LastLevel using (levJ-⌈⌉)
open import Cayley.Foundations.Equivalences using (ε' ; ×-equiv ; trE)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ε'ᵒ ; ε'ᵒ-β)
import Cayley.Comparison.Assembly.PeelingTails as PeelingTails

finCase : {N : ℕ} {A : Set} (x : Fin (suc N)) → (x ≡ fzero → A) → ((y : Fin N) → x ≡ fsuc y → A) → A
finCase fzero    f g = f refl
finCase (fsuc y) f g = g y refl

------------------------------------------------------------------------
-- The lower roots are absurd at the last level.

module LowRoot (k : ℕᵉ) (n : ℕ) (hn : suc (suc ⌈ k ⌉) < n)
               {Ob' : Set} (fo : Ob' → Ob (suc (suc (suc ⌈ k ⌉))))
               (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c)
               (hf : (x y : Ob') → H x y → ConeGraphs.Gr (suc (suc ⌈ k ⌉)) n (fo x) (fo y)) where

  rk : Ob' → ℕ
  rk x = ConeGraphs.rank (suc (suc ⌈ k ⌉)) n (fo x)

  rk< : (x y : Ob') → H x y → rk y < rk x
  rk< x y h = ConeGraphs.NoLongs.rank-< (suc (suc ⌈ k ⌉)) n hn (fo x) (fo y) (hf x y h)

  lowAbs : {Γ : Con} (γ : Interp.⟦_⟧C H m Γ) (w : Dv.Words.Wd H m (Lvl.m (tower k)) γ) (y : Ob (suc (suc ⌈ k ⌉)))
         → fo (Dv.Words.root H m (Lvl.m (tower k)) γ w) ≡ fsuc y → ⊥
  lowAbs γ w y e =
    noBetween (suc (suc ⌈ k ⌉)) (deg (suc (suc ⌈ k ⌉)) y)
      (tr (λ a → a < deg (suc (suc ⌈ k ⌉)) y) (ap suc (levJ-⌈⌉ (suc k)))
          (tr (λ a → suc ⌈ Lvl.m (tower k) ⌉ < ConeGraphs.rank (suc (suc ⌈ k ⌉)) n a) e
              (RootRank.rootRk H m rk rk< (Lvl.m (tower k)) γ w)))
      (deg-bound (suc (suc ⌈ k ⌉)) y)

------------------------------------------------------------------------
-- Moving a relation along a path of pairs.

module _ {A : Set} {B : A → Set} (C : A → Set) {X : Set} (f : (a : A) → B a → X) (R : X → Set)
         (F : (a : A) (b : B a) → R (f a b) → C a) where

  relocTr : {u v : Σ A B} (P : u ≡ v) (r : R (f (fst u) (snd u)))
          → tr C (ap fst P) (F (fst u) (snd u) r) ≡ F (fst v) (snd v) (tr (λ z → R (f (fst z) (snd z))) P r)
  relocTr refl r = refl

------------------------------------------------------------------------
-- The last peel's inverse, read back: the small side's last level is
-- the last relation r at the big cell's rest part, moved along the
-- small half of the peel's ε (Assembly.PeelingTails.Tail.E1, whose inverse moves
-- it back along Σ-base's ε').

trSnd : {A : Set} {T As : A → Set} {Tp : (a : A) → T a → Set} (B : Σ A T → Set) {x x' : Σ A T} (q : x ≡ x')
        (t : B x') (s : As (fst x'))
      → tr As (ap fst q) (snd (tr (λ μ → B μ × As (fst μ)) (sym q) (t , s))) ≡ s
trSnd B refl t s = refl

module TailLast
  (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
  (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i (prb i g)))
  (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs i) → Ps i g → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i (prs i g)))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  (Top Rest : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
  (spl : (i : ℕᵉ) (g : Gb i) (π : Pb i g) → Ab i g π ≃ (Top i g π × Rest i g π))
  where

  open PeelingTails.Tail Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl

  lastTop : (k : ℕᵉ) (gb : Gb k) (gs : Gs k) (h : R1 k gb gs) (r : RL k gb gs h)
            (μ : Σ (Ps k gs) (As k gs)) (w : Last k gb gs h μ)
          → snd μ ≡ tr (As k gs) (ap fst (ε' (E k gb gs h) (fst μ , fst w)))
                       (fst (r (fst (inv (E1 k gb gs h r) (μ , w))))
                            (snd (fst (spl k gb (fst (inv (E1 k gb gs h r) (μ , w)))) (snd (inv (E1 k gb gs h r) (μ , w))))))
  lastTop k gb gs h r μ w =
    sym ( ap (λ v → tr (As k gs) (ap fst (ε' (E k gb gs h) (fst μ , fst w))) (fst (r (inv (E k gb gs h) (fst μ , fst w))) (snd v)))
             (inv-ε (spl k gb (inv (E k gb gs h) (fst μ , fst w))) z)
        ∙ ap (tr (As k gs) (ap fst (ε' (E k gb gs h) (fst μ , fst w)))) (inv-ε (r (inv (E k gb gs h) (fst μ , fst w))) (snd y))
        ∙ trSnd {Tp = λ _ _ → ⊤} (λ μ' → Top k gb (inv (E k gb gs h) μ')) (ε' (E k gb gs h) (fst μ , fst w)) (snd w) (snd μ) )
    where
      y : Top k gb (inv (E k gb gs h) (fst (E k gb gs h) (inv (E k gb gs h) (fst μ , fst w))))
        × As k gs (fst (fst (E k gb gs h) (inv (E k gb gs h) (fst μ , fst w))))
      y = tr (λ μ' → Top k gb (inv (E k gb gs h) μ') × As k gs (fst μ')) (sym (ε' (E k gb gs h) (fst μ , fst w))) (snd w , snd μ)
      z : Top k gb (inv (E k gb gs h) (fst μ , fst w)) × Rest k gb (inv (E k gb gs h) (fst μ , fst w))
      z = inv (×-equiv (trE (Top k gb) (sym (inv-η (E k gb gs h) (inv (E k gb gs h) (fst μ , fst w))))) (r (inv (E k gb gs h) (fst μ , fst w)))) y

  -- The same with the opaque ε'ᵒ, which conversion compares by its
  -- arguments.
  lastTopᵒ : (k : ℕᵉ) (gb : Gb k) (gs : Gs k) (h : R1 k gb gs) (r : RL k gb gs h)
             (μ : Σ (Ps k gs) (As k gs)) (w : Last k gb gs h μ)
           → snd μ ≡ tr (As k gs) (ap fst (ε'ᵒ (E k gb gs h) (fst μ , fst w)))
                        (fst (r (fst (inv (E1 k gb gs h r) (μ , w))))
                             (snd (fst (spl k gb (fst (inv (E1 k gb gs h r) (μ , w)))) (snd (inv (E1 k gb gs h r) (μ , w))))))
  lastTopᵒ k gb gs h r μ w =
      lastTop k gb gs h r μ w
    ∙ ap (λ q → tr (As k gs) (ap fst q)
                   (fst (r (fst (inv (E1 k gb gs h r) (μ , w))))
                        (snd (fst (spl k gb (fst (inv (E1 k gb gs h r) (μ , w)))) (snd (inv (E1 k gb gs h r) (μ , w)))))))
         (sym (ε'ᵒ-β (E k gb gs h) (fst μ , fst w)))
