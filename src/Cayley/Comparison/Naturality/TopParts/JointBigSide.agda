{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- In degree 2, at level 0, the big cone's words through the triangles are a
-- Π-type of path equations.
--
-- This is the big side of (R2) at the joint (TopParts.Joint).  The words are
-- Joint.Split.AtData.S2B.Top2, with second object fsuc fzero, at any top
-- data t', p':
--
--   bigE : S2B.Top2 t' p' zero g⊤ π
--        ≃ ((b c : Ob 1) (g) (f) (θ : Δ₊ 2 m)
--           → H2 (φs …) (t' fzero θ)
--             ≡ sym (p' fzero …)
--               ∙ (ap (t' …) αΔ ∙ (p' … ∙ ap (F g) (p' fzero …))))
--
-- as Joint.FreeFace.ΘE₀ does for the ⊤⊤-models: the words whose second or
-- first letter is empty split off (ΠF2; here by degrees, as m > 2); the
-- fat cone over the root world ⊤ contracted (FCcontr); each square at
-- the thin cone a path from the value of φs at θ's label t' fzero θ
-- (Joint.Square.sqThinE), with the other three sides read through H2ff
-- (φT is a double funext of p' at the top) and the source associator
-- moved to Gr|θ's (αΔ; paths in the set Δ₊).  The letter θ into the
-- triangles is kept (the ⊤⊤-model's is ⊤).
--
-- Generic in t', p': labE is not unfolded here (TopParts.Joint does that).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.JointBigSide where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-contr)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; <-trans ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Δ₊-isSet)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl ; deg-bound)
open import Cayley.Correctness.Translation.Words using (zero ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.Cones as SC
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.Joint.Split as JS
open import Cayley.Comparison.Assembly.Joint.Square using (module SqG ; FCcontr ; H2ff ; post∙E ; Π-isContr ; empty-isContr)
import Cayley.Comparison.Assembly.Joint.FreeFace as JPH1
open JPH1 using (ΠF2)

module AtData (m : ℕ) (hm : H.M zero < m) (Xs : H.Sp.ObS zero → Set) (Fs : H.Sp.SmallF zero Xs)
              (φs : H.Sp.Smallφ zero Xs Fs) where

  open JS.AtData m hm Xs Fs φs

  -- The ⊤⊤-models' generic part (for Gr|θ's associator αΔ).
  module A (θ : Δ₊ (suc (suc zero)) m) = JPH1.AtΘ m θ LB.X LB.F LB.φ

  -- The squares of the big model at top data t', p'.
  module SQ (t' : Bg.Ftop) (p' : Bg.φtop t') =
    SqG GrB (ConeGraphs.Gr-comp (SC.M zero) m) Bg.Q⊤ (Bg.FT t') (Bg.φT t' p')

  -- The target: at each word θ → f → g through the triangles, a path
  -- from φs's value at θ's label to the composite of p' around it.
  BigT : (t' : Bg.Ftop) → Bg.φtop t' → Set
  BigT t' p' =
    (b c : Ob (suc zero)) (g : SL.Δ≤ (suc zero) b c) (f : GrB (fsuc fzero) (fsuc (fsuc b))) (θ : Δ₊ (suc (suc zero)) m)
    → happly (happly (φs fzero (fsuc b) (fsuc c) g f) tt) (t' fzero θ)
    ≡ sym (p' fzero (fsuc c) (Δ₊-comp f g) θ)
      ∙ (ap (λ v → t' (fsuc c) v) (A.αΔ θ b c g f)
         ∙ (p' (fsuc b) (fsuc c) g (Δ₊-comp θ f) ∙ ap (LB.F b c g tt) (p' fzero (fsuc b) f θ)))

  private
    -- No letter from the triangles to the top or to themselves, and none
    -- from the vertices or edges to the top or to the triangles.
    e0 : GrB (fsuc fzero) fzero → ⊥
    e0 f = <-irrefl (<-trans hm (snd (snd f)))

    e1 : GrB (fsuc fzero) (fsuc fzero) → ⊥
    e1 f = <-irrefl (snd (snd f))

    eC0 : (b : Ob (suc zero)) → GrB (fsuc (fsuc b)) fzero → ⊥
    eC0 b g = <-irrefl (<-trans hm (<-trans (snd (snd g)) (deg-bound (suc zero) b)))

    eC1 : (b : Ob (suc zero)) → GrB (fsuc (fsuc b)) (fsuc fzero) → ⊥
    eC1 b g = <-irrefl (<-trans (snd (snd g)) (deg-bound (suc zero) b))

  bigE : (t' : Bg.Ftop) (p' : Bg.φtop t') (π : ⊤) → S2B.Top2 t' p' zero Bg.g⊤ π ≃ BigT t' p'
  bigE t' p' π =
      ΠF2 (Π-isContr (λ c → Π-isContr (λ g → empty-isContr (λ f → e0 f))))
          (Π-isContr (λ c → Π-isContr (λ g → empty-isContr (λ f → e1 f))))
    ● Π-fib (λ b →
          ΠF2 (empty-isContr (λ g → eC0 b g)) (empty-isContr (λ g → eC1 b g))
        ● Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ θ →
              Π-contr (FCcontr (Bg.FT t' (fsuc (fsuc b)) (fsuc (fsuc c)) g)
                               (Bg.FT t' (fsuc fzero) (fsuc (fsuc b)) f)
                               (Bg.FT t' fzero (fsuc fzero) θ))
            ● SQ.sqThinE t' p' (snd (fst Bg.g⊤)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero θ tt
            ● post∙E (SQ.πstar≡ t' p' (snd (fst Bg.g⊤)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero θ tt
                        (H2ff (λ (_ : ⊤) (_ : ⊤) → p' fzero (fsuc c) (Δ₊-comp f g) θ) tt tt)
                        (H2ff (λ (_ : ⊤) (_ : ⊤) → p' (fsuc b) (fsuc c) g (Δ₊-comp θ f)) tt tt)
                        (H2ff (λ (_ : ⊤) (_ : ⊤) → p' fzero (fsuc b) f θ) tt tt)
                        (Δ₊-isSet _ _ _ _ (snd (fst Bg.g⊤) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero θ)
                                          (A.αΔ θ b c g f))))))))
