{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (R2) in degree 2, at level 0: the big cone's words through the triangles
-- are the product, over the triangles θ, of the words of the model at θ.
--
-- This is where the explicit low degrees meet the general step (the joint).
-- What is proved is
--
--   r2J-pf : Joint.Split.R2J
--
-- Both sides are Π-types of path equations of the same shape:
--
--   big side   TopParts.JointBigSide.bigE, at any top data t', p';
--   labels     labT: at t', p' = labE (t, p, w), the equations are the
--              ⊤⊤-models' on the nose (opaque unfolding of Assembly.Labels's
--              labE: t' fzero θ = x_θ, p' fzero (fsuc c) g θ = q_θ c g,
--              t' and p' at fsuc are t and p), with θ moved outermost;
--   ⊤⊤ side   Joint.FreeFace.AtΘ.AtV.ΘE₀ backwards, at each θ.
--
-- It needs no coherence between peels: at level 0
-- the leaves read no lower cells, so the two sides meet at the leaves,
-- where the triangle label with its path from x_θ is a singleton (the
-- big fat cone) as ⊤ is (the ⊤⊤-model's), φT agrees with φTT through
-- H2ff (happly ∘ funext), and the source associators are paths in sets.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.Joint where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (zero ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.Labels as Lab
import Cayley.Comparison.Assembly.Joint.Split as JS
open JS using (R2J)
import Cayley.Comparison.Naturality.TopParts.JointBigSide as Big

module AtData (m : ℕ) (hm : H.M zero < m) (Xs : H.Sp.ObS zero → Set) (Fs : H.Sp.SmallF zero Xs)
              (φs : H.Sp.Smallφ zero Xs Fs) where

  open JS.AtData m hm Xs Fs φs
  open Big.AtData m hm Xs Fs φs using (module A ; BigT ; bigE)

  -- The ⊤⊤-models' equations (ΘE₀'s codomain), θ outermost.
  TTT : (t : LB.TS.Ftop) (p : LB.TS.φtop t) (w : WT t) → Set
  TTT t p w = (θ : Δ₊ (suc (suc zero)) m) (b c : Ob (suc zero)) (g : SL.Δ≤ (suc zero) b c) (f : LB.G1.Gr fzero (fsuc b))
            → φtx (fst (w θ)) b c g f ≡ A.pu* θ t p (Ftx (fst (w θ))) (snd (w θ)) b c g f

  -- At the reassembled labels, the big side's equations are the
  -- ⊤⊤-models', with θ moved outermost.
  opaque
    unfolding Lab.labE

    labT : (t : LB.TS.Ftop) (p : LB.TS.φtop t) (w : WT t)
         → BigT (fst (fst LB.labE (t , p , w))) (snd (fst LB.labE (t , p , w))) ≃ TTT t p w
    labT t p w = (λ k θ b c g f → k b c g f θ)
               , qinv→isEquiv (λ k b c g f θ → k θ b c g f) (λ _ → refl) (λ _ → refl)

  r2T : R2T
  r2T t p w π =
      bigE (fst (fst LB.labE (t , p , w))) (snd (fst LB.labE (t , p , w))) π
    ● labT t p w
    ● Π-fib (λ θ → ≃-sym (A.AtV.ΘE₀ θ t p (Ftx (fst (w θ))) (φtx (fst (w θ))) (snd (w θ))))

r2J-pf : R2J
r2J-pf m hm Xs Fs φs = AtData.r2T m hm Xs Fs φs
