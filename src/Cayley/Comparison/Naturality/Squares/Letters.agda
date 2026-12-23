{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The arrows of the two triangles of models that make up the square of the
-- second peel at a face.
--
-- At a face θ, with the small cone's labels t, p, the label cone's labels
-- tz, pz, and the paths q (as in RestParts.FaceInstance), there are four
-- categories of elements, and the square L → U → T, L → c → T commutes:
--
--   L   the lower data (RestParts.Tower.Tower's small model, the restriction
--       to fsuc, of the label cone's ⊤-model: TU.Ms; of the small
--       cone's: TC.Ms; the two agree after unfolding);
--   U   the label cone's ⊤-model over Gr M (M + 1)   (TU.Mb);
--   c   the small cone's ⊤-model over Gr M n          (TC.Mb);
--   T   the ⊤⊤-model over Gr|θ                        (HI.T.Mb).
--
--   j       c → T, along jF (Squares.ConeRestriction): eWj, eHj, μj by cases
--           on the objects, as RestParts.FaceInstance's embedding U → T over
--           fsuc: the identity wherever both graphs have letters (Gr M n and
--           Gr|θ agree along jF on the nose, and so do the face maps, the
--           top's included: both spell φ by the same funext), the
--           equivalence of empty types into the top; noSecT: a letter of
--           Gr|θ into sec comes from the top;
--   RJ      Squares.ConeRestriction.ResJ at j;
--   S₁₃     the shared 1→3 letter relation along L → T (fsuc ∘ fsuc):
--           the identity path, since both composites L → U → T and
--           L → c → T are (fsuc (fsuc a) , w) on objects and ≃-refl on
--           letters; Sm₁₃ is refl.
--   TlA, TlB  the ternary letter relations p₁₂ ∙ p₂₃ ≡ p₁₃ of the
--           triangles L → U → T and L → c → T, with closure under
--           composition (Tlm), composites (TlC), quotients (TlD), and the
--           1→2 relation functional (F1S): Squares.Composites.SqPi's letter
--           hypotheses.  At L's objects every letter map is ≃-refl, so
--           all of them are singletons.
--
-- The two "nothing maps into fzero" proofs of RestParts.Tower.Tower's
-- instances are parameters (nIc, nIU), as in TopParts.Inclusion:
-- RestParts.Main.r1N binds them in a where block, and unification supplies
-- them at the use.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.Letters where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Fin ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.FaceRelation as KTh
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
open import Cayley.Comparison.Naturality.RestParts.Tower using (module Tower)
open import Cayley.Comparison.Naturality.Squares.ConeRestriction using (jF ; module ResJ)
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HTI
open HTI using (emptyE)

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module KD = KTh.AtD k n hn' X' F' φ' hM
    module A = KD.A
    module GN = ConeGraphs M n
    module G1 = ConeGraphs M (suc M)

    module AtTh (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz)
                (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIU : (a : Ob (suc M)) → G1.Gr a fzero → ⊥) where

      module HI = HTI.Sp.AtD.AtTh k n hn' X' F' φ' hM t p θ tz pz q

      -- The towers of the two cones (as RestParts.Main.r1N spells them).
      module TC = Tower {M} GN.Gr GN.Gr-comp GN.Gr-isSet A.Sm.Q⊤ (A.Sm.FT t) (A.Sm.φT t p) nIc
      module TU = Tower {M} G1.Gr G1.Gr-comp G1.Gr-isSet A.Tp.Q⊤ (A.Tp.FT tz) (A.Tp.φT tz pz) nIU

      QT : Ob (suc (suc M)) → ⊤ → Set
      QT = FaceModels.AtTheta.QTT k n θ A.X A.F A.φ

      ------------------------------------------------------------------
      -- j : c → T.

      eWj : (a : Fin (suc (suc M))) → A.Sm.Q⊤ a tt ≃ QT (jF a) tt
      eWj fzero    = ≃-refl
      eWj (fsuc a) = ≃-refl

      ιj : TC.Mb.∫Ob → HI.T.Mb.∫Ob
      ιj o = jF (fst o) , fst (eWj (fst o)) (snd o)

      eHj : (x y : TC.Mb.∫Ob) → TC.Mb.∫H x y ≃ HI.T.Mb.∫H (ιj x) (ιj y)
      eHj (fzero , w)  (fzero , w')  = emptyE (λ z → nIc fzero (fst z)) (λ z → fst z)
      eHj (fzero , w)  (fsuc b , w') = ≃-refl
      eHj (fsuc a , w) (fzero , w')  = emptyE (λ z → nIc (fsuc a) (fst z)) (λ z → fst z)
      eHj (fsuc a , w) (fsuc b , w') = ≃-refl

      μj : (x y z : TC.Mb.∫Ob) (g : TC.Mb.∫H y z) (f : TC.Mb.∫H x y)
         → fst (eHj x z) (TC.Mb.∫m x y z g f) ≡ HI.T.Mb.∫m (ιj x) (ιj y) (ιj z) (fst (eHj y z) g) (fst (eHj x y) f)
      μj x               (fzero , w₂)  (fzero , w₃)  g f = ⊥-elim (nIc fzero (fst g))
      μj x               (fsuc b , w₂) (fzero , w₃)  g f = ⊥-elim (nIc (fsuc b) (fst g))
      μj (fzero , w₁)    (fzero , w₂)  (fsuc c , w₃) g f = ⊥-elim (nIc fzero (fst f))
      μj (fsuc a , w₁)   (fzero , w₂)  (fsuc c , w₃) g f = ⊥-elim (nIc (fsuc a) (fst f))
      μj (fzero , w₁)    (fsuc b , w₂) (fsuc c , w₃) g f = refl
      μj (fsuc a , w₁)   (fsuc b , w₂) (fsuc c , w₃) g f = refl

      -- Only the top maps into sec.
      noSecT : (x d : HI.T.Mb.∫Ob) → fst d ≡ fsuc fzero → HI.T.Mb.∫H x d → fst x ≡ fzero
      noSecT (fzero , w)  d e h = refl
      noSecT (fsuc a , w) d e h = ⊥-elim (HI.GT.noTop a (tr (HI.GT.Grθ (fsuc a)) e (fst h)))

      module RJ = ResJ {suc M} (λ a → QT a tt) (λ a → A.Sm.Q⊤ a tt) eWj HI.T.Mb.∫H HI.T.Mb.∫m TC.Mb.∫H TC.Mb.∫m
                       eHj μj HI.T.noIn∫ noSecT

      ------------------------------------------------------------------
      -- The shared 1→3 letter relation, L → T over fsuc ∘ fsuc.

      ι₁₃ : TU.Ms.∫Ob → HI.T.Mb.∫Ob
      ι₁₃ a = HI.TE.R.ι (TU.R.ι a)

      S₁₃ : (a b : TU.Ms.∫Ob) → TU.Ms.∫H a b → HI.T.Mb.∫H (ι₁₃ a) (ι₁₃ b) → Set
      S₁₃ a b u u' = u ≡ u'

      Sm₁₃ : (a b c : TU.Ms.∫Ob) {g' : TU.Ms.∫H b c} {g : HI.T.Mb.∫H (ι₁₃ b) (ι₁₃ c)}
             {f' : TU.Ms.∫H a b} {f : HI.T.Mb.∫H (ι₁₃ a) (ι₁₃ b)}
           → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (TU.Ms.∫m a b c g' f') (HI.T.Mb.∫m (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) g f)
      Sm₁₃ a b c refl refl = refl

      ------------------------------------------------------------------
      -- Triangle A: L → U → T.

      TlA : (a b : TU.Ms.∫Ob) → Tri (TU.R.S a b) (HI.TE.R.S (TU.R.ι a) (TU.R.ι b)) (S₁₃ a b)
      TlA a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TlmA : (a b c : TU.Ms.∫Ob) {g₁ : TU.Ms.∫H b c} {g₂ : TU.Mb.∫H (TU.R.ι b) (TU.R.ι c)} {g₃ : HI.T.Mb.∫H (ι₁₃ b) (ι₁₃ c)}
             {f₁ : TU.Ms.∫H a b} {f₂ : TU.Mb.∫H (TU.R.ι a) (TU.R.ι b)} {f₃ : HI.T.Mb.∫H (ι₁₃ a) (ι₁₃ b)}
             {g₁₂ : TU.R.S b c g₁ g₂} {g₂₃ : HI.TE.R.S (TU.R.ι b) (TU.R.ι c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
             {f₁₂ : TU.R.S a b f₁ f₂} {f₂₃ : HI.TE.R.S (TU.R.ι a) (TU.R.ι b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
           → TlA b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → TlA a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
           → TlA a c (TU.Ms.∫m a b c g₁ f₁) (TU.Mb.∫m (TU.R.ι a) (TU.R.ι b) (TU.R.ι c) g₂ f₂)
                 (HI.T.Mb.∫m (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) g₃ f₃)
                 (TU.R.Sm a b c g₁₂ f₁₂) (HI.TE.R.Sm (TU.R.ι a) (TU.R.ι b) (TU.R.ι c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)
      TlmA a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TlCA : (a b : TU.Ms.∫Ob) → C13 (TlA a b)
      TlCA a b u₁ u₂ u₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TlDA : (a b : TU.Ms.∫Ob) → D23 (TlA a b)
      TlDA a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      F1SA : (a b : TU.Ms.∫Ob) (u₁ : TU.Ms.∫H a b) → isContr (Σ (TU.Mb.∫H (TU.R.ι a) (TU.R.ι b)) (TU.R.S a b u₁))
      F1SA a b u₁ = singl-contr u₁

      ------------------------------------------------------------------
      -- Triangle B: L → c → T, with the same 1→3 side.

      TlB : (a b : TC.Ms.∫Ob) → Tri (TC.R.S a b) (RJ.S (TC.R.ι a) (TC.R.ι b)) (S₁₃ a b)
      TlB a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TlmB : (a b c : TC.Ms.∫Ob) {g₁ : TC.Ms.∫H b c} {g₂ : TC.Mb.∫H (TC.R.ι b) (TC.R.ι c)} {g₃ : HI.T.Mb.∫H (ι₁₃ b) (ι₁₃ c)}
             {f₁ : TC.Ms.∫H a b} {f₂ : TC.Mb.∫H (TC.R.ι a) (TC.R.ι b)} {f₃ : HI.T.Mb.∫H (ι₁₃ a) (ι₁₃ b)}
             {g₁₂ : TC.R.S b c g₁ g₂} {g₂₃ : RJ.S (TC.R.ι b) (TC.R.ι c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
             {f₁₂ : TC.R.S a b f₁ f₂} {f₂₃ : RJ.S (TC.R.ι a) (TC.R.ι b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
           → TlB b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → TlB a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
           → TlB a c (TC.Ms.∫m a b c g₁ f₁) (TC.Mb.∫m (TC.R.ι a) (TC.R.ι b) (TC.R.ι c) g₂ f₂)
                 (HI.T.Mb.∫m (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) g₃ f₃)
                 (TC.R.Sm a b c g₁₂ f₁₂) (RJ.Sm (TC.R.ι a) (TC.R.ι b) (TC.R.ι c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)
      TlmB a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TlCB : (a b : TC.Ms.∫Ob) → C13 (TlB a b)
      TlCB a b u₁ u₂ u₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TlDB : (a b : TC.Ms.∫Ob) → D23 (TlB a b)
      TlDB a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      F1SB : (a b : TC.Ms.∫Ob) (u₁ : TC.Ms.∫H a b) → isContr (Σ (TC.Mb.∫H (TC.R.ι a) (TC.R.ι b)) (TC.R.S a b u₁))
      F1SB a b u₁ = singl-contr u₁
