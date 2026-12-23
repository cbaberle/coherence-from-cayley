{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The general peel applied to the pointwise cells of SST≤ N, with one model
-- for the big data, one for the lower data, and one for each top simplex.
--
-- So (R1) and (R2) become statements about the cells themselves: the words
-- that do not start at the top object form the lower data, and those that do
-- form a product over the top simplices.
--
--   big      the model along F : Δ≤ (M+1) → Fam X (top object fzero);
--   small    the model along F restricted to Δ≤ M (the objects fsuc a;
--            Δ≤ (M+1) (fsuc a) (fsuc b) is Δ≤ M a b on the nose);
--   ⊤ x      the ⊤-model at a top simplex x : X fzero: the top type replaced
--            by the unit, the top face maps by their values at x (F⊤, φ⊤).
--            It is TopModel at n = M + 1, over the graph
--            Assembly.ConeGraphs.Gr M (M+1) (Δ≤ (M+1) on constructor
--            patterns), so the first peel's cone is the cone of
--            Assembly.Cones on the nose;
--   TB, TS, T⊤ x
--            the cells of the three models, as telescopes by level (Tele),
--            each level split by the root of its words:
--            Support.RootedWords's sepE at level 0, Assembly.PeelingLevel's
--            topSplit above;
--   R1B, R1⊤ (R1) the rest part of each level is the small level at the
--            projected point (for the big model and every ⊤-model);
--   E        Assembly.Peeling.Eval at these telescopes: (R2), and the split.
--
-- The face maps and the functoriality witnesses are split in
-- Assembly.LevelZeroSplit, and Assembly.PeelingStep puts the two together.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.PeelingInstance where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; <-trans ; Fin ; fzero ; fsuc)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl ; deg-bound)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax using (Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; fstW ; _▷W_)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.RootedWords using (module Roots ; module Split)
open import Cayley.Comparison.Assembly.PeelingLevel using () renaming (module Peel to B1P)
open import Cayley.Comparison.Assembly.Peeling using (module Eval)

------------------------------------------------------------------------
-- Decidable equality of objects.

private
  fpred : {n : ℕ} → Fin (suc n) → Fin n → Fin n
  fpred fzero    d = d
  fpred (fsuc i) d = i

finDec : {n : ℕ} (i j : Fin n) → Dec (i ≡ j)
finDec fzero    fzero    = yes refl
finDec fzero    (fsuc j) = no (λ ())
finDec (fsuc i) fzero    = no (λ ())
finDec (fsuc i) (fsuc j) with finDec i j
... | yes p = yes (ap fsuc p)
... | no q  = no (λ p → q (ap (λ k → fpred k i) p))

-- The base of the telescope: the source, target and Ω points of the
-- signature context, with their projections.
module Base (Ob' : Set) (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c) (Q : Ob' → ⊤ → Set) where
  module I₁ = Interp H m
  module I₂ = Interp (RCo.Fam Ob' Q) (RCo.famcomp Ob' Q)
  module Ω  = OmegaF Q tt

  G : ℕᵉ → Set
  G i = Σ (I₁.⟦ Γₖ i ⟧C) (λ γ₁ → Σ (I₂.⟦ Γₖ i ⟧C) (λ γ₂ → Ω.ΩC (Γₖ i) γ₂))

  pr : (i : ℕᵉ) → G (suc i) → G i
  pr i g = fst (fst g) , fst (fst (snd g)) , fst (snd (snd g))

-- The telescope of pointwise cells of a model, and its split by root
-- at a chosen top object.
module Tele (Ob' : Set) (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c)
            (Q : Ob' → ⊤ → Set) (F : (a b : Ob') → H a b → RCo.Fam Ob' Q a b)
            (φ : (a b c : Ob') (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ RCo.famcomp Ob' Q a b c (F b c g) (F a b f))
            (dec : (x y : Ob') → Dec (x ≡ y)) (top : Ob') where
  open Base Ob' H m Q using (G ; pr)
  module W  = PtWords H m Q F φ
  module Rt = Roots H m Q F φ
  module Pl = B1P H m Q F φ dec top
  module Sp = Rt.Sep dec top

  Pc : (i : ℕᵉ) → G i → Set
  Pc i g = W.Cellsᴾ i (fst g) (fst (snd g)) (snd (snd g))

  -- The relational point of a pointwise one (the Ω component is read
  -- only at the lower level, so the implicit points are given).
  cpe : (i : ℕᵉ) (g : G (suc i)) → Pc i (pr i g) → _
  cpe i g π = fst (W.CPE i {fst (fst g)} {fst (fst (snd g))} {fst (snd (snd g))}) π

  Ac : (i : ℕᵉ) (g : G (suc i)) → Pc i (pr i g) → Set
  Ac i g π = W.CellP i (cpe i g π) (fst (snd (snd g))) (snd (fst g))

  stc : (i : ℕᵉ) (g : G (suc i)) → Pc (suc i) g ≃ Σ (Pc i (pr i g)) (Ac i g)
  stc i g = ≃-refl

  zc : (g : G zero) → Pc zero g ≃ ⊤
  zc g = ≃-refl

  private
    B₀ : Ty (Γₖ zero ▷W zero)
    B₀ = Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))

  -- The words rooted at the top object, and all others.
  Top Rest : (i : ℕᵉ) (g : G (suc i)) → Pc i (pr i g) → Set
  Top zero    g π = W.SrcL zero B₀ (Rt.RootLeaf zero (Lvl.B (tower zero)) (W.PtLeaf (suc zero) (NC.bodyTw zero)) top)
                           (cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))
  Top (suc n) g π = Pl.AtLevel.TopPart n (cpe (suc n) g π) (fst (snd (snd g))) (snd (fst g))
  Rest zero    g π = Split.Off dec top (λ y →
                       W.SrcL zero B₀ (Rt.RootLeaf zero (Lvl.B (tower zero)) (W.PtLeaf (suc zero) (NC.bodyTw zero)) y)
                              (cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g)))
  Rest (suc n) g π = Pl.AtLevel.RestPart n (cpe (suc n) g π) (fst (snd (snd g))) (snd (fst g))

  spl : (i : ℕᵉ) (g : G (suc i)) (π : Pc i (pr i g)) → Ac i g π ≃ (Top i g π × Rest i g π)
  spl zero    g π = Sp.sepE zero (Lvl.B (tower zero)) (W.PtLeaf (suc zero) (NC.bodyTw zero))
                            (cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))
  spl (suc n) g π = Pl.AtLevel.topSplit n (cpe (suc n) g π) (fst (snd (snd g))) (snd (fst g))

------------------------------------------------------------------------
-- The ⊤-model over Gr M n (Assembly.ConeGraphs): the top type replaced by the
-- unit, the top face maps given as values (Ftop, φtop), over data X, F, φ
-- on Δ≤ M.  The cones over the faces of [n] of dimension ≤ M are its top
-- data; the first peel's ⊤-model at a top simplex x is the case n = M + 1
-- with the values of the top face maps at x.

module TopModel (M n : ℕ) (hn : M < n) (X : Ob M → Set)
                (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
                (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                   → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f)) where

  open ConeGraphs M n using (Gr ; Gr-comp ; module NoLongs)

  Q⊤ : Ob (suc M) → ⊤ → Set
  Q⊤ fzero    _ = ⊤
  Q⊤ (fsuc a) _ = X a

  -- The top data: labels of the faces, and paths from the faces of a
  -- label to the labels of the faces.
  Ftop : Set
  Ftop = (b : Ob M) → Gr fzero (fsuc b) → X b

  φtop : Ftop → Set
  φtop t = (b c : Ob M) (g : SL.Δ≤ M b c) (f : Gr fzero (fsuc b)) → t c (Gr-comp fzero (fsuc b) (fsuc c) g f) ≡ F b c g tt (t b f)

  private
    top-top : Gr fzero fzero → ⊥
    top-top h = <-irrefl (snd (snd h))

    noUp : (a : Ob M) → Gr (fsuc a) fzero → ⊥
    noUp a h = <-irrefl (<-trans (NoLongs.rank-< hn (fsuc a) fzero h) (deg-bound M a))

  FT : Ftop → (a b : Ob (suc M)) → Gr a b → RCo.Fam (Ob (suc M)) Q⊤ a b
  FT t fzero    fzero    h     = ⊥-elim (top-top h)
  FT t fzero    (fsuc b) h u _ = t b h
  FT t (fsuc a) fzero    h     = ⊥-elim (noUp a h)
  FT t (fsuc a) (fsuc b) h     = F a b h

  φT : (t : Ftop) → φtop t → (a b c : Ob (suc M)) (g : Gr b c) (f : Gr a b)
     → FT t a c (Gr-comp a b c g f) ≡ RCo.famcomp (Ob (suc M)) Q⊤ a b c (FT t b c g) (FT t a b f)
  φT t p fzero    fzero    c        g f = ⊥-elim (top-top f)
  φT t p fzero    (fsuc b) fzero    g f = ⊥-elim (noUp b g)
  φT t p fzero    (fsuc b) (fsuc c) g f = funext (λ u → funext (λ _ → p b c g f))
  φT t p (fsuc a) fzero    c        g f = ⊥-elim (noUp a f)
  φT t p (fsuc a) (fsuc b) fzero    g f = ⊥-elim (noUp b g)
  φT t p (fsuc a) (fsuc b) (fsuc c) g f = φ a b c g f

------------------------------------------------------------------------
-- The three models, for a big degree M + 1.

module Models (M : ℕ) where

  module B = SL (suc M)
  module S = SL M

  ObB ObS : Set
  ObB = Ob (suc M)
  ObS = Ob M

  Qof : (ObB → Set) → ObB → ⊤ → Set
  Qof X a _ = X a

  module G = ConeGraphs M (suc M)

  <-suc : (m : ℕ) → m < suc m
  <-suc zero    = z<s
  <-suc (suc m) = s<s (<-suc m)

  ----------------------------------------------------------------------
  -- At a type of simplices X, face maps F, and functoriality φ.

  module AtX (X : ObB → Set)
             (F : (a b : ObB) → B.Δ≤ a b → RCo.Fam ObB (Qof X) a b)
             (φ : (a b c : ObB) (g : B.Δ≤ b c) (f : B.Δ≤ a b)
                → F a c (B.Δ≤-comp a b c g f) ≡ RCo.famcomp ObB (Qof X) a b c (F b c g) (F a b f)) where

    -- The small model: the lower degrees.
    Qs : ObS → ⊤ → Set
    Qs a _ = X (fsuc a)

    Fs : (a b : ObS) → S.Δ≤ a b → RCo.Fam ObS Qs a b
    Fs a b f = F (fsuc a) (fsuc b) f

    φs : (a b c : ObS) (g : S.Δ≤ b c) (f : S.Δ≤ a b)
       → Fs a c (S.Δ≤-comp a b c g f) ≡ RCo.famcomp ObS Qs a b c (Fs b c g) (Fs a b f)
    φs a b c g f = φ (fsuc a) (fsuc b) (fsuc c) g f

    -- The ⊤-model at a top simplex x: TopModel at n = M + 1, with the
    -- values of the top face maps at x.
    module TM = TopModel M (suc M) (<-suc M) (λ a → X (fsuc a)) Fs φs
    open TM using (Q⊤)

    Ftx : X fzero → TM.Ftop
    Ftx x b h = F fzero (fsuc b) h tt x

    φtx : (x : X fzero) → TM.φtop (Ftx x)
    φtx x b c g f = happly (happly (φ fzero (fsuc b) (fsuc c) g f) tt) x

    F⊤ : X fzero → (a b : ObB) → G.Gr a b → RCo.Fam ObB Q⊤ a b
    F⊤ x = TM.FT (Ftx x)

    φ⊤ : (x : X fzero) (a b c : ObB) (g : G.Gr b c) (f : G.Gr a b)
       → F⊤ x a c (G.Gr-comp a b c g f) ≡ RCo.famcomp ObB Q⊤ a b c (F⊤ x b c g) (F⊤ x a b f)
    φ⊤ x = TM.φT (Ftx x) (φtx x)

    module BB = Base ObB B.Δ≤ B.Δ≤-comp (Qof X)
    module BS = Base ObS S.Δ≤ S.Δ≤-comp Qs
    module B⊤ = Base ObB G.Gr G.Gr-comp Q⊤

    module TB = Tele ObB B.Δ≤ B.Δ≤-comp (Qof X) F φ finDec fzero
    module TS = Tele ObS S.Δ≤ S.Δ≤-comp Qs Fs φs finDec fzero
    module T⊤ (x : X fzero) = Tele ObB G.Gr G.Gr-comp Q⊤ (F⊤ x) (φ⊤ x) finDec fzero

    -- (R1) and (R2), and the first peel on the cells, from Assembly.Peeling.
    module E = Eval (X fzero)
                    BS.G BS.pr TS.Pc TS.Ac TS.stc TS.zc
                    BB.G BB.pr TB.Pc TB.Ac TB.stc TB.zc TB.Top TB.Rest TB.spl
                    B⊤.G B⊤.pr (λ x → T⊤.Pc x) (λ x → T⊤.Ac x) (λ x → T⊤.stc x) (λ x → T⊤.zc x)
                    (λ x → T⊤.Top x) (λ x → T⊤.Rest x) (λ x → T⊤.spl x)

    -- (R1) for the big model, below level i, at base points gX (big) and gs
    -- (small).
    R1B : (i : ℕᵉ) → BB.G i → BS.G i → Set
    R1B = E.PX.R1

    -- (R1) for the ⊤-model at x.
    R1⊤ : (x : X fzero) (i : ℕᵉ) → B⊤.G i → BS.G i → Set
    R1⊤ x = E.P⊤.R1 x
