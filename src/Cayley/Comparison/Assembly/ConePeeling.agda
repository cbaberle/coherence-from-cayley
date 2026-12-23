{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The second peel: the cells of a cone are the cells of the smaller cone
-- and, for each new face, the cells that pass through that face.
--
-- The big cone has the faces of [n] of dimension ≤ M + 1, over the graph Gr
-- (M+1) n (Assembly.Cones (suc k), for data X', F', φ' of degrees ≤ M + 1
-- with cells λ'').  The small cone has those of dimension ≤ M, over Gr M n
-- (Assembly.Cones k, for the restricted data with cells λs).  The words of
-- the big cone split by their second object (Assembly.SecondObject), and the
-- ones through a face θ are read in a model of their own, the ⊤⊤-model at θ
-- (Assembly.FaceModels).
--
-- Every telescope is a cone's top telescope (Tops, with the last level
-- separately), never a whole model along the inclusion.  It is written
-- shifted, with each level's family over the base at that level
-- (Assembly.PeelingTails), so that a cone's cells are Σ (P k g) (A k g) on
-- the nose.
--
--   Sml          c's top telescope (the small cone at labels t, p);
--   Big          the big cone's top telescope at labels t', p', split by
--                second object: Top2 (through the faces θ of dimension
--                M + 1) and TopR (the rest);
--   Th.Mod       for a face θ with label x and layer-0 paths q, the
--                ⊤⊤-model's top telescope (after its first peel against
--                the ⊤-model of x's cone, TopModel M (M+1) at the values
--                of the top face maps at x), split by second object:
--                Top2 (through ι) and TopR (the cone c);
--   Th.Θ         its top parts over c's cells: the data through θ, the last
--                two levels included (Assembly.PeelingTails.Tail.Final);
--   cellsB2      the big cone's cells ≃ Σ (μ : c's cells). (θ : Δ₊ (M+1) n)
--                → Θ θ μ (Assembly.PeelingTails.EvalTail.B1T).
--
-- The hypotheses, all at the given point (Assembly.ConeStepBase quantifies
-- them): (R1) says that the rest part of a peel is the smaller cone, and
-- (R2) that its top part is a product over the faces.
--   (R1)  hX, rX, cX: the big cone's TopR is c's level, at level k c's
--         last level, at level k + 1 contractible; hT, h⊤, r⊤: the
--         ⊤⊤-model's non-top-rooted part is the ⊤-model of x's cone, and
--         its TopR is c's level, at level k c's last level;
--   (R2)  g2, q2, f2: the big cone's Top2 is the product over θ of the
--         ⊤⊤-models' Top2 at the point evaluated at θ, at every level.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.Assembly.ConePeeling (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-base)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.Cones as Cones
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.Labels as Labels
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
open import Cayley.Comparison.Assembly.Peeling using (module Peel)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Assembly.PeelingTails using (module Tail ; module EvalTail)

M : ℕ
M = CayleySide.N k

module CSm = Cones k
module CBg = Cones (suc k)
module TTk = FaceModels k

-- The data of degrees ≤ M + 1, and a top degree n > M + 1.
module AtData (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
  -- the proof of M < M + 1 at which the cones of the top simplices are taken
  (hM : M < suc M) where

  module LB = Labels M n hn' X' F' φ'
  open LB using (X ; F ; φ ; hn ; Qθ ; LabS ; labE) public

  module Bg = CBg.AtL n hn' X' F' φ'
  module Sm = CSm.AtL n hn X F φ
  module Tp = CSm.AtL (suc M) hM X F φ
  module G1 = ConeGraphs M (suc M)

  -- The values of the top face maps at a top simplex: the labels and
  -- paths of its cone (Assembly.PeelingInstance.Models.AtX.Ftx, φtx).
  Ftx : X' fzero → Tp.Ftop
  Ftx x b h = F' fzero (fsuc b) h tt x

  φtx : (x : X' fzero) → Tp.φtop (Ftx x)
  φtx x b c g f = happly (happly (φ' fzero (fsuc b) (fsuc c) g f) tt) x

  -- The cone of a top simplex x (n = M + 1), at its labels Ftx x.
  module U (x : X' fzero) = Tp.AtTop (Ftx x) (φtx x)

  ----------------------------------------------------------------------
  -- At the small cone's labels t, p, its (R1) ρs, and the small cells λs.

  module AtTP (t : Sm.Ftop) (p : Sm.φtop t) (ρs : Sm.AtTop.R1c t p) (λs : Sm.TS.Pc k Sm.gs) where

    module SA = Sm.AtTop t p

    -- c's top telescope, shifted.
    module Sml where
      G : ℕᵉ → Set
      G i = Σ (Sm.B⊤.G (suc i)) (λ g → Σ (Sm.BS.G i) (λ gs → Σ (SA.PC.R1 i (Sm.B⊤.pr i g) gs) (λ _ → Sm.TS.Pc i gs)))

      pr : (i : ℕᵉ) → G (suc i) → G i
      pr i (g , gs , h , λ') = Sm.B⊤.pr (suc i) g , Sm.BS.pr i gs , fst h , fst λ'

      P : (i : ℕᵉ) → G i → Set
      P i (g , gs , h , λ') = SA.PC.Tops i (Sm.B⊤.pr i g) gs h λ'

      A : (i : ℕᵉ) (g : G i) → P i g → Set
      A i (g , gs , h , λ') τ = SA.T⊤.Top i g (inv (SA.PC.E i (Sm.B⊤.pr i g) gs h) (λ' , τ))

      st : (i : ℕᵉ) (g : G (suc i)) → P (suc i) g ≃ Σ (P i (pr i g)) (A i (pr i g))
      st i g = ≃-refl

      z : (g : G zero) → P zero g ≃ ⊤
      z g = ≃-refl

      -- The base of c's cells: its cells are Σ (P k top) (A k top).
      -- Opaque, with the identification cellsS (refl inside).
      opaque
        top : G k
        top = Sm.g⊤ , Sm.gs , fst ρs , λs

        cellsS : SA.Cells ρs λs ≃ Σ (P k top) (A k top)
        cellsS = ≃-refl

    ----------------------------------------------------------------------
    -- The ⊤⊤-model at a face θ, with label x and layer-0 paths q.

    module Th (θ : Δ₊ (suc M) n) (x : X' fzero) (q : Qθ θ t x) where

      module V = TTk.AtTheta.AtValues n θ X F φ t p (Ftx x) (φtx x) q
      module PT = Peel V.BTT.G V.BTT.pr Tp.B⊤.G Tp.B⊤.pr V.TTT.Pc V.TTT.Ac V.TTT.stc V.TTT.zc
                       (U.T⊤.Pc x) (U.T⊤.Ac x) (U.T⊤.stc x) (U.T⊤.zc x) V.TTT.Top V.TTT.Rest V.TTT.spl
      module S2 = Sec (Ob (suc (suc M))) (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT
                      finDec fzero (fsuc fzero)

      -- The first peel's (R1), by name (opaque: its unfolding exposes
      -- the Cayley side's base point gTT).
      opaque
        R1T : Set
        R1T = PT.R1 (suc k) (V.BTT.pr (suc k) V.gTT) Tp.g⊤

      -- Its top telescope after the first peel, shifted.
      module Mod where
        G : ℕᵉ → Set
        G i = Σ (V.BTT.G (suc i)) (λ g → Σ (Tp.B⊤.G i) (λ gs → Σ (PT.R1 i (V.BTT.pr i g) gs) (λ _ → U.T⊤.Pc x i gs)))

        -- Opaque, so that the per-face families compare by name when
        -- reached through two module paths (D and the evaluation): their
        -- unfoldings expose the Cayley side's base points.
        opaque
          unfolding R1T
          pr : (i : ℕᵉ) → G (suc i) → G i
          pr i (g , gs , h , λ') = V.BTT.pr (suc i) g , Tp.B⊤.pr i gs , fst h , fst λ'

          P : (i : ℕᵉ) → G i → Set
          P i (g , gs , h , λ') = PT.Tops i (V.BTT.pr i g) gs h λ'

          pt : (i : ℕᵉ) (g : G i) → P i g → V.TTT.Pc i (V.BTT.pr i (fst g))
          pt i (g , gs , h , λ') τ = inv (PT.E i (V.BTT.pr i g) gs h) (λ' , τ)

          A : (i : ℕᵉ) (g : G i) → P i g → Set
          A i g τ = V.TTT.Top i (fst g) (pt i g τ)

          st : (i : ℕᵉ) (g : G (suc i)) → P (suc i) g ≃ Σ (P i (pr i g)) (A i (pr i g))
          st i g = ≃-refl

          z : (g : G zero) → P zero g ≃ ⊤
          z g = ≃-refl

          Top Rest : (i : ℕᵉ) (g : G i) → P i g → Set
          Top  i g τ = S2.Top2 i (fst g) (pt i g τ)
          Rest i g τ = S2.TopR i (fst g) (pt i g τ)

          spl : (i : ℕᵉ) (g : G i) (τ : P i g) → A i g τ ≃ (Top i g τ × Rest i g τ)
          spl i g τ = S2.sec2 i (fst g) (pt i g τ)

          -- The base at the top, from the first peel's (R1) and the point
          -- of the ⊤-model of x's cone.
          top : R1T → U.T⊤.Pc x (suc k) Tp.g⊤ → G (suc k)
          top hT λu = V.gTT , Tp.g⊤ , hT , λu

      module T = Tail Mod.G Mod.pr Sml.G Sml.pr Mod.P Mod.A Mod.st Mod.z Sml.P Sml.A Sml.st Sml.z
                      Mod.Top Mod.Rest Mod.spl

      -- The data through θ over c's cells μ: the ⊤⊤-model's top parts
      -- through ι, at every level, the last two included.
      Θ : (hT : R1T) (λu : U.T⊤.Pc x (suc k) Tp.g⊤)
          (h⊤ : T.R1 k (Mod.pr k (Mod.top hT λu)) Sml.top) (r⊤ : T.RL k (Mod.pr k (Mod.top hT λu)) Sml.top h⊤)
        → Σ (Sml.P k Sml.top) (Sml.A k Sml.top) → Set
      Θ hT λu h⊤ r⊤ = T.Final k (Mod.top hT λu) Sml.top h⊤ r⊤

    ----------------------------------------------------------------------
    -- The big cone at the labels reassembled from (t, p) and, at each
    -- face θ of dimension M + 1, a label and its layer-0 paths.

    module AtW (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (Qθ θ t)) (ρb : Bg.AtTop.R1c (fst (fst labE (t , p , w))) (snd (fst labE (t , p , w))))
               (λb : Bg.TS.Pc (suc k) Bg.gs) where

      t' : Bg.Ftop
      t' = fst (fst labE (t , p , w))

      p' : Bg.φtop t'
      p' = snd (fst labE (t , p , w))

      module BA = Bg.AtTop t' p'
      module S2 = Sec (Ob (suc (suc M))) (ConeGraphs.Gr (suc M) n) (ConeGraphs.Gr-comp (suc M) n) Bg.Q⊤ (Bg.FT t') (Bg.φT t' p')
                      finDec fzero (fsuc fzero)

      module Big where
        G : ℕᵉ → Set
        G i = Σ (Bg.B⊤.G (suc i)) (λ g → Σ (Bg.BS.G i) (λ gs → Σ (BA.PC.R1 i (Bg.B⊤.pr i g) gs) (λ _ → Bg.TS.Pc i gs)))

        pr : (i : ℕᵉ) → G (suc i) → G i
        pr i (g , gs , h , λ') = Bg.B⊤.pr (suc i) g , Bg.BS.pr i gs , fst h , fst λ'

        P : (i : ℕᵉ) → G i → Set
        P i (g , gs , h , λ') = BA.PC.Tops i (Bg.B⊤.pr i g) gs h λ'

        pt : (i : ℕᵉ) (g : G i) → P i g → BA.T⊤.Pc i (Bg.B⊤.pr i (fst g))
        pt i (g , gs , h , λ') τ = inv (BA.PC.E i (Bg.B⊤.pr i g) gs h) (λ' , τ)

        A : (i : ℕᵉ) (g : G i) → P i g → Set
        A i g τ = BA.T⊤.Top i (fst g) (pt i g τ)

        st : (i : ℕᵉ) (g : G (suc i)) → P (suc i) g ≃ Σ (P i (pr i g)) (A i (pr i g))
        st i g = ≃-refl

        z : (g : G zero) → P zero g ≃ ⊤
        z g = ≃-refl

        Top Rest : (i : ℕᵉ) (g : G i) → P i g → Set
        Top  i g τ = S2.Top2 i (fst g) (pt i g τ)
        Rest i g τ = S2.TopR i (fst g) (pt i g τ)

        spl : (i : ℕᵉ) (g : G i) (τ : P i g) → A i g τ ≃ (Top i g τ × Rest i g τ)
        spl i g τ = S2.sec2 i (fst g) (pt i g τ)

        opaque
          top : G (suc k)
          top = Bg.g⊤ , Bg.gs , fst ρb , λb

          cellsB : BA.Cells ρb λb ≃ Σ (P (suc k) top) (A (suc k) top)
          cellsB = ≃-refl

      -- The per-face models of the big cone, at the labels in w.
      module W (θ : Δ₊ (suc M) n) = Th θ (fst (w θ)) (snd (w θ))

      module ET = EvalTail (Δ₊ (suc M) n) Sml.G Sml.pr Sml.P Sml.A Sml.st Sml.z
                           Big.G Big.pr Big.P Big.A Big.st Big.z Big.Top Big.Rest Big.spl
                           (λ θ → W.Mod.G θ) (λ θ → W.Mod.pr θ) (λ θ → W.Mod.P θ) (λ θ → W.Mod.A θ)
                           (λ θ → W.Mod.st θ) (λ θ → W.Mod.z θ)
                           (λ θ → W.Mod.Top θ) (λ θ → W.Mod.Rest θ) (λ θ → W.Mod.spl θ)

      -- The second peel of the cells: the big cone's cells are c's cells
      -- with, over them, the data through every face θ of dimension M + 1.
      module Cells (hT : (θ : Δ₊ (suc M) n) → W.R1T θ)
                   (λu : (θ : Δ₊ (suc M) n) → U.T⊤.Pc (fst (w θ)) (suc k) Tp.g⊤) where

        -- The per-face bases at the top, and below.
        gT : (θ : Δ₊ (suc M) n) → W.Mod.G θ (suc k)
        gT θ = W.Mod.top θ (hT θ) (λu θ)

        gT' : (θ : Δ₊ (suc M) n) → W.Mod.G θ k
        gT' θ = W.Mod.pr θ k (gT θ)

        module Hyp
          -- (R1)
          (hX : ET.TX.R1 k (Big.pr k Big.top) Sml.top)
          (rX : ET.TX.RL k (Big.pr k Big.top) Sml.top hX)
          (cX : (π : Big.P (suc k) Big.top) → isContr (Big.Rest (suc k) Big.top π))
          (h⊤ : (θ : Δ₊ (suc M) n) → ET.T⊤.R1 θ k (gT' θ) Sml.top)
          (r⊤ : (θ : Δ₊ (suc M) n) → ET.T⊤.RL θ k (gT' θ) Sml.top (h⊤ θ))
          -- (R2)
          (g2 : ET.EI.R2 k (Big.pr k Big.top) gT' Sml.top hX h⊤)
          (q2 : ET.R2L k (Big.pr k Big.top) gT' Sml.top hX h⊤ g2)
          (f2 : ET.R2F k Big.top gT Sml.top hX h⊤ rX r⊤ g2 q2) where

          cellsB2 : BA.Cells ρb λb
                  ≃ Σ (SA.Cells ρs λs)
                      (λ μ → (θ : Δ₊ (suc M) n) → ET.T⊤.Final θ k (gT θ) Sml.top (h⊤ θ) (r⊤ θ) (fst Sml.cellsS μ))
          cellsB2 = Big.cellsB ● ET.B1T k Big.top gT Sml.top hX h⊤ rX r⊤ cX g2 q2 f2
                  ● ≃-sym (Σ-base Sml.cellsS (λ μ → (θ : Δ₊ (suc M) n) → ET.T⊤.Final θ k (gT θ) Sml.top (h⊤ θ) (r⊤ θ) μ))
