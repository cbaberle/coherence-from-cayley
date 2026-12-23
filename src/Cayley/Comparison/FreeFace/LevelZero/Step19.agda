{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Given a point of V that does not read the cell, and a path to it, (H1) at
-- one word follows from its statement with the data read at that point.
--
-- LevelZero.Step07.Chain.datPt is the chain leaf's (datum , point) pair at a
-- level-0 cell: rd̂, the identity step's datum over V at ⟦ dX ⟧ δ, and the
-- free face's point.  rd̂ reads the cell through ⟦ dX ⟧ᴿ δᵣ.  Along a path
-- pv : ⟦ dX ⟧ᴿ δᵣ ≡ vᵣ, LevelZero.TransportGeneric.GenB.TrC moves the datum
-- to the one at vᵣ (rdV) and the point along it (ptV); here the pair moves
-- with them:
--
--   pairV     generic (any model, ρ, pieces): TrG.liftE's pair is
--             TrC.liftV's pair along pv (by J on pv; at a variable ρ the
--             comparison is cheap);
--   ChainV.datV
--             at a level-0 cell (the cell a variable), for every vᵣ and pv,
--             LevelZero.Step07.Chain.datPt is TrC.liftV's pair at vᵣ;
--   kcore0V   KCore0 g π X ι from a, e : SL0 ≃ IdPt a, a V-point vr c at
--             every cell c, and for every rest part Y, at the cell
--             spl⁻¹ (X , Y), a path pv and a path from TrC.liftV's pair
--             (rdV , fst ptV z) to (a , e of eR0's value).
--
-- With vr built from the top part X, rdV no longer reads the rest part.  The
-- pairs are read off the equivalences' codomains by
-- LevelZero.Step07.codPair, never restated; the module arguments are spelled
-- as LevelZero.Step07's.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step19 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩ ; cc)
open import Cayley.Correctness.Translation.Generic using (module IdTr)
open import Cayley.Correctness.Translation.Kernel using (homT)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; bodyα)
open import Cayley.Correctness.Translation.Tower using (tower ; module Next)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.FreeFace.Slots as LV
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt)
open import Cayley.Comparison.Support.LevelZero.Body using (V ; dX ; yV ; xV ; cV ; wxV ; wcV)
import Cayley.Comparison.Support.LevelZero.Transport as LevelZeroTransport
open import Cayley.Comparison.Support.LevelZero.Transport using (sV ; tV ; ŝV ; t̂V ; eK ; e')
open import Cayley.Comparison.Support.LevelZero.TransportGeneric using (module GenB)
import Cayley.Comparison.FreeFace.LevelZero.Step07 as G0
open import Cayley.Comparison.FreeFace.LevelZero.Step07 using (codPair)

------------------------------------------------------------------------
-- Generic: the pair moves along pv.

module PairC {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
             (Q : Ob → ⊤ → Set)
             (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
             (φ : (a b c : Ob) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open OmegaF Q tt using (ΩC ; ΩS)
  open GenB H m Q F φ using (GrG ; module TrG ; module TrC)

  pairV : {X Y : Con} (ρ : Sub X Y) {K' : Ty X} (C' : Ty (X ▷ K'))
          {A : Ty Y} (T : Ty (Y ▷ A)) (s t : Tm Y A)
          (ŝ : Tm Y (T [ ⟨ s ⟩ ]T)) (t̂ : Tm Y (T [ ⟨ t ⟩ ]T)) (gA : GrG T)
          (eK : K' ≈ Id A s t [ ρ ]T) (e' : C' ≈ IdTr.IdT T s t ŝ t̂ [ ρ ↑ ∘ cc eK ]T)
          {δ₁ : I₁.⟦ X ⟧C} {δ₂ : I₂.⟦ X ⟧C} (δᵣ : ⟦ X ⟧Cᴿ δ₁ δ₂) (δω : ΩC X δ₂)
          (z₁ : I₁.⟦ K' ⟧T δ₁) (l₁ : I₁.⟦ C' ⟧T (δ₁ , z₁))
          (z : TrG.CmpPt ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁)
          (vᵣ : ⟦ Y ⟧Cᴿ (I₁.⟦ ρ ⟧S δ₁) (I₂.⟦ ρ ⟧S δ₂)) (pv : ⟦ ρ ⟧Sᴿ δᵣ ≡ vᵣ)
        → codPair (TrG.liftE ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ z)
        ≡ codPair (TrC.liftV ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ vᵣ pv z)
  pairV ρ C' T s t ŝ t̂ gA eK e' δᵣ δω z₁ l₁ z vᵣ refl = refl

------------------------------------------------------------------------
-- At the chain leaf of a level-0 cell, in LevelZero.Step07's names.

module L0V (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtC (t : LV.Lv.AtD.A.Sm.Ftop k n hn' X' F' φ' hM) (p : LV.Lv.AtD.A.Sm.φtop k n hn' X' F' φ' hM t)
               (ρs : LV.Lv.AtD.A.Sm.AtTop.R1c k n hn' X' F' φ' hM t p) (λs : LV.Lv.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM k (LV.Lv.AtD.A.Sm.gs k n hn' X' F' φ' hM)) where

      module AtG (θ : Δ₊ (suc M) n) (tz : LV.Lv.AtD.A.Tp.Ftop k n hn' X' F' φ' hM) (pz : LV.Lv.AtD.A.Tp.φtop k n hn' X' F' φ' hM tz)
                 (q : FaceModels.AtTheta.Qθ k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM) t tz)
                 (rz : LV.Lv.AtD.A.Tp.AtTop.R1c k n hn' X' F' φ' hM tz pz) where

        -- The module arguments exactly as LevelZero.Step07 spells them.
        module TRM = LevelZeroTransport.Tr (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                                  (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        module GB = GenB (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                         (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        module PC = PairC (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                          (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        open RelModel (FaceGraphs.Grθ M n θ) (RCo.Fam (Ob (suc (suc M))) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))) (FaceGraphs.Grθ-comp M n θ)
                      (RCo.famcomp (Ob (suc (suc M))) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        open OmegaF (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) tt using (ΩS ; Ωt)

        -- At a level-0 cell (π ranges over Pc (suc zero), so the cell is a
        -- variable), for every V-point vᵣ over ⟦ dX ⟧ δ and path pv from
        -- ⟦ dX ⟧ᴿ δᵣ: the chain leaf's pair is TrC.liftV's.  The chain's
        -- points are LevelZero.Step07.Chain's, by their full names; the
        -- arguments are written inline.
        module ChainV (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
                      (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))
                      (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero) where

          datV : (vᵣ : ⟦ V ⟧Cᴿ (I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)))
                                 (I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))))
                 (pv : ⟦ dX ⟧Sᴿ {I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)}
                                {I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)}
                                (⟦ Next.κ (tower zero) ⟧Sᴿ {G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                           {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                           (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                       ≡ vᵣ)
               → G0.L0G.AtD.AtC.AtG.Chain.datPt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι
               ≡ codPair (GB.TrC.liftV dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V TRM.grV eK e'
                            {I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)}
                            {I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)}
                            (⟦ Next.κ (tower zero) ⟧Sᴿ {G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                       {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                       (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                            (ΩS (Next.κ (tower zero)) {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                      (G0.L0G.AtD.AtC.AtG.Chain.wω k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                            (I₁.⟦ Next.u (tower zero) ⟧t (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                            (G0.L0G.AtD.AtC.AtG.Chain.π₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)
                            vᵣ pv
                            (I₂.⟦ Next.u (tower zero) ⟧t (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)
                            , ⟦ Next.u (tower zero) ⟧tᴿ {G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                       {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                       (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)
                            , Ωt (Next.u (tower zero)) {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                       (G0.L0G.AtD.AtC.AtG.Chain.wω k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)))
          datV vᵣ pv =
            PC.pairV dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V TRM.grV eK e'
                     {I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)}
                     {I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)}
                     (⟦ Next.κ (tower zero) ⟧Sᴿ {G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                     (ΩS (Next.κ (tower zero)) {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                               (G0.L0G.AtD.AtC.AtG.Chain.wω k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                     (I₁.⟦ Next.u (tower zero) ⟧t (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                     (G0.L0G.AtD.AtC.AtG.Chain.π₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)
                     (I₂.⟦ Next.u (tower zero) ⟧t (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)
                     , ⟦ Next.u (tower zero) ⟧tᴿ {G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι)
                     , Ωt (Next.u (tower zero)) {G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι}
                                                (G0.L0G.AtD.AtC.AtG.Chain.wω k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π ι))
                     vᵣ pv

        --------------------------------------------------------------
        -- KCore0 from a, e, a V-point at every cell, and for every rest
        -- part Y a path pv at the cell spl⁻¹ (X , Y) and a path from
        -- TrC.liftV's pair there to (a , the free face's value through
        -- eR0).  vᵣ is quantified over the cell (built from X, it reads no
        -- rest part); pv and the last path only at spl⁻¹ (X , Y).

        kcore0V : (g : G0.L0G.AtD.AtC.AtG.Gk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc zero)))
                  (π : G0.L0G.AtD.AtC.AtG.Pck k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (G0.L0G.AtD.AtC.AtG.prk k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g)))
                  (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (ι : G0.L0G.AtD.AtC.AtG.UM.U.Ix k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero) (a : IdArg)
                  (e : G0.L0G.AtD.AtC.AtG.SL0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι ≃ IdPt a)
                  (vr : (c : LV.Lv.AtD.AtC.AtG.G.V.TTT.Ac k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → ⟦ V ⟧Cᴿ (I₁.⟦ dX ⟧S (I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , c) ι))) (I₂.⟦ dX ⟧S (I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , c) ι))))
                  (pv : (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) → ⟦ dX ⟧Sᴿ {(I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι))} {(I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι))} (⟦ Next.κ (tower zero) ⟧Sᴿ {(G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} {(G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)) ≡ vr (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)))
                → ((Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                   → codPair (GB.TrC.liftV dX (𝒞T bodyα) (homT {a = xV} {b = cV} id yV wxV wcV) sV tV ŝV t̂V TRM.grV eK e' {(I₁.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι))} {(I₂.⟦ Next.κ (tower zero) ⟧S (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι))} (⟦ Next.κ (tower zero) ⟧Sᴿ {(G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} {(G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)) (ΩS (Next.κ (tower zero)) {(G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} (G0.L0G.AtD.AtC.AtG.Chain.wω k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)) (I₁.⟦ Next.u (tower zero) ⟧t (G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)) (G0.L0G.AtD.AtC.AtG.Chain.π₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι) (vr (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) (pv Y) (I₂.⟦ Next.u (tower zero) ⟧t (G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι) , ⟦ Next.u (tower zero) ⟧tᴿ {(G0.L0G.AtD.AtC.AtG.Chain.w₁ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} {(G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} (G0.L0G.AtD.AtC.AtG.Chain.wᵣ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι) , Ωt (Next.u (tower zero)) {(G0.L0G.AtD.AtC.AtG.Chain.w₂ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)} (G0.L0G.AtD.AtC.AtG.Chain.wω k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι)))
                   ≡ (a , (fst e (fst (G0.L0G.AtD.AtC.AtG.eR0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι))))
                → G0.L0G.AtD.AtC.AtG.KCore0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι
        kcore0V g π X ι a e vr pv qp =
          G0.L0G.AtD.AtC.AtG.kcore0 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz g π X ι a e
            (λ Y → ChainV.datV g (π , (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) ι (vr (inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y))) (pv Y) ∙ qp Y)
