{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For any notion of free face, (H1) at a layer of the relation at a face
-- follows from its statement at the model of the face; used at level 0.
--
-- FreeFace.Slots does this above level 0, for the lifts of
-- Assembly.SupportForms.  At level 0 the package (Arg, PtA, LiftA) is
-- LevelZero.Statement's (IdArg, IdPt, IdLift).
--
--   GENi P i g   Generic.Step05.TT.GENTP for the package P at the ⊤⊤ model's
--                level i over the base g (FreeFace.Statement.GENT i at one
--                g, for any package);
--   lvlObP       the slot of H1Tw (suc i) (Assembly.LayeredRelation.Sup),
--                Θ's level i + 1 over the label cone's level-i top cell:
--                from the first peel's (R1) split at level i (SplitAt) and
--                GENi;
--   topObP       the top slot, likewise at level k;
--   lvlOb0, topOb0   at level 0, with (IdArg, IdPt, IdLift).
--
-- FreeFace.Slots's step1 and step2 (Θ's top level unfolded to Top2 at the
-- first peel's inverse, and the point replaced by (u₀, cell), (τ₀, t₀)) are
-- used as they are; only the last step differs (Generic.Step05).  What
-- remains at level 0 is GENi (IdArg, IdPt, IdLift) zero g, which
-- LevelZero.Step24 proves.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Comparison.DependentSide.Layers using (Pt)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.FreeFace.Slots as LV
open import Cayley.Comparison.FreeFace.Generic.Step05 using (module TT)
open import Cayley.Comparison.Support.LevelZero.Statement using (LiftFormP ; IdArg ; IdPt ; IdLift)

lfCongP : {ℓa : Level} {Arg : Set ℓa} {PtA : Arg → Set} {LiftA : (a : Arg) → PtA a → Set} {A₀ : Set} {B B' : A₀ → Set}
        → ((a : A₀) → B' a ≃ B a) → LiftFormP Arg PtA LiftA A₀ B' → LiftFormP Arg PtA LiftA A₀ B
lfCongP f (I , δ , eA , eB) = I , δ , eA , (λ a → ≃-sym (f a) ● eB a)

module L0 (k : ℕᵉ) where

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

        -- The generic core at level i over the ⊤⊤ base g, for a package.
        GENi : {ℓa : Level} (Arg : Set ℓa) (PtA : Arg → Set) (LiftA : (a : Arg) → PtA a → Set)
               (i : ℕᵉ) (g : LV.Lv.AtD.AtC.AtG.G.V.BTT.G k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc i))) → Set (lsuc lzero ⊔ ℓa)
        GENi Arg PtA LiftA i g =
          TT.GENTP Arg PtA LiftA
            (LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
            (LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
            (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
            (LV.Lv.AtD.AtC.AtG.SP.SecR k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
            (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
            (λ π c → LV.Lv.AtD.AtC.AtG.G.S2.Top2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g (π , c))

        --------------------------------------------------------------
        -- A level i below the top.

        module LOP (i : ℕᵉ) (gb : LV.Lv.AtD.A.Tp.B⊤.G k n hn' X' F' φ' hM (suc i)) (gs : LV.Lv.AtD.A.Tp.BS.G k n hn' X' F' φ' hM (suc i))
                   (h : LV.Lv.AtD.AtC.AtG.G.U.PC.R1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) gb gs)
                   (λ' : LV.Lv.AtD.A.Tp.TS.Pc k n hn' X' F' φ' hM (suc i) gs) (g : LV.Lv.AtD.AtC.AtG.G.V.BTT.G k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc (suc i)))
                   (hV : LV.Lv.AtD.AtC.AtG.G.PT.R1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g) gb)
                   (gc : LV.Lv.AtD.AtC.C.P.Sml.G k n hn' X' F' φ' hM t p ρs λs (suc i)) (μ : LV.Lv.AtD.AtC.C.P.Sml.P k n hn' X' F' φ' hM t p ρs λs (suc i) gc)
                   (ws : LV.Lv.AtD.AtC.AtG.G.Stp k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) ((g , gb , hV , gc) , gs , h , λ'))
                   (π : Pt ⌈ i ⌉ (LV.Lv.AtD.AtC.AtG.G.LY.layT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM i gb) (LV.Lv.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM i gs) (fst h)
                                    (fst (fst (LV.Lv.AtD.A.Tp.TS.stc k n hn' X' F' φ' hM i gs) λ'))))
                   (τ : LV.Lv.AtD.AtC.AtG.G.Tops⁺ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i ((LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g , LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM i gb , fst hV ,
                                                       LV.Lv.AtD.AtC.C.P.Sml.pr k n hn' X' F' φ' hM t p ρs λs i gc) ,
                                                      LV.Lv.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM i gs , fst h , fst (fst (LV.Lv.AtD.A.Tp.TS.stc k n hn' X' F' φ' hM i gs) λ'))
                                    (fst ws) (fst (fst (LV.Lv.AtD.AtC.C.P.Sml.st k n hn' X' F' φ' hM t p ρs λs i gc) μ))
                                    (LV.Lv.AtD.AtC.AtG.G.τAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM i gb) (LV.Lv.AtD.A.Tp.BS.pr k n hn' X' F' φ' hM i gs) (fst h)
                                                         (fst (fst (LV.Lv.AtD.A.Tp.TS.stc k n hn' X' F' φ' hM i gs) λ')) π)) where

          opaque
            unfolding LV.Lv.AtD.AtC.AtG.LO.τ₂

            lvlObP : {ℓa : Level} (Arg : Set ℓa) (PtA : Arg → Set) (LiftA : (a : Arg) → PtA a → Set)
                   → LV.Lv.AtD.AtC.AtG.SP.SplitAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g) gb (fst hV) (snd hV)
                   → GENi Arg PtA LiftA i g
                   → LiftFormP Arg PtA LiftA (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb (LV.Lv.AtD.AtC.AtG.LO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ))
                                             (LV.Lv.AtD.AtC.AtG.LO.B k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ)
            lvlObP Arg PtA LiftA spA gen =
              lfCongP {Arg = Arg} {PtA = PtA} {LiftA = LiftA} (λ a → ≃-sym (LV.Lv.AtD.AtC.AtG.LO.step1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ a ● LV.Lv.AtD.AtC.AtG.LO.step2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ a))
                (TT.Lab.Fam.lf Arg PtA LiftA
                   (LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                   (LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                   (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                   (LV.Lv.AtD.AtC.AtG.SP.SecR k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                   (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                   (λ π' c → LV.Lv.AtD.AtC.AtG.G.S2.Top2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g (π' , c))
                   (LV.Lv.AtD.AtC.AtG.G.PT.Tops k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                                                    (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM i gb) (fst hV))
                   (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb) (LV.Lv.AtD.AtC.AtG.G.U.T⊤.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb)
                   (LV.Lv.AtD.AtC.AtG.G.PT.E k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g))
                                                 (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM i gb) (fst hV))
                   (snd hV)
                   (LV.Lv.AtD.AtC.AtG.LO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ) (LV.Lv.AtD.AtC.AtG.LO.τ₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ) (LV.Lv.AtD.AtC.AtG.LO.t₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ)
                   (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb (LV.Lv.AtD.AtC.AtG.LO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ))
                   (LV.Lv.AtD.AtC.AtG.LB.Ea k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' (LV.Lv.AtD.AtC.AtG.LO.τA k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ))
                   (LV.Lv.AtD.AtC.AtG.LB.uc k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' (LV.Lv.AtD.AtC.AtG.LO.τA k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ))
                   (LV.Lv.AtD.AtC.AtG.LB.ptop k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' (LV.Lv.AtD.AtC.AtG.LO.τA k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ))
                   spA gen)

          -- At level 0: LevelZero.Statement's package.
          lvlOb0 : LV.Lv.AtD.AtC.AtG.SP.SplitAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc i) g) gb (fst hV) (snd hV)
                 → GENi IdArg IdPt IdLift i g
                 → LiftFormP IdArg IdPt IdLift (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb (LV.Lv.AtD.AtC.AtG.LO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ))
                                               (LV.Lv.AtD.AtC.AtG.LO.B k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i gb gs h λ' g hV gc μ ws π τ)
          lvlOb0 = lvlObP IdArg IdPt IdLift

        --------------------------------------------------------------
        -- The top cell.

        module LTP (hT : LV.Lv.AtD.AtC.AtG.G.R1T k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (Wt : LV.Lv.AtD.AtC.AtG.G.StT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT)
                   (μ : Σ (LV.Lv.AtD.AtC.C.P.Sml.P k n hn' X' F' φ' hM t p ρs λs k (LV.Lv.AtD.AtC.C.P.Sml.top k n hn' X' F' φ' hM t p ρs λs))
                          (LV.Lv.AtD.AtC.C.P.Sml.A k n hn' X' F' φ' hM t p ρs λs k (LV.Lv.AtD.AtC.C.P.Sml.top k n hn' X' F' φ' hM t p ρs λs)))
                   (π : Pt ⌈ k ⌉ (LV.Lv.AtD.AtC.AtG.G.LY.layT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM))
                                    (LV.Lv.AtD.A.Tp.gs k n hn' X' F' φ' hM) (fst rz) λs))
                   (τ : LV.Lv.AtD.AtC.AtG.G.Tops⁺ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.qT' k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT) (fst Wt) (fst μ)
                          (LV.Lv.AtD.AtC.AtG.G.τAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM))
                                               (LV.Lv.AtD.A.Tp.gs k n hn' X' F' φ' hM) (fst rz) λs π)) where

          opaque
            unfolding LV.Lv.AtD.AtC.AtG.LTO.τ₂

            topObP : {ℓa : Level} (Arg : Set ℓa) (PtA : Arg → Set) (LiftA : (a : Arg) → PtA a → Set)
                   → LV.Lv.AtD.AtC.AtG.SP.SplitAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz))
                                                     (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM) (fst hT) (snd hT)
                   → GENi Arg PtA LiftA k (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
                   → LiftFormP Arg PtA LiftA (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM) (LV.Lv.AtD.AtC.AtG.LTO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                                             (LV.Lv.AtD.AtC.AtG.LTO.B k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ)
            topObP Arg PtA LiftA spA gen =
              lfCongP {Arg = Arg} {PtA = PtA} {LiftA = LiftA} (λ a → ≃-sym (LV.Lv.AtD.AtC.AtG.LTO.step1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ a ● LV.Lv.AtD.AtC.AtG.LTO.step2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ a))
                (TT.Lab.Fam.lf Arg PtA LiftA
                   (LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                   (LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                   (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                   (LV.Lv.AtD.AtC.AtG.SP.SecR k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                   (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                   (λ π' c → LV.Lv.AtD.AtC.AtG.G.S2.Top2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (π' , c))
                   (LV.Lv.AtD.AtC.AtG.G.PT.Tops k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                                                    (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM)) (fst hT))
                   (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM)) (LV.Lv.AtD.AtC.AtG.G.U.T⊤.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM))
                   (LV.Lv.AtD.AtC.AtG.G.PT.E k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)))
                                                 (LV.Lv.AtD.A.Tp.B⊤.pr k n hn' X' F' φ' hM k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM)) (fst hT))
                   (snd hT)
                   (LV.Lv.AtD.AtC.AtG.LTO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ) (LV.Lv.AtD.AtC.AtG.LTO.τ₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ) (LV.Lv.AtD.AtC.AtG.LTO.t₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ)
                   (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM) (LV.Lv.AtD.AtC.AtG.LTO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                   (LV.Lv.AtD.AtC.AtG.LT.Ea k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.LTO.τA k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                   (LV.Lv.AtD.AtC.AtG.LT.uc k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.LTO.τA k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                   (LV.Lv.AtD.AtC.AtG.LT.ptop k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (LV.Lv.AtD.AtC.AtG.LTO.τA k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                   spA gen)

          topOb0 : LV.Lv.AtD.AtC.AtG.SP.SplitAt k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc k) (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz))
                                                (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM) (fst hT) (snd hT)
                 → GENi IdArg IdPt IdLift k (LV.Lv.AtD.AtC.AtG.G.V.gTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
                 → LiftFormP IdArg IdPt IdLift (LV.Lv.AtD.AtC.AtG.G.U.T⊤.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz k (LV.Lv.AtD.A.Tp.g⊤ k n hn' X' F' φ' hM) (LV.Lv.AtD.AtC.AtG.LTO.u₀ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ))
                                               (LV.Lv.AtD.AtC.AtG.LTO.B k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz hT Wt μ π τ)
          topOb0 = topObP IdArg IdPt IdLift
