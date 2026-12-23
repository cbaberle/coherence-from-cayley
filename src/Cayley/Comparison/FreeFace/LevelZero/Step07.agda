{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At level 0, the cells rooted at a face and the cells one level up through
-- it are products over words, so (H1) reduces to one word at a time.
--
-- At the closed level 0, two spellings of a level-1 type are expensive to
-- compare.  Assembly.SecondObject.Top2 (suc zero) through
-- FreeFace.Statement's copy of the ⊤⊤-model against the same through
-- Assembly.FaceRelation's ran past 200 s and 22 GB: the module arguments,
-- and with them the relational point cpe, are spelled through different
-- module applications, so the checker unfolds the pentagonator's pointwise
-- reading down to the leaves.  The same happened with
-- Generic.Step06.Unf.At.unfoldTop's spelling against
-- Assembly.SecondObject's.  So every statement here is made in the names of
-- LevelZero.Step01's GENi, and the unfolding of the level-1 cells is proved
-- generically in the tower index (where it is cheap) and only instantiated
-- at zero, never restated.  The implicit points of the relational base are
-- given explicitly (inferring them from ⟦ Γₖ 1 ⟧Cᴿ took 12 s and 12 GB).
--
--   Gk, prk, Pck, cpek, SecRk, Top2k
--               GENi's names, as abbreviations;
--   UM          LevelZero.Step06.UnfM at the ⊤⊤-model (the labels at top and
--               sec, and the letter between them, are ⊤);
--   CLn, eTn    Top2 (suc n') g π ≃ Π ι. CLn …, for any tower index n'
--               with Lvl.m (tower n') ≡ˢ suc j;
--   CL0, eT0    the level-0 chain leaves and unfolding: eTn at zero, zero,
--               reflˢ;
--   SL0, eR0    the level-0 cells rooted at sec, unfolded;
--   KCore0      the core at one word: a datum a : IdArg, SL0 ≃ IdPt a, and
--               for every rest part Y the chain leaf at spl⁻¹ (X , Y) as
--               IdLift a at the value of secOf Y at the word;
--   gen0        GENi IdArg IdPt IdLift zero g from KCore0 at every g, π, X
--               and ι (Generic.Step06.PerWord.gentp; the type is GENi's);
--   Chain.chain0
--               at any level-0 cell (π ranges over Pc (suc zero)), the chain
--               leaf CL0 g π ι is IdLift rd̂ at the point map ptE of the
--               free face's Cmp-point z (Word.Step01.cellG, then
--               LevelZero.Transport.Tr.At.liftE), with rd̂ the identity
--               step's datum over V at ⟦ dX ⟧ (⟦ κ₀ ⟧ wᵣ).  rd̂ still reads
--               the cell.  For KCore0 it is replaced by a datum fixed before
--               the rest part (LevelZero.TransportGeneric.TrC, at a V-point
--               vᵣ built from the top part X), with SL0 ≃ IdPt at that datum
--               and the free face's value matched with eR0's
--               (LevelZero.Step19 and LevelZero.Step20);
--   codPair, liftPathC
--               an equivalence's (datum , point) pair, read off its
--               codomain by unification, and IdLift along a path of pairs;
--   Chain.datPt, Chain.lift0
--               chain0's pair, and the chain leaf as IdLift at any pair it
--               equals;
--   kcore0      KCore0 g π X ι from a, e : SL0 ≃ IdPt a, and for every rest
--               part Y a path from datPt at spl⁻¹ (X , Y) to (a , e of eR0's
--               value) (LevelZero.Step19 reduces it further, along TrC).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_ ; reflˢ)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
import Cayley.Comparison.FreeFace.Slots as LV
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.FreeFace.LevelZero.Step06 using (module UnfM)
open import Cayley.Comparison.FreeFace.Generic.Step06 using (module PerWord)
open import Cayley.Comparison.Support.LevelZero.Statement using (IdArg ; IdPt ; IdLift)
import Cayley.Comparison.FreeFace.LevelZero.Step01 as H1L0
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Correctness.Translation.Tower using (module Next)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Word.Step01 using (module KPt)
import Cayley.Comparison.Support.LevelZero.Transport as LevelZeroTransport

------------------------------------------------------------------------
-- IdLift along a path of (datum , point) pairs.  The pair is read off an
-- equivalence's codomain by unification, never restated: typing the free
-- face's point as the second component of a stated Σ IdArg IdPt compares
-- IdPt at two spellings of the datum.

codPair : {A : Set} {r : IdArg} {z : IdPt r} → A ≃ IdLift r z → Σ IdArg IdPt
codPair {r = r} {z} _ = r , z

liftPathC : {A : Set} {r : IdArg} {z : IdPt r} (E : A ≃ IdLift r z) (a : IdArg) (z' : IdPt a)
          → codPair E ≡ (a , z') → A ≃ IdLift a z'
liftPathC E a z' refl = E

module L0G (k : ℕᵉ) where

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

        --------------------------------------------------------------
        -- GENi's names, as functions (abbreviations that unfold to them).

        Gk : ℕᵉ → Set
        Gk i = LV.Lv.AtD.AtC.AtG.G.V.BTT.G k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i

        prk : (i : ℕᵉ) → Gk (suc i) → Gk i
        prk i g = LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i g

        Pck : (i : ℕᵉ) → Gk i → Set
        Pck i g = LV.Lv.AtD.AtC.AtG.G.V.TTT.Pc k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i g

        cpek : (i : ℕᵉ) (g : Gk (suc i)) → Pck i (prk i g) → _
        cpek i g π = LV.Lv.AtD.AtC.AtG.G.V.TTT.cpe k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i g π

        SecRk : (i : ℕᵉ) (g : Gk (suc i)) → Pck i (prk i g) → Set
        SecRk i g π = LV.Lv.AtD.AtC.AtG.SP.SecR k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i g π

        Top2k : (i : ℕᵉ) (g : Gk (suc i)) → Pck i (prk i g) → Set
        Top2k i g π = LV.Lv.AtD.AtC.AtG.G.S2.Top2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz i g π

        --------------------------------------------------------------
        -- The unfolding package at the ⊤⊤-model.

        module UM = UnfM (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                         (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                         (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
                         (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
                         finDec fzero (fsuc fzero) (tt , λ _ → refl) (tt , λ _ → refl) (tt , λ _ → refl)

        -- The chain leaves, generic in the tower index.
        CLn : (n' j : ℕᵉ) → Lvl.m (tower n') ≡ˢ suc j → (g : Gk (suc (suc n'))) (π : Pck (suc n') (prk (suc n') g))
            → UM.U.Ix j → Set
        CLn n' j e g π ι =
          UM.AtN.CLn n' {fst (fst g)} {fst (fst (snd g))} (cpek (suc n') g π) (fst (snd (snd g))) j e (snd (fst g)) ι

        eTn : (n' j : ℕᵉ) (e : Lvl.m (tower n') ≡ˢ suc j) (g : Gk (suc (suc n'))) (π : Pck (suc n') (prk (suc n') g))
            → Top2k (suc n') g π ≃ ((ι : UM.U.Ix j) → CLn n' j e g π ι)
        eTn n' j e g π =
          UM.AtN.unfoldTopN n' {fst (fst g)} {fst (fst (snd g))} (cpek (suc n') g π) (fst (snd (snd g))) j e (snd (fst g))

        -- At level 0.
        CL0 : (g : Gk (suc (suc zero))) (π : Pck (suc zero) (prk (suc zero) g)) → UM.U.Ix zero → Set
        CL0 g π ι = CLn zero zero reflˢ g π ι

        eT0 : (g : Gk (suc (suc zero))) (π : Pck (suc zero) (prk (suc zero) g))
            → Top2k (suc zero) g π ≃ ((ι : UM.U.Ix zero) → CL0 g π ι)
        eT0 g π = eTn zero zero reflˢ g π

        -- The level-0 cells rooted at sec, unfolded.
        SL0 : (g : Gk (suc zero)) (π : Pck zero (prk zero g)) → UM.U.Ix zero → Set
        SL0 g π ι =
          UM.At.SLm {γ₁ = fst (fst g)} {γ₂ = fst (fst (snd g))} (cpek zero g π) (fst (snd (snd g))) zero (Lvl.B (tower zero))
                    (NC.bodyTw zero) (snd (fst g)) ι

        eR0 : (g : Gk (suc zero)) (π : Pck zero (prk zero g)) → SecRk zero g π ≃ ((ι : UM.U.Ix zero) → SL0 g π ι)
        eR0 g π =
          UM.At.unfoldSecM {γ₁ = fst (fst g)} {γ₂ = fst (fst (snd g))} (cpek zero g π) (fst (snd (snd g))) zero (Lvl.B (tower zero))
                           (NC.bodyTw zero) (snd (fst g))

        --------------------------------------------------------------
        -- The level-0 generic core from the core at one word.

        -- GENi's components at level 0 over g (spelled as GENi spells them).
        module PW0 (g : Gk (suc (suc zero))) =
          PerWord IdArg IdPt IdLift
            (LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))
            (LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))
            (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))
            (LV.Lv.AtD.AtC.AtG.SP.SecR k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))
            (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g))
            (λ π c → LV.Lv.AtD.AtC.AtG.G.S2.Top2 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g (π , c))
            (λ π → UM.U.Ix zero) (λ π ι → SL0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι)
            (λ π → eR0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
            (λ π c ι → CL0 g (π , c) ι) (λ π c → eT0 g (π , c))

        -- The core at one word (Generic.Step08.KCore's analogue at level 0, with
        -- the free face's value read through eR0).
        KCore0 : (g : Gk (suc (suc zero))) (π : Pck zero (prk zero (prk (suc zero) g)))
                 (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                 (ι : UM.U.Ix zero) → Set₁
        KCore0 g π X ι =
          Σ IdArg (λ a → Σ (SL0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι ≃ IdPt a) (λ e →
            (Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
            → CL0 g (π , inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)) ι
            ≃ IdLift a (fst e (fst (eR0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                                   (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι))))

        gen0 : ((g : Gk (suc (suc zero))) (π : Pck zero (prk zero (prk (suc zero) g)))
                (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                (ι : UM.U.Ix zero) → KCore0 g π X ι)
             → (g : Gk (suc (suc zero))) → H1L0.L0.AtD.AtC.AtG.GENi k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz IdArg IdPt IdLift zero g
        gen0 kc g = PW0.gentp g (kc g)

        --------------------------------------------------------------
        -- The chain leaf at any level-0 cell, as the identity step's lift
        -- family (Support.FreeFaceProperty.Level.cellL through
        -- Word.Step01.cellG, then the level-0 transport
        -- LevelZero.Transport.Tr.At.liftE along dX), at the datum rd̂ over ⟦
        -- dX ⟧ (⟦ κ₀ ⟧ wᵣ).  The module arguments of every application are
        -- spelled as UM's, and the points are passed explicitly: then the
        -- junctions between the module applications' copies compare by their
        -- arguments (143 ms and 1 s; the same junctions with differently
        -- spelled arguments do not finish).

        module KP = KPt (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                        (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        module WD = Wd (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                       (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        module TRM = LevelZeroTransport.Tr (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))
                                  (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        open RelModel (FaceGraphs.Grθ M n θ) (RCo.Fam (Ob (suc (suc M))) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))) (FaceGraphs.Grθ-comp M n θ)
                      (RCo.famcomp (Ob (suc (suc M))) (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM))) (LV.Lv.AtD.AtC.AtG.G.V.FTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz) (LV.Lv.AtD.AtC.AtG.G.V.φTT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz)
        open OmegaF (FaceModels.AtTheta.QTT k n θ (LV.Lv.AtD.A.X k n hn' X' F' φ' hM) (LV.Lv.AtD.A.F k n hn' X' F' φ' hM) (LV.Lv.AtD.A.φ k n hn' X' F' φ' hM)) tt using (ΩS ; Ωt)

        module Chain (g : Gk (suc (suc zero))) (π : Pck (suc zero) (prk (suc zero) g)) (ι : UM.U.Ix zero) where

          -- The canonical chain top → sec → wd over the cell's point.
          w₁ = WD.At.W₁ {Γₖ (suc zero)} {fst (fst g)} {fst (fst (snd g))} (cpek (suc zero) g π) (fst (snd (snd g))) (suc (suc zero)) (UM.U.ch zero ι)
          w₂ = WD.At.W₂ {Γₖ (suc zero)} {fst (fst g)} {fst (fst (snd g))} (cpek (suc zero) g π) (fst (snd (snd g))) (suc (suc zero)) (UM.U.ch zero ι)
          wᵣ = WD.At.Wᵣ {Γₖ (suc zero)} {fst (fst g)} {fst (fst (snd g))} (cpek (suc zero) g π) (fst (snd (snd g))) (suc (suc zero)) (UM.U.ch zero ι)
          wω = WD.At.Wω {Γₖ (suc zero)} {fst (fst g)} {fst (fst (snd g))} (cpek (suc zero) g π) (fst (snd (snd g))) (suc (suc zero)) (UM.U.ch zero ι) tt
          π₁ = WD.At.ap₁ {Γₖ (suc zero)} {fst (fst g)} {fst (fst (snd g))} (cpek (suc zero) g π) (fst (snd (snd g))) (suc (suc zero))
                         (Lvl.B (tower (suc zero))) (snd (fst g)) (UM.U.ch zero ι)

          -- CL0 g π ι ≃ IdLift rd̂ (fst ptE z), with δ = ⟦ κ₀ ⟧ wᵣ and z the
          -- Cmp-point of u₀ (the free face).  The arguments are written
          -- inline: named without types (z a triple), they were compared
          -- through their inferred types (past 180 s).
          chain0 : CL0 g π ι ≃ _
          chain0 =
              KP.cellG (tower zero) (NC.bodyTw (suc zero)) {w₁} {w₂} wᵣ wω π₁
            ● TRM.At.liftE {I₁.⟦ Next.κ (tower zero) ⟧S w₁} {I₂.⟦ Next.κ (tower zero) ⟧S w₂}
                           (⟦ Next.κ (tower zero) ⟧Sᴿ {w₁} {w₂} wᵣ) (ΩS (Next.κ (tower zero)) {w₂} wω)
                           (I₁.⟦ Next.u (tower zero) ⟧t w₁) π₁
                           (I₂.⟦ Next.u (tower zero) ⟧t w₂ , ⟦ Next.u (tower zero) ⟧tᴿ {w₁} {w₂} wᵣ , Ωt (Next.u (tower zero)) {w₂} wω)

          -- chain0's (datum , point) pair, read off its codomain, and the
          -- chain leaf as IdLift at any pair it equals.
          datPt : Σ IdArg IdPt
          datPt = codPair chain0

          lift0 : (a : IdArg) (z : IdPt a) → datPt ≡ (a , z) → CL0 g π ι ≃ IdLift a z
          lift0 a z qd = liftPathC chain0 a z qd

        --------------------------------------------------------------
        -- KCore0 from a datum a, SL0 ≃ IdPt a, and, for every rest part Y,
        -- a path from chain0's pair at the cell spl⁻¹ (X , Y) to a with the
        -- free face's value through eR0 (the cell is instantiated only
        -- here).

        kcore0 : (g : Gk (suc (suc zero))) (π : Pck zero (prk zero (prk (suc zero) g)))
                 (X : LV.Lv.AtD.AtC.AtG.G.V.TTT.Top k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                 (ι : UM.U.Ix zero) (a : IdArg)
                 (e : SL0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π ι ≃ IdPt a)
               → ((Y : LV.Lv.AtD.AtC.AtG.G.V.TTT.Rest k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                  → Chain.datPt g (π , inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)) ι
                  ≡ (a , fst e (fst (eR0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                                     (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι)))
               → KCore0 g π X ι
        kcore0 g π X ι a e qd =
          a , e , (λ Y → Chain.lift0 g (π , inv (LV.Lv.AtD.AtC.AtG.G.V.TTT.spl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π) (X , Y)) ι
                                     a (fst e (fst (eR0 (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π)
                                                    (LV.Lv.AtD.AtC.AtG.SP.secOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz zero (LV.Lv.AtD.AtC.AtG.G.V.BTT.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz (suc zero) g) π Y) ι))
                                     (qd Y))
