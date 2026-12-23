{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The ingredients of the data through a face θ, named over big data in split
-- form, and the same names over big data with no new simplices.
--
-- Step03 compares the two, to show that the data through θ see the new
-- simplices only through two hypotheses.  Here the big data consist of fixed
-- small data Xs, Fs, φs and a top (X₀, T, Pp).
--
--   FinalW     an opaque wrapper of the Tail's Final
--              (Assembly.PeelingTails), with its unfolding FinalW-β, so that
--              two spellings can be compared argument by argument;
--   Nm         the names, at a top (X₀, T, Pp);
--   N0         the same at the empty top;
--   Cmp        both at once, over any small cone data t, p, ρs, λs: C₁ at
--              the top and C₀ at the empty top, and the map cμTr of their
--              cells, which is the identity once ConePeeling's families
--              unfold.
--
-- The big modules are never applied as modules, since their copies are slow
-- to check: their names are applied inline (Nm).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.LayeredRelationWhole as KAl
import Cayley.Comparison.Assembly.LevelZeroSplit as PS
import Cayley.Comparison.Assembly.PeelingTails as Tl

------------------------------------------------------------------------
-- Assembly.PeelingTails.Tail's Final behind an opaque wrapper, so that two
-- spellings of the Tail's parameters are compared argument by argument
-- (unfolded, Final's comparison ran to 61 s).

opaque
  FinalW : (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
           (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
           (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
           (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i (prb i g)))
           (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
           (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs i) → Ps i g → Set)
           (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i (prs i g)))
           (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
           (Top Rest : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
           (spl : (i : ℕᵉ) (g : Gb i) (π : Pb i g) → Ab i g π ≃ (Top i g π × Rest i g π))
           (k : ℕᵉ) (gb : Gb (suc k)) (gs : Gs k)
           (h : Tl.Tail.R1 Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl k (prb k gb) gs)
         → Tl.Tail.RL Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl k (prb k gb) gs h
         → Σ (Ps k gs) (As k gs) → Set
  FinalW = Tl.Tail.Final

  FinalW-β : (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
             (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
             (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
             (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i (prb i g)))
             (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
             (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs i) → Ps i g → Set)
             (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i (prs i g)))
             (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
             (Top Rest : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
             (spl : (i : ℕᵉ) (g : Gb i) (π : Pb i g) → Ab i g π ≃ (Top i g π × Rest i g π))
             (k : ℕᵉ)
           → FinalW Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl k ≡ Tl.Tail.Final Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl k
  FinalW-β Gb prb Gs prs Pb Ab stb zb Ps As sts zs Top Rest spl k = refl

module At (k : ℕᵉ) where

  open ConePeeling k using (M)
  module Sp = PS M

  module AtS (n : ℕ) (hn' : suc M < n) (hM : M < suc M)
             (Xs : Sp.ObS → Set) (Fs : Sp.SmallF Xs) (φs : Sp.Smallφ Xs Fs) where

    absT : ⊥ → Sp.Ftop Xs
    absT ()

    absP : (x : ⊥) → Sp.φtop Xs Fs (absT x)
    absP ()

    -- The big data with top (X₀, T, Pp), and the names read at it.
    module Nm (X₀ : Set) (T : X₀ → Sp.Ftop Xs) (Pp : (x : X₀) → Sp.φtop Xs Fs (T x)) where
      X' : Sp.ObB → Set
      X' = Sp.ext X₀ Xs
      F' : Sp.BigF X'
      F' = Sp.asmF X' T Fs
      φ' : Sp.Bigφ X' F'
      φ' = Sp.asmφ X' F' Pp φs

      Ftop = KTh.AtD.A.Sm.Ftop k n hn' X' F' φ' hM
      φtop = KTh.AtD.A.Sm.φtop k n hn' X' F' φ' hM
      R1c  = KTh.AtD.A.Sm.AtTop.R1c k n hn' X' F' φ' hM
      Pc   = KTh.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM k (KTh.AtD.A.Sm.gs k n hn' X' F' φ' hM)
      TFtop = KTh.AtD.A.Tp.Ftop k n hn' X' F' φ' hM
      Tφtop = KTh.AtD.A.Tp.φtop k n hn' X' F' φ' hM
      TR1c  = KTh.AtD.A.Tp.AtTop.R1c k n hn' X' F' φ' hM
      Cone  = KTh.AtD.A.Tp.Cone k n hn' X' F' φ' hM

      module AtC (t : Ftop) (p : φtop t) (ρs : R1c t p) (λs : Pc) where
        top = KTh.AtD.AtC.P.Sml.top k n hn' X' F' φ' hM t p ρs λs
        SP  = KTh.AtD.AtC.P.Sml.P k n hn' X' F' φ' hM t p ρs λs k
        SA  = KTh.AtD.AtC.P.Sml.A k n hn' X' F' φ' hM t p ρs λs k
        SGf  = KTh.AtD.AtC.P.Sml.G k n hn' X' F' φ' hM t p ρs λs
        Sprf = KTh.AtD.AtC.P.Sml.pr k n hn' X' F' φ' hM t p ρs λs
        SPf  = KTh.AtD.AtC.P.Sml.P k n hn' X' F' φ' hM t p ρs λs
        SAf  = KTh.AtD.AtC.P.Sml.A k n hn' X' F' φ' hM t p ρs λs
        Sstf = KTh.AtD.AtC.P.Sml.st k n hn' X' F' φ' hM t p ρs λs
        Szf  = KTh.AtD.AtC.P.Sml.z k n hn' X' F' φ' hM t p ρs λs

        Cμ : Set
        Cμ = Σ (SP top) (SA top)

        DG = KAl.AtD.AtC.KAll.DG k n hn' X' F' φ' hM t p ρs λs

        module AtZ (θ : Δ₊ (suc M) n) (tz : TFtop) (pz : Tφtop tz)
                   (q : KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' X' F' φ' hM) (KTh.AtD.A.F k n hn' X' F' φ' hM)
                                           (KTh.AtD.A.φ k n hn' X' F' φ' hM) t tz)
                   (rz : TR1c tz pz) where
          R1T  = KTh.AtD.AtC.ThG.R1T k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          G    = KTh.AtD.AtC.ThG.G k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          pr   = KTh.AtD.AtC.ThG.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Pm   = KTh.AtD.AtC.ThG.Pm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Am   = KTh.AtD.AtC.ThG.Am k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          stm  = KTh.AtD.AtC.ThG.stm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          zm   = KTh.AtD.AtC.ThG.zm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Topm = KTh.AtD.AtC.ThG.Topm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Restm = KTh.AtD.AtC.ThG.Restm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          splm = KTh.AtD.AtC.ThG.splm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Q'   = KTh.AtD.AtC.ThG.Q' k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Tu   = KTh.AtD.AtC.ThG.Tu k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          bs   = KTh.AtD.AtC.ThG.bs k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          uOf  = KTh.AtD.AtC.ThG.uOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          gcQ  = KTh.AtD.AtC.ThG.gcQ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          prQ' = KTh.AtD.AtC.ThG.prQ' k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          qT   = KTh.AtD.AtC.ThG.qT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          qT'  = KTh.AtD.AtC.ThG.qT' k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Stp  = KTh.AtD.AtC.ThG.Stp k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          rl   = KTh.AtD.AtC.ThG.rl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          StT  = KTh.AtD.AtC.ThG.StT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          topG = KTh.AtD.AtC.ThG.topG k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          uTop = KTh.AtD.AtC.ThG.uTop k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Θu   = KTh.AtD.AtC.ThG.Θu k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Cells = KTh.AtD.AtC.ThG.U.Cells k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz rz λs
          TR1  = KTh.AtD.AtC.ThG.T.R1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          TRL  = KTh.AtD.AtC.ThG.T.RL k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          TFinal = KTh.AtD.AtC.ThG.T.Final k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz

    module N0 = Nm ⊥ absT absP

