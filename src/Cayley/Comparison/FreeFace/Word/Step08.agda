{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- (H1) at a single word, from the steps above.
--
-- This is KCore of Generic.Step08, at the model of a face and at every level
-- above 0.
--
--   toK, bArg, bPtA, bLiftA
--            the cell of a level as K′ of the level below, and
--            Assembly.SupportForms's Arg, PtA and LiftA against
--            Word.Step03's spellings: each generic in the level, by reflᶠ;
--   W        the point ξ of Next.Ξ (tower ℓ), the cells c₁, c₂, č and
--            π₁, read off g;
--   RLoc     R-locality at (ℓ, g, π, X, ι): a value Rv of R, free of the
--            relational cell, that rv (cR (spl⁻¹ (X , Y))) equals for
--            every Y;
--   kcore    KCore from RLoc: a = aOf Rv, e = eOf Rv (with bPtA), and at
--            each Y, outerF at cR (spl⁻¹ (X , Y)), the transport of Fam
--            along R-locality, LAtβ and bLiftA;
--   rlocI    RLoc, from Word.Step07 (Rval, rloc);
--   kCore, genH-pf
--            KCoreH k, hence Generic.Step08.K3.genH's hypothesis discharged:
--            GenH k.
--
-- With --lossy-unification, the junctions between Generic.Step07's spellings
-- (CLs, SLn, Zc) and Word.Step03's (PtTw at the chain word, the Cmp-point x)
-- check in seconds.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE)
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; symᶠ)
open Syntax using (_[_]T)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞T ; 𝒞p)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.FreeFace.Generic.Step08 as GK3
import Cayley.Comparison.FreeFace.Word.Step03 as KPs
import Cayley.Comparison.FreeFace.Word.Step01 as KPm
import Cayley.Comparison.FreeFace.Word.Step07 as KRl
import Cayley.Comparison.FreeFace.Statement as GN
open import Cayley.Comparison.Assembly.PeelingInstance using (finDec)
open import Cayley.Comparison.Support.FreeFaceProperty using (coeE)
import Cayley.Comparison.Support.FreeFaceProperty as FFG
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)

module KC (k : ℕᵉ) where

  module TTk = FaceModels k
  open TTk using (M)

  module AtV (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
             (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
             (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
             (t : TTk.AtTheta.Lab n θ X F φ) (p : TTk.AtTheta.LabP n θ X F φ t)
             (u : TTk.AtTheta.LabT n θ X F φ) (pu : TTk.AtTheta.LabTP n θ X F φ u)
             (q : TTk.AtTheta.Qθ n θ X F φ t u) where

    module G3 = GK3.K3.AtV k n θ X F φ t p u pu q
    module V = G3.TU.V
    module P = KPs.KPsi (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT
                        fzero (fsuc fzero) tt tt tt reflᶠ
    module PT = KPm.KPt (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT
    open RelModel (FaceGraphs.Grθ M n θ) (RCo.Fam (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) (FaceGraphs.Grθ-comp M n θ)
                  (RCo.famcomp (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) V.FTT V.φTT
    open Pointwise (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT using (CmpTw ; module Ω)
    open Ω using (ΩS)

    -- The cell of a level, read as K′ of the level below (generic in the
    -- level, where the two spellings compare at once).
    toK : (ℓ' : ℕᵉ) {γ : I₁.⟦ Γₖ (suc ℓ') ⟧C} → I₁.⟦ Aₖ (suc ℓ') ⟧T γ → I₁.⟦ Next.K' (tower ℓ') ⟧T γ
    toK ℓ' c = c

    -- Assembly.SupportForms's Arg, PtA, LiftA, against KPsi's spellings.
    bArg : (n' : ℕᵉ) → G3.TU.LF.AtLevel.Arg n' ≡ᶠ P.ArgL (tower n')
    bArg n' = reflᶠ

    bPtA : (n' : ℕᵉ) (δ : PT.Pt (𝒞C (Lvl.Γ (tower n') ▷W Lvl.m (tower n'))))
           (u₁ : I₁.⟦ Lvl.B (tower n') [ 𝒞p (Lvl.Γ (tower n') ▷W Lvl.m (tower n')) ]T ⟧T (PT.p₁ δ))
           (π̂ : I₁.⟦ 𝒞T (Lvl.B (tower n')) ⟧T (PT.p₁ δ , u₁))
         → G3.TU.LF.AtLevel.PtA n' (coeᶠ (symᶠ (bArg n')) (PT.p₁ δ , PT.p₂ δ , PT.pᵣ δ , PT.pω δ , u₁ , π̂))
         ≡ᶠ PT.GL.PtQ (Lvl.B (tower n')) (NC.bodyTw n') (PT.⟦ 𝒞p (Lvl.Γ (tower n') ▷W Lvl.m (tower n')) ⟧P δ , u₁)
    bPtA n' δ u₁ π̂ = reflᶠ

    bLiftA : (n' : ℕᵉ) (δ : PT.Pt (𝒞C (Lvl.Γ (tower n') ▷W Lvl.m (tower n'))))
             (u₁ : I₁.⟦ Lvl.B (tower n') [ 𝒞p (Lvl.Γ (tower n') ▷W Lvl.m (tower n')) ]T ⟧T (PT.p₁ δ))
             (π̂ : I₁.⟦ 𝒞T (Lvl.B (tower n')) ⟧T (PT.p₁ δ , u₁))
             (Z : G3.TU.LF.AtLevel.PtA n' (coeᶠ (symᶠ (bArg n')) (PT.p₁ δ , PT.p₂ δ , PT.pᵣ δ , PT.pω δ , u₁ , π̂)))
           → G3.TU.LF.AtLevel.LiftA n' (coeᶠ (symᶠ (bArg n')) (PT.p₁ δ , PT.p₂ δ , PT.pᵣ δ , PT.pω δ , u₁ , π̂)) Z
           ≡ᶠ FFG.FF.Lift (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT
                (Lvl.B (tower n')) (PT.pᵣ δ) (PT.pω δ) u₁ π̂
                (inv (CmpTw (NC.bodyTw n') (⟦ 𝒞p (Lvl.Γ (tower n') ▷W Lvl.m (tower n')) ⟧Sᴿ (PT.pᵣ δ))
                            (ΩS (𝒞p (Lvl.Γ (tower n') ▷W Lvl.m (tower n'))) (PT.pω δ)) u₁) Z)
    bLiftA n' δ u₁ π̂ Z = reflᶠ

    module W (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
             (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g))) where

      ξ : PT.Pt (Next.Ξ (tower ℓ))
      ξ = PT.mkP (fst (fst (V.BTT.pr (suc (suc ℓ)) g))) (fst (fst (snd (V.BTT.pr (suc (suc ℓ)) g))))
                 (V.TTT.cpe (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (fst (snd (snd (V.BTT.pr (suc (suc ℓ)) g))))

      c₁ = snd (fst (V.BTT.pr (suc (suc ℓ)) g))
      c₂ = snd (fst (snd (V.BTT.pr (suc (suc ℓ)) g)))
      č = snd (snd (snd (V.BTT.pr (suc (suc ℓ)) g)))

      π₁ : I₁.⟦ Next.K' (tower (suc ℓ)) ⟧T (fst (fst g))
      π₁ = toK (suc ℓ) {fst (fst g)} (snd (fst g))

    -- R-locality (proved below, as rlocI): the R-component of the point
    -- of Ŷ at the relational cell of spl⁻¹ (X , Y) does not depend on Y.
    RLoc : (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
           (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
           (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : G3.TU.I₀ (suc ℓ)) → Set
    RLoc ℓ g π X' ι =
      Σ (P.AtLev.AtX.RT ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι) (λ Rv →
        (Y : V.TTT.Rest (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π)
        → P.AtLev.AtX.rv ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι
             (G3.AtG.cR ℓ (V.BTT.pr (suc (suc ℓ)) g) π (inv (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (X' , Y)))
        ≡ Rv)

    module KCo (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
               (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
               (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : G3.TU.I₀ (suc ℓ))
               (rl : RLoc ℓ g π X' ι) where

      a : G3.TU.LF.AtLevel.Arg (suc ℓ)
      a = coeᶠ (symᶠ (bArg (suc ℓ))) (P.AtLev.AtX.aOf ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))

      e : G3.TU.SLn (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π ι ≃ G3.TU.LF.AtLevel.PtA (suc ℓ) a
      e = P.AtLev.AtX.eOf ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (NC.bodyTw (suc ℓ)) (fst rl)
        ● coeE (symᶠ (bPtA (suc ℓ) (P.AtLev.AtX.δa ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                   (P.AtLev.AtX.u₁ ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                   (P.AtLev.AtX.π̂ ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))))

      module _ (Y : V.TTT.Rest (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) where

        c = inv (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (X' , Y)

        o1 : G3.TU.CLs ℓ g π c ι ≃ _
        o1 = P.AtLev.AtX.Out.outerF ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι
                                   (NC.bodyTw (suc ℓ)) (NC.bodyTw (suc (suc ℓ))) (G3.AtG.cR ℓ (V.BTT.pr (suc (suc ℓ)) g) π c)

        o2 : _
        o2 = trE (P.AtLev.AtX.Fam ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (NC.bodyTw (suc ℓ))
                                  (G3.AtG.Zc ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι c))
                 (snd rl Y)

        o3 : _
        o3 = coeE (symᶠ (P.LAtβ (tower (suc ℓ)) (NC.bodyTw (suc ℓ))
                                (P.AtLev.AtX.δa ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                (P.AtLev.AtX.u₁ ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                (P.AtLev.AtX.π̂ ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                (fst e (G3.AtG.Zc ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι c))))

        o4 : _
        o4 = coeE (symᶠ (bLiftA (suc ℓ) (P.AtLev.AtX.δa ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                       (P.AtLev.AtX.u₁ ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                       (P.AtLev.AtX.π̂ ℓ (W.ξ ℓ g π) (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) (W.π₁ ℓ g π) ι (fst rl))
                                       (fst e (G3.AtG.Zc ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι c))))

        kcY : G3.TU.CLs ℓ g π c ι ≃ G3.TU.LF.AtLevel.LiftA (suc ℓ) a (fst e (G3.AtG.Zc ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι c))
        kcY = o1 ● o2 ● o3 ● o4

    kcore : (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
            (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
            (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : G3.TU.I₀ (suc ℓ))
          → RLoc ℓ g π X' ι → G3.KCore ℓ g π X' ι
    kcore ℓ g π X' ι rl = KCo.a ℓ g π X' ι rl , KCo.e ℓ g π X' ι rl , KCo.kcY ℓ g π X' ι rl

    -- R-locality at the instance (Word.Step07).
    module RLi = KRl.RL (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT
                        finDec fzero

    rlocI : (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
            (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
            (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : G3.TU.I₀ (suc ℓ)) → RLoc ℓ g π X' ι
    rlocI ℓ g π X' ι =
        RLi.At.Rval ℓ (V.TTT.cpe (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (fst (snd (snd (V.BTT.pr (suc (suc ℓ)) g))))
                    (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) tt X'
      , λ Y → RLi.At.rloc ℓ (V.TTT.cpe (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (fst (snd (snd (V.BTT.pr (suc (suc ℓ)) g))))
                          (W.c₁ ℓ g π) (W.c₂ ℓ g π) (W.č ℓ g π) tt X' Y

  -- KCore, everywhere; hence GenH.
  kCore : GK3.K3.KCoreH k
  kCore n θ X F φ t p u pu q ℓ g π X' ι =
    AtV.kcore n θ X F φ t p u pu q ℓ g π X' ι (AtV.rlocI n θ X F φ t p u pu q ℓ g π X' ι)

  genH-pf : GN.G.GenH k
  genH-pf = GK3.K3.genH k kCore
