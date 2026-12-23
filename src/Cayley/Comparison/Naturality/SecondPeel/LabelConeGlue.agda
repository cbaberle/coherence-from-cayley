{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The invariant that relates the cells of the small cone to those of the
-- model at a face, and its step from one level to the next.
--
-- The words of the model at a face θ that start at the top object and whose
-- second object is not θ form the small cone: this is (R1) for the second
-- peel.  It is proved along a square of inclusions of categories of
-- elements, L → U → T and L → c → T (Squares.Letters): the relations along
-- three sides are known, and division gives the fourth.
--
-- Four models: L (the lower data), U (the label cone), c (the small
-- cone), T (the ⊤⊤-model); three towers, each with its relocation
-- applied once here:
--
--   XU   the label cone's (R1) tower, U over L (SecondPeel.BigTower.TowerX);
--   XC   the small cone's (R1) tower, c over L (SecondPeel.BigTower.TowerX);
--   RE   the first peel, T over U (SecondPeel.Relocation, at
--        RestParts.FaceInstance's embedding).
--
-- At a level i, an L-point λ', the label cone's top parts τ over it
-- (the U-point Upt = XU's inv E), the first peel's top parts π over that
-- (the T-point Tpt = RE's inv E), and the small cone's top parts σ over
-- λ' (the c-point Cpt = XC's inv E):
--
--   R-LU   XU.relNB: the label cone's relation, canonical at both ends;
--   R-UT   RE.relNT: the first peel's, small end at the canonical U-partner;
--   R-LT   the composite (Squares.Models.ctxCA's centre): L → T along fsuc ∘
--          fsuc;
--   R-Lc   XC's relNT: small end at the canonical L-partner, big end at
--          the tower's c-partner;
--   step*  the first components one level up are the relations one
--          level down (relNT-step, relNB-step, and ctxC's centre
--          restricting to ctxC's centre judgmentally; R-LT is opaque,
--          with stepLT in its block);
--   Inv₂   the second peel's invariant (opaque; Inv₂-rel, Inv₂-tri,
--          mkInv₂, Inv₂-zero): a NatI relation along j from the
--          c-partner to the T-partner, and triangle B (Squares.Models.TriB)
--          over R-Lc, it, and R-LT;
--   InvStep₂  the invariant one level up, at the c-point's top parts
--          σ'' whose new component is Squares.RestLevel.R1lev₂ of the
--          T-cell's TopR (hx): triangle B moved along the steps (trTri),
--          then Squares.Division's divCell, its top-rooted words from
--          Squares.RestLevel.nrelTopK, whose hypothesis is two topInv's.
--
-- The points are spelled with each tower's own CP.E (TopParts.Relocation's
-- rule); comparisons with Assembly.FaceRelation's spelling happen at
-- variable levels only.  Squares.Letters's, Squares.Models's and
-- RestParts.FaceInstance's names are referenced with their parameters
-- (copying their modules costs about 60 s and 16 GB).
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.LabelConeGlue where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HTI
import Cayley.Comparison.Naturality.Squares.Letters as Let
import Cayley.Comparison.Naturality.Squares.Models as TriM
open import Cayley.Correctness.Translation.Tower using (module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Naturality.Squares.Composites using (singl-contr')
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (module SqTw)
import Cayley.Comparison.Naturality.Squares.Division as Dv
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Comparison.Naturality.Squares.RestLevel using (module TowerJ ; notImTop)
open import Cayley.Comparison.Naturality.SecondPeel.BigTower using (module TowerX)
open import Cayley.Comparison.Naturality.SecondPeel.Relocation using (module TowerRelG)

ap₂ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
ap₂ f refl refl = refl

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    -- Cheap copies only.
    module A  = ConePeeling.AtData k n hn' X' F' φ' hM
    module GN = ConeGraphs M n
    module G1 = ConeGraphs M (suc M)

    module AtTh (t : A.Sm.Ftop) (p : A.Sm.φtop t) (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz)
                (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIU : (a : Ob (suc M)) → G1.Gr a fzero → ⊥) where

      module GT = FaceGraphs M n θ

      -- Squares.Models's, Squares.Letters's and RestParts.FaceInstance's
      -- names at this point.
      ctxCA : _
      ctxCA = TriM.Sp.AtD.AtTh.ctxCA k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      TriB : _
      TriB = TriM.Sp.AtD.AtTh.TriB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      N₁₃C : _
      N₁₃C = TriM.Sp.AtD.AtTh.N₁₃C k n hn' X' F' φ' hM t p θ tz pz q nIc nIU

      QT : _
      QT = FaceModels.AtTheta.QTT k n θ A.X A.F A.φ
      FTT : _
      FTT = FaceModels.AtTheta.AtValues.FTT k n θ A.X A.F A.φ t p tz pz q
      φTT : _
      φTT = FaceModels.AtTheta.AtValues.φTT k n θ A.X A.F A.φ t p tz pz q

      noInθ : _
      noInθ = HTI.Sp.AtD.AtTh.noInθ k n hn' X' F' φ' hM t p θ tz pz q
      eW : _
      eW = HTI.Sp.AtD.AtTh.eW k n hn' X' F' φ' hM t p θ tz pz q
      eH : _
      eH = HTI.Sp.AtD.AtTh.eH k n hn' X' F' φ' hM t p θ tz pz q
      μ : _
      μ = HTI.Sp.AtD.AtTh.μ k n hn' X' F' φ' hM t p θ tz pz q
      hPbT : _
      hPbT = HTI.Sp.AtD.AtTh.T.hPbT k n hn' X' F' φ' hM t p θ tz pz q
      noIn∫ : _
      noIn∫ = HTI.Sp.AtD.AtTh.T.noIn∫ k n hn' X' F' φ' hM t p θ tz pz q
      hPsT : _
      hPsT = Let.Sp.AtD.AtTh.TC.hPbT k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      eWj : _
      eWj = Let.Sp.AtD.AtTh.eWj k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      eHj : _
      eHj = Let.Sp.AtD.AtTh.eHj k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      μj : _
      μj = Let.Sp.AtD.AtTh.μj k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
      noSecT : _
      noSecT = Let.Sp.AtD.AtTh.noSecT k n hn' X' F' φ' hM t p θ tz pz q nIc nIU

      -- The towers, with their relocations (the only copies here).
      module XU = TowerX {M} G1.Gr G1.Gr-comp G1.Gr-isSet A.Tp.Q⊤ (A.Tp.FT tz) (A.Tp.φT tz pz) nIU
      module XC = TowerX {M} GN.Gr GN.Gr-comp GN.Gr-isSet A.Sm.Q⊤ (A.Sm.FT t) (A.Sm.φT t p) nIc
      module RG = TowerRelG {suc M} GT.Grθ GT.Grθ-comp GT.Grθ-isSet QT FTT φTT noInθ
                            G1.Gr G1.Gr-comp G1.Gr-isSet A.Tp.Q⊤ (A.Tp.FT tz) (A.Tp.φT tz pz)
      module RE = RG.AtE eW eH μ

      -- The second peel's NatI instance.
      module J  = TowerJ {suc M} GT.Grθ GT.Grθ-comp QT FTT φTT GN.Gr GN.Gr-comp A.Sm.Q⊤ (A.Sm.FT t) (A.Sm.φT t p) hPbT hPsT
      module JE = J.Emb eWj eHj μj noIn∫ noSecT

      ------------------------------------------------------------------
      -- The points.

      Upt : (i : ℕᵉ) (gU : XU.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
            (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ') → XU.T.Tb.Pc i gU
      Upt i gU gL λ' τ = XU.ptB i gU gL (λ' , τ)

      Tpt : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
            (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
            (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ)) → RG.T.Tb.Pc i g
      Tpt i g gU gL λ' τ π = inv (RE.CP.E i g gU (RE.TE.r1 i g gU)) (Upt i gU gL λ' τ , π)

      Cpt : (i : ℕᵉ) (gC : XC.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
            (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) λ') → XC.T.Tb.Pc i gC
      Cpt i gC gL λ' σ = XC.ptB i gC gL (λ' , σ)

      ------------------------------------------------------------------
      -- The relations.

      R-LU : (i : ℕᵉ) (gU : XU.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
             (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
           → XU.T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (XU.TR.can i gL λ')) (fst (XU.canB i gU (Upt i gU gL λ' τ)))
      R-LU i gU gL λ' τ = XU.relNB i gU gL (λ' , τ)

      R-UT : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
             (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
             (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ))
           → RE.TE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (RE.can i gU (Upt i gU gL λ' τ))) (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))
      R-UT i g gU gL λ' τ π = RE.relNT i g gU (Upt i gU gL λ' τ , π)

      R-Lc : (i : ℕᵉ) (gC : XC.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
             (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) λ')
           → XC.T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (XC.TR.can i gL λ')) (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
      R-Lc i gC gL λ' σ = XC.TR.relNT i gC gL (λ' , σ)

      ------------------------------------------------------------------
      -- The level steps.

      stepLc : (i : ℕᵉ) (gC : XC.T.Bb.G (suc i)) (gL : XU.T.Bs.G (suc i)) (λ'' : XU.T.Ts.Pc (suc i) gL)
               (σ'' : XC.CP.Tops (suc i) gC gL (XC.T.r1 (suc i) gC gL) λ'')
             → fst (R-Lc (suc i) gC gL λ'' σ'') ≡ R-Lc i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')
      stepLc i gC gL λ'' σ'' = XC.TR.relNT-step i gC gL (λ'' , σ'')

      stepLU : (i : ℕᵉ) (gU : XU.T.Bb.G (suc i)) (gL : XU.T.Bs.G (suc i)) (λ'' : XU.T.Ts.Pc (suc i) gL)
               (τ'' : XU.CP.Tops (suc i) gU gL (XU.T.r1 (suc i) gU gL) λ'')
             → fst (R-LU (suc i) gU gL λ'' τ'') ≡ R-LU i (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'')
      stepLU i gU gL λ'' τ'' = XU.relNB-step i gU gL (λ'' , τ'')

      stepUT : (i : ℕᵉ) (g : RG.T.Bb.G (suc i)) (gU : XU.T.Bb.G (suc i)) (gL : XU.T.Bs.G (suc i)) (λ'' : XU.T.Ts.Pc (suc i) gL)
               (τ'' : XU.CP.Tops (suc i) gU gL (XU.T.r1 (suc i) gU gL) λ'')
               (π'' : RE.CP.Tops (suc i) g gU (RE.TE.r1 (suc i) g gU) (Upt (suc i) gU gL λ'' τ''))
             → fst (R-UT (suc i) g gU gL λ'' τ'' π'')
               ≡ R-UT i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')
      stepUT i g gU gL λ'' τ'' π'' = RE.relNT-step i g gU (Upt (suc i) gU gL λ'' τ'' , π'')

      -- The composite L → T, opaque: its unfolding exposes ctxC's
      -- composite at the cells, which conversion would normalise.
      opaque
        R-LT : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
               (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
               (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ))
             → N₁₃C i (fst (XU.TR.can i gL λ')) (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))
        R-LT i g gU gL λ' τ π = fst (fst (ctxCA i (R-LU i gU gL λ' τ) (R-UT i g gU gL λ' τ π)))

        stepLT : (i : ℕᵉ) (g : RG.T.Bb.G (suc i)) (gU : XU.T.Bb.G (suc i)) (gL : XU.T.Bs.G (suc i)) (λ'' : XU.T.Ts.Pc (suc i) gL)
                 (τ'' : XU.CP.Tops (suc i) gU gL (XU.T.r1 (suc i) gU gL) λ'')
                 (π'' : RE.CP.Tops (suc i) g gU (RE.TE.r1 (suc i) g gU) (Upt (suc i) gU gL λ'' τ''))
               → fst (R-LT (suc i) g gU gL λ'' τ'' π'')
                 ≡ R-LT i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')
        stepLT i g gU gL λ'' τ'' π'' =
          ap₂ (λ a b → fst (fst (ctxCA i a b))) (stepLU i gU gL λ'' τ'') (stepUT i g gU gL λ'' τ'' π'')

      ------------------------------------------------------------------
      -- The invariant.

      -- Opaque, with its relation (Inv₂-rel) and its value at level 0:
      -- two spellings of Inv₂ (suc i) at the same arguments are compared
      -- by reducing their bodies (invN (suc i)), not syntactically.
      opaque
        Inv₂ : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
               (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
               (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ))
               (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) λ') → Set
        Inv₂ i g gU gC gL λ' τ π σ =
          Σ (JE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
                               (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))) (λ r →
            TriB i (fst (XC.TR.can i gL λ')) (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
                    (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))
                    (R-Lc i gC gL λ' σ) r (R-LT i g gU gL λ' τ π))

      opaque
        unfolding Inv₂

        Inv₂-rel : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
                   (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
                   (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ))
                   (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) λ')
                 → Inv₂ i g gU gC gL λ' τ π σ
                 → JE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
                                     (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))
        Inv₂-rel i g gU gC gL λ' τ π σ I = fst I

        Inv₂-tri : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
                   (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
                   (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ))
                   (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) λ')
                   (I : Inv₂ i g gU gC gL λ' τ π σ)
                 → TriB i (fst (XC.TR.can i gL λ')) (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
                          (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))
                          (R-Lc i gC gL λ' σ) (Inv₂-rel i g gU gC gL λ' τ π σ I) (R-LT i g gU gL λ' τ π)
        Inv₂-tri i g gU gC gL λ' τ π σ I = snd I

        mkInv₂ : (i : ℕᵉ) (g : RG.T.Bb.G i) (gU : XU.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XU.T.Bs.G i) (λ' : XU.T.Ts.Pc i gL)
                   (τ : XU.CP.Tops i gU gL (XU.T.r1 i gU gL) λ')
                   (π : RE.CP.Tops i g gU (RE.TE.r1 i g gU) (Upt i gU gL λ' τ))
                   (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) λ')
                 (r : JE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
                                        (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π)))))
               → TriB i (fst (XC.TR.can i gL λ')) (fst (fst (XC.T.invN i gC gL (Cpt i gC gL λ' σ))))
                        (fst (fst (RE.TE.invN i g gU (Tpt i g gU gL λ' τ π))))
                        (R-Lc i gC gL λ' σ) r (R-LT i g gU gL λ' τ π)
               → Inv₂ i g gU gC gL λ' τ π σ
        mkInv₂ i g gU gC gL λ' τ π σ r t = r , t

        Inv₂-zero : (g : RG.T.Bb.G zero) (gU : XU.T.Bb.G zero) (gC : XC.T.Bb.G zero) (gL : XU.T.Bs.G zero) (λ' : XU.T.Ts.Pc zero gL)
                    (τ : XU.CP.Tops zero gU gL (XU.T.r1 zero gU gL) λ')
                    (π : RE.CP.Tops zero g gU (RE.TE.r1 zero g gU) (Upt zero gU gL λ' τ))
                    (σ : XC.CP.Tops zero gC gL (XC.T.r1 zero gC gL) λ')
                  → Inv₂ zero g gU gC gL λ' τ π σ
        Inv₂-zero g gU gC gL λ' τ π σ = tt , tt

      ------------------------------------------------------------------
      -- Triangle B's letter data, Squares.Division's and Squares.IdentityTowers's
      -- hypotheses there (Squares.Models's copies, as TriB spells them).

      module LB where
        ι₁ : _
        ι₁ = TriM.Sp.AtD.AtTh.L.TC.R.ι k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        ι₂ : _
        ι₂ = TriM.Sp.AtD.AtTh.L.RJ.ι k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        H₁ : _
        H₁ = TriM.Sp.AtD.AtTh.L.TC.Ms.∫H k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        H₂ : _
        H₂ = TriM.Sp.AtD.AtTh.L.TC.Mb.∫H k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        H₃ : _
        H₃ = TriM.Sp.AtD.AtTh.L.HI.T.Mb.∫H k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        m₁ : _
        m₁ = TriM.Sp.AtD.AtTh.L.TC.Ms.∫m k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        m₂ : _
        m₂ = TriM.Sp.AtD.AtTh.L.TC.Mb.∫m k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        m₃ : _
        m₃ = TriM.Sp.AtD.AtTh.L.HI.T.Mb.∫m k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        S₁ : _
        S₁ = TriM.Sp.AtD.AtTh.L.TC.R.S k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        Sm₁ : _
        Sm₁ = TriM.Sp.AtD.AtTh.L.TC.R.Sm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        S₂ : _
        S₂ = TriM.Sp.AtD.AtTh.L.RJ.S k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        Sm₂ : _
        Sm₂ = TriM.Sp.AtD.AtTh.L.RJ.Sm k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        S₁₃ : _
        S₁₃ = TriM.Sp.AtD.AtTh.L.S₁₃ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        Sm₁₃ : _
        Sm₁₃ = TriM.Sp.AtD.AtTh.L.Sm₁₃ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        Tl : _
        Tl = TriM.Sp.AtD.AtTh.L.TlB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        Tlm : _
        Tlm = TriM.Sp.AtD.AtTh.L.TlmB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        TlC : _
        TlC = TriM.Sp.AtD.AtTh.L.TlCB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        TlD : _
        TlD = TriM.Sp.AtD.AtTh.L.TlDB k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        embF : _
        embF = TriM.Sp.AtD.AtTh.FI.embF k n hn' X' F' φ' hM t p θ tz pz q nIc nIU
        cloF : _
        cloF = TriM.Sp.AtD.AtTh.FI.cloF k n hn' X' F' φ' hM t p θ tz pz q nIc nIU H₂
                 (TriM.Sp.AtD.AtTh.L.TC.noIn∫ k n hn' X' F' φ' hM t p θ tz pz q nIc nIU)
        decF : _
        decF = TriM.Sp.AtD.AtTh.FI.decF k n hn' X' F' φ' hM t p θ tz pz q nIc nIU

      ------------------------------------------------------------------
      -- The step.  No aliases in positions that end in types: two
      -- spellings of a point under a reducible head (invN (suc i), the
      -- inverse of E (suc i)) are compared by reducing both.  The c-point's
      -- top parts σ'' at level i + 1 are a parameter, with the path hx
      -- defining their new component, so that the tower passes its own
      -- spelling of them (Tail's forward map), which its expected type
      -- contains.

      InvStep₂ : (i : ℕᵉ) (g : RG.T.Bb.G (suc i)) (gU : XU.T.Bb.G (suc i)) (gC : XC.T.Bb.G (suc i)) (gL : XU.T.Bs.G (suc i))
                 (λ'' : XU.T.Ts.Pc (suc i) gL) (τ'' : XU.CP.Tops (suc i) gU gL (XU.T.r1 (suc i) gU gL) λ'')
                 (π'' : RE.CP.Tops (suc i) g gU (RE.TE.r1 (suc i) g gU) (Upt (suc i) gU gL λ'' τ''))
                 (σ'' : XC.CP.Tops (suc i) gC gL (XC.T.r1 (suc i) gC gL) λ'')
                 (I : Inv₂ i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ''))
                 (hx : snd σ'' ≡ fst (JE.R1lev₂ i g gC (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π''))
                                          (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ''))
                                          ( fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                                                  (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))
                                          , fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')))
                                          , Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL)
                                                      (fst λ'') (fst τ'') (fst π'') (fst σ'') I))
                                (snd (fst (J.S2.sec2 i g (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))
                                          (snd π''))))
               → Inv₂ (suc i) g gU gC gL λ'' τ'' π'' σ''
      InvStep₂ i g gU gC gL λ'' τ'' π'' σ'' I hx =
          mkInv₂ (suc i) g gU gC gL λ'' τ'' π'' σ'' (Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I , fst dv) (γT , snd dv)
        where
          -- Triangle B at level i, over the first components of the
          -- relations one level up.
          γT : TriB i (fst (XC.TR.can i (XU.T.Bs.pr i gL) (fst λ'')))
                      (fst (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')))))
                      (fst (fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                                  (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))))
                      (fst (R-Lc (suc i) gC gL λ'' σ'')) (Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I) (fst (R-LT (suc i) g gU gL λ'' τ'' π''))
          γT = trTri (TriB i) (sym (stepLc i gC gL λ'' σ'')) (sym (stepLT i g gU gL λ'' τ'' π'')) (Inv₂-tri i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I)

          -- nrelTopK's hypothesis: the new cells' top parts.
          h : fst (fst (J.Ts.spl i gC (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ''))) (snd (Cpt (suc i) gC gL λ'' σ'')))
              ≡ fst (JE.R1lev₂ i g gC (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π''))
                               (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ''))
                               ( fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                                       (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))
                               , fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')))
                               , Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I))
                    (snd (fst (J.S2.sec2 i g (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))
                              (fst (fst (J.Tb.spl i g (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))
                                        (snd (Tpt (suc i) g gU gL λ'' τ'' π''))))))
          h = XC.topInv i gC gL λ'' (fst σ'') (snd σ'')
            ∙ hx
            ∙ ap (λ z → fst (JE.R1lev₂ i g gC (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π''))
                                       (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ''))
                                       ( fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                                               (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))
                                       , fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')))
                                       , Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I))
                            (snd (fst (J.S2.sec2 i g (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π''))) z)))
                 (sym (RE.topInv i g gU (Upt (suc i) gU gL λ'' τ'') (fst π'') (snd π'')))

          dv = Dv.Div.AtCell.divCell LB.ι₁ LB.ι₂ LB.H₁ LB.H₂ LB.H₃ LB.m₁ LB.m₂ LB.m₃ LB.S₁ LB.Sm₁ LB.S₂ LB.Sm₂ LB.S₁₃ LB.Sm₁₃
                 LB.Tl LB.Tlm LB.TlC (λ a b u₂ → singl-contr' u₂) LB.embF LB.cloF LB.decF
                 {Γₖ i} {fst (XC.TR.can i (XU.T.Bs.pr i gL) (fst λ''))}
                 {fst (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ''))))}
                 {fst (fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                             (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π''))))}
                 {fst (R-Lc (suc i) gC gL λ'' σ'')} {Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I} {fst (R-LT (suc i) g gU gL λ'' τ'' π'')}
                 γT (Lvl.m (tower i)) (Lvl.B (tower i))
                 (λ δᵀ → snd (SqTw.twCD LB.ι₁ LB.ι₂ LB.H₁ LB.H₂ LB.H₃ LB.m₁ LB.m₂ LB.m₃ LB.S₁ LB.Sm₁ LB.S₂ LB.Sm₂ LB.S₁₃ LB.Sm₁₃
                                       LB.Tl LB.Tlm LB.TlC LB.TlD (NC.bodyTw i) δᵀ))
                 (snd (fst (XC.TR.can (suc i) gL λ'')))
                 (snd (fst (fst (XC.T.invN (suc i) gC gL (Cpt (suc i) gC gL λ'' σ'')))))
                 (snd (fst (fst (RE.TE.invN (suc i) g gU (Tpt (suc i) g gU gL λ'' τ'' π'')))))
                 (snd (R-Lc (suc i) gC gL λ'' σ'')) (snd (R-LT (suc i) g gU gL λ'' τ'' π''))
                 (λ w₂ w₃ w₂₃ nq →
                    JE.nrelTopK i g gC (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π''))
                                (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ''))
                                (fst (fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                                            (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))))
                                (snd (fst (RE.TE.invN i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU)
                                            (Tpt i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'')))))
                                (fst (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')))))
                                (snd (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (Cpt i (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst σ'')))))
                                (Inv₂-rel i (RG.T.Bb.pr i g) (XU.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XU.T.Bs.pr i gL) (fst λ'') (fst τ'') (fst π'') (fst σ'') I) (snd (Tpt (suc i) g gU gL λ'' τ'' π'')) (snd (Cpt (suc i) gC gL λ'' σ'')) h
                                w₂ w₃ w₂₃ (notImTop _ nq))
