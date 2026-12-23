{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Each layer of cells in the relation at a face is, once its definitions are
-- unfolded, a case of FreeFace.LevelStep.
--
-- A layer is a level i of Assembly.LayeredRelation's H1Tw, or the top cell.
-- The definitions to unfold are the opaque Topm of Assembly.FaceRelation,
-- and with it pt, Pm, Am, and stm.
--
--   LB, LO.lvlOb  the layer at H1Tw (suc i), Θ's level i + 1 over the
--           label cone's level-i top cell a: the free face's point is
--           uOf (suc i) … (τS π a), the label cone's peel at suc i
--           (Peel.E (suc i)), whose level-i cell has top part a carried by
--           one transport in a product (LB.Ea, LB.ptop); the second
--           peel's top part is T.E1 at the projected base gb₀ (T.E (suc i)
--           is stm ● T.E1 up to association, stm is ≃-refl), so it does
--           not read a;
--   LT, LTO.topOb  the top layer, Θ's last level over the top cell a: the
--           label cone's point uTop (τA , a), by Peel.Etop (one
--           transport, rest part contractible: LT.Ea, LT.ptop); the second
--           peel's top part is T.E1 at the projected base (T.E1' is
--           stm ● T.E1).
--
-- Both in two steps: step1 unfolds Θ's top level to Top2 at the first peel's
-- inverse (≃-refl), step2 replaces the point (uOf …, the second peel's
-- inverse) by (u₀ , cell) and (τ₀ , t₀), by transport along refl over the
-- point only.  Then lfCong turns FreeFace.LevelStep's LiftForm for B' into
-- one for B.  The first peel's (R1) at level i (snd hV, resp. snd hT) is
-- split (SplitAt), and the statement at the model of a face, at level i
-- (GENT i), is a parameter.
--
-- Name the second peel's top part inside the opaque block, with its
-- unfolded type (τ₀, t₀, τ₂): with fst tt₀ written in the transport's
-- implicit endpoint, the checker did not unfold Pm there and reported
-- Pm i gb₀ against Peel's Tops.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Slots where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE ; ε')
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Levels using (⌈_⌉)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Comparison.DependentSide.Layers using (Pt)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.FaceRelation as KTh
open import Cayley.Comparison.Assembly.SupportForms using (module LiftF)
import Cayley.Comparison.FreeFace.RootSplit as HS
import Cayley.Comparison.FreeFace.Statement as GN
import Cayley.Comparison.FreeFace.LevelStep as CR
open CR using (trEq ; trFst)

module Lv (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module KD = KTh.AtD k n hn' X' F' φ' hM
    module A = KD.A

    module AtC (t : A.Sm.Ftop) (p : A.Sm.φtop t) (ρs : A.Sm.AtTop.R1c t p) (λs : A.Sm.TS.Pc k A.Sm.gs) where

      module C = KD.AtC t p ρs λs

      module AtG (θ : Δ₊ (suc M) n) (tz : A.Tp.Ftop) (pz : A.Tp.φtop tz)
                 (q : FaceModels.AtTheta.Qθ k n θ A.X A.F A.φ t tz) (rz : A.Tp.AtTop.R1c tz pz) where

        module G = C.ThG θ tz pz q rz
        module SP = HS.Sp.AtD.AtC.AtG k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
        module GV = GN.G.AtV k n θ A.X A.F A.φ t p tz pz q
        module CO = CR.Co.AtD.AtC.AtG k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
        module LF = LiftF (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                          (FaceModels.AtTheta.QTT k n θ A.X A.F A.φ) G.V.FTT G.V.φTT

        lfCong : (i : ℕᵉ) {A₀ : Set} {B B' : A₀ → Set} → ((a : A₀) → B' a ≃ B a) → LF.LiftForm i A₀ B' → LF.LiftForm i A₀ B
        lfCong i f (I , δ , eA , eB) = I , δ , eA , (λ a → ≃-sym (f a) ● eB a)

        ------------------------------------------------------------------
        -- The label cone's top part, below the top (Peel.E (suc i)).

        module LB (i : ℕᵉ) (gb : A.Tp.B⊤.G (suc i)) (gs : A.Tp.BS.G (suc i)) (h : G.U.PC.R1 (suc i) gb gs)
                  (λ' : A.Tp.TS.Pc (suc i) gs) (τA : G.U.PC.Tops i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst λ')) where

          μU : Σ (A.Tp.TS.Pc i (A.Tp.BS.pr i gs)) (G.U.PC.Tops i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h))
          μU = fst λ' , τA

          u₀ : G.U.T⊤.Pc i (A.Tp.B⊤.pr i gb)
          u₀ = inv (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) μU

          P₁ P₂ : Σ (A.Tp.TS.Pc i (A.Tp.BS.pr i gs)) (G.U.PC.Tops i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) → Set
          P₁ μ = G.U.T⊤.Top i gb (inv (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) μ)
          P₂ μ = A.Tp.TS.Ac i gs (fst μ)

          εU : μU ≡ fst (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) u₀
          εU = sym (ε' (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) μU)

          ηU : u₀ ≡ inv (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h))
                        (fst (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) u₀)
          ηU = sym (inv-η (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) u₀)

          Ea : G.U.T⊤.Top i gb u₀ ≃ G.U.T⊤.Top i gb u₀
          Ea = trEq P₁ εU ● ≃-sym (trE (G.U.T⊤.Top i gb) ηU)

          xU : G.U.T⊤.Top i gb u₀ → P₁ (fst (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) u₀)
                                    × P₂ (fst (G.U.PC.E i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h)) u₀)
          xU a = tr (λ μ → P₁ μ × P₂ μ) εU (a , snd λ')

          XU : G.U.T⊤.Top i gb u₀ → G.U.T⊤.Top i gb u₀
          XU a = inv (trE (G.U.T⊤.Top i gb) ηU) (fst (xU a))

          YU : G.U.T⊤.Top i gb u₀ → G.U.T⊤.Rest i gb u₀
          YU a = inv (snd h u₀) (snd (xU a))

          -- The label cone's point at suc i, and its level-i cell.
          uc : G.U.T⊤.Top i gb u₀ → G.U.T⊤.Ac i gb u₀
          uc a = snd (inv (G.U.PC.E (suc i) gb gs h) (λ' , (τA , a)))

          ptop : (a : G.U.T⊤.Top i gb u₀) → fst (fst (G.U.T⊤.spl i gb u₀) (uc a)) ≡ fst Ea a
          ptop a = ap fst (inv-ε (G.U.T⊤.spl i gb u₀) (XU a , YU a))
                 ∙ ap (inv (trE (G.U.T⊤.Top i gb) ηU)) (trFst P₁ P₂ εU a (snd λ'))

        ------------------------------------------------------------------
        -- The label cone's top cell (Peel.Etop).

        module LT (τA : G.U.PC.Tops k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs) where

          μU : Σ (A.Tp.TS.Pc k A.Tp.gs) (G.U.PC.Tops k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz))
          μU = λs , τA

          u₀ : G.U.T⊤.Pc k (A.Tp.B⊤.pr k A.Tp.g⊤)
          u₀ = inv (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) μU

          P₁ : Σ (A.Tp.TS.Pc k A.Tp.gs) (G.U.PC.Tops k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) → Set
          P₁ μ = G.U.T⊤.Top k A.Tp.g⊤ (inv (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) μ)

          εU : μU ≡ fst (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) u₀
          εU = sym (ε' (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) μU)

          ηU : u₀ ≡ inv (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz))
                        (fst (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) u₀)
          ηU = sym (inv-η (G.U.PC.E k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz)) u₀)

          Ea : G.U.T⊤.Top k A.Tp.g⊤ u₀ ≃ G.U.T⊤.Top k A.Tp.g⊤ u₀
          Ea = trEq P₁ εU ● ≃-sym (trE (G.U.T⊤.Top k A.Tp.g⊤) ηU)

          uc : G.U.T⊤.Top k A.Tp.g⊤ u₀ → G.U.T⊤.Ac k A.Tp.g⊤ u₀
          uc a = snd (G.uTop (τA , a))

          ptop : (a : G.U.T⊤.Top k A.Tp.g⊤ u₀) → fst (fst (G.U.T⊤.spl k A.Tp.g⊤ u₀) (uc a)) ≡ fst Ea a
          ptop a = ap fst (inv-ε (G.U.T⊤.spl k A.Tp.g⊤ u₀) (fst Ea a , fst (snd rz u₀)))

        ------------------------------------------------------------------
        -- A level i below the top: the second component of H1Tw (suc i).

        module LO (i : ℕᵉ) (gb : A.Tp.B⊤.G (suc i)) (gs : A.Tp.BS.G (suc i)) (h : G.U.PC.R1 (suc i) gb gs)
                  (λ' : A.Tp.TS.Pc (suc i) gs) (g : G.V.BTT.G (suc (suc i))) (hV : G.PT.R1 (suc i) (G.V.BTT.pr (suc i) g) gb)
                  (gc : C.P.Sml.G (suc i)) (μ : C.P.Sml.P (suc i) gc)
                  (ws : G.Stp (suc i) ((g , gb , hV , gc) , gs , h , λ'))
                  (π : Pt ⌈ i ⌉ (G.LY.layT i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ'))))
                  (τ : G.Tops⁺ i ((G.V.BTT.pr (suc i) g , A.Tp.B⊤.pr i gb , fst hV , C.P.Sml.pr i gc) ,
                                  A.Tp.BS.pr i gs , fst h , fst (fst (A.Tp.TS.stc i gs) λ'))
                               (fst ws) (fst (fst (C.P.Sml.st i gc) μ))
                               (G.τAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π)) where

          τA : G.U.PC.Tops i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst λ')
          τA = G.τAt i (A.Tp.B⊤.pr i gb) (A.Tp.BS.pr i gs) (fst h) (fst (fst (A.Tp.TS.stc i gs) λ')) π

          u₀ : G.U.T⊤.Pc i (A.Tp.B⊤.pr i gb)
          u₀ = LB.u₀ i gb gs h λ' τA

          -- The second peel's top part over u₀: T.E1 at the projected base.
          gb₀ : G.G i
          gb₀ = G.V.BTT.pr (suc i) g , A.Tp.B⊤.pr i gb , fst hV , u₀

          tt₀ : _
          tt₀ = inv (G.T.E1 i gb₀ (C.P.Sml.pr i gc)
                            (G.rl i (G.prQ' i ((g , gb , hV , gc) , gs , h , λ')) (fst ws) τA)
                            (snd ws τA))
                    (μ , τ)

          Fz : Σ (G.U.T⊤.Pc (suc i) gb) (G.PT.Tops (suc i) (G.V.BTT.pr (suc i) g) gb hV) → Set
          Fz z = G.S2.Top2 (suc i) g (inv (G.PT.E (suc i) (G.V.BTT.pr (suc i) g) gb hV) z)

          B : G.U.T⊤.Top i gb u₀ → Set
          B a = G.ThF (suc i) ((g , gb , hV , gc) , gs , h , λ') ws μ (G.τS i gb gs h λ' π a) τ

          opaque
            unfolding KTh.AtD.AtC.ThG.Topm

            τ₀ : G.PT.Tops i (G.V.BTT.pr i (G.V.BTT.pr (suc i) g)) (A.Tp.B⊤.pr i gb) (fst hV) u₀
            τ₀ = fst tt₀

            t₀ : G.V.TTT.Top i (G.V.BTT.pr (suc i) g) (inv (G.PT.E i (G.V.BTT.pr i (G.V.BTT.pr (suc i) g)) (A.Tp.B⊤.pr i gb) (fst hV)) (u₀ , τ₀))
            t₀ = snd tt₀

            -- ThF at a, unfolded, is Top2 at the first peel's inverse.
            xA : G.U.T⊤.Top i gb u₀ → Σ (G.U.T⊤.Pc (suc i) gb) (G.PT.Tops (suc i) (G.V.BTT.pr (suc i) g) gb hV)
            xA a = G.uOf (suc i) ((g , gb , hV , gc) , gs , h , λ') (G.τS i gb gs h λ' π a)
                 , inv (G.T.E (suc i) (G.bs (suc i) (g , gb , hV , gc) (G.uOf (suc i) ((g , gb , hV , gc) , gs , h , λ') (G.τS i gb gs h λ' π a)))
                                      gc (G.rl (suc i) ((g , gb , hV , gc) , gs , h , λ') ws (G.τS i gb gs h λ' π a)))
                       (μ , τ)

            step1 : (a : G.U.T⊤.Top i gb u₀) → B a ≃ Fz (xA a)
            step1 a = ≃-refl

            -- The point is u₀ with the label cone's cell, and the top part
            -- (τ₀ , t₀).
            τ₂ : (a : G.U.T⊤.Top i gb u₀) → G.PT.Tops (suc i) (G.V.BTT.pr (suc i) g) gb hV (u₀ , LB.uc i gb gs h λ' τA a)
            τ₂ a = τ₀ , t₀

            step2 : (a : G.U.T⊤.Top i gb u₀) → Fz (xA a) ≃ Fz ((u₀ , LB.uc i gb gs h λ' τA a) , τ₂ a)
            step2 a = trE Fz {xA a} {(u₀ , LB.uc i gb gs h λ' τA a) , τ₂ a} refl

            lvlOb : SP.SplitAt i (G.V.BTT.pr (suc i) g) gb (fst hV) (snd hV) → GV.GENT i → LF.LiftForm i (G.U.T⊤.Top i gb u₀) B
            lvlOb spA gen =
              lfCong i (λ a → ≃-sym (step1 a ● step2 a))
                (CO.Lv.Fam.lf i g gb (fst hV) (snd hV) u₀ τ₀ t₀
                   (G.U.T⊤.Top i gb u₀) (LB.Ea i gb gs h λ' τA) (LB.uc i gb gs h λ' τA) (LB.ptop i gb gs h λ' τA) spA gen)

        ------------------------------------------------------------------
        -- The top cell: the second component of H1T.

        module LTO (hT : G.R1T) (Wt : G.StT hT) (μ : Σ (C.P.Sml.P k C.P.Sml.top) (C.P.Sml.A k C.P.Sml.top))
                   (π : Pt ⌈ k ⌉ (G.LY.layT k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs))
                   (τ : G.Tops⁺ k (G.qT' hT) (fst Wt) (fst μ) (G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π)) where

          τA : G.U.PC.Tops k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs
          τA = G.τAt k (A.Tp.B⊤.pr k A.Tp.g⊤) A.Tp.gs (fst rz) λs π

          u₀ : G.U.T⊤.Pc k (A.Tp.B⊤.pr k A.Tp.g⊤)
          u₀ = LT.u₀ τA

          gb₀ : G.G k
          gb₀ = G.V.BTT.pr (suc k) G.V.gTT , A.Tp.B⊤.pr k A.Tp.g⊤ , fst hT , u₀

          tt₀ : _
          tt₀ = inv (G.T.E1 k gb₀ C.P.Sml.top (G.rl k (G.qT' hT) (fst Wt) τA) (snd Wt τA)) (μ , τ)

          Fz : Σ (G.U.T⊤.Pc (suc k) A.Tp.g⊤) (G.PT.Tops (suc k) (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ hT) → Set
          Fz z = G.S2.Top2 (suc k) G.V.gTT (inv (G.PT.E (suc k) (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ hT) z)

          B : G.U.T⊤.Top k A.Tp.g⊤ u₀ → Set
          B a = G.Topm (suc k) (G.topG hT (G.uTop (τA , a)))
                       (inv (G.T.E1' k (G.topG hT (G.uTop (τA , a))) C.P.Sml.top (G.rl k (G.qT' hT) (fst Wt) τA) (snd Wt τA))
                            (μ , τ))

          opaque
            unfolding KTh.AtD.AtC.ThG.Topm

            τ₀ : G.PT.Tops k (G.V.BTT.pr k (G.V.BTT.pr (suc k) G.V.gTT)) (A.Tp.B⊤.pr k A.Tp.g⊤) (fst hT) u₀
            τ₀ = fst tt₀

            t₀ : G.V.TTT.Top k (G.V.BTT.pr (suc k) G.V.gTT)
                   (inv (G.PT.E k (G.V.BTT.pr k (G.V.BTT.pr (suc k) G.V.gTT)) (A.Tp.B⊤.pr k A.Tp.g⊤) (fst hT)) (u₀ , τ₀))
            t₀ = snd tt₀

            xA : G.U.T⊤.Top k A.Tp.g⊤ u₀ → Σ (G.U.T⊤.Pc (suc k) A.Tp.g⊤) (G.PT.Tops (suc k) (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ hT)
            xA a = G.uTop (τA , a)
                 , inv (G.T.E1' k (G.topG hT (G.uTop (τA , a))) C.P.Sml.top (G.rl k (G.qT' hT) (fst Wt) τA) (snd Wt τA)) (μ , τ)

            step1 : (a : G.U.T⊤.Top k A.Tp.g⊤ u₀) → B a ≃ Fz (xA a)
            step1 a = ≃-refl

            τ₂ : (a : G.U.T⊤.Top k A.Tp.g⊤ u₀) → G.PT.Tops (suc k) (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ hT (u₀ , LT.uc τA a)
            τ₂ a = τ₀ , t₀

            step2 : (a : G.U.T⊤.Top k A.Tp.g⊤ u₀) → Fz (xA a) ≃ Fz ((u₀ , LT.uc τA a) , τ₂ a)
            step2 a = trE Fz {xA a} {(u₀ , LT.uc τA a) , τ₂ a} refl

            topOb : SP.SplitAt k (G.V.BTT.pr (suc k) G.V.gTT) A.Tp.g⊤ (fst hT) (snd hT) → GV.GENT k
                  → LF.LiftForm k (G.U.T⊤.Top k A.Tp.g⊤ u₀) B
            topOb spA gen =
              lfCong k (λ a → ≃-sym (step1 a ● step2 a))
                (CO.Lv.Fam.lf k G.V.gTT A.Tp.g⊤ (fst hT) (snd hT) u₀ τ₀ t₀
                   (G.U.T⊤.Top k A.Tp.g⊤ u₀) (LT.Ea τA) (LT.uc τA) (LT.ptop τA) spA gen)
