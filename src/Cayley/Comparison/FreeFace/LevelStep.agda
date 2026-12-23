{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At one level, the cells through a face are products of lifts over the
-- cells of the label's cone, if they are so at the model of the face.
--
-- The model of a face reads the cone of its label only through the first
-- peel's (R1).  If that equivalence splits by the object at which words
-- start (FreeFace.RootSplit), then the free face at the model
-- (FreeFace.Statement) is also one over the cone of the label.
--
-- At a face θ, a label (tz, pz) with paths q and (R1) rz, a ⊤⊤ base g at
-- level ℓ + 2, a label base gb at ℓ + 1, the first peel's (R1) (hV₀ , r)
-- at ℓ + 1, a lower label point u₀, and a top part (τ₀ , t₀) over it, the
-- family over the label cone's level-ℓ cells ua a
--
--   B' a = Top2 (ℓ + 1) g (PT.E⁻¹ ((u₀ , ua a) , (τ₀ , t₀)))
--
-- is LiftForm ℓ, whenever the top part of ua a is Ea a for an
-- equivalence Ea (ptop).  PT.E⁻¹ computes: its level-ℓ cell is
-- inv spl (X a , Y a), with X a, Y a the two components of one transport
-- of the pair (t₀ , ua a) along ε' (Peel.E (suc i)).  So
--
--   X a ≡ X₀        transport in a product (trFst): X₀ does not read a;
--   secOf (Y a) ≡ e⁻¹ (tr (Ea a))
--                   SplitAt's e at the lower point π₀, r's round trip,
--                   trSnd, the naturality of the label cone's split
--                   (trMap), and ptop;
--
-- and GENT ℓ at (g , π₀ , X₀) gives I, δ, eS.  eA = Ea ● tr ● e⁻¹ ● eS.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelStep where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; trE ; ε')
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Assembly.FaceRelation as KTh
open import Cayley.Comparison.Assembly.SupportForms using (module LiftF)
import Cayley.Comparison.FreeFace.RootSplit as HS
import Cayley.Comparison.FreeFace.Statement as GN

------------------------------------------------------------------------
-- Transport lemmas.

-- Transport as an equivalence, with tr as its forward map.
trEq : {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x ≃ P y
trEq P p = tr P p , qinv→isEquiv (tr P (sym p)) (l p) (r p)
  where
    l : {x y : _} (p : x ≡ y) (z : P x) → tr P (sym p) (tr P p z) ≡ z
    l refl z = refl
    r : {x y : _} (p : x ≡ y) (z : P y) → tr P p (tr P (sym p) z) ≡ z
    r refl z = refl

trFst : {A : Set} (P Q : A → Set) {x y : A} (p : x ≡ y) (s : P x) (t : Q x)
      → fst (tr (λ z → P z × Q z) p (s , t)) ≡ tr P p s
trFst P Q refl s t = refl

trSnd : {A : Set} (P Q : A → Set) {x y : A} (p : x ≡ y) (s : P x) (t : Q x)
      → snd (tr (λ z → P z × Q z) p (s , t)) ≡ tr Q p t
trSnd P Q refl s t = refl

trMap : {A : Set} (P Q : A → Set) (f : (z : A) → P z → Q z) {x y : A} (p : x ≡ y) (c : P x)
      → f y (tr P p c) ≡ tr Q p (f x c)
trMap P Q f refl c = refl

------------------------------------------------------------------------

module Co (k : ℕᵉ) where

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
        module LF = LiftF (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ)
                          (FaceModels.AtTheta.QTT k n θ A.X A.F A.φ) G.V.FTT G.V.φTT

        -- FreeFace.RootSplit's SecR and secOf are FreeFace.Statement's, level
        -- by level.
        srE : (ℓ : ℕᵉ) (g : G.V.BTT.G (suc ℓ)) (π : G.V.TTT.Pc ℓ (G.V.BTT.pr ℓ g)) → SP.SecR ℓ g π ≃ GV.SecRV ℓ g π
        srE zero    g π = ≃-refl
        srE (suc ℓ) g π = ≃-refl

        srS : (ℓ : ℕᵉ) (g : G.V.BTT.G (suc ℓ)) (π : G.V.TTT.Pc ℓ (G.V.BTT.pr ℓ g)) (Y : G.V.TTT.Rest ℓ g π)
            → GV.secOfV ℓ g π Y ≡ fst (srE ℓ g π) (SP.secOf ℓ g π Y)
        srS zero    g π Y = refl
        srS (suc ℓ) g π Y = refl

        module Lv (ℓ : ℕᵉ) (g : G.V.BTT.G (suc (suc ℓ))) (gb : A.Tp.B⊤.G (suc ℓ))
                  (hV₀ : G.PT.R1 ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb))
                  (r : (π : G.V.TTT.Pc ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)))
                     → G.V.TTT.Rest ℓ (G.V.BTT.pr (suc ℓ) g) π
                     ≃ G.U.T⊤.Ac ℓ gb (fst (fst (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π)))
                  (u₀ : G.U.T⊤.Pc ℓ (A.Tp.B⊤.pr ℓ gb))
                  (τ₀ : G.PT.Tops ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀ u₀)
                  (t₀ : G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g)
                          (inv (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) (u₀ , τ₀)))
                  where

          -- The lower ⊤⊤ point, and the transport of the first peel.
          π₀ : G.V.TTT.Pc ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g))
          π₀ = inv (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) (u₀ , τ₀)

          Pt Pa : Σ (G.U.T⊤.Pc ℓ (A.Tp.B⊤.pr ℓ gb)) (G.PT.Tops ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) → Set
          Pt μ = G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g) (inv (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) μ)
          Pa μ = G.U.T⊤.Ac ℓ gb (fst μ)

          ε₀ : (u₀ , τ₀) ≡ fst (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀
          ε₀ = sym (ε' (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) (u₀ , τ₀))

          -- The level-ℓ top part, independent of the label cone's cell.
          X₀ : G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g) π₀
          X₀ = inv (trE (G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g))
                        (sym (inv-η (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀)))
                   (tr Pt ε₀ t₀)

          module Fam (A₀ : Set) (Ea : A₀ ≃ G.U.T⊤.Top ℓ gb u₀) (ua : A₀ → G.U.T⊤.Ac ℓ gb u₀)
                     (ptop : (a : A₀) → fst (fst (G.U.T⊤.spl ℓ gb u₀) (ua a)) ≡ fst Ea a)
                     (spA : SP.SplitAt ℓ (G.V.BTT.pr (suc ℓ) g) gb hV₀ r)
                     (gen : GV.GENT ℓ) where

            B' : A₀ → Set
            B' a = G.S2.Top2 (suc ℓ) g
                     (inv (G.PT.E (suc ℓ) (G.V.BTT.pr (suc ℓ) g) gb (hV₀ , r)) ((u₀ , ua a) , (τ₀ , t₀)))

            -- The components of PT.E⁻¹'s level-ℓ cell.
            xa : (a : A₀) → Pt (fst (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀)
                          × Pa (fst (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀)
            xa a = tr (λ μ → Pt μ × Pa μ) ε₀ (t₀ , ua a)

            Xa : (a : A₀) → G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g) π₀
            Xa a = inv (trE (G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g))
                            (sym (inv-η (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀)))
                       (fst (xa a))

            Ya : (a : A₀) → G.V.TTT.Rest ℓ (G.V.BTT.pr (suc ℓ) g) π₀
            Ya a = inv (r π₀) (snd (xa a))

            -- PT.E⁻¹ computes.
            B'E : (a : A₀) → B' a ≃ G.S2.Top2 (suc ℓ) g (π₀ , inv (G.V.TTT.spl ℓ (G.V.BTT.pr (suc ℓ) g) π₀) (Xa a , Ya a))
            B'E a = ≃-refl

            pathX : (a : A₀) → Xa a ≡ X₀
            pathX a = ap (inv (trE (G.V.TTT.Top ℓ (G.V.BTT.pr (suc ℓ) g))
                                   (sym (inv-η (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀))))
                         (trFst Pt Pa ε₀ t₀ (ua a))

            -- SplitAt at the lower point.
            e : SP.SecR ℓ (G.V.BTT.pr (suc ℓ) g) π₀
              ≃ G.U.T⊤.Top ℓ gb (fst (fst (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) π₀))
            e = fst (spA π₀)

            -- The label cone's top part, carried to the lower point.
            Pτ : Σ (G.U.T⊤.Pc ℓ (A.Tp.B⊤.pr ℓ gb)) (G.PT.Tops ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g)) (A.Tp.B⊤.pr ℓ gb) hV₀) → Set
            Pτ μ = G.U.T⊤.Top ℓ gb (fst μ)

            pathS : (a : A₀) → SP.secOf ℓ (G.V.BTT.pr (suc ℓ) g) π₀ (Ya a) ≡ inv e (tr Pτ ε₀ (fst Ea a))
            pathS a =
                sym (inv-η e (SP.secOf ℓ (G.V.BTT.pr (suc ℓ) g) π₀ (Ya a)))
              ∙ ap (inv e) (snd (spA π₀) (Ya a)
                            ∙ ap (λ z → fst (fst (G.U.T⊤.spl ℓ gb (fst (fst (G.PT.E ℓ (G.V.BTT.pr ℓ (G.V.BTT.pr (suc ℓ) g))
                                                                                   (A.Tp.B⊤.pr ℓ gb) hV₀) π₀))) z))
                                 (inv-ε (r π₀) (snd (xa a)) ∙ trSnd Pt Pa ε₀ t₀ (ua a))
                            ∙ trMap Pa Pτ (λ μ z → fst (fst (G.U.T⊤.spl ℓ gb (fst μ)) z)) ε₀ (ua a)
                            ∙ ap (tr Pτ ε₀) (ptop a))

            cg : _
            cg = gen g π₀ X₀

            I : Set
            I = fst cg

            δ : I → LF.AtLevel.Arg ℓ
            δ = fst (snd cg)

            eS : GV.SecRV ℓ (G.V.BTT.pr (suc ℓ) g) π₀ ≃ ((ι : I) → LF.AtLevel.PtA ℓ (δ ι))
            eS = fst (snd (snd cg))

            eA : A₀ ≃ ((ι : I) → LF.AtLevel.PtA ℓ (δ ι))
            eA = Ea ● trEq Pτ ε₀ ● ≃-sym e ● srE ℓ (G.V.BTT.pr (suc ℓ) g) π₀ ● eS

            pathS' : (a : A₀) → GV.secOfV ℓ (G.V.BTT.pr (suc ℓ) g) π₀ (Ya a)
                              ≡ fst (srE ℓ (G.V.BTT.pr (suc ℓ) g) π₀) (inv e (tr Pτ ε₀ (fst Ea a)))
            pathS' a = srS ℓ (G.V.BTT.pr (suc ℓ) g) π₀ (Ya a) ∙ ap (fst (srE ℓ (G.V.BTT.pr (suc ℓ) g) π₀)) (pathS a)

            eB : (a : A₀) → B' a ≃ ((ι : I) → LF.AtLevel.LiftA ℓ (δ ι) (fst eA a ι))
            eB a =
                B'E a
              ● trE (λ X → G.S2.Top2 (suc ℓ) g (π₀ , inv (G.V.TTT.spl ℓ (G.V.BTT.pr (suc ℓ) g) π₀) (X , Ya a))) (pathX a)
              ● snd (snd (snd cg)) (Ya a)
              ● Π-fib (λ ι → trE (λ s → LF.AtLevel.LiftA ℓ (δ ι) (fst eS s ι)) (pathS' a))

            lf : LF.LiftForm ℓ A₀ B'
            lf = I , δ , eA , eB
