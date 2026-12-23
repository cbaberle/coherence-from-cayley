{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The free face at a word is the value there of the cells rooted at the
-- face, so (H1) above level 0 follows from its case at one word.
--
-- That case is KCore, and FreeFace.Word proves it.
--
-- At the ⊤⊤-model (Generic.Step07.TTU.AtV) and a level suc i, for a
-- pointwise cell c of level suc i and cᵣ = (CellE ● CellPE)⁻¹ c its
-- relational cell (the Cayley side's CPE):
--
--   kA   CmpTw's forward map at the canonical word w' through sec, of the
--        Cmp-point (c₂ at w', cᵣ at w', č at w'), is the flattened c at w'
--        (Generic.Step02's srcE-fwd and srcLE-fwd, and inv-ε);
--   kB   at c = spl⁻¹ (X , Y), the flattened c at w' is
--        Generic.Step07.eRn's value of secOfV Y at the word (srcLΠ-inv for
--        rootE, the split at the top computing at sec, ¬-isProp for the
--        two proofs of sec ≢ top);
--   Zc   the free face's value (the left side of kA), typed as
--        Generic.Step07.SLn: its spelling is SLn's exactly (cpe, the
--        canonical words, the body), which took kA and kB from 134 s to
--        5 s;
--   KCore ℓ g π X ι
--        what remains: a point a of Assembly.SupportForms's Arg (suc ℓ), the
--        sec leaf at ι as PtA a (e), and for every rest part Y the chain
--        leaf at ι (Generic.Step07.CLs) as LiftA a at e (Zc (spl⁻¹ (X ,
--        Y)));
--   pwOf, gentAt, genH
--        KCore at every face, value, level, g, π, X and ι gives
--        FreeFace.Statement.G.GenH k (Generic.Step06.PerWord.pwOfZ and
--        gentp, with Generic.Step07's eRn and eTs).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Πo ; Π ; hom ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
open import Cayley.Comparison.Support.RootedWords using (¬-isProp)
open import Cayley.Comparison.FreeFace.Generic.Step02 using (module FF)
import Cayley.Comparison.FreeFace.Generic.Step07 as GT
import Cayley.Comparison.FreeFace.Statement as GN
open import Cayley.Comparison.FreeFace.Generic.Step06 using (module PerWord)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)

module K3 (k : ℕᵉ) where

  module TTk = FaceModels k
  open TTk using (M)

  module AtV (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
             (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
             (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
                → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
             (t : TTk.AtTheta.Lab n θ X F φ) (p : TTk.AtTheta.LabP n θ X F φ t)
             (u : TTk.AtTheta.LabT n θ X F φ) (pu : TTk.AtTheta.LabTP n θ X F φ u)
             (q : TTk.AtTheta.Qθ n θ X F φ t u) where

    module TU = GT.TTU.AtV k n θ X F φ t p u pu q
    open TU using (module V ; module GV ; module WA ; module U ; I₀ ; eRn)
    open RelModel (FaceGraphs.Grθ M n θ) (RCo.Fam (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) (FaceGraphs.Grθ-comp M n θ)
                  (RCo.famcomp (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) V.FTT V.φTT
    open Letters (FaceGraphs.Grθ M n θ) (RCo.Fam (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) (FaceGraphs.Grθ-comp M n θ)
                 (RCo.famcomp (Ob (suc (suc M))) (TTk.AtTheta.QTT n θ X F φ)) V.FTT V.φTT using (CellE)
    open Pointwise (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT using (CmpTw)
    module FA = FF.AtF (FaceGraphs.Grθ M n θ) (FaceGraphs.Grθ-comp M n θ) (TTk.AtTheta.QTT n θ X F φ) V.FTT V.φTT
    module W' = V.TTT.W
    module Rt = V.TTT.Rt

    module AtG (i : ℕᵉ) (g : V.BTT.G (suc (suc i))) (π : V.TTT.Pc (suc i) (V.BTT.pr (suc i) g)) where

      -- The relational cell of a pointwise one (the Cayley side's CPE).
      cR : V.TTT.Ac (suc i) g π
         → ⟦ ΠW (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) ⟧Tᴿ (V.TTT.cpe (suc i) g π) (snd (fst g)) (snd (fst (snd g)))
      cR c = inv (CellE (suc i) (V.TTT.cpe (suc i) g π) (snd (fst g)) (snd (fst (snd g))) ● W'.CellPE (suc i) (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (snd (fst g)) (snd (fst (snd g))) (snd (snd (snd g)))) c

      module _ (ι : I₀ (suc i)) where

        -- The free face's value: CmpTw at the canonical word through sec
        -- of the Cmp-point of the relational cell.
        Zc : V.TTT.Ac (suc i) g π → TU.SLn (suc i) g π ι
        Zc c = fst (CmpTw (NC.bodyTw (suc i)) (WA.Wᵣ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι)) (WA.Wω (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt) (WA.ap₁ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (snd (fst g)) (U.sw' (Lvl.m (tower i)) ι)))
                   (WA.ap₂ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (snd (fst (snd g))) (U.sw' (Lvl.m (tower i)) ι) , FA.apᴿ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (cR c) (U.sw' (Lvl.m (tower i)) ι)
                   , FA.ď (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (λ _ → (snd (snd (snd g)))) (U.sw' (Lvl.m (tower i)) ι) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt))

        kA : (c : V.TTT.Ac (suc i) g π)
           → Zc c ≡ fst (WA.flatB (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (W'.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (snd (fst g))) c (U.sw' (Lvl.m (tower i)) ι) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt)
        kA c =
            ap (λ z → fst (CmpTw (NC.bodyTw (suc i)) (WA.Wᵣ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι)) (WA.Wω (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt) (WA.ap₁ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (snd (fst g)) (U.sw' (Lvl.m (tower i)) ι)))
                          (WA.ap₂ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (snd (fst (snd g))) (U.sw' (Lvl.m (tower i)) ι) , z , FA.ď (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (λ _ → (snd (snd (snd g)))) (U.sw' (Lvl.m (tower i)) ι) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt)))
               (sym (FA.srcE-fwd (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (λ w₁ w₂ wᵣ → ⟦ (Lvl.B (tower (suc i))) ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) (snd (fst g)) (snd (fst (snd g))) (cR c) (U.sw' (Lvl.m (tower i)) ι)))
          ∙ sym (happly (FA.srcLE-fwd (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (λ w₁ w₂ wᵣ → ⟦ (Lvl.B (tower (suc i))) ⟧Tᴿ wᵣ) (W'.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (W'.PtHyp (suc (Lvl.m (tower i))) (NC.bodyTw (suc i)))
                                      (tt , λ _ → refl) (snd (fst g)) (snd (fst (snd g))) (λ _ → (snd (snd (snd g)))) (fst (CellE (suc i) (V.TTT.cpe (suc i) g π) (snd (fst g)) (snd (fst (snd g)))) (cR c)) (U.sw' (Lvl.m (tower i)) ι)) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt))
          ∙ ap (λ z → fst (WA.flatB (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (W'.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (snd (fst g))) z (U.sw' (Lvl.m (tower i)) ι) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt))
               (inv-ε (CellE (suc i) (V.TTT.cpe (suc i) g π) (snd (fst g)) (snd (fst (snd g))) ● W'.CellPE (suc i) (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (snd (fst g)) (snd (fst (snd g))) (snd (snd (snd g)))) c)

        -- At c = spl⁻¹ (X , Y): secOf Y's value at the word.
        kB : (X' : V.TTT.Top (suc i) g π) (Y : V.TTT.Rest (suc i) g π)
           → fst (WA.flatB (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (Lvl.B (tower (suc i))) (W'.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (snd (fst g))) (inv (V.TTT.spl (suc i) g π) (X' , Y)) (U.sw' (Lvl.m (tower i)) ι) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt)
           ≡ fst (eRn (suc i) g π) (GV.secOfV (suc i) g π Y) ι
        kB X' Y =
            ap (λ k' → k' (fsuc fzero) (WA.lt (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (Lvl.m (tower i)) (fst ι) (fsuc fzero) (snd ι)) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt))
               (FA.srcLΠ-inv (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (Lvl.m (tower i)) (Πo (Π (hom oz (oso (fstW (Lvl.m (tower i))))) (Lvl.B (tower (suc i))))) (Ob (suc (suc M)))
                             (Rt.RootLeaf (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (W'.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i)))) (snd (fst g)) _ (fst ι))
          ∙ ap (λ q → fst (WA.flatB (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (Lvl.m (tower i)) (Πo (Π (hom oz (oso (fstW (Lvl.m (tower i))))) (Lvl.B (tower (suc i))))) (Rt.RootLeaf (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (W'.PtLeaf (suc (Lvl.m (tower i))) (NC.bodyTw (suc i))) (fsuc fzero)) (snd (fst g)))
                          (Y (fsuc fzero) q) (fst ι) (WA.lt (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (Lvl.m (tower i)) (fst ι) (fsuc fzero) (snd ι)) (WA.l⁰ (V.TTT.cpe (suc i) g π) (fst (snd (snd g))) (suc (Lvl.m (tower i))) (U.sw' (Lvl.m (tower i)) ι) tt))
               (¬-isProp _ _)

    ------------------------------------------------------------------
    -- What remains of GenH: the core at one word (KCore), and GenH
    -- from it (through Generic.Step06.PerWord, with this module's copy of
    -- Generic.Step07, so that every name below is read through one copy).

    module PWl (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ)))) =
      PerWord (TU.LF.AtLevel.Arg (suc ℓ)) (TU.LF.AtLevel.PtA (suc ℓ)) (TU.LF.AtLevel.LiftA (suc ℓ))
              (V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)) (V.TTT.Rest (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g))
              (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g))
              (GV.SecRV (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)) (GV.secOfV (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g))
              (λ π c → TU.S2.Top2 (suc (suc ℓ)) g (π , c))
              (λ π → I₀ (suc ℓ)) (λ π ι → TU.SLn (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π ι)
              (λ π → eRn (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π)
              (λ π c ι → TU.CLs ℓ g π c ι) (λ π c → TU.eTs ℓ g π c)

    KCore : (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
            (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
            (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : I₀ (suc ℓ)) → Set
    KCore ℓ g π X' ι =
      Σ (TU.LF.AtLevel.Arg (suc ℓ)) (λ a →
        Σ (TU.SLn (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π ι ≃ TU.LF.AtLevel.PtA (suc ℓ) a) (λ e →
          (Y : V.TTT.Rest (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π)
          → TU.CLs ℓ g π (inv (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (X' , Y)) ι
          ≃ TU.LF.AtLevel.LiftA (suc ℓ) a
              (fst e (AtG.Zc ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι (inv (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (X' , Y))))))

    pwOf : (ℓ : ℕᵉ) (g : V.BTT.G (suc (suc (suc ℓ))))
         → ((π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
            (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : I₀ (suc ℓ)) → KCore ℓ g π X' ι)
         → PWl.PW ℓ g
    pwOf ℓ g kc = PWl.pwOfZ ℓ g (λ π X' ι →
        fst (kc π X' ι)
      , fst (snd (kc π X' ι))
      , (λ Y → AtG.Zc ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι (inv (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (X' , Y)))
      , (λ Y → AtG.kA ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι (inv (V.TTT.spl (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (X' , Y))
             ∙ AtG.kB ℓ (V.BTT.pr (suc (suc ℓ)) g) π ι X' Y)
      , snd (snd (kc π X' ι)))

    gentAt : (ℓ : ℕᵉ)
           → ((g : V.BTT.G (suc (suc (suc ℓ)))) (π : V.TTT.Pc (suc ℓ) (V.BTT.pr (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g)))
              (X' : V.TTT.Top (suc ℓ) (V.BTT.pr (suc (suc ℓ)) g) π) (ι : I₀ (suc ℓ)) → KCore ℓ g π X' ι)
           → GV.GENT (suc ℓ)
    gentAt ℓ kc g = PWl.gentp ℓ g (pwOf ℓ g (kc g))

  -- GenH from the core at one word.
  KCoreH : SSet₁
  KCoreH = (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
           (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
           (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
              → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f))
           (t : TTk.AtTheta.Lab n θ X F φ) (p : TTk.AtTheta.LabP n θ X F φ t)
           (u : TTk.AtTheta.LabT n θ X F φ) (pu : TTk.AtTheta.LabTP n θ X F φ u)
           (q : TTk.AtTheta.Qθ n θ X F φ t u) (ℓ : ℕᵉ)
           (g : AtV.TU.V.BTT.G n θ X F φ t p u pu q (suc (suc (suc ℓ))))
           (π : AtV.TU.V.TTT.Pc n θ X F φ t p u pu q (suc ℓ)
                  (AtV.TU.V.BTT.pr n θ X F φ t p u pu q (suc ℓ) (AtV.TU.V.BTT.pr n θ X F φ t p u pu q (suc (suc ℓ)) g)))
           (X' : AtV.TU.V.TTT.Top n θ X F φ t p u pu q (suc ℓ) (AtV.TU.V.BTT.pr n θ X F φ t p u pu q (suc (suc ℓ)) g) π)
           (ι : AtV.TU.I₀ n θ X F φ t p u pu q (suc ℓ))
         → AtV.KCore n θ X F φ t p u pu q ℓ g π X' ι

  genH : KCoreH → GN.G.GenH k
  genH kc n θ X F φ t p u pu q ℓ = AtV.gentAt n θ X F φ t p u pu q ℓ (kc n θ X F φ t p u pu q ℓ)
