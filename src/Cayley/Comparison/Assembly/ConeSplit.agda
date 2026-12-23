{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A cone over the faces of dimension ≤ M + 1 is a cone over those of
-- dimension ≤ M with, for each new face, a label and the data through the
-- face, given (R1) and (R2).
--
--   split : Bg.Cone ρ' λb
--             ≃ Σ (c : Sm.Cone ρ λs).
--                 (θ : Th (M+2) (n+1)) → Σ (x : X' fzero). D θ c x
--
-- with the big cone (degrees ≤ M + 1, cells λb) and the small cone
-- (degrees ≤ M, cells λs) of Assembly.Cones, and
--
--   D θ (t, p, μ) x = Σ (q : Qθ θ t x). Θ θ x q μ
--
-- the data through the face θ with label x: its layer-0 paths q
-- (Assembly.Labels), and the ⊤⊤-model's top parts through ι over c's cells μ
-- (Assembly.ConePeeling.AtTP.Th.Θ), whose base is the point of the ⊤-model
-- of x's cone (λu x, from the cells μx x of the cone that the first peel
-- gives for x).
--
-- Proof: the labels and paths split (Assembly.Labels.labE), the cells split
-- (Assembly.ConePeeling's cellsB2), and a rearrangement; then the faces as
-- thinnings.
--
-- The cells λb, λs, the cones' own (R1) ρ, ρ', ρu (Assembly.Cones's R1c),
-- and the cells μx of the cones of the top simplices come from the tower.
-- The labels of x's cone must be Ftx x, φtx x on the nose.  The hypotheses
-- are (R1), as hT, h⊤, r⊤, hX, rX, cX, and (R2), as g2, q2, f2, at every
-- point.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Assembly.ConeSplit (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
open ConePeeling k using (M ; module AtData)

module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
  (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
  (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
      → F' a c (SL.Δ≤-comp (suc M) a b c g f)
      ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
  (hM : M < suc M) where

  open AtData n hn' X' F' φ' hM

  module In (λb : Bg.TS.Pc (suc k) Bg.gs) (λs : Sm.TS.Pc k Sm.gs)
            (ρ : (t : Sm.Ftop) (p : Sm.φtop t) → Sm.AtTop.R1c t p)
            (ρ' : (t' : Bg.Ftop) (p' : Bg.φtop t') → Bg.AtTop.R1c t' p')
            (ρu : (x : X' fzero) → U.R1c x)
            (μx : (x : X' fzero) → U.Cells x (ρu x) λs) where

    -- The point of the ⊤-model of x's cone.
    λu : (x : X' fzero) → U.T⊤.Pc x (suc k) Tp.g⊤
    λu x = inv (U.cellsE x (ρu x)) (λs , μx x)

    module P (t : Sm.Ftop) (p : Sm.φtop t) = AtTP t p (ρ t p) λs
    module W (t : Sm.Ftop) (p : Sm.φtop t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (Qθ θ t)) =
      P.AtW t p w (ρ' (fst (fst labE (t , p , w))) (snd (fst labE (t , p , w)))) λb

    -- The hypotheses' types, by name (so that an instance refers to them
    -- without restating them; Assembly.ConeStepBase).
    HT : Set
    HT = (t : Sm.Ftop) (p : Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero) (q : Qθ θ t x) → P.Th.R1T t p θ x q

    H⊤T : HT → Set
    H⊤T hT = (t : Sm.Ftop) (p : Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero) (q : Qθ θ t x)
           → P.Th.T.R1 t p θ x q k (P.Th.Mod.pr t p θ x q k (P.Th.Mod.top t p θ x q (hT t p θ x q) (λu x))) (P.Sml.top t p)

    R⊤T : (hT : HT) → H⊤T hT → Set
    R⊤T hT h⊤ = (t : Sm.Ftop) (p : Sm.φtop t) (θ : Δ₊ (suc M) n) (x : X' fzero) (q : Qθ θ t x)
              → P.Th.T.RL t p θ x q k (P.Th.Mod.pr t p θ x q k (P.Th.Mod.top t p θ x q (hT t p θ x q) (λu x))) (P.Sml.top t p)
                          (h⊤ t p θ x q)

    -- (R1) for the ⊤⊤-models: the first peel, and against c's telescope.
    module Hyps1 (hT : HT) (h⊤ : H⊤T hT) (r⊤ : R⊤T hT h⊤) where

      -- The data through θ with label x, over the small cone c.
      D : Δ₊ (suc M) n → Sm.Cone ρ λs → X' fzero → Set
      D θ (t , p , μ) x = Σ (Qθ θ t x) (λ q → P.Th.Θ t p θ x q (hT t p θ x q) (λu x) (h⊤ t p θ x q) (r⊤ t p θ x q) (fst (P.Sml.cellsS t p) μ))

      module C (t : Sm.Ftop) (p : Sm.φtop t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (Qθ θ t)) =
        W.Cells t p w (λ θ → hT t p θ (fst (w θ)) (snd (w θ))) (λ θ → λu (fst (w θ)))

      -- Hyps2's parameter types, by name.
      WT : Sm.Ftop → Set
      WT t = (θ : Δ₊ (suc M) n) → Σ (X' fzero) (Qθ θ t)

      HXT : Set
      HXT = (t : Sm.Ftop) (p : Sm.φtop t) (w : WT t) → W.ET.TX.R1 t p w k (W.Big.pr t p w k (W.Big.top t p w)) (P.Sml.top t p)

      RXT : HXT → Set
      RXT hX = (t : Sm.Ftop) (p : Sm.φtop t) (w : WT t) → W.ET.TX.RL t p w k (W.Big.pr t p w k (W.Big.top t p w)) (P.Sml.top t p) (hX t p w)

      CXT : Set
      CXT = (t : Sm.Ftop) (p : Sm.φtop t) (w : WT t) (π : W.Big.P t p w (suc k) (W.Big.top t p w)) → isContr (W.Big.Rest t p w (suc k) (W.Big.top t p w) π)

      G2T : HXT → Set
      G2T hX = (t : Sm.Ftop) (p : Sm.φtop t) (w : WT t)
             → W.ET.EI.R2 t p w k (W.Big.pr t p w k (W.Big.top t p w)) (C.gT' t p w) (P.Sml.top t p) (hX t p w)
                          (λ θ → h⊤ t p θ (fst (w θ)) (snd (w θ)))

      Q2T : (hX : HXT) → G2T hX → Set
      Q2T hX g2 = (t : Sm.Ftop) (p : Sm.φtop t) (w : WT t)
                → W.ET.R2L t p w k (W.Big.pr t p w k (W.Big.top t p w)) (C.gT' t p w) (P.Sml.top t p) (hX t p w)
                           (λ θ → h⊤ t p θ (fst (w θ)) (snd (w θ))) (g2 t p w)

      F2T : (hX : HXT) → RXT hX → (g2 : G2T hX) → Q2T hX g2 → Set
      F2T hX rX g2 q2 = (t : Sm.Ftop) (p : Sm.φtop t) (w : WT t)
                      → W.ET.R2F t p w k (W.Big.top t p w) (C.gT t p w) (P.Sml.top t p) (hX t p w)
                                 (λ θ → h⊤ t p θ (fst (w θ)) (snd (w θ))) (rX t p w)
                                 (λ θ → r⊤ t p θ (fst (w θ)) (snd (w θ))) (g2 t p w) (q2 t p w)

      -- (R1) and (R2) for the big cone.
      module Hyps2 (hX : HXT) (rX : RXT hX) (cX : CXT) (g2 : G2T hX) (q2 : Q2T hX g2) (f2 : F2T hX rX g2 q2) where

        -- The data through θ at the labels in w, without its layer 0.
        ΘW : (t : Sm.Ftop) (p : Sm.φtop t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (Qθ θ t))
           → P.SA.Cells t p (ρ t p) λs → Δ₊ (suc M) n → Set
        ΘW t p w μ θ = P.Th.Θ t p θ (fst (w θ)) (snd (w θ)) (hT t p θ (fst (w θ)) (snd (w θ))) (λu (fst (w θ)))
                                (h⊤ t p θ (fst (w θ)) (snd (w θ))) (r⊤ t p θ (fst (w θ)) (snd (w θ))) (fst (P.Sml.cellsS t p) μ)

        private
          assocL : {A : Set} {B : A → Set} {E : (a : A) → B a → Set}
                 → Σ A (λ a → Σ (B a) (E a)) ≃ Σ (Σ A B) (λ ab → E (fst ab) (snd ab))
          assocL = (λ { (a , b , c) → (a , b) , c }) , qinv→isEquiv (λ { ((a , b) , c) → a , b , c }) (λ _ → refl) (λ _ → refl)

          cellsAt : (s : LabS)
                  → Bg.AtTop.Cells (fst (fst labE s)) (snd (fst labE s)) (ρ' (fst (fst labE s)) (snd (fst labE s))) λb
                  ≃ Σ (P.SA.Cells (fst s) (fst (snd s)) (ρ (fst s) (fst (snd s))) λs)
                      (λ μ → (θ : Δ₊ (suc M) n) → ΘW (fst s) (fst (snd s)) (snd (snd s)) μ θ)
          cellsAt (t , p , w) =
              C.Hyp.cellsB2 t p w (hX t p w) (rX t p w) (cX t p w)
                            (λ θ → h⊤ t p θ (fst (w θ)) (snd (w θ))) (λ θ → r⊤ t p θ (fst (w θ)) (snd (w θ)))
                            (g2 t p w) (q2 t p w) (f2 t p w)
            ● Σ-fib (λ μ → ≃-refl)

        split : Bg.Cone ρ' λb ≃ Σ (Sm.Cone ρ λs) (λ c → (θ : Δ₊ (suc M) n) → Σ (X' fzero) (D θ c))
        split = assocL
              ● ≃-sym (Σ-base labE (λ tp → Bg.AtTop.Cells (fst tp) (snd tp) (ρ' (fst tp) (snd tp)) λb))
              ● Σ-fib cellsAt
              ● rearr
          where
            rearr : Σ LabS (λ s → Σ (P.SA.Cells (fst s) (fst (snd s)) (ρ (fst s) (fst (snd s))) λs)
                                    (λ μ → (θ : Δ₊ (suc M) n) → ΘW (fst s) (fst (snd s)) (snd (snd s)) μ θ))
                  ≃ Σ (Sm.Cone ρ λs) (λ c → (θ : Δ₊ (suc M) n) → Σ (X' fzero) (D θ c))
            rearr = (λ { ((t , p , w) , μ , f) → (t , p , μ) , (λ θ → fst (w θ) , snd (w θ) , f θ) })
                  , qinv→isEquiv (λ { ((t , p , μ) , g) → (t , p , (λ θ → fst (g θ) , fst (snd (g θ))))
                                                        , μ , (λ θ → snd (snd (g θ))) })
                                 (λ _ → refl) (λ _ → refl)
