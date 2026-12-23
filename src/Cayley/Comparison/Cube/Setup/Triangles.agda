{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The ternary naturality data at the triangles of the cube with an edge into
-- the big cone, with unique composites and quotients for each.
--
-- These are the triangles that Naturality does not already supply.  The data
-- are Tri over the packages of Setup.Vertices with closure TlmTy (as
-- Letters.Base expects them); C13 says that composites are unique, and D23
-- that quotients are.
--
--   Tc, Tcm, TcC, TcD
--                               T_c = (c, T, T′), over the moved package Sc;
--   TU, TUm      T_U = (U, T, T′), over the moved package SU;
--   TLT, TLTm    (L, T, T′), shared by chains 1 and 2;
--   TLU, TLUm    (L, U, T′), over the moved SU (chain 2); TLU', TLUm' are
--                the same terms over D's package SD (chain 3);
--   TD, TDm      D = (U, U′, T′), over D's composite package SD.
--
-- Every relation is a graph, and at every pair of objects the composite
-- of the two letter maps is the third on the nose (ι_θ reuses topE,
-- topμ and TopParts.Inclusion's μx): so the triangle relation is
-- p₁₂ ∙ p₂₃ ≡ p₁₃ (with ap topE at T_c's top → lower), by cases on the
-- first vertex's objects at T_c and T_U (where hc, hU then reduce to
-- refl), uniformly elsewhere; the closures are refl (∙-unitʳ at D).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.Triangles where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
import Cayley.Comparison.Cube.Setup.Vertices as BC
open import Cayley.Comparison.Cube.Setup.TriangleHomotopy using (TlmTy)

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      ----------------------------------------------------------------
      -- Setup.Vertices's vertices, maps and packages (references).

      ObL : Set
      ObL = BC.Sp.AtD.AtL.ObL k n hn' X' F' φ' t p w θ nIc nIU nIT

      HL : ObL → ObL → Set
      HL = BC.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT

      mL : (a b c : ObL) → HL b c → HL a b → HL a c
      mL = BC.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT

      Obc : Set
      Obc = BC.Sp.AtD.AtL.Obc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Hc : Obc → Obc → Set
      Hc = BC.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT

      mc : (a b c : Obc) → Hc b c → Hc a b → Hc a c
      mc = BC.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObU : Set
      ObU = BC.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT

      HU : ObU → ObU → Set
      HU = BC.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT

      mU : (a b c : ObU) → HU b c → HU a b → HU a c
      mU = BC.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObU' : Set
      ObU' = BC.Sp.AtD.AtL.ObU' k n hn' X' F' φ' t p w θ nIc nIU nIT

      HU' : ObU' → ObU' → Set
      HU' = BC.Sp.AtD.AtL.HU' k n hn' X' F' φ' t p w θ nIc nIU nIT

      mU' : (a b c : ObU') → HU' b c → HU' a b → HU' a c
      mU' = BC.Sp.AtD.AtL.mU' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT : Set
      ObT = BC.Sp.AtD.AtL.ObT k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT : ObT → ObT → Set
      HT = BC.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT

      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = BC.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT' : Set
      ObT' = BC.Sp.AtD.AtL.ObT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT' : ObT' → ObT' → Set
      HT' = BC.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = BC.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLc : ObL → Obc
      ιLc = BC.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLU : ObL → ObU
      ιLU = BC.Sp.AtD.AtL.ιLU k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιcT : Obc → ObT
      ιcT = BC.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιUT : ObU → ObT
      ιUT = BC.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιx : ObU → ObU'
      ιx = BC.Sp.AtD.AtL.ιx k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιU'T' : ObU' → ObT'
      ιU'T' = BC.Sp.AtD.AtL.ιU'T' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιθ : ObT → ObT'
      ιθ = BC.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιcT' : Obc → ObT'
      ιcT' = BC.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιUT' : ObU → ObT'
      ιUT' = BC.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLT : ObL → ObT
      ιLT = BC.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLU : (a b : ObL) → HL a b → HU (ιLU a) (ιLU b) → Set
      SLU = BC.Sp.AtD.AtL.SLU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLU : (a b c : ObL) {g' : HL b c} {g : HU (ιLU b) (ιLU c)} {f' : HL a b} {f : HU (ιLU a) (ιLU b)}
           → SLU b c g' g → SLU a b f' f → SLU a c (mL a b c g' f') (mU (ιLU a) (ιLU b) (ιLU c) g f)
      SmLU = BC.Sp.AtD.AtL.SmLU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLT : (a b : ObL) → HL a b → HT (ιLT a) (ιLT b) → Set
      SLT = BC.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLT : (a b c : ObL) {g' : HL b c} {g : HT (ιLT b) (ιLT c)} {f' : HL a b} {f : HT (ιLT a) (ιLT b)}
           → SLT b c g' g → SLT a b f' f → SLT a c (mL a b c g' f') (mT (ιLT a) (ιLT b) (ιLT c) g f)
      SmLT = BC.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ScT : (a b : Obc) → Hc a b → HT (ιcT a) (ιcT b) → Set
      ScT = BC.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmcT : (a b c : Obc) {g' : Hc b c} {g : HT (ιcT b) (ιcT c)} {f' : Hc a b} {f : HT (ιcT a) (ιcT b)}
           → ScT b c g' g → ScT a b f' f → ScT a c (mc a b c g' f') (mT (ιcT a) (ιcT b) (ιcT c) g f)
      SmcT = BC.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SUT : (a b : ObU) → HU a b → HT (ιUT a) (ιUT b) → Set
      SUT = BC.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmUT : (a b c : ObU) {g' : HU b c} {g : HT (ιUT b) (ιUT c)} {f' : HU a b} {f : HT (ιUT a) (ιUT b)}
           → SUT b c g' g → SUT a b f' f → SUT a c (mU a b c g' f') (mT (ιUT a) (ιUT b) (ιUT c) g f)
      SmUT = BC.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      Sθ : (a b : ObT) → HT a b → HT' (ιθ a) (ιθ b) → Set
      Sθ = BC.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      Smθ : (a b c : ObT) {g' : HT b c} {g : HT' (ιθ b) (ιθ c)} {f' : HT a b} {f : HT' (ιθ a) (ιθ b)}
          → Sθ b c g' g → Sθ a b f' f → Sθ a c (mT a b c g' f') (mT' (ιθ a) (ιθ b) (ιθ c) g f)
      Smθ = BC.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      SUx : (a b : ObU) → HU a b → HU' (ιx a) (ιx b) → Set
      SUx = BC.Sp.AtD.AtL.SUx k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmUx : (a b c : ObU) {g' : HU b c} {g : HU' (ιx b) (ιx c)} {f' : HU a b} {f : HU' (ιx a) (ιx b)}
           → SUx b c g' g → SUx a b f' f → SUx a c (mU a b c g' f') (mU' (ιx a) (ιx b) (ιx c) g f)
      SmUx = BC.Sp.AtD.AtL.SmUx k n hn' X' F' φ' t p w θ nIc nIU nIT

      SXT : (a b : ObU') → HU' a b → HT' (ιU'T' a) (ιU'T' b) → Set
      SXT = BC.Sp.AtD.AtL.SXT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmXT : (a b c : ObU') {g' : HU' b c} {g : HT' (ιU'T' b) (ιU'T' c)} {f' : HU' a b} {f : HT' (ιU'T' a) (ιU'T' b)}
           → SXT b c g' g → SXT a b f' f → SXT a c (mU' a b c g' f') (mT' (ιU'T' a) (ιU'T' b) (ιU'T' c) g f)
      SmXT = BC.Sp.AtD.AtL.SmXT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SD : (a b : ObU) → HU a b → HT' (ιU'T' (ιx a)) (ιU'T' (ιx b)) → Set
      SD = BC.Sp.AtD.AtL.SD k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmD : (a b c : ObU) {g' : HU b c} {g : HT' (ιU'T' (ιx b)) (ιU'T' (ιx c))} {f' : HU a b}
            {f : HT' (ιU'T' (ιx a)) (ιU'T' (ιx b))}
          → SD b c g' g → SD a b f' f → SD a c (mU a b c g' f') (mT' (ιU'T' (ιx a)) (ιU'T' (ιx b)) (ιU'T' (ιx c)) g f)
      SmD = BC.Sp.AtD.AtL.SmD k n hn' X' F' φ' t p w θ nIc nIU nIT

      Sc : (a b : Obc) → Hc a b → HT' (ιcT' a) (ιcT' b) → Set
      Sc = BC.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Smc : (a b c : Obc) {g' : Hc b c} {g : HT' (ιcT' b) (ιcT' c)} {f' : Hc a b} {f : HT' (ιcT' a) (ιcT' b)}
          → Sc b c g' g → Sc a b f' f → Sc a c (mc a b c g' f') (mT' (ιcT' a) (ιcT' b) (ιcT' c) g f)
      Smc = BC.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT

      SU : (a b : ObU) → HU a b → HT' (ιUT' a) (ιUT' b) → Set
      SU = BC.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmU : (a b c : ObU) {g' : HU b c} {g : HT' (ιUT' b) (ιUT' c)} {f' : HU a b} {f : HT' (ιUT' a) (ιUT' b)}
          → SU b c g' g → SU a b f' f → SU a c (mU a b c g' f') (mT' (ιUT' a) (ιUT' b) (ιUT' c) g f)
      SmU = BC.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLT' : (a b : ObL) → HL a b → HT' (ιcT' (ιLc a)) (ιcT' (ιLc b)) → Set
      SLT' = BC.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLT' : (a b c : ObL) {g' : HL b c} {g : HT' (ιcT' (ιLc b)) (ιcT' (ιLc c))} {f' : HL a b}
              {f : HT' (ιcT' (ιLc a)) (ιcT' (ιLc b))}
            → SLT' b c g' g → SLT' a b f' f
            → SLT' a c (mL a b c g' f') (mT' (ιcT' (ιLc a)) (ιcT' (ιLc b)) (ιcT' (ιLc c)) g f)
      SmLT' = BC.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- T_c = (c, T, T′).

      topE : (b : Ob M) (w₁ : ⊤) (w₂ : X' (fsuc b)) → Hc (fzero , w₁) (fsuc b , w₂) → HT' (fzero , w₁) (fsuc (fsuc b) , w₂)
      topE b w₁ w₂ = fst (SqH.Sp.AtD.AtL.topE k n hn' X' F' φ' hM t p w nIc nIT b w₁ w₂)

      Tc : (a b : Obc) → Tri (ScT a b) (Sθ (ιcT a) (ιcT b)) (Sc a b)
      Tc (fzero , w₁)  (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIc fzero (fst u₁))
      Tc (fzero , w₁)  (fsuc b , w₂) u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = ap (topE b w₁ w₂) p₁₂ ∙ p₂₃ ≡ p₁₃
      Tc (fsuc a , w₁) (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIc (fsuc a) (fst u₁))
      Tc (fsuc a , w₁) (fsuc b , w₂) u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      Tcm : TlmTy ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc
      Tcm a b (fzero , w₃) {g₁ = g₁} tg tf = ⊥-elim (nIc (fst b) (fst g₁))
      Tcm a (fzero , w₂) (fsuc c , w₃) {f₁ = f₁} tg tf = ⊥-elim (nIc (fst a) (fst f₁))
      Tcm (fzero , w₁)  (fsuc b , w₂) (fsuc c , w₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl
      Tcm (fsuc a , w₁) (fsuc b , w₂) (fsuc c , w₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TcC : (a b : Obc) → C13 (Tc a b)
      TcC (fzero , w₁)  (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₂₃ = ⊥-elim (nIc fzero (fst u₁))
      TcC (fzero , w₁)  (fsuc b , w₂) u₁ u₂ u₃ p₁₂ p₂₃ = (ap (topE b w₁ w₂) p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }
      TcC (fsuc a , w₁) (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₂₃ = ⊥-elim (nIc (fsuc a) (fst u₁))
      TcC (fsuc a , w₁) (fsuc b , w₂) u₁ u₂ u₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TcD : (a b : Obc) → D23 (Tc a b)
      TcD (fzero , w₁)  (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₁₃    = ⊥-elim (nIc fzero (fst u₁))
      TcD (fzero , w₁)  (fsuc b , w₂) u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }
      TcD (fsuc a , w₁) (fzero , w₂)  u₁ u₂ u₃ p₁₂ p₁₃    = ⊥-elim (nIc (fsuc a) (fst u₁))
      TcD (fsuc a , w₁) (fsuc b , w₂) u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      ----------------------------------------------------------------
      -- T_U = (U, T, T′).

      TU : (a b : ObU) → Tri (SUT a b) (Sθ (ιUT a) (ιUT b)) (SU a b)
      TU (fzero , u₁)  (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIU fzero (fst v₁))
      TU (fzero , u₁)  (fsuc b , u₂) v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃
      TU (fsuc a , u₁) (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = ⊥-elim (nIU (fsuc a) (fst v₁))
      TU (fsuc a , u₁) (fsuc b , u₂) v₁ v₂ v₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TUm : TlmTy ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU
      TUm a b (fzero , u₃) {g₁ = g₁} tg tf = ⊥-elim (nIU (fst b) (fst g₁))
      TUm a (fzero , u₂) (fsuc c , u₃) {f₁ = f₁} tg tf = ⊥-elim (nIU (fst a) (fst f₁))
      TUm (fzero , u₁)  (fsuc b , u₂) (fsuc c , u₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl
      TUm (fsuc a , u₁) (fsuc b , u₂) (fsuc c , u₃) {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TUC : (a b : ObU) → C13 (TU a b)
      TUC (fzero , u₁)  (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₂₃ = ⊥-elim (nIU fzero (fst v₁))
      TUC (fzero , u₁)  (fsuc b , u₂) v₁ v₂ v₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }
      TUC (fsuc a , u₁) (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₂₃ = ⊥-elim (nIU (fsuc a) (fst v₁))
      TUC (fsuc a , u₁) (fsuc b , u₂) v₁ v₂ v₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TUD : (a b : ObU) → D23 (TU a b)
      TUD (fzero , u₁)  (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₁₃  = ⊥-elim (nIU fzero (fst v₁))
      TUD (fzero , u₁)  (fsuc b , u₂) v₁ v₂ v₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }
      TUD (fsuc a , u₁) (fzero , u₂)  v₁ v₂ v₃ p₁₂ p₁₃  = ⊥-elim (nIU (fsuc a) (fst v₁))
      TUD (fsuc a , u₁) (fsuc b , u₂) v₁ v₂ v₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      ----------------------------------------------------------------
      -- (L, T, T′): every letter map is the identity at L's images.

      TLT : (a b : ObL) → Tri (SLT a b) (Sθ (ιLT a) (ιLT b)) (SLT' a b)
      TLT a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TLTm : TlmTy ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT
      TLTm a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TLTC : (a b : ObL) → C13 (TLT a b)
      TLTC a b u₁ u₂ u₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TLTD : (a b : ObL) → D23 (TLT a b)
      TLTD a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      ----------------------------------------------------------------
      -- (L, U, T′), over the moved SU (chain 2) and over SD (chain 3).

      TLU : (a b : ObL) → Tri (SLU a b) (SU (ιLU a) (ιLU b)) (SLT' a b)
      TLU a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TLUm : TlmTy ιLU ιUT' HL HU HT' mL mU mT' SLU SmLU SU SmU SLT' SmLT' TLU
      TLUm a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TLU' : (a b : ObL) → Tri (SLU a b) (SD (ιLU a) (ιLU b)) (SLT' a b)
      TLU' = TLU

      TLUm' : TlmTy ιLU (λ o → ιU'T' (ιx o)) HL HU HT' mL mU mT' SLU SmLU SD SmD SLT' SmLT' TLU'
      TLUm' = TLUm

      ----------------------------------------------------------------
      -- D = (U, U′, T′), over D's composite package.

      TD : (a b : ObU) → Tri (SUx a b) (SXT (ιx a) (ιx b)) (SD a b)
      TD a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TDm : TlmTy ιx ιU'T' HU HU' HT' mU mU' mT' SUx SmUx SXT SmXT SD SmD TD
      TDm a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = ∙-unitʳ _

      TDD : (a b : ObU) → D23 (TD a b)
      TDD a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }
