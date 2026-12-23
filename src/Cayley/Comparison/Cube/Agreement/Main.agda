{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The small cone c, the label cone U, and the lower data L embed in the
-- model T at a face; c and U cover its objects, and meet in L.
--
-- These are the facts about the actual graphs that the agreement of
-- Agreement.Agreement needs.  All later folders of the cube take the names
-- of the graphs from here.
--
--   c   along j (jF on indices), with embc, decc, and F21c from
--       DivisionInstance (top → sec leaves the image);
--   U   along fsuc over the label equivalence HI.eW: embU, decU, cloU
--       through FsucIm (fibEU: U's fibres are FsucIm's along Σ-fib eW), F21U
--       = equiv-fib HI.eH;
--   L   along fsuc ∘ fsuc: embL, decL, cloL by FFIm (nothing enters the top,
--       and only the top enters sec), F21L = singl-contr' (the naturality
--       relation out of L is the path type).
--
-- On objects: cov (the only object outside c's image is sec, which is U's),
-- meet (an object in c's and U's images is lower, hence L's), and Lc (L's
-- objects are c's, by refl).
--
-- The names are written out with all their parameters, not through copies of
-- the modules.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Agreement.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Fin ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; Fin-isSet)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23)
open import Cayley.Comparison.Naturality.Squares.Composites using (singl-contr')
open import Cayley.Comparison.Cube.Setup.TriangleHomotopy using (TlmTy)
open import Cayley.Comparison.Naturality.Squares.Division using (module FsucIm)
open import Cayley.Comparison.Cube.Agreement.Division using (prop-≃ ; dec-≃ ; equiv-fib)
import Cayley.Comparison.Naturality.Squares.Letters as SqL
import Cayley.Comparison.Cube.Setup.Vertices as BC
import Cayley.Comparison.Cube.Setup.Triangles as CT
import Cayley.Comparison.Cube.Agreement.DivisionInstance as DT

------------------------------------------------------------------------
-- Generic: fsuc is not fzero; the image of fsuc ∘ fsuc on a category of
-- elements (an embedding, decidable, and closed under letters when
-- nothing enters fzero and only fzero enters fsuc fzero).

fsuc≢fzero : {m : ℕ} {a : Fin m} → _≡_ {A = Fin (suc m)} (fsuc a) fzero → ⊥
fsuc≢fzero e = tr isS e tt
  where
    isS : {m : ℕ} → Fin (suc m) → Set
    isS fzero    = ⊥
    isS (fsuc _) = ⊤

module FFIm {n : ℕ} (W : Fin (suc (suc n)) → Set) where

  Ob₀ Ob' : Set
  Ob₀ = Σ (Fin (suc (suc n))) W
  Ob' = Σ (Fin n) (λ a → W (fsuc (fsuc a)))

  ι : Ob' → Ob₀
  ι o = fsuc (fsuc (fst o)) , snd o

  ImF : Ob₀ → Set
  ImF y = Σ Ob' (λ o → ι o ≡ y)

  private
    predFF : Fin n → Fin (suc (suc n)) → Fin n
    predFF d fzero           = d
    predFF d (fsuc fzero)    = d
    predFF d (fsuc (fsuc i)) = i

    ff-inj : {a b : Fin n} → _≡_ {A = Fin (suc (suc n))} (fsuc (fsuc a)) (fsuc (fsuc b)) → a ≡ b
    ff-inj {a} q = ap (predFF a) q

    Pre : Fin (suc (suc n)) → Set
    Pre x = Σ (Fin n) (λ b → fsuc (fsuc b) ≡ x)

    pre-isProp : (x : Fin (suc (suc n))) → isProp (Pre x)
    pre-isProp x (b , e) (b' , e') = Σ-path (ff-inj (e ∙ sym e')) (Fin-isSet _ _ _ _)

    tr-sym : {x y : Fin (suc (suc n))} (e : x ≡ y) (w : W y) → tr W e (tr W (sym e) w) ≡ w
    tr-sym refl w = refl

    toP : (y : Ob₀) → ImF y → Pre (fst y)
    toP y (o , q) = fst o , ap fst q

    fromP : (y : Ob₀) → Pre (fst y) → ImF y
    fromP (x , w) (b , e) = (b , tr W (sym e) w) , Σ-path e (tr-sym e w)

    ft : (y : Ob₀) (u : ImF y) → fromP y (toP y u) ≡ u
    ft .(fsuc (fsuc b) , w) ((b , w) , refl) = refl

  embFF : (y : Ob₀) → isProp (ImF y)
  embFF y u v = sym (ft y u) ∙ ap (fromP y) (pre-isProp (fst y) (toP y u) (toP y v)) ∙ ft y v

  decFF : (y : Ob₀) → Dec (ImF y)
  decFF (fzero , w)         = no (λ { (o , ()) })
  decFF (fsuc fzero , w)    = no (λ { (o , ()) })
  decFF (fsuc (fsuc a) , w) = yes ((a , w) , refl)

  cloFF : (H : Ob₀ → Ob₀ → Set) (noIn : (x d : Ob₀) → fst d ≡ fzero → H x d → ⊥)
          (noSec : (x d : Ob₀) → fst d ≡ fsuc fzero → H x d → fst x ≡ fzero)
          (x y : Ob₀) → H x y → ImF x → ImF y
  cloFF H noIn noSec x (fzero , w)         h _       = ⊥-elim (noIn x (fzero , w) refl h)
  cloFF H noIn noSec x (fsuc fzero , w)    h (o , e) = ⊥-elim (fsuc≢fzero (ap fst e ∙ noSec x (fsuc fzero , w) refl h))
  cloFF H noIn noSec x (fsuc (fsuc b) , w) h _       = (b , w) , refl

------------------------------------------------------------------------
-- At the cube's telescope.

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
      -- Setup.Triangles's names (references).

      ObL : Set
      ObL = CT.Sp.AtD.AtL.ObL k n hn' X' F' φ' t p w θ nIc nIU nIT

      HL : ObL → ObL → Set
      HL = CT.Sp.AtD.AtL.HL k n hn' X' F' φ' t p w θ nIc nIU nIT

      mL : (a b c : ObL) → HL b c → HL a b → HL a c
      mL = CT.Sp.AtD.AtL.mL k n hn' X' F' φ' t p w θ nIc nIU nIT

      Obc : Set
      Obc = CT.Sp.AtD.AtL.Obc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Hc : Obc → Obc → Set
      Hc = CT.Sp.AtD.AtL.Hc k n hn' X' F' φ' t p w θ nIc nIU nIT

      mc : (a b c : Obc) → Hc b c → Hc a b → Hc a c
      mc = CT.Sp.AtD.AtL.mc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObU : Set
      ObU = CT.Sp.AtD.AtL.ObU k n hn' X' F' φ' t p w θ nIc nIU nIT

      HU : ObU → ObU → Set
      HU = CT.Sp.AtD.AtL.HU k n hn' X' F' φ' t p w θ nIc nIU nIT

      mU : (a b c : ObU) → HU b c → HU a b → HU a c
      mU = CT.Sp.AtD.AtL.mU k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT : Set
      ObT = CT.Sp.AtD.AtL.ObT k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT : ObT → ObT → Set
      HT = CT.Sp.AtD.AtL.HT k n hn' X' F' φ' t p w θ nIc nIU nIT

      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = CT.Sp.AtD.AtL.mT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ObT' : Set
      ObT' = CT.Sp.AtD.AtL.ObT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      HT' : ObT' → ObT' → Set
      HT' = CT.Sp.AtD.AtL.HT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = CT.Sp.AtD.AtL.mT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLc : ObL → Obc
      ιLc = CT.Sp.AtD.AtL.ιLc k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιcT : Obc → ObT
      ιcT = CT.Sp.AtD.AtL.ιcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιUT : ObU → ObT
      ιUT = CT.Sp.AtD.AtL.ιUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιθ : ObT → ObT'
      ιθ = CT.Sp.AtD.AtL.ιθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιcT' : Obc → ObT'
      ιcT' = CT.Sp.AtD.AtL.ιcT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιUT' : ObU → ObT'
      ιUT' = CT.Sp.AtD.AtL.ιUT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      ιLT : ObL → ObT
      ιLT = CT.Sp.AtD.AtL.ιLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLT : (a b : ObL) → HL a b → HT (ιLT a) (ιLT b) → Set
      SLT = CT.Sp.AtD.AtL.SLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLT : (a b c : ObL) {g' : HL b c} {g : HT (ιLT b) (ιLT c)} {f' : HL a b} {f : HT (ιLT a) (ιLT b)}
           → SLT b c g' g → SLT a b f' f → SLT a c (mL a b c g' f') (mT (ιLT a) (ιLT b) (ιLT c) g f)
      SmLT = CT.Sp.AtD.AtL.SmLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      ScT : (a b : Obc) → Hc a b → HT (ιcT a) (ιcT b) → Set
      ScT = CT.Sp.AtD.AtL.ScT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmcT : (a b c : Obc) {g' : Hc b c} {g : HT (ιcT b) (ιcT c)} {f' : Hc a b} {f : HT (ιcT a) (ιcT b)}
           → ScT b c g' g → ScT a b f' f → ScT a c (mc a b c g' f') (mT (ιcT a) (ιcT b) (ιcT c) g f)
      SmcT = CT.Sp.AtD.AtL.SmcT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SUT : (a b : ObU) → HU a b → HT (ιUT a) (ιUT b) → Set
      SUT = CT.Sp.AtD.AtL.SUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmUT : (a b c : ObU) {g' : HU b c} {g : HT (ιUT b) (ιUT c)} {f' : HU a b} {f : HT (ιUT a) (ιUT b)}
           → SUT b c g' g → SUT a b f' f → SUT a c (mU a b c g' f') (mT (ιUT a) (ιUT b) (ιUT c) g f)
      SmUT = CT.Sp.AtD.AtL.SmUT k n hn' X' F' φ' t p w θ nIc nIU nIT

      Sθ : (a b : ObT) → HT a b → HT' (ιθ a) (ιθ b) → Set
      Sθ = CT.Sp.AtD.AtL.Sθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      Smθ : (a b c : ObT) {g' : HT b c} {g : HT' (ιθ b) (ιθ c)} {f' : HT a b} {f : HT' (ιθ a) (ιθ b)}
          → Sθ b c g' g → Sθ a b f' f → Sθ a c (mT a b c g' f') (mT' (ιθ a) (ιθ b) (ιθ c) g f)
      Smθ = CT.Sp.AtD.AtL.Smθ k n hn' X' F' φ' t p w θ nIc nIU nIT

      Sc : (a b : Obc) → Hc a b → HT' (ιcT' a) (ιcT' b) → Set
      Sc = CT.Sp.AtD.AtL.Sc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Smc : (a b c : Obc) {g' : Hc b c} {g : HT' (ιcT' b) (ιcT' c)} {f' : Hc a b} {f : HT' (ιcT' a) (ιcT' b)}
          → Sc b c g' g → Sc a b f' f → Sc a c (mc a b c g' f') (mT' (ιcT' a) (ιcT' b) (ιcT' c) g f)
      Smc = CT.Sp.AtD.AtL.Smc k n hn' X' F' φ' t p w θ nIc nIU nIT

      SU : (a b : ObU) → HU a b → HT' (ιUT' a) (ιUT' b) → Set
      SU = CT.Sp.AtD.AtL.SU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmU : (a b c : ObU) {g' : HU b c} {g : HT' (ιUT' b) (ιUT' c)} {f' : HU a b} {f : HT' (ιUT' a) (ιUT' b)}
          → SU b c g' g → SU a b f' f → SU a c (mU a b c g' f') (mT' (ιUT' a) (ιUT' b) (ιUT' c) g f)
      SmU = CT.Sp.AtD.AtL.SmU k n hn' X' F' φ' t p w θ nIc nIU nIT

      SLT' : (a b : ObL) → HL a b → HT' (ιcT' (ιLc a)) (ιcT' (ιLc b)) → Set
      SLT' = CT.Sp.AtD.AtL.SLT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      SmLT' : (a b c : ObL) {g' : HL b c} {g : HT' (ιcT' (ιLc b)) (ιcT' (ιLc c))} {f' : HL a b}
              {f : HT' (ιcT' (ιLc a)) (ιcT' (ιLc b))}
            → SLT' b c g' g → SLT' a b f' f
            → SLT' a c (mL a b c g' f') (mT' (ιcT' (ιLc a)) (ιcT' (ιLc b)) (ιcT' (ιLc c)) g f)
      SmLT' = CT.Sp.AtD.AtL.SmLT' k n hn' X' F' φ' t p w θ nIc nIU nIT

      Tc : (a b : Obc) → Tri (ScT a b) (Sθ (ιcT a) (ιcT b)) (Sc a b)
      Tc = CT.Sp.AtD.AtL.Tc k n hn' X' F' φ' t p w θ nIc nIU nIT

      Tcm : TlmTy ιcT ιθ Hc HT HT' mc mT mT' ScT SmcT Sθ Smθ Sc Smc Tc
      Tcm = CT.Sp.AtD.AtL.Tcm k n hn' X' F' φ' t p w θ nIc nIU nIT

      TcC : (a b : Obc) → C13 (Tc a b)
      TcC = CT.Sp.AtD.AtL.TcC k n hn' X' F' φ' t p w θ nIc nIU nIT

      TcD : (a b : Obc) → D23 (Tc a b)
      TcD = CT.Sp.AtD.AtL.TcD k n hn' X' F' φ' t p w θ nIc nIU nIT

      TU : (a b : ObU) → Tri (SUT a b) (Sθ (ιUT a) (ιUT b)) (SU a b)
      TU = CT.Sp.AtD.AtL.TU k n hn' X' F' φ' t p w θ nIc nIU nIT

      TUm : TlmTy ιUT ιθ HU HT HT' mU mT mT' SUT SmUT Sθ Smθ SU SmU TU
      TUm = CT.Sp.AtD.AtL.TUm k n hn' X' F' φ' t p w θ nIc nIU nIT

      TUC : (a b : ObU) → C13 (TU a b)
      TUC = CT.Sp.AtD.AtL.TUC k n hn' X' F' φ' t p w θ nIc nIU nIT

      TUD : (a b : ObU) → D23 (TU a b)
      TUD = CT.Sp.AtD.AtL.TUD k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLT : (a b : ObL) → Tri (SLT a b) (Sθ (ιLT a) (ιLT b)) (SLT' a b)
      TLT = CT.Sp.AtD.AtL.TLT k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLTm : TlmTy ιLT ιθ HL HT HT' mL mT mT' SLT SmLT Sθ Smθ SLT' SmLT' TLT
      TLTm = CT.Sp.AtD.AtL.TLTm k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLTC : (a b : ObL) → C13 (TLT a b)
      TLTC = CT.Sp.AtD.AtL.TLTC k n hn' X' F' φ' t p w θ nIc nIU nIT

      TLTD : (a b : ObL) → D23 (TLT a b)
      TLTD = CT.Sp.AtD.AtL.TLTD k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- T's labels, U's label equivalence and letters, and T's letters
      -- into the top and into sec (Squares.Letters's, references).

      WT : Fin (suc (suc (suc M))) → Set
      WT a = SqL.Sp.AtD.AtTh.QT k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
               (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
               (snd (w θ)) nIc nIU a tt

      eWU : (a : Fin (suc (suc M))) → _ ≃ WT (fsuc a)
      eWU = SqL.Sp.AtD.AtTh.HI.eW k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
              (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
              (snd (w θ)) nIc nIU

      eHU : (x y : ObU) → HU x y ≃ HT (ιUT x) (ιUT y)
      eHU = SqL.Sp.AtD.AtTh.HI.eH k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
              (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
              (snd (w θ)) nIc nIU

      noInT : (x d : ObT) → fst d ≡ fzero → HT x d → ⊥
      noInT = SqL.Sp.AtD.AtTh.HI.T.noIn∫ k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
                (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
                (snd (w θ)) nIc nIU

      noSecT : (x d : ObT) → fst d ≡ fsuc fzero → HT x d → fst x ≡ fzero
      noSecT = SqL.Sp.AtD.AtTh.noSecT k n hn' X' F' φ' (BC.Sp.AtD.hM k n hn' X' F' φ') t p θ
                 (BC.Sp.AtD.AtL.tz k n hn' X' F' φ' t p w θ nIc nIU nIT) (BC.Sp.AtD.AtL.pz k n hn' X' F' φ' t p w θ nIc nIU nIT)
                 (snd (w θ)) nIc nIU

      ----------------------------------------------------------------
      -- Leg U: fsuc over eWU.

      fibEU : (y : ObT) → Σ ObU (λ o → ιUT o ≡ y) ≃ FsucIm.ImF {suc (suc M)} WT y
      fibEU y = Σ-base (Σ-fib eWU) (λ o → FsucIm.ι {suc (suc M)} WT o ≡ y)

      embU : (y : ObT) → isProp (Σ ObU (λ o → ιUT o ≡ y))
      embU y = prop-≃ (fibEU y) (FsucIm.embF {suc (suc M)} WT y)

      decU : (y : ObT) → Dec (Σ ObU (λ o → ιUT o ≡ y))
      decU y = dec-≃ (fibEU y) (FsucIm.decF {suc (suc M)} WT y)

      cloU : (x y : ObT) → HT x y → Σ ObU (λ o → ιUT o ≡ x) → Σ ObU (λ o → ιUT o ≡ y)
      cloU x y h u = inv (fibEU y) (FsucIm.cloF {suc (suc M)} WT HT noInT x y h (fst (fibEU x) u))

      F21U : (a b : ObU) (u₂ : HT (ιUT a) (ιUT b)) → isContr (Σ (HU a b) (λ u₁ → SUT a b u₁ u₂))
      F21U a b u₂ = equiv-fib (eHU a b) u₂

      ----------------------------------------------------------------
      -- Leg L: fsuc ∘ fsuc.

      embL : (y : ObT) → isProp (Σ ObL (λ o → ιLT o ≡ y))
      embL = FFIm.embFF {suc M} WT

      decL : (y : ObT) → Dec (Σ ObL (λ o → ιLT o ≡ y))
      decL = FFIm.decFF {suc M} WT

      cloL : (x y : ObT) → HT x y → Σ ObL (λ o → ιLT o ≡ x) → Σ ObL (λ o → ιLT o ≡ y)
      cloL = FFIm.cloFF {suc M} WT HT noInT noSecT

      F21L : (a b : ObL) (u₂ : HT (ιLT a) (ιLT b)) → isContr (Σ (HL a b) (λ u₁ → SLT a b u₁ u₂))
      F21L a b u₂ = singl-contr' u₂

      ----------------------------------------------------------------
      -- Leg c (Agreement.DivisionInstance's, references).

      embc : (x : ObT) → isProp (Σ Obc (λ y → ιcT y ≡ x))
      embc = DT.Sp.AtD.AtL.embc k n hn' X' F' φ' t p w θ nIc nIU nIT

      decc : (x : ObT) → Dec (Σ Obc (λ y → ιcT y ≡ x))
      decc = DT.Sp.AtD.AtL.decc k n hn' X' F' φ' t p w θ nIc nIU nIT

      F21c : (a b : Obc) (u₂ : HT (ιcT a) (ιcT b)) → isContr (Σ (Hc a b) (λ u₁ → ScT a b u₁ u₂))
      F21c = DT.Sp.AtD.AtL.F21c k n hn' X' F' φ' t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- Objects: c's image is the top and the lower objects; U's is sec
      -- and the lower objects; L's the lower objects.

      cov : (x : ObT) → (Σ Obc (λ y → ιcT y ≡ x) → ⊥) → Σ ObU (λ y → ιUT y ≡ x)
      cov (fzero , v)  nc = ⊥-elim (nc ((fzero , v) , refl))
      cov (fsuc a , v) nc = inv (fibEU (fsuc a , v)) ((a , v) , refl)

      meet : (x : ObT) → Σ Obc (λ y → ιcT y ≡ x) → Σ ObU (λ y → ιUT y ≡ x) → Σ ObL (λ y → ιLT y ≡ x)
      meet x ((fzero , v) , e)  (y' , e') = ⊥-elim (fsuc≢fzero (ap fst (e' ∙ sym e)))
      meet x ((fsuc a , v) , e) _         = (a , v) , e

      Lc : (x : ObT) → Σ ObL (λ y → ιLT y ≡ x) → Σ Obc (λ y → ιcT y ≡ x)
      Lc x (y , e) = ιLc y , e
