{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The cone over the faces of [n] of dimension at most M, for data of degrees
-- ≤ M on the Cayley side: labels, paths, and pointwise cells.
--
-- The data L are those of CayleySide.Main at level k (its Dataᴾ), with M =
-- CayleySide.Main.N k and M < n.
--
--   big      TopModel M n: the ⊤-model over Gr M n (Assembly.ConeGraphs)
--            with top data (t , p) (labels of the faces of [n], paths from
--            the faces of a label to the labels of the faces), and L's X, F,
--            φ below; its pointwise cells (level suc k) at the base point g⊤
--            = (the source coordinates of Gr M n from CayleySide.Main (suc
--            k).Over, the strict target of Fam Q⊤ and its Ω lift, from the
--            metatheorem's interface at Ob (M+1));
--   small    L's model on Δ≤ M at the base point gs (CayleySide.Main k's γδ
--            and the strict target of Fam X);
--   R1c      (R1) for these two models: the tower below level k
--            (Assembly.Peeling.Peel.R1), and at level k (one more big level
--            than small ones) the rest part is contractible;
--   Cone     Σ t. Σ p. the cells: the top parts of the big model over L's
--            cells, the last level included (Assembly.Peeling.Peel.Etop).
--
-- At n = M + 1, TopModel is the ⊤-model of the first peel
-- (Assembly.PeelingInstance.Models.AtX.TM), so the cone of an (M+1)-simplex
-- is the one that the first peel gives, on the nose.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)

module Cayley.Comparison.Assembly.Cones (k : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; fzero)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.Induction.Interface as Interface
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Induction.Assembly NC.nfi using (allP ; base)
import Cayley.Correctness.Main as SM
import Cayley.Comparison.CayleySide.Main as CayleySide
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.Peeling using (module Peel)
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; module TopModel ; finDec)

-- The lower degree.
M : ℕ
M = CayleySide.N k

module AS = CayleySide k
module AB = CayleySide (suc k)

module SPS = Interface (Ob M) NC.nfi
module IS  = SPS.P (allP base SM.step k (Ob M))
module SPB = Interface (Ob (suc M)) NC.nfi
module IB  = SPB.P (allP base SM.step (suc k) (Ob (suc M)))

<-suc : (m : ℕ) → m < suc m
<-suc zero    = z<s
<-suc (suc m) = s<s (<-suc m)

------------------------------------------------------------------------
-- At lower data X, F, φ, and a top degree n > M.

module AtL (n : ℕ) (hn : M < n) (X : Ob M → Set)
           (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
           (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
              → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f)) where

  open ConeGraphs M n using (Gr ; Gr-comp ; Gr-isSet ; δGr ; module NoLongs)
  module TM = TopModel M n hn X F φ
  open TM using (Q⊤ ; Ftop ; φtop ; FT ; φT) public

  P : Ob M → ⊤ → Set
  P a _ = X a

  -- The bases.
  module BS = Base (Ob M) (SL.Δ≤ M) (SL.Δ≤-comp M) P
  module B⊤ = Base (Ob (suc M)) Gr Gr-comp Q⊤

  gs : BS.G k
  gs = AS.γδ , IS.strictΓ ⊤ P , IS.strictω ⊤ P tt

  module OG = AB.Over Gr Gr-comp Gr-isSet δGr (NoLongs.noLongGr hn (suc M) (<-suc (suc M)))

  g⊤ : B⊤.G (suc k)
  g⊤ = OG.γδ , IB.strictΓ ⊤ Q⊤ , IB.strictω ⊤ Q⊤ tt

  -- The telescopes, at top data (t , p).
  module TS = Tele (Ob M) (SL.Δ≤ M) (SL.Δ≤-comp M) P F φ finDec fzero

  module AtTop (t : Ftop) (p : φtop t) where
    module T⊤ = Tele (Ob (suc M)) Gr Gr-comp Q⊤ (FT t) (φT t p) finDec fzero
    module PC = Peel B⊤.G B⊤.pr BS.G BS.pr T⊤.Pc T⊤.Ac T⊤.stc T⊤.zc TS.Pc TS.Ac TS.stc TS.zc
                     T⊤.Top T⊤.Rest T⊤.spl

    -- (R1) for the cone: the tower below level k, and contractible rest
    -- parts at level k.
    R1c : Set
    R1c = Σ (PC.R1 k (B⊤.pr k g⊤) gs) (λ h → (π : T⊤.Pc k (B⊤.pr k g⊤)) → isContr (T⊤.Rest k g⊤ π))

    -- The cells of the cone over the small cells λ.
    Cells : R1c → TS.Pc k gs → Set
    Cells r λ' = Σ (PC.Tops k (B⊤.pr k g⊤) gs (fst r) λ')
                   (λ τ → T⊤.Top k g⊤ (inv (PC.E k (B⊤.pr k g⊤) gs (fst r)) (λ' , τ)))

    -- The big model's cells are the small cells with the cone's cells over them.
    cellsE : (r : R1c) → T⊤.Pc (suc k) g⊤ ≃ Σ (TS.Pc k gs) (Cells r)
    cellsE r = PC.Etop k g⊤ gs (fst r) (snd r)

  -- The cone, given (R1) at every top data.
  Cone : ((t : Ftop) (p : φtop t) → AtTop.R1c t p) → TS.Pc k gs → Set
  Cone ρ λ' = Σ Ftop (λ t → Σ (φtop t) (λ p → AtTop.Cells t p (ρ t p) λ'))
