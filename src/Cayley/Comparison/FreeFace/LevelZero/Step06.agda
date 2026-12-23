{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The cells through a face unfold into products over words, at every level
-- at once and in a form that can be used at level 0.
--
-- Generic.Step07.eTs unfolds the next level's top-rooted cells through sec
-- (Assembly.SecondObject.Top2 (suc (suc i))) into a Π over the words through
-- sec, at suc levels only: at level 0 the instance of
-- Generic.Step06.Unf.At.unfoldTop compared Assembly.SecondObject's spelling
-- of the cells (RP at Lvl.m (tower zero)) with unfoldTop's (SrcL at the
-- closed length zero) by evaluating the closed leaves (past 120 s and 17
-- GB).  Here the bridge is generic: the length m' is taken in
-- Assembly.SecondObject's spelling with a proof m' ≡ˢ suc j, matched on
-- reflˢ, and AtN states the unfolding generically in the tower index n, in
-- Assembly.SecondObject.BodyS n's spelling, so that it is checked at a
-- variable n (cheap, as Generic.Step07.eTs) and only instantiated at zero
-- (LevelZero.Step07):
--
--   SLm, unfoldSecM      the cells rooted at sec, unfolded (Unf.At.
--                        unfoldSec with its codomain named in this
--                        module's copies);
--   CLm m' j e B t c₁ ι  the pointwise cell at the chain top → sec → wd,
--                        as Generic.Step07.CLs spells it;
--   unfoldTopM           (x : Q top tt) → RP m' … (FibLeaf m' B t x) … sec
--                        ≃ Π ι. CLm m' j e B t c₁ ι;
--   AtN.CLn, unfoldTopN  the same at the cells of level suc n, in
--                        Assembly.SecondObject.BodyS n's spelling.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_ ; reflˢ)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.Assembly.PeelingLevel using (module Peel)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
open import Cayley.Comparison.Assembly.SecondObject using (module RootP)
open import Cayley.Comparison.FreeFace.Generic.Step06 using (module Unf)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC

module UnfM {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
            (Q : Ob → ⊤ → Set)
            (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
            (φ : (a b c : Ob) (g : H b c) (f : H a b)
               → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
            (dec : (x y : Ob) → Dec (x ≡ y)) (top sec : Ob)
            (cTop : isContr (Q top tt)) (cSec : isContr (Q sec tt)) (cθ : isContr (H top sec)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω ; PtTw)
  open Ω using (ΩC)
  open RootP H m Q F φ using (RP)
  open PtWords H m Q F φ using (SrcL ; PtLeaf)
  open Roots H m Q F φ using (RootLeaf)
  module Pl = Peel H m Q F φ dec top
  module U = Unf H m Q F φ dec top sec cTop cSec cθ

  module At {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where

    private
      module UA = U.At γᵣ ω
      module WA = Wd.At H m Q F φ γᵣ ω

    -- The pointwise cell at the canonical word through sec, and the
    -- cells rooted at sec unfolded (unfoldSec, with the codomain named).
    SLm : (j : ℕᵉ) (B : Ty (Γ ▷W suc j)) → Tw (fstW (suc j)) B → I₁.⟦ ΠW (suc j) B ⟧T γ₁ → U.Ix j → Set
    SLm j B t c₁ ι =
      PtTw t (WA.Wᵣ (suc j) (U.sw' j ι)) (WA.Wω (suc j) (U.sw' j ι) (fst cSec)) (WA.ap₁ (suc j) B c₁ (U.sw' j ι))

    unfoldSecM : (j : ℕᵉ) (B : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B) (c₁ : I₁.⟦ ΠW (suc j) B ⟧T γ₁)
               → SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B (PtLeaf (suc j) t) sec) γᵣ ⊤ (λ _ → ω) c₁
               ≃ ((ι : U.Ix j) → SLm j B t c₁ ι)
    unfoldSecM j B t c₁ = UA.unfoldSec j B t c₁

    -- The pointwise cell at the canonical chain top → sec → wd.
    CLm : (m' j : ℕᵉ) → m' ≡ˢ suc j → (B : Ty (Γ ▷W suc m')) → Tw (fstW (suc m')) B
        → I₁.⟦ ΠW (suc m') B ⟧T γ₁ → U.Ix j → Set
    CLm .(suc j) j reflˢ B t c₁ ι =
      PtTw t (WA.Wᵣ (suc (suc j)) (U.ch j ι)) (WA.Wω (suc (suc j)) (U.ch j ι) (fst cTop))
             (WA.ap₁ (suc (suc j)) B c₁ (U.ch j ι))

    -- The next level's top-rooted cells through sec, unfolded.
    unfoldTopM : (m' j : ℕᵉ) (e : m' ≡ˢ suc j) (B : Ty (Γ ▷W suc m')) (t : Tw (fstW (suc m')) B)
                 (c₁ : I₁.⟦ ΠW (suc m') B ⟧T γ₁)
               → ((x : Q top tt) → RP m' (Πo (Π (hom oz (oso (fstW m'))) B)) (Pl.FibLeaf m' B t x) γᵣ ⊤ (λ _ → ω) c₁ sec)
               ≃ ((ι : U.Ix j) → CLm m' j e B t c₁ ι)
    unfoldTopM .(suc j) j reflˢ B t c₁ = UA.unfoldTop j B t c₁

  ----------------------------------------------------------------------
  -- Generic in the tower index n, in Assembly.SecondObject's spelling (BodyS
  -- n): the cell's type and the body are those of level suc n, so that at the
  -- instance n := zero nothing is compared through another spelling of the
  -- closed level.

  module AtN (n : ℕᵉ) {γ₁ : I₁.⟦ Γₖ (suc n) ⟧C} {γ₂ : I₂.⟦ Γₖ (suc n) ⟧C} (γᵣ : ⟦ Γₖ (suc n) ⟧Cᴿ γ₁ γ₂)
             (ω : ΩC (Γₖ (suc n)) γ₂) where

    CLn : (j : ℕᵉ) → Lvl.m (tower n) ≡ˢ suc j
        → I₁.⟦ ΠW (Lvl.m (tower (suc n))) (Lvl.B (tower (suc n))) ⟧T γ₁ → U.Ix j → Set
    CLn j e c₁ ι = At.CLm γᵣ ω (Lvl.m (tower n)) j e (Lvl.B (tower (suc n))) (NC.bodyTw (suc n)) c₁ ι

    unfoldTopN : (j : ℕᵉ) (e : Lvl.m (tower n) ≡ˢ suc j)
                 (c₁ : I₁.⟦ ΠW (Lvl.m (tower (suc n))) (Lvl.B (tower (suc n))) ⟧T γ₁)
               → ((x : Q top tt) → RP (Lvl.m (tower n)) (Πo (Π (hom oz (oso (fstW (Lvl.m (tower n))))) (Lvl.B (tower (suc n)))))
                                     (Pl.FibLeaf (Lvl.m (tower n)) (Lvl.B (tower (suc n))) (NC.bodyTw (suc n)) x)
                                     γᵣ ⊤ (λ _ → ω) c₁ sec)
               ≃ ((ι : U.Ix j) → CLn j e c₁ ι)
    unfoldTopN j e c₁ = At.unfoldTopM γᵣ ω (Lvl.m (tower n)) j e (Lvl.B (tower (suc n))) (NC.bodyTw (suc n)) c₁
