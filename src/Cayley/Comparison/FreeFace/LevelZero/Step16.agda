{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A level-0 cell read at a word through the face has the value that its part
-- rooted at the face has there, in any model.
--
-- Over any model with decidable objects, top and sec (sec ≠ top), and
-- level-0 data γᵣ, ω₀, c₁, c₂, č: for the pointwise cell spl⁻¹ (X , Y)
-- (Roots.Sep.sepE's inverse), its relational cell cᵣ (the Cayley side's
-- CellE ● CellPE, inverted), and a word sw = (wd , sec , h) through sec,
--
--   kfwd   PtHk sw's forward map at cᵣ's reading at sw, at the lift
--          l⁰ sw ŵ₀, is the sec-rooted factor S of the cell (any S with
--          Y sec nst ≡ S) read at wd, the moved letter, and l⁰ sw ŵ₀:
--          Word.Step07.RL.KA.kAg at k := zero, inv-ε, and the split at
--          sec through FF.AtF.srcLΠ-inv and Split.pick;
--   offEq  an off-diagonal value does not depend on the proof of x ≢ a;
--   kabGen xc ≡ fst J v from inv J xc ≡ v (inv-ε).
--
-- At the instance (LevelZero.Step24), the left side is the inverse of
-- LevelZero.Step22.j0 at the cell's reading LevelZero.Step15.CellM.At.xc,
-- and the right side is LevelZero.Step07.eR0's value at secOf Y, both by
-- conversion.
--
-- Every name from another module is the original one, applied to the
-- whole telescope.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step16 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Πo ; Π ; hom ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (zero ; suc ; fstW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
import Cayley.Comparison.CayleySide.LetterContraction
import Cayley.Comparison.CayleySide.PointwiseCells
import Cayley.Comparison.Support.RootedWords
import Cayley.Comparison.FreeFace.Generic.Step01
import Cayley.Comparison.FreeFace.Generic.Step02
import Cayley.Comparison.FreeFace.Word.Step07

-- The split at a root other than top picks the rest part.
pickOff : {Ob : Set} (dec : (x y : Ob) → Dec (x ≡ y)) (top sec : Ob) (nst : sec ≡ top → ⊥) {P : Ob → Set}
          (pa : P top) (Y : Cayley.Comparison.Support.RootedWords.Split.Off dec top P) (d : Dec (sec ≡ top))
        → Cayley.Comparison.Support.RootedWords.Split.pick dec top {P} pa Y sec d ≡ Y sec nst
pickOff dec top sec nst pa Y (yes e) = ⊥-elim (nst e)
pickOff dec top sec nst pa Y (no q)  = ap (Y sec) (funext (λ e → ⊥-elim (q e)))

-- Off-diagonal values do not depend on the proof of x ≢ a.
offEq : {Ob : Set} {a : Ob} {P : Ob → Set} (Y : (x : Ob) → (x ≡ a → ⊥) → P x) (x : Ob) (q q' : x ≡ a → ⊥)
      → Y x q ≡ Y x q'
offEq Y x q q' = ap (Y x) (funext (λ e → ⊥-elim (q e)))

-- A point path xc ≡ fst J v from inv J xc ≡ v.
kabGen : {A B : Set} (J : A ≃ B) (xc : B) (v : A) → inv J xc ≡ v → xc ≡ fst J v
kabGen J xc v p = sym (inv-ε J xc) ∙ ap (fst J) p

module KF {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
          (dec : (x y : Ob) → Dec (x ≡ y)) (top sec : Ob) (nst : sec ≡ top → ⊥) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (module I₁ ; module I₂ ; ⟦_⟧Cᴿ)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; ΩT)

  module At {γ₁ : I₁.⟦ Γₖ zero ⟧C} {γ₂ : I₂.⟦ Γₖ zero ⟧C} (γᵣ : ⟦ Γₖ zero ⟧Cᴿ γ₁ γ₂) (ω₀ : ΩC (Γₖ zero) γ₂)
            (c₁ : I₁.⟦ Aₖ zero ⟧T γ₁) (c₂ : I₂.⟦ Aₖ zero ⟧T γ₂) (č : ΩT (Aₖ zero) ω₀ c₂) where

    -- (K2) and (K3).
    kfwd : (X : (λ x → Cayley.Comparison.CayleySide.PointwiseCells.PtWords.SrcL H m Q F φ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) x) γᵣ ⊤ (λ _ → ω₀) c₁) top) (Y : Cayley.Comparison.Support.RootedWords.Split.Off dec top (λ x → Cayley.Comparison.CayleySide.PointwiseCells.PtWords.SrcL H m Q F φ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) x) γᵣ ⊤ (λ _ → ω₀) c₁))
           (S : (λ x → Cayley.Comparison.CayleySide.PointwiseCells.PtWords.SrcL H m Q F φ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) x) γᵣ ⊤ (λ _ → ω₀) c₁) sec) (eS : Y sec nst ≡ S)
           (wd : Cayley.Comparison.FreeFace.Generic.Step01.Wd.Wrd H m Q F φ zero) (h : H sec (Cayley.Comparison.FreeFace.Generic.Step01.Wd.fstWrd H m Q F φ zero wd)) (ŵ₀ : Q sec tt)
         → fst (Cayley.Comparison.FreeFace.Word.Step07.RL.KA.PtHk H m Q F φ dec top zero {γ₁} {γ₂} γᵣ ω₀ c₁ c₂ č (wd , sec , h)) (Cayley.Comparison.FreeFace.Generic.Step02.FF.AtF.apᴿ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (Lvl.B (tower zero)) {c₁} {c₂} (inv (Cayley.Comparison.CayleySide.LetterContraction.Letters.CellE H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ zero γᵣ c₁ c₂ ● Cayley.Comparison.CayleySide.PointwiseCells.PtWords.CellPE H m Q F φ zero γᵣ ω₀ c₁ c₂ č) (inv (Cayley.Comparison.Support.RootedWords.Roots.Sep.sepE H m Q F φ dec top zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) γᵣ ⊤ (λ _ → ω₀) c₁) (X , Y))) (wd , sec , h)) (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.l⁰ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (wd , sec , h) ŵ₀) ≡ fst (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.flatB H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) sec) c₁) S wd (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.lt H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ zero wd sec h) (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.l⁰ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (wd , sec , h) ŵ₀)
    kfwd X Y S eS wd h ŵ₀ =
        ap (λ a → fst (Cayley.Comparison.FreeFace.Word.Step07.RL.KA.PtHk H m Q F φ dec top zero {γ₁} {γ₂} γᵣ ω₀ c₁ c₂ č (wd , sec , h)) a (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.l⁰ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (wd , sec , h) ŵ₀)) (Cayley.Comparison.FreeFace.Word.Step07.RL.KA.kAg H m Q F φ dec top zero {γ₁} {γ₂} γᵣ ω₀ c₁ c₂ č (inv (Cayley.Comparison.Support.RootedWords.Roots.Sep.sepE H m Q F φ dec top zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) γᵣ ⊤ (λ _ → ω₀) c₁) (X , Y)) (wd , sec , h))
      ∙ happly (inv-ε (Cayley.Comparison.FreeFace.Word.Step07.RL.KA.PtHk H m Q F φ dec top zero {γ₁} {γ₂} γᵣ ω₀ c₁ c₂ č (wd , sec , h)) _) (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.l⁰ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (wd , sec , h) ŵ₀)
      ∙ ap (λ k → k sec (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.lt H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ zero wd sec h) (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.l⁰ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (wd , sec , h) ŵ₀)) (Cayley.Comparison.FreeFace.Generic.Step02.FF.AtF.srcLΠ-inv H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) Ob (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero))) c₁ (λ x → Cayley.Comparison.Support.RootedWords.Split.pick dec top {(λ x → Cayley.Comparison.CayleySide.PointwiseCells.PtWords.SrcL H m Q F φ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) x) γᵣ ⊤ (λ _ → ω₀) c₁)} X Y x (dec x top)) wd)
      ∙ ap (λ s → fst (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.flatB H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) sec) c₁) s wd (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.lt H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ zero wd sec h) (Cayley.Comparison.FreeFace.Generic.Step01.Wd.At.l⁰ H m Q F φ {Γₖ zero} {γ₁} {γ₂} γᵣ ω₀ (suc zero) (wd , sec , h) ŵ₀)) (pickOff dec top sec nst {(λ x → Cayley.Comparison.CayleySide.PointwiseCells.PtWords.SrcL H m Q F φ zero (Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))) (Cayley.Comparison.Support.RootedWords.Roots.RootLeaf H m Q F φ zero (Lvl.B (tower zero)) (Cayley.Comparison.CayleySide.PointwiseCells.PtWords.PtLeaf H m Q F φ (suc zero) (NC.bodyTw zero)) x) γᵣ ⊤ (λ _ → ω₀) c₁)} X Y (dec sec top) ∙ eS)
