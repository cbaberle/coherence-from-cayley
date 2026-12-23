{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The part of a cell of the big cone at the words through both top objects
-- is a family of such parts, one for each face θ, over the category of
-- elements.
--
-- Here the words have length at least two; Step10 treats length one.
--
-- This is the core of Step11.  It combines the reordering of Step07 with the
-- restriction of Step06.
--
-- The words have an inner word δ of length j.  At T′ the leaf over δ is
--   K2' δ = Π ŝ Π (h : sec_ŝ → root δ) Π u Π (l : top u → sec_ŝ). B (…)
--
-- (the big model's stepK∫ j (stepK∫ (suc j) B top) sec).  Then
--
--   core = IΠfib leafShS (the shuffle: Π ŝ Π l becomes Π θ′ at
--          (x_θ′ , pθ′)) ● swapE (θ′ outermost) ● Π θ′ resT2 θ′
--          (Tower.Step06: ResTh along ι_θ′ at the Top2 leaves),
--
-- an equivalence IΠ j K2' γ₃ ≃ Π θ′ IΠ j K₂ (γ₂ θ′), the left side over T′
-- and the factors on the right over the models at the θ′.  It assumes that
-- the points γ₂ θ′ and γ₃ are related along ι_θ′, and that the bodies supply
-- BodyN at every θ′; core-β reads it componentwise.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.TopParts.Level as WL
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step07 as CQS
import Cayley.Comparison.Cube.Tower.Step06 as CQF

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtW (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- Tower.Step07 at the same arguments (its only application here).
      open CQS.Sp.AtD.AtW k n hn' X' F' φ' hM t p w nIc nIU nIT

      module U₃ = WL.Unc k HT' mT'
      module P₃ = IPi HT' mT'
      module W₃ = Words HT' mT'

      -- A leaf equivalence under the words.
      IΠfib : (j : ℕᵉ) {Γ : Con} {K K' : I₃.⟦ Γ ▷W j ⟧C → Set} → ((δ : I₃.⟦ Γ ▷W j ⟧C) → K δ ≃ K' δ)
            → (γ : I₃.⟦ Γ ⟧C) → P₃.IΠ j {Γ} K γ ≃ P₃.IΠ j {Γ} K' γ
      IΠfib j {Γ} {K} {K'} e γ = U₃.uncE j K γ ● Π-fib (λ v → e (W₃.ext j γ v)) ● ≃-sym (U₃.uncE j K' γ)

      module Core (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc (suc j))) (γ₃ : I₃.⟦ Γ ⟧C)
                  (γ₂ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.I₂.⟦_⟧C k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ)
                  (γᴺ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ (γ₂ θ′) γ₃)
                  (nb : (θ′ : Δ₊ (suc M) n) → CQF.Sp.AtD.AtL.Leaf2.BodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B)
                  where

        -- T′'s Top2 leaf, and after the shuffle.
        K2' : I₃.⟦ Γ ▷W j ⟧C → Set
        K2' δ = (ŝ : X' fzero) (h : HT' (fsuc fzero , ŝ) (I₃.⟦ fstW j ⟧o δ)) (u : ⊤) (l : HT' (fzero , u) (fsuc fzero , ŝ))
              → I₃.⟦ B ⟧T ((((δ , (fsuc fzero , ŝ)) , h) , (fzero , u)) , l)

        Kθ : Δ₊ (suc M) n → I₃.⟦ Γ ▷W j ⟧C → Set
        Kθ θ′ δ = (h : HT' (fsuc fzero , xf θ′) (I₃.⟦ fstW j ⟧o δ)) (u : ⊤)
                → I₃.⟦ B ⟧T ((((δ , (fsuc fzero , xf θ′)) , h) , (fzero , u)) , (θ′ , pf θ′))

        -- The T_θ′ side.
        Tgt : Δ₊ (suc M) n → Set
        Tgt θ′ = CQL.Sp.AtD.AtL.P₂.IΠ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j {Γ}
                   (CQF.Sp.AtD.AtL.Leaf2.K₂ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B) (γ₂ θ′)

        RT : (θ′ : Δ₊ (suc M) n) → P₃.IΠ j {Γ} (Kθ θ′) γ₃ ≃ Tgt θ′
        RT θ′ = CQF.Sp.AtD.AtL.Leaf2.resT2 k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B (nb θ′) (γ₂ θ′) γ₃ (γᴺ θ′)

        SH : P₃.IΠ j {Γ} K2' γ₃ ≃ P₃.IΠ j {Γ} (λ δ → (θ′ : Δ₊ (suc M) n) → Kθ θ′ δ) γ₃
        SH = IΠfib j {Γ} (λ δ → leafShS j {Γ} I₃.⟦ B ⟧T δ) γ₃

        -- Opaque.
        abstract
          core : P₃.IΠ j {Γ} K2' γ₃ ≃ ((θ′ : Δ₊ (suc M) n) → Tgt θ′)
          core = SH ● U₃.swapE j {Γ} Kθ γ₃ ● Π-fib RT

          core-β : (u : P₃.IΠ j {Γ} K2' γ₃) (θ′ : Δ₊ (suc M) n)
                 → fst core u θ′ ≡ fst (RT θ′) (fst (U₃.swapE j {Γ} Kθ γ₃) (fst SH u) θ′)
          core-β u θ′ = refl
