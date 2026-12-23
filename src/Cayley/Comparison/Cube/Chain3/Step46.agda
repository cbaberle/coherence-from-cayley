{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Moving a triangle along a path of the vertex U′, at one level and at two
-- consecutive levels.
--
-- A triangle whose second and third relations end at a big point moves
-- with that point (mvG at any level, mv₁ and mv₀ at two: dependent
-- transport along a path of SecondPeel.BigTower's SCB, so its relations are
-- XB.relRB's on the nose).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step46 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.Vertices as BrC
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as GlH
import Cayley.Comparison.Cube.Chain3.Step43 as V2
open V2 using (tr3ᵛ)

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ'))
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nI : X' fzero → (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- moving a triangle with its third vertex, at any level (opaque: a
      -- stuck move is compared by its arguments)
      opaque
       mvG : (j : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j) (R₂ R₃ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j) → Set) (A₁₂ : Set)
             (T : (γ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ j)) → A₁₂ → R₂ γ → R₃ γ → Set)
             {z z' : (GlH.Sp.AtD.AtL.XB.SCB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU} (W : z ≡ z') {a₁₂ : A₁₂} {a : R₂ (fst (snd z))} {b : R₃ (fst (snd z))}
           → T (fst (snd z)) a₁₂ a b → T (fst (snd z')) a₁₂ ((GlH.Sp.AtD.AtL.XB.relRB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU R₂ W a) ((GlH.Sp.AtD.AtL.XB.relRB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) j gU R₃ W b)
       mvG j gU R₂ R₃ A₁₂ T refl u = u

      module St2 (i : ℕᵉ) (gU : (GlH.Sp.AtD.AtL.XB.T.Bb.G k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i))
                 (A₁₂ : Set) (S₁₂ : A₁₂ → Set)
                 (R₂ R₃ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i) → Set)
                 (S₂ : (γ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i)) → (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧T k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Aₖ i) γ → R₂ γ → Set)
                 (S₃ : (γ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i)) → (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧T k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Aₖ i) γ → R₃ γ → Set)
                 (T₀ : (γ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ i)) → A₁₂ → R₂ γ → R₃ γ → Set)
                 (Tc : (γ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ (suc i))) (a₁₂ : Σ A₁₂ S₁₂) (a : Σ (R₂ (fst γ)) (S₂ (fst γ) (snd γ))) (b : Σ (R₃ (fst γ)) (S₃ (fst γ) (snd γ)))
                     → T₀ (fst γ) (fst a₁₂) (fst a) (fst b) → Set) where

        R₂¹ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ (suc i)) → Set
        R₂¹ γ = Σ (R₂ (fst γ)) (S₂ (fst γ) (snd γ))

        R₃¹ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ (suc i)) → Set
        R₃¹ γ = Σ (R₃ (fst γ)) (S₃ (fst γ) (snd γ))

        T₁ : (γ : (GlH.Sp.AtD.AtL.XB.T.Mb.I∫.⟦_⟧C k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (Γₖ (suc i))) → Σ A₁₂ S₁₂ → R₂¹ γ → R₃¹ γ → Set
        T₁ γ a₁₂ a b = Σ (T₀ (fst γ) (fst a₁₂) (fst a) (fst b)) (Tc γ a₁₂ a b)

        mv₁ : {z z' : (GlH.Sp.AtD.AtL.XB.SCB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU} (W : z ≡ z') {a₁₂ : Σ A₁₂ S₁₂} {a : R₂¹ (fst (snd z))} {b : R₃¹ (fst (snd z))}
            → T₁ (fst (snd z)) a₁₂ a b → T₁ (fst (snd z')) a₁₂ ((GlH.Sp.AtD.AtL.XB.relRB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU R₂¹ W a) ((GlH.Sp.AtD.AtL.XB.relRB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) (suc i) gU R₃¹ W b)
        mv₁ = mvG (suc i) gU R₂¹ R₃¹ (Σ A₁₂ S₁₂) T₁

        mv₀ : {z z' : (GlH.Sp.AtD.AtL.XB.SCB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU)} (W : z ≡ z') {a₁₂ : A₁₂} {a : R₂ (fst (snd z))} {b : R₃ (fst (snd z))}
            → T₀ (fst (snd z)) a₁₂ a b → T₀ (fst (snd z')) a₁₂ ((GlH.Sp.AtD.AtL.XB.relRB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) R₂ W a) ((GlH.Sp.AtD.AtL.XB.relRB k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) R₃ W b)
        mv₀ = mvG i ((GlH.Sp.AtD.AtL.XB.T.Bb.pr k n hn' X' F' φ' (BrC.Sp.AtD.hM k n hn' X' F' φ') t p w nIc nIT) i gU) R₂ R₃ A₁₂ T₀
