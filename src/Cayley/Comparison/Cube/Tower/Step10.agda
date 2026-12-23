{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The equivalence of Step08 at the lowest level, where the words have length
-- 1.
--
-- At T′ the Top2 part of level 0, after Tower.Step07.leafShZ, is at
-- each θ′
--
--   Π b c (g : b → c) (f : sec_{x_θ′} → b) Π u. B (sec, b, c, g, f, top u,
--   (θ′, pθ′)),
--
-- and in the model at θ′ (Step01.Int at K = 0)
--
--   Π (ŝ : ⊤) Π b c g (f : sec → b) Π u Π (l : top u → sec). B (…).
--
--   ResThZ  the restriction along ι_θ: b and c drop their top and sec
--           components (contractible: nothing maps into the top, and
--           into sec only from the top), g and f by precomposition with
--           eHθ (homTh, homSec), the letter l by the constant map
--           (constE: T's letters top → sec are contractible), the body
--           by the NatTw data (Tower.Step09.BodyNZ); ResThZev, its
--           value at related words of lower objects (refl);
--   coreZ   leafShZ ● Π θ′ ResThZ θ′, with coreZ-β (refl, opaque).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step10 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step07 as CQS
import Cayley.Comparison.Cube.Tower.Step06 as CQF
import Cayley.Comparison.Cube.Tower.Step09 as CQB

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- Tower.Step05 at the same arguments (its only application here).
      open CQL.Sp.AtD.AtL k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      xθ : X' fzero
      xθ = fst (w θ)

      lθ : (u : ⊤) → HT' (fzero , u) (fsuc fzero , xθ)
      lθ = CQF.Sp.AtD.AtL.lθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      module _ {Γ : Con} (B : Ty (Γ ▷W suc zero))
               (nbZ : CQB.Sp.AtD.AtL.LeafZ.BodyNZ k n hn' X' F' φ' hM t p w θ nIc nIU nIT B)
               (γ₂ : I₂.⟦ Γ ⟧C) (γ₃ : I₃.⟦ Γ ⟧C) (γᴺ : N.⟦ Γ ⟧Cᴺ γ₂ γ₃) where

        W₃Z : (b c : ObT') → HT' b c → HT' (fsuc fzero , xθ) b → ⊤ → I₃.⟦ Γ ▷W suc zero ⟧C
        W₃Z b c gg ff u = (((((((γ₃ , (fsuc fzero , xθ)) , b) , c) , gg) , ff) , (fzero , u)) , lθ u)

        W₂Z : (ŝ : ⊤) (b c : ObT) → HT b c → HT (fsuc fzero , ŝ) b → (u : ⊤) → HT (fzero , u) (fsuc fzero , ŝ)
            → I₂.⟦ Γ ▷W suc zero ⟧C
        W₂Z ŝ b c gg ff u l = (((((((γ₂ , (fsuc fzero , ŝ)) , b) , c) , gg) , ff) , (fzero , u)) , l)

        LHS₃ : Set
        LHS₃ = (b c : ObT') (gg : HT' b c) (ff : HT' (fsuc fzero , xθ) b) (u : ⊤) → I₃.⟦ B ⟧T (W₃Z b c gg ff u)

        RHS₂ : Set
        RHS₂ = (ŝ : ⊤) (b c : ObT) (gg : HT b c) (ff : HT (fsuc fzero , ŝ) b) (u : ⊤) (l : HT (fzero , u) (fsuc fzero , ŝ))
             → I₂.⟦ B ⟧T (W₂Z ŝ b c gg ff u l)

        -- The letters f, then the leaf.
        eF : (b c : ObT) (lb : Low b) (lc : Low c) (gg : HT b c) (gg' : HT' (ιθ b) (ιθ c))
             (gᴺ : N.homN {b} {c} {ιθ b} {ιθ c} refl refl gg gg')
           → ((ff' : HT' (fsuc fzero , xθ) (ιθ b)) (u : ⊤) → I₃.⟦ B ⟧T (W₃Z (ιθ b) (ιθ c) gg' ff' u))
           ≃ ((ff : HT (fsuc fzero , tt) b) (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt)) → I₂.⟦ B ⟧T (W₂Z tt b c gg ff u l))
        eF b c lb lc gg gg' gᴺ =
          CQF.Sp.AtD.AtL.homSec k n hn' X' F' φ' hM t p w θ nIc nIU nIT {b} {ιθ b} lb refl
            (λ ff' → (u : ⊤) → I₃.⟦ B ⟧T (W₃Z (ιθ b) (ιθ c) gg' ff' u))
            (λ ff → (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt)) → I₂.⟦ B ⟧T (W₂Z tt b c gg ff u l))
            (λ ff ff' fᴺ → Π-fib (λ u → CQF.constE (CQF.Sp.AtD.AtL.cTS k n hn' X' F' φ' hM t p w θ nIc nIU nIT u)
                                      ● Π-fib (λ l → ≃-sym (fst (nbZ γ₂ γ₃ γᴺ b c lb lc gg gg' gᴺ ff ff' fᴺ u l)))))

        -- The letter g.
        eG : (b c : ObT) (lb : Low b) (lc : Low c)
           → ((gg' : HT' (ιθ b) (ιθ c)) (ff' : HT' (fsuc fzero , xθ) (ιθ b)) (u : ⊤) → I₃.⟦ B ⟧T (W₃Z (ιθ b) (ιθ c) gg' ff' u))
           ≃ ((gg : HT b c) (ff : HT (fsuc fzero , tt) b) (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
              → I₂.⟦ B ⟧T (W₂Z tt b c gg ff u l))
        eG b c lb lc =
          homTh {b} {c} {ιθ c} lb refl
            (λ gg' → (ff' : HT' (fsuc fzero , xθ) (ιθ b)) (u : ⊤) → I₃.⟦ B ⟧T (W₃Z (ιθ b) (ιθ c) gg' ff' u))
            (λ gg → (ff : HT (fsuc fzero , tt) b) (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt)) → I₂.⟦ B ⟧T (W₂Z tt b c gg ff u l))
            (λ gg gg' gᴺ → eF b c lb lc gg gg' gᴺ)

        -- The object c.
        eC : (b : ObT) (lb : Low b)
           → ((c : ObT') (gg : HT' (ιθ b) c) (ff : HT' (fsuc fzero , xθ) (ιθ b)) (u : ⊤) → I₃.⟦ B ⟧T (W₃Z (ιθ b) c gg ff u))
           ≃ ((c : ObT) (gg : HT b c) (ff : HT (fsuc fzero , tt) b) (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
              → I₂.⟦ B ⟧T (W₂Z tt b c gg ff u l))
        eC b lb =
          preTh _ _ (λ u → Π⊥-contr (λ gg → nIT (fst (ιθ b)) (fst gg)))
                    (λ u → Π⊥-contr (λ gg → noSec₃ b lb gg))
                    (λ u → Π⊥-contr (λ gg → noIn₂ (fst b) (fst gg)))
                    (λ u → Π⊥-contr (λ gg → noSec₂ b lb gg))
                    (λ c lc → eG b c lb lc)

        -- The restriction (Opaque, as Tower.Step05's sucLeafTh).
        abstract
          ResThZ : LHS₃ ≃ RHS₂
          ResThZ =
              preTh _ _ (λ u → Π-isContr λ c → Π-isContr λ gg → Π⊥-contr (λ ff → nIT (fsuc fzero) (fst ff)))
                        (λ u → Π-isContr λ c → Π-isContr λ gg → Π⊥-contr (λ ff → GT.noTop fzero (fst ff)))
                        (λ u → Π-isContr λ c → Π-isContr λ gg → Π⊥-contr (λ ff → noIn₂ (fsuc fzero) (fst ff)))
                        (λ u → Π-isContr λ c → Π-isContr λ gg → Π⊥-contr (λ ff → GT.noTop fzero (fst ff)))
                        (λ b lb → eC b lb)
            ● ((λ φ ŝ → φ) , qinv→isEquiv (λ ψ → ψ tt) (λ _ → refl) (λ _ → refl))

          -- Its value at related words of lower objects.
          ResThZev : (φ : LHS₃) (b c : ObT) (lb : Low b) (lc : Low c)
                     (gg : HT b c) (gg' : HT' (ιθ b) (ιθ c)) (gᴺ : N.homN {b} {c} {ιθ b} {ιθ c} refl refl gg gg')
                     (ff : HT (fsuc fzero , tt) b) (ff' : HT' (fsuc fzero , xθ) (ιθ b))
                     (fᴺ : N.homN {fsuc fzero , tt} {b} {fsuc fzero , xθ} {ιθ b} refl refl ff ff')
                     (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
                   → fst ResThZ φ tt b c gg ff u l
                     ≡ inv (fst (nbZ γ₂ γ₃ γᴺ b c lb lc gg gg' gᴺ ff ff' fᴺ u l)) (φ (ιθ b) (ιθ c) gg' ff' u)
          ResThZev φ (fsuc (fsuc a) , va) (fsuc (fsuc a') , va') lb lc gg .(eHθ (fsuc (fsuc a) , va) (fsuc (fsuc a') , va') gg) refl
                   ff .(eHθ (fsuc fzero , tt) (fsuc (fsuc a) , va) ff) refl u l = refl

    ------------------------------------------------------------------
    -- At T′: the core at level 0, over every θ′.

    module AtW (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- Tower.Step07 at the same arguments (its only application here).
      open CQS.Sp.AtD.AtW k n hn' X' F' φ' hM t p w nIc nIU nIT

      module CoreZ {Γ : Con} (B : Ty (Γ ▷W suc zero)) (γ₃ : I₃.⟦ Γ ⟧C)
                   (γ₂ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.I₂.⟦_⟧C k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ)
                   (γᴺ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ (γ₂ θ′) γ₃)
                   (nbZ : (θ′ : Δ₊ (suc M) n) → CQB.Sp.AtD.AtL.LeafZ.BodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B)
                   where

        -- T′'s Top2 part of level 0, in the ∫ form.
        Z3 : Set
        Z3 = (ŝ : X' fzero) (b c : ObT') (gg : HT' b c) (ff : HT' (fsuc fzero , ŝ) b) (u : ⊤)
             (l : HT' (fzero , u) (fsuc fzero , ŝ))
           → I₃.⟦ B ⟧T ((((((((γ₃ , (fsuc fzero , ŝ)) , b) , c) , gg) , ff) , (fzero , u)) , l))

        Tgt : Δ₊ (suc M) n → Set
        Tgt θ′ = AtL.RHS₂ t p w θ′ nIc nIU nIT B (nbZ θ′) (γ₂ θ′) γ₃ (γᴺ θ′)

        RZ : (θ′ : Δ₊ (suc M) n) → AtL.LHS₃ t p w θ′ nIc nIU nIT B (nbZ θ′) (γ₂ θ′) γ₃ (γᴺ θ′) ≃ Tgt θ′
        RZ θ′ = AtL.ResThZ t p w θ′ nIc nIU nIT B (nbZ θ′) (γ₂ θ′) γ₃ (γᴺ θ′)

        abstract
          coreZ : Z3 ≃ ((θ′ : Δ₊ (suc M) n) → Tgt θ′)
          coreZ = leafShZ {Γ} I₃.⟦ B ⟧T γ₃ ● Π-fib RZ

          coreZ-β : (φ : Z3) (θ′ : Δ₊ (suc M) n)
                  → fst coreZ φ θ′ ≡ fst (RZ θ′) (λ b c gg ff u → φ (xf θ′) b c gg ff u (θ′ , pf θ′))
          coreZ-β φ θ′ = refl
