{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If a cell of the model at θ is the θ-component of a cell of the big cone,
-- naturality relates the two at the words through both top objects.
--
-- Here for cells over the category of elements.
--
-- The hypothesis is that the restriction of T's cell to these words is the
-- θ-component of coreK (Step11) of the restriction of T′'s cell.  The two
-- cells are then related along ι_θ at every pair of related words with root
-- top, second object sec, and lower inner objects.
--
--   restr₃, restr₂   the Top2 restriction of an ∫-cell of words of length
--                    j + 2 (an IΠ-map: the roots top, then sec);
--   nrelS            at the words of length j + 2, by the values of core,
--                    ResThev, and the reordering, and the body's graph (snd
--                    nb); T′'s letter top → sec is lθ u, where every letter
--                    of T there goes;
--   restrZ₃, restrZ₂, nrelZ
--                    the same at level 0 (words of length 1, root a = sec
--                    under the top): coreZ-β, ResThZev, snd nbZ.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step12 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Naturality.TopParts.Level as WL
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step06 as CQF
import Cayley.Comparison.Cube.Tower.Step07 as CQS
import Cayley.Comparison.Cube.Tower.Step08 as CQC
import Cayley.Comparison.Cube.Tower.Step09 as CQB
import Cayley.Comparison.Cube.Tower.Step10 as CQZ

-- From a value under an equivalence to the graph.
grE : {A B : Set} (e : A ≃ B) {a : A} {b : B} → a ≡ inv e b → fst e a ≡ b
grE e {b = b} p = ap (fst e) p ∙ inv-ε e b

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

      ----------------------------------------------------------------
      -- The inner levels: words of length j + 2.

      module GS (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc (suc j))) (γ₃ : I₃.⟦ Γ ⟧C)
                (γ₂ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.I₂.⟦_⟧C k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ)
                (γᴺ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ (γ₂ θ′) γ₃)
                (nb : (θ′ : Δ₊ (suc M) n) → CQF.Sp.AtD.AtL.Leaf2.BodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B)
                where

        K2' : I₃.⟦ Γ ▷W j ⟧C → Set
        K2' = CQC.Sp.AtD.AtW.Core.K2' k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ nb

        K₂ : I₂.⟦ Γ ▷W j ⟧C → Set
        K₂ = CQF.Sp.AtD.AtL.Leaf2.K₂ k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B

        K₃ : I₃.⟦ Γ ▷W j ⟧C → Set
        K₃ = CQF.Sp.AtD.AtL.Leaf2.K₃ k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B

        Kθ : Δ₊ (suc M) n → I₃.⟦ Γ ▷W j ⟧C → Set
        Kθ = CQC.Sp.AtD.AtW.Core.Kθ k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ nb

        -- The Top2 restrictions.
        Kf₃ : I₃.⟦ Γ ▷W j ⟧C → Set
        Kf₃ δ = (y : ObT') (h : HT' y (I₃.⟦ fstW j ⟧o δ)) (x : ObT') (h' : HT' x y) → I₃.⟦ B ⟧T ((((δ , y) , h) , x) , h')

        Kf₂ : I₂.⟦ Γ ▷W j ⟧C → Set
        Kf₂ δ = (y : ObT) (h : HT y (I₂.⟦ fstW j ⟧o δ)) (x : ObT) (h' : HT x y) → I₂.⟦ B ⟧T ((((δ , y) , h) , x) , h')

        ν₃ : (δ : I₃.⟦ Γ ▷W j ⟧C) → Kf₃ δ → K2' δ
        ν₃ δ k₀ ŝ h u l = k₀ (fsuc fzero , ŝ) h (fzero , u) l

        ν₂ : (δ : I₂.⟦ Γ ▷W j ⟧C) → Kf₂ δ → K₂ δ
        ν₂ δ k₀ ŝ h u l = k₀ (fsuc fzero , ŝ) h (fzero , u) l

        restr₃ : P₃.IΠ (suc (suc j)) {Γ} I₃.⟦ B ⟧T γ₃ → P₃.IΠ j {Γ} K2' γ₃
        restr₃ = P₃.IΠ-map j {Γ} {Kf₃} {K2'} ν₃ γ₃

        restr₂ : P₂.IΠ (suc (suc j)) {Γ} I₂.⟦ B ⟧T (γ₂ θ) → P₂.IΠ j {Γ} K₂ (γ₂ θ)
        restr₂ = P₂.IΠ-map j {Γ} {Kf₂} {K₂} ν₂ (γ₂ θ)

        core : P₃.IΠ j {Γ} K2' γ₃
             → (θ′ : Δ₊ (suc M) n) → CQC.Sp.AtD.AtW.Core.Tgt k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ nb θ′
        core = fst (CQC.Sp.AtD.AtW.Core.core k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ nb)

        -- The graph lemma.
        nrelS : (u₂ : P₂.IΠ (suc (suc j)) {Γ} I₂.⟦ B ⟧T (γ₂ θ)) (u₃ : P₃.IΠ (suc (suc j)) {Γ} I₃.⟦ B ⟧T γ₃)
              → core (restr₃ u₃) θ ≡ restr₂ u₂
              → (v₂ : W₂.Wd j (γ₂ θ)) (v₃ : W₃.Wd j γ₃) (vᴺ : V.WdN j (γᴺ θ) v₂ v₃) (lw : LowW {Γ} j (W₂.ext j (γ₂ θ) v₂))
                (h : HT (fsuc fzero , tt) (W₂.root j (γ₂ θ) v₂)) (h' : HT' (fsuc fzero , xθ) (W₃.root j γ₃ v₃))
                (hᴺ : N.homN {fsuc fzero , tt} {W₂.root j (γ₂ θ) v₂} {fsuc fzero , xθ} {W₃.root j γ₃ v₃}
                             refl (N.⟦ fstW j ⟧oᴺ (V.extN j (γᴺ θ) vᴺ)) h h')
                (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
              → N.⟦ B ⟧Tᴺ ((((V.extN j (γᴺ θ) vᴺ , refl) , hᴺ) , refl) , refl)
                  (E₂.evI (suc (suc j)) I₂.⟦ B ⟧T (γ₂ θ) u₂ ((v₂ , (fsuc fzero , tt) , h) , (fzero , u) , l))
                  (E₃.evI (suc (suc j)) I₃.⟦ B ⟧T γ₃ u₃ ((v₃ , (fsuc fzero , xθ) , h') , (fzero , u) , lθ u))
        nrelS u₂ u₃ E v₂ v₃ vᴺ lw h h' hᴺ u l =
          inv (snd e a₂ a₃) (grE (fst e) eq)
          where
            δ₂ = W₂.ext j (γ₂ θ) v₂
            δ₃ = W₃.ext j γ₃ v₃
            δᴺ = V.extN j (γᴺ θ) vᴺ

            e = nb θ δ₂ δ₃ lw δᴺ h h' hᴺ u l

            a₂ = E₂.evI (suc (suc j)) I₂.⟦ B ⟧T (γ₂ θ) u₂ ((v₂ , (fsuc fzero , tt) , h) , (fzero , u) , l)
            a₃ = E₃.evI (suc (suc j)) I₃.⟦ B ⟧T γ₃ u₃ ((v₃ , (fsuc fzero , xθ) , h') , (fzero , u) , lθ u)

            r₃ = restr₃ u₃
            S₃ = fst (CQC.Sp.AtD.AtW.Core.SH k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ nb) r₃
            X₃ = fst (WL.Unc.swapE k HT' mT' j {Γ} Kθ γ₃) S₃ θ

            -- The T′ side at the inner word: the shuffle, then the swap.
            sw : E₃.evI j K₃ γ₃ X₃ v₃ ≡ (λ h'' u' → E₃.evI j K2' γ₃ r₃ v₃ xθ h'' u' (lθ u'))
            sw = WL.Unc.swapEv k HT' mT' j {Γ} Kθ γ₃ S₃ θ v₃
               ∙ happly (happly (inv-ε (WL.Unc.uncE k HT' mT' j {Γ} (λ δ → (θ′ : Δ₊ (suc M) n) → Kθ θ′ δ) γ₃)
                                       (λ v → fst (CQS-leafShS v) (E₃.evI j K2' γ₃ r₃ v))) v₃) θ
              where
                CQS-leafShS : (v : W₃.Wd j γ₃) → K2' (W₃.ext j γ₃ v) ≃ ((θ′ : Δ₊ (suc M) n) → Kθ θ′ (W₃.ext j γ₃ v))
                CQS-leafShS v = CQS.Sp.AtD.AtW.leafShS k n hn' X' F' φ' hM t p w nIc nIU nIT j {Γ} I₃.⟦ B ⟧T (W₃.ext j γ₃ v)

            eq : a₂ ≡ inv (fst e) a₃
            eq = sym (happly (happly (happly (happly
                         (E₂.evI-map j {Γ} {Kf₂} {K₂} ν₂ (γ₂ θ) u₂ v₂) tt) h) u) l)
               ∙ ap (λ z → E₂.evI j K₂ (γ₂ θ) z v₂ tt h u l) (sym E)
               ∙ ap (λ z → E₂.evI j K₂ (γ₂ θ) z v₂ tt h u l)
                    (CQC.Sp.AtD.AtW.Core.core-β k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ nb r₃ θ)
               ∙ happly (happly (happly (happly
                   (ResThev j K₃ K₂ (CQF.Sp.AtD.AtL.Leaf2.cond₃ k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B)
                            (CQF.Sp.AtD.AtL.Leaf2.cond₂ k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B)
                            (CQF.Sp.AtD.AtL.Leaf2.leafT2 k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B (nb θ))
                            (γ₂ θ) γ₃ (γᴺ θ) X₃ v₂ v₃ vᴺ lw) tt) h) u) l
               ∙ CQF.Sp.AtD.AtL.Leaf2.leafT2-β k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B (nb θ) δ₂ δ₃ lw δᴺ
                   (E₃.evI j K₃ γ₃ X₃ v₃) h h' hᴺ u l
               ∙ ap (inv (fst e)) (happly (happly sw h') u
                    ∙ happly (happly (happly (happly
                        (E₃.evI-map j {Γ} {Kf₃} {K2'} ν₃ γ₃ u₃ v₃) xθ) h') u) (lθ u))

      ----------------------------------------------------------------
      -- Level 0: words of length 1.

      module GZ {Γ : Con} (B : Ty (Γ ▷W suc zero)) (γ₃ : I₃.⟦ Γ ⟧C)
                (γ₂ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.I₂.⟦_⟧C k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ)
                (γᴺ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ (γ₂ θ′) γ₃)
                (nbZ : (θ′ : Δ₊ (suc M) n) → CQB.Sp.AtD.AtL.LeafZ.BodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B)
                where

        restrZ₃ : P₃.IΠ (suc zero) {Γ} I₃.⟦ B ⟧T γ₃ → CQZ.Sp.AtD.AtW.CoreZ.Z3 k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ nbZ
        restrZ₃ φ ŝ b c gg ff u l = φ (fsuc fzero , ŝ) b c gg ff (fzero , u) l

        restrZ₂ : P₂.IΠ (suc zero) {Γ} I₂.⟦ B ⟧T (γ₂ θ) → CQZ.Sp.AtD.AtW.CoreZ.Tgt k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ nbZ θ
        restrZ₂ φ ŝ b c gg ff u l = φ (fsuc fzero , ŝ) b c gg ff (fzero , u) l

        coreZ : CQZ.Sp.AtD.AtW.CoreZ.Z3 k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ nbZ
              → (θ′ : Δ₊ (suc M) n) → CQZ.Sp.AtD.AtW.CoreZ.Tgt k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ nbZ θ′
        coreZ = fst (CQZ.Sp.AtD.AtW.CoreZ.coreZ k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ nbZ)

        nrelZ : (u₂ : P₂.IΠ (suc zero) {Γ} I₂.⟦ B ⟧T (γ₂ θ)) (u₃ : P₃.IΠ (suc zero) {Γ} I₃.⟦ B ⟧T γ₃)
              → coreZ (restrZ₃ u₃) θ ≡ restrZ₂ u₂
              → (b c : ObT) (lb : Low b) (lc : Low c) (gg : HT b c) (gg' : HT' (ιθ b) (ιθ c))
                (gᴺ : N.homN {b} {c} {ιθ b} {ιθ c} refl refl gg gg')
                (ff : HT (fsuc fzero , tt) b) (ff' : HT' (fsuc fzero , xθ) (ιθ b))
                (fᴺ : N.homN {fsuc fzero , tt} {b} {fsuc fzero , xθ} {ιθ b} refl refl ff ff')
                (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
              → N.⟦ B ⟧Tᴺ (((((((γᴺ θ , refl) , refl) , refl) , gᴺ) , fᴺ) , refl) , refl)
                  (u₂ (fsuc fzero , tt) b c gg ff (fzero , u) l)
                  (u₃ (fsuc fzero , xθ) (ιθ b) (ιθ c) gg' ff' (fzero , u) (lθ u))
        nrelZ u₂ u₃ E b c lb lc gg gg' gᴺ ff ff' fᴺ u l =
          inv (snd e a₂ a₃) (grE (fst e) eq)
          where
            e = nbZ θ (γ₂ θ) γ₃ (γᴺ θ) b c lb lc gg gg' gᴺ ff ff' fᴺ u l
            a₂ = u₂ (fsuc fzero , tt) b c gg ff (fzero , u) l
            a₃ = u₃ (fsuc fzero , xθ) (ιθ b) (ιθ c) gg' ff' (fzero , u) (lθ u)

            eq : a₂ ≡ inv (fst e) a₃
            eq = happly (happly (happly (happly (happly (happly (happly (sym E) tt) b) c) gg) ff) u) l
               ∙ happly (happly (happly (happly (happly (happly (happly
                   (CQZ.Sp.AtD.AtW.CoreZ.coreZ-β k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ nbZ (restrZ₃ u₃) θ)
                   tt) b) c) gg) ff) u) l
               ∙ CQZ.Sp.AtD.AtL.ResThZev k n hn' X' F' φ' hM t p w θ nIc nIU nIT B (nbZ θ) (γ₂ θ) γ₃ (γᴺ θ)
                   (λ b' c' gg'' ff'' u' → restrZ₃ u₃ xθ b' c' gg'' ff'' u' (lθ u'))
                   b c lb lc gg gg' gᴺ ff ff' fᴺ u l
