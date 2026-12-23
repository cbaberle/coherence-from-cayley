{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of Step12 holds at every word of the model at θ that starts
-- in the small cone and leaves it, which is the form that the agreement
-- needs.
--
-- For any c → T whose image is the top and the lower objects (ιc, with imNS:
-- sec is not in it, imTL: everything else is), a word of T rooted in c's
-- image with some object outside it is rooted at the top, has second object
-- sec, and has lower objects after that (only the top maps to sec; nothing
-- maps into the top; lower objects map only to lower ones).  At such words
-- Tower.Step12's nrelS (words of length j + 2) and nrelZ (length 1) relate
-- the ∫-cells along ι_θ, read through evIE.
--
--   HypK K      the hypothesis: the T ∫-cell's Top2 restriction is
--               coreK's image of the T′ one's at θ (by cases on K);
--   nrelTop2θ   AgreeC.AtCell.Top2 at the word length K + 1, for a body
--               tower whose base target is the deepest object.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step13 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Cube.Agreement.Division using (module AllW)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step09 as CQB
import Cayley.Comparison.Cube.Tower.Step12 as CQN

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

      ----------------------------------------------------------------
      -- Objects along T's letters.

      lowSucc : (x y : ObT) → Low x → HT x y → Low y
      lowSucc x (fzero , u)         lx h = noIn₂ (fst x) (fst h)
      lowSucc x (fsuc fzero , u)    lx h = noSec₂ x lx h
      lowSucc x (fsuc (fsuc b) , v) lx h = tt

      secSucc : (s : ⊤) (y : ObT) → HT (fsuc fzero , s) y → Low y
      secSucc s (fzero , u)         h = noIn₂ (fsuc fzero) (fst h)
      secSucc s (fsuc fzero , u)    h = GT.noTop fzero (fst h)
      secSucc s (fsuc (fsuc b) , v) h = tt

      -- A word rooted at a lower object is lower.
      allLow : (j : ℕᵉ) {Γ : Con} (γ : I₂.⟦ Γ ⟧C) (v : W₂.Wd j γ) → Low (W₂.root j γ v) → LowW {Γ} j (W₂.ext j γ v)
      allLow zero    γ (a , b , c , g , f) la = la , lowSucc a b la f , lowSucc b c (lowSucc a b la f) g
      allLow (suc j) γ (v , x , h)         lx = allLow j γ v (lowSucc x (W₂.root j γ v) lx h) , lx

      ----------------------------------------------------------------
      -- c's image: the top and the lower objects.

      TL : ObT → Set
      TL (fzero , u)         = ⊤
      TL (fsuc fzero , u)    = ⊥
      TL (fsuc (fsuc a) , v) = ⊤

      lowTL : (o : ObT) → Low o → TL o
      lowTL (fsuc (fsuc a) , v) lo = tt

      module AtC {Obc : Set} (ιc : Obc → ObT)
                 (imNS : (y : Obc) (s : ⊤) → ιc y ≡ (fsuc fzero , s) → ⊥)
                 (imTL : (o : ObT) → TL o → Σ Obc (λ y → ιc y ≡ o)) where

        Im : ObT → Set
        Im = AllW.Im ιc HT mT

        lowIm : (j : ℕᵉ) {Γ : Con} (γ : I₂.⟦ Γ ⟧C) (v : W₂.Wd j γ) → LowW {Γ} j (W₂.ext j γ v) → AllW.AllIm ιc HT mT j γ v
        lowIm zero    γ (a , b , c , g , f) (la , lb , lc) =
          imTL a (lowTL a la) , imTL b (lowTL b lb) , imTL c (lowTL c lc)
        lowIm (suc j) γ (v , x , h)         (lw , lx)      = lowIm j γ v lw , imTL x (lowTL x lx)

        notSec : (o : ObT) → Im o → TL o
        notSec (fzero , u)         q = tt
        notSec (fsuc fzero , u)    q = imNS (fst q) u (snd q)
        notSec (fsuc (fsuc a) , v) q = tt

        ------------------------------------------------------------
        -- The Top2 form, at a cell (AgreeC.AtCell.Top2, unfolded).

        Top2F : (J : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W J)) {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C} (γᴺ : N.⟦ Γ ⟧Cᴺ γ₂ γ₃)
              → I₂.⟦ ΠW J B ⟧T γ₂ → I₃.⟦ ΠW J B ⟧T γ₃ → Set
        Top2F J B {γ₂} {γ₃} γᴺ cT cT' =
          (w₂ : W₂.Wd J γ₂) (w₃ : W₃.Wd J γ₃) (w₂₃ : V.WdN J γᴺ w₂ w₃)
          → Σ Obc (λ y → ιc y ≡ W₂.root J γ₂ w₂) → (AllW.AllIm ιc HT mT J γ₂ w₂ → ⊥)
          → N.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) (W₂.ev J B γ₂ cT w₂) (W₃.ev J B γ₃ cT' w₃)

        -- From the ∫ form, through evIE.
        fromI : (J : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W J)) {γ₂ : I₂.⟦ Γ ⟧C} {γ₃ : I₃.⟦ Γ ⟧C} (γᴺ : N.⟦ Γ ⟧Cᴺ γ₂ γ₃)
                (cT : I₂.⟦ ΠW J B ⟧T γ₂) (cT' : I₃.⟦ ΠW J B ⟧T γ₃)
                (w₂ : W₂.Wd J γ₂) (w₃ : W₃.Wd J γ₃) (w₂₃ : V.WdN J γᴺ w₂ w₃)
              → N.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) (E₂.evI J I₂.⟦ B ⟧T γ₂ (fst (P₂.IΠE J B γ₂) cT) w₂)
                                             (E₃.evI J I₃.⟦ B ⟧T γ₃ (fst (P₃.IΠE J B γ₃) cT') w₃)
              → N.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) (W₂.ev J B γ₂ cT w₂) (W₃.ev J B γ₃ cT' w₃)
        fromI J B {γ₂} {γ₃} γᴺ cT cT' w₂ w₃ w₂₃ r =
          tr (λ z → N.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) z (W₃.ev J B γ₃ cT' w₃)) (sym (E₂.evIE J B γ₂ cT w₂))
             (tr (λ z → N.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) (E₂.evI J I₂.⟦ B ⟧T γ₂ (fst (P₂.IΠE J B γ₂) cT) w₂) z)
                 (sym (E₃.evIE J B γ₃ cT' w₃)) r)

        ------------------------------------------------------------
        -- The hypothesis and the graph lemma, by cases on the length.

        module _ {Γ : Con} (γ₃ : I₃.⟦ Γ ⟧C)
                 (γ₂ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.I₂.⟦_⟧C k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ)
                 (γᴺ : (θ′ : Δ₊ (suc M) n) → CQL.Sp.AtD.AtL.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT Γ (γ₂ θ′) γ₃)
                 where

          HypK : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t' : Tw (fstW (suc K)) B) → CQB.baseTgt t' ≡ˢ CQB.lastW (suc K)
               → I₂.⟦ ΠW (suc K) B ⟧T (γ₂ θ) → I₃.⟦ ΠW (suc K) B ⟧T γ₃ → Set
          HypK zero    B t' bt cT cT' =
            CQN.Sp.AtD.AtL.GZ.coreZ k n hn' X' F' φ' hM t p w θ nIc nIU nIT B γ₃ γ₂ γᴺ
              (λ θ′ → CQB.Sp.AtD.AtL.LeafZ.bodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B t' bt)
              (CQN.Sp.AtD.AtL.GZ.restrZ₃ k n hn' X' F' φ' hM t p w θ nIc nIU nIT B γ₃ γ₂ γᴺ
                 (λ θ′ → CQB.Sp.AtD.AtL.LeafZ.bodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B t' bt)
                 (fst (P₃.IΠE (suc zero) B γ₃) cT'))
              θ
            ≡ CQN.Sp.AtD.AtL.GZ.restrZ₂ k n hn' X' F' φ' hM t p w θ nIc nIU nIT B γ₃ γ₂ γᴺ
                (λ θ′ → CQB.Sp.AtD.AtL.LeafZ.bodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B t' bt)
                (fst (P₂.IΠE (suc zero) B (γ₂ θ)) cT)
          HypK (suc j) B t' bt cT cT' =
            CQN.Sp.AtD.AtL.GS.core k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B γ₃ γ₂ γᴺ
              (λ θ′ → CQB.Sp.AtD.AtL.bodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B t' bt)
              (CQN.Sp.AtD.AtL.GS.restr₃ k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B γ₃ γ₂ γᴺ
                 (λ θ′ → CQB.Sp.AtD.AtL.bodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B t' bt)
                 (fst (P₃.IΠE (suc (suc j)) B γ₃) cT'))
              θ
            ≡ CQN.Sp.AtD.AtL.GS.restr₂ k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B γ₃ γ₂ γᴺ
                (λ θ′ → CQB.Sp.AtD.AtL.bodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B t' bt)
                (fst (P₂.IΠE (suc (suc j)) B (γ₂ θ)) cT)

          nrelTop2θ : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t' : Tw (fstW (suc K)) B) (bt : CQB.baseTgt t' ≡ˢ CQB.lastW (suc K))
                      (cT : I₂.⟦ ΠW (suc K) B ⟧T (γ₂ θ)) (cT' : I₃.⟦ ΠW (suc K) B ⟧T γ₃)
                    → HypK K B t' bt cT cT' → Top2F (suc K) B (γᴺ θ) cT cT'
          -- level 0: ((a , b , c , g , f) , x , l)
          nrelTop2θ zero B t' bt cT cT' E ((a , b , c , g , f) , (fsuc fzero , s) , l) w₃ w₂₃ q na =
            ⊥-elim (notSec (fsuc fzero , s) q)
          nrelTop2θ zero B t' bt cT cT' E ((a , b , c , g , f) , (fsuc (fsuc x) , v) , l) w₃ w₂₃ q na =
            ⊥-elim (na (lowIm (suc zero) (γ₂ θ) ((a , b , c , g , f) , (fsuc (fsuc x) , v) , l)
                               (allLow (suc zero) (γ₂ θ) ((a , b , c , g , f) , (fsuc (fsuc x) , v) , l) tt)))
          nrelTop2θ zero B t' bt cT cT' E (((fzero , s) , b , c , g , f) , (fzero , u) , l) w₃ w₂₃ q na =
            ⊥-elim (noIn₂ fzero (fst l))
          nrelTop2θ zero B t' bt cT cT' E (((fsuc (fsuc a) , s) , b , c , g , f) , (fzero , u) , l) w₃ w₂₃ q na =
            ⊥-elim (na ( lowIm zero (γ₂ θ) ((fsuc (fsuc a) , s) , b , c , g , f)
                               (allLow zero (γ₂ θ) ((fsuc (fsuc a) , s) , b , c , g , f) tt)
                       , imTL (fzero , u) tt))
          nrelTop2θ zero B t' bt cT cT' E
                    (((fsuc fzero , s) , b , c , g , f) , (fzero , u) , l)
                    ((.(fsuc fzero , fst (w θ)) , .(ιθ b) , .(ιθ c) , g' , f') , .(fzero , u) , l')
                    ((refl , refl , refl , gᴺ , fᴺ) , refl , lᴺ) q na =
            fromI (suc zero) B (γᴺ θ) cT cT' _ _ _
              (J-l l' lᴺ)
            where
              lb = secSucc s b f
              lc = lowSucc b c lb g
              nbZ = λ θ′ → CQB.Sp.AtD.AtL.LeafZ.bodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B t' bt
              J-l : (l'' : HT' (fzero , u) (fsuc fzero , fst (w θ))) (lᴺ' : eHθ (fzero , u) (fsuc fzero , s) l ≡ l'')
                  → N.⟦ B ⟧Tᴺ (V.extN (suc zero) (γᴺ θ) ((refl , refl , refl , gᴺ , fᴺ) , refl , lᴺ'))
                      (E₂.evI (suc zero) I₂.⟦ B ⟧T (γ₂ θ) (fst (P₂.IΠE (suc zero) B (γ₂ θ)) cT)
                              (((fsuc fzero , s) , b , c , g , f) , (fzero , u) , l))
                      (E₃.evI (suc zero) I₃.⟦ B ⟧T γ₃ (fst (P₃.IΠE (suc zero) B γ₃) cT')
                              ((ιθ (fsuc fzero , s) , ιθ b , ιθ c , g' , f') , (fzero , u) , l''))
              J-l .(eHθ (fzero , u) (fsuc fzero , s) l) refl =
                CQN.Sp.AtD.AtL.GZ.nrelZ k n hn' X' F' φ' hM t p w θ nIc nIU nIT B γ₃ γ₂ γᴺ nbZ
                  (fst (P₂.IΠE (suc zero) B (γ₂ θ)) cT) (fst (P₃.IΠE (suc zero) B γ₃) cT') E
                  b c lb lc g g' gᴺ f f' fᴺ u l
          -- inner levels: ((v , y , h) , x , l)
          nrelTop2θ (suc j) B t' bt cT cT' E ((v , y , h) , (fsuc fzero , s) , l) w₃ w₂₃ q na =
            ⊥-elim (notSec (fsuc fzero , s) q)
          nrelTop2θ (suc j) B t' bt cT cT' E ((v , y , h) , (fsuc (fsuc x) , s) , l) w₃ w₂₃ q na =
            ⊥-elim (na (lowIm (suc (suc j)) (γ₂ θ) ((v , y , h) , (fsuc (fsuc x) , s) , l)
                               (allLow (suc (suc j)) (γ₂ θ) ((v , y , h) , (fsuc (fsuc x) , s) , l) tt)))
          nrelTop2θ (suc j) B t' bt cT cT' E ((v , (fzero , s') , h) , (fzero , u) , l) w₃ w₂₃ q na =
            ⊥-elim (noIn₂ fzero (fst l))
          nrelTop2θ (suc j) B t' bt cT cT' E ((v , (fsuc (fsuc y) , s') , h) , (fzero , u) , l) w₃ w₂₃ q na =
            ⊥-elim (na ((lowIm (suc j) (γ₂ θ) (v , (fsuc (fsuc y) , s') , h)
                                (allLow (suc j) (γ₂ θ) (v , (fsuc (fsuc y) , s') , h) tt))
                        , imTL (fzero , u) tt))
          nrelTop2θ (suc j) B t' bt cT cT' E
                    ((v , (fsuc fzero , s') , h) , (fzero , u) , l)
                    ((v₃ , .(fsuc fzero , fst (w θ)) , h') , .(fzero , u) , l')
                    ((vᴺ , refl , hᴺ) , refl , lᴺ) q na =
            fromI (suc (suc j)) B (γᴺ θ) cT cT' _ _ _ (J-l l' lᴺ)
            where
              nb = λ θ′ → CQB.Sp.AtD.AtL.bodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B t' bt
              lw = allLow j (γ₂ θ) v (secSucc s' (W₂.root j (γ₂ θ) v) h)
              J-l : (l'' : HT' (fzero , u) (fsuc fzero , fst (w θ))) (lᴺ' : eHθ (fzero , u) (fsuc fzero , s') l ≡ l'')
                  → N.⟦ B ⟧Tᴺ (V.extN (suc (suc j)) (γᴺ θ) ((vᴺ , refl , hᴺ) , refl , lᴺ'))
                      (E₂.evI (suc (suc j)) I₂.⟦ B ⟧T (γ₂ θ) (fst (P₂.IΠE (suc (suc j)) B (γ₂ θ)) cT)
                              ((v , (fsuc fzero , s') , h) , (fzero , u) , l))
                      (E₃.evI (suc (suc j)) I₃.⟦ B ⟧T γ₃ (fst (P₃.IΠE (suc (suc j)) B γ₃) cT')
                              ((v₃ , (fsuc fzero , fst (w θ)) , h') , (fzero , u) , l''))
              J-l .(eHθ (fzero , u) (fsuc fzero , s') l) refl =
                CQN.Sp.AtD.AtL.GS.nrelS k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B γ₃ γ₂ γᴺ nb
                  (fst (P₂.IΠE (suc (suc j)) B (γ₂ θ)) cT) (fst (P₃.IΠE (suc (suc j)) B γ₃) cT') E
                  v v₃ vᴺ lw h h' hᴺ u l
