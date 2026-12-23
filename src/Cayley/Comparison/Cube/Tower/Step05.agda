{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Products over words of lower objects are the same in the big cone and in
-- the model at a face θ: restriction along ι_θ is an equivalence.
--
--   preTh    Step03.Pre2.preΠ2 at T and T′ (the lower labels matched by
--            ≃-refl);
--   homTh    one letter out of a lower object: precomposition with
--            eHθ, an equivalence there (isEqLo: into the top both sides
--            are empty, into sec too (noTop), lower → lower is the
--            identity), and homTh-β;
--   ResTh    IΠ_{T′} j K₃ γ₃ ≃ IΠ_T j K₂ γ₂ over Nθ-related points, when
--            both leaves are contractible at words rooted at the top or
--            at sec (Cond₃, Cond₂) and correspond over related words
--            whose T objects are all lower (LeafTh): every binder drops
--            its top and sec components (contractible: nothing maps into
--            the top, only the top maps into sec);
--   ResThev  ResTh read at related uncurried words of lower objects (the
--            only inner words that matter here), by homTh's value.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN)
open import Cayley.Comparison.Naturality.Squares.RestWords using (module EvW)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Cube.Tower.Step04 as CQTw
open import Cayley.Comparison.Cube.Tower.Step03 using (module Pre2)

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

      -- Tower.Step04's names (references).
      ObT : Set
      ObT = CQTw.Sp.AtD.AtL.ObT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ObT' : Set
      ObT' = CQTw.Sp.AtD.AtL.ObT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      HT : ObT → ObT → Set
      HT = CQTw.Sp.AtD.AtL.HT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      HT' : ObT' → ObT' → Set
      HT' = CQTw.Sp.AtD.AtL.HT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = CQTw.Sp.AtD.AtL.mT k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = CQTw.Sp.AtD.AtL.mT' k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ιθ : ObT → ObT'
      ιθ = CQTw.Sp.AtD.AtL.ιθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      eHθ : (x y : ObT) → HT x y → HT' (ιθ x) (ιθ y)
      eHθ = CQTw.Sp.AtD.AtL.eHθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      Sθ : (a b : ObT) → HT a b → HT' (ιθ a) (ιθ b) → Set
      Sθ = CQTw.Sp.AtD.AtL.Sθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      Smθ : (a b c : ObT) {g' : HT b c} {g : HT' (ιθ b) (ιθ c)} {f' : HT a b} {f : HT' (ιθ a) (ιθ b)}
          → Sθ b c g' g → Sθ a b f' f → Sθ a c (mT a b c g' f') (mT' (ιθ a) (ιθ b) (ιθ c) g f)
      Smθ = CQTw.Sp.AtD.AtL.Smθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      module GT = FaceGraphs M n θ
      module N  = NatI ιθ HT HT' mT mT' Sθ Smθ
      module V  = WordsN ιθ HT HT' mT mT' Sθ Smθ
      module I₂ = Interp HT mT
      module I₃ = Interp HT' mT'
      module P₂ = IPi HT mT
      module P₃ = IPi HT' mT'
      module W₂ = Words HT mT
      module W₃ = Words HT' mT'
      module E₂ = EvW HT mT
      module E₃ = EvW HT' mT'

      ----------------------------------------------------------------
      -- Objects.

      -- The top and sec objects.
      TS : Ob (suc (suc M)) → Set
      TS fzero           = ⊤
      TS (fsuc fzero)    = ⊤
      TS (fsuc (fsuc a)) = ⊥

      -- The lower objects of T.
      Low : ObT → Set
      Low (fzero , u)         = ⊥
      Low (fsuc fzero , u)    = ⊥
      Low (fsuc (fsuc a) , v) = ⊤

      noIn₂ : (a : Ob (suc (suc M))) → GT.Grθ a fzero → ⊥
      noIn₂ fzero    h = h
      noIn₂ (fsuc a) h = h

      -- Nothing maps from a lower object into sec.
      noSec₂ : (a : ObT) → Low a → {s : _} → HT a (fsuc fzero , s) → ⊥
      noSec₂ (fsuc (fsuc a) , v) la h = GT.noTop (fsuc a) (fst h)

      noSec₃ : (a : ObT) → Low a → {s : _} → HT' (ιθ a) (fsuc fzero , s) → ⊥
      noSec₃ (fsuc (fsuc a) , v) la h = GT.noTop (fsuc a) (fst h)

      ----------------------------------------------------------------
      -- eHθ out of a lower object is an equivalence.

      isEqLo : (y d : ObT) → Low y → isEquiv (eHθ y d)
      isEqLo (fsuc (fsuc a) , v) (fzero , u')         ly = CQTw.Sp.AtD.AtL.isEqθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT (fsuc (fsuc a) , v) (fzero , u') tt
      isEqLo (fsuc (fsuc a) , v) (fsuc fzero , u')    ly =
        qinv→isEquiv (λ h' → ⊥-elim (GT.noTop (fsuc a) (fst h'))) (λ h → ⊥-elim (GT.noTop (fsuc a) (fst h)))
                     (λ h' → ⊥-elim (GT.noTop (fsuc a) (fst h')))
      isEqLo (fsuc (fsuc a) , v) (fsuc (fsuc b) , v') ly = CQTw.Sp.AtD.AtL.isEqθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT (fsuc (fsuc a) , v) (fsuc (fsuc b) , v') tt

      ----------------------------------------------------------------
      -- One object binder: top and sec dropped, lower objects matched.

      preTh : (Q : ObT' → Set) (Q' : ObT → Set)
            → ((u : _) → isContr (Q (fzero , u))) → ((u : _) → isContr (Q (fsuc fzero , u)))
            → ((u : _) → isContr (Q' (fzero , u))) → ((u : _) → isContr (Q' (fsuc fzero , u)))
            → ((o : ObT) → Low o → Q (ιθ o) ≃ Q' o)
            → ((o : ObT') → Q o) ≃ ((o : ObT) → Q' o)
      preTh Q Q' c0 c1 c0' c1' e = Pre2.preΠ2 _ _ (λ a → ≃-refl) Q Q' c0 c1 c0' c1' (λ a v → e (fsuc (fsuc a) , v) tt)

      -- One letter out of a lower object, over an object path at its
      -- target: precomposition with eHθ.
      homTh : {y d : ObT} {d' : ObT'} → Low y → (pd : ιθ d ≡ d')
              (P : HT' (ιθ y) d' → Set) (P' : HT y d → Set)
            → ((h : HT y d) (h' : HT' (ιθ y) d') → N.homN {y} {d} {ιθ y} {d'} refl pd h h' → P h' ≃ P' h)
            → ((h' : HT' (ιθ y) d') → P h') ≃ ((h : HT y d) → P' h)
      homTh {y} {d} ly refl P P' e = Π-base (eHθ y d , isEqLo y d ly) P ● Π-fib (λ h → e h _ refl)

      homTh-β : {y d : ObT} {d' : ObT'} (ly : Low y) (pd : ιθ d ≡ d')
                (P : HT' (ιθ y) d' → Set) (P' : HT y d → Set)
                (e : (h : HT y d) (h' : HT' (ιθ y) d') → N.homN {y} {d} {ιθ y} {d'} refl pd h h' → P h' ≃ P' h)
                (ψ : (h' : HT' (ιθ y) d') → P h') (h : HT y d) (h' : HT' (ιθ y) d')
                (hᴺ : N.homN {y} {d} {ιθ y} {d'} refl pd h h')
              → fst (homTh ly pd P P' e) ψ h ≡ fst (e h h' hᴺ) (ψ h')
      homTh-β {y} {d} ly refl P P' e ψ h .(eHθ y d h) refl = refl

      ----------------------------------------------------------------
      -- The leaf conditions, and their steps.

      contr₃ : (r : ObT') → TS (fst r) → (y : ObT') (P : HT' y r → Set)
             → (TS (fst y) → (h : HT' y r) → isContr (P h)) → isContr ((h : HT' y r) → P h)
      contr₃ (fzero , s)          ts y                     P c = Π⊥-contr (λ h → nIT (fst y) (fst h))
      contr₃ (fsuc fzero , s)     ts (fzero , u)           P c = Π-isContr (c tt)
      contr₃ (fsuc fzero , s)     ts (fsuc fzero , u)      P c = Π⊥-contr (λ h → GT.noTop fzero (fst h))
      contr₃ (fsuc fzero , s)     ts (fsuc (fsuc a) , u)   P c = Π⊥-contr (λ h → GT.noTop (fsuc a) (fst h))
      contr₃ (fsuc (fsuc b) , s)  ()

      contr₂ : (r : ObT) → TS (fst r) → (y : ObT) (P : HT y r → Set)
             → (TS (fst y) → (h : HT y r) → isContr (P h)) → isContr ((h : HT y r) → P h)
      contr₂ (fzero , s)          ts y                     P c = Π⊥-contr (λ h → noIn₂ (fst y) (fst h))
      contr₂ (fsuc fzero , s)     ts (fzero , u)           P c = Π-isContr (c tt)
      contr₂ (fsuc fzero , s)     ts (fsuc fzero , u)      P c = Π⊥-contr (λ h → GT.noTop fzero (fst h))
      contr₂ (fsuc fzero , s)     ts (fsuc (fsuc a) , u)   P c = Π⊥-contr (λ h → GT.noTop (fsuc a) (fst h))
      contr₂ (fsuc (fsuc b) , s)  ()

      module _ {Γ : Con} where

        Cond₃ : (j : ℕᵉ) → (I₃.⟦ Γ ▷W j ⟧C → Set) → Set
        Cond₃ j K = (δ : I₃.⟦ Γ ▷W j ⟧C) → TS (fst (I₃.⟦ fstW j ⟧o δ)) → isContr (K δ)

        Cond₂ : (j : ℕᵉ) → (I₂.⟦ Γ ▷W j ⟧C → Set) → Set
        Cond₂ j K = (δ : I₂.⟦ Γ ▷W j ⟧C) → TS (fst (I₂.⟦ fstW j ⟧o δ)) → isContr (K δ)

        sucK₃ : (j : ℕᵉ) → (I₃.⟦ Γ ▷W suc j ⟧C → Set) → I₃.⟦ Γ ▷W j ⟧C → Set
        sucK₃ j K δ = (y : ObT') (h : HT' y (I₃.⟦ fstW j ⟧o δ)) → K ((δ , y) , h)

        sucK₂ : (j : ℕᵉ) → (I₂.⟦ Γ ▷W suc j ⟧C → Set) → I₂.⟦ Γ ▷W j ⟧C → Set
        sucK₂ j K δ = (y : ObT) (h : HT y (I₂.⟦ fstW j ⟧o δ)) → K ((δ , y) , h)

        sucCond₃ : (j : ℕᵉ) (K : I₃.⟦ Γ ▷W suc j ⟧C → Set) → Cond₃ (suc j) K → Cond₃ j (sucK₃ j K)
        sucCond₃ j K c δ ts =
          Π-isContr (λ y → contr₃ (I₃.⟦ fstW j ⟧o δ) ts y (λ h → K ((δ , y) , h)) (λ ty h → c ((δ , y) , h) ty))

        sucCond₂ : (j : ℕᵉ) (K : I₂.⟦ Γ ▷W suc j ⟧C → Set) → Cond₂ (suc j) K → Cond₂ j (sucK₂ j K)
        sucCond₂ j K c δ ts =
          Π-isContr (λ y → contr₂ (I₂.⟦ fstW j ⟧o δ) ts y (λ h → K ((δ , y) , h)) (λ ty h → c ((δ , y) , h) ty))

        -- The T words whose objects are all lower.
        LowW : (j : ℕᵉ) → I₂.⟦ Γ ▷W j ⟧C → Set
        LowW zero    (((((γ , a) , b) , c) , g) , f) = Low a × (Low b × Low c)
        LowW (suc j) ((δ , y) , h)                  = LowW j δ × Low y

        -- The leaves correspond over related words of lower objects.
        LeafTh : (j : ℕᵉ) → (I₃.⟦ Γ ▷W j ⟧C → Set) → (I₂.⟦ Γ ▷W j ⟧C → Set) → Set
        LeafTh j K₃ K₂ = (δ₂ : I₂.⟦ Γ ▷W j ⟧C) (δ₃ : I₃.⟦ Γ ▷W j ⟧C) → LowW j δ₂ → N.⟦ Γ ▷W j ⟧Cᴺ δ₂ δ₃ → K₃ δ₃ ≃ K₂ δ₂

      -- Opaque, as TopParts.Words's sucLeafX.
      abstract
        sucLeafTh : (j : ℕᵉ) {Γ : Con} (K₃ : I₃.⟦ Γ ▷W suc j ⟧C → Set) (K₂ : I₂.⟦ Γ ▷W suc j ⟧C → Set)
                  → Cond₃ {Γ} (suc j) K₃ → Cond₂ {Γ} (suc j) K₂ → LeafTh {Γ} (suc j) K₃ K₂
                  → LeafTh {Γ} j (sucK₃ j K₃) (sucK₂ j K₂)
        sucLeafTh j K₃ K₂ c₃ c₂ eK δ₂ δ₃ lw δᴺ =
          preTh (λ y → (h : HT' y (I₃.⟦ fstW j ⟧o δ₃)) → K₃ ((δ₃ , y) , h))
                (λ y → (h : HT y (I₂.⟦ fstW j ⟧o δ₂)) → K₂ ((δ₂ , y) , h))
                (λ u → Π-isContr (λ h → c₃ ((δ₃ , (fzero , u)) , h) tt))
                (λ u → Π-isContr (λ h → c₃ ((δ₃ , (fsuc fzero , u)) , h) tt))
                (λ u → Π-isContr (λ h → c₂ ((δ₂ , (fzero , u)) , h) tt))
                (λ u → Π-isContr (λ h → c₂ ((δ₂ , (fsuc fzero , u)) , h) tt))
                (λ y ly → homTh {y} {I₂.⟦ fstW j ⟧o δ₂} {I₃.⟦ fstW j ⟧o δ₃} ly (N.⟦ fstW j ⟧oᴺ δᴺ)
                                (λ h' → K₃ ((δ₃ , ιθ y) , h')) (λ h → K₂ ((δ₂ , y) , h))
                                (λ h h' hᴺ → eK ((δ₂ , y) , h) ((δ₃ , ιθ y) , h') (lw , ly) ((δᴺ , refl) , hᴺ)))

        sucLeafTh-β : (j : ℕᵉ) {Γ : Con} (K₃ : I₃.⟦ Γ ▷W suc j ⟧C → Set) (K₂ : I₂.⟦ Γ ▷W suc j ⟧C → Set)
                      (c₃ : Cond₃ {Γ} (suc j) K₃) (c₂ : Cond₂ {Γ} (suc j) K₂) (eK : LeafTh {Γ} (suc j) K₃ K₂)
                      (δ₂ : I₂.⟦ Γ ▷W j ⟧C) (δ₃ : I₃.⟦ Γ ▷W j ⟧C) (lw : LowW {Γ} j δ₂) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ₂ δ₃)
                      (ψ : sucK₃ {Γ} j K₃ δ₃) (y : ObT) (ly : Low y)
                    → fst (sucLeafTh j K₃ K₂ c₃ c₂ eK δ₂ δ₃ lw δᴺ) ψ y
                      ≡ fst (homTh {y} {I₂.⟦ fstW j ⟧o δ₂} {I₃.⟦ fstW j ⟧o δ₃} ly (N.⟦ fstW j ⟧oᴺ δᴺ)
                                   (λ h' → K₃ ((δ₃ , ιθ y) , h')) (λ h → K₂ ((δ₂ , y) , h))
                                   (λ h h' hᴺ → eK ((δ₂ , y) , h) ((δ₃ , ιθ y) , h') (lw , ly) ((δᴺ , refl) , hᴺ)))
                            (ψ (ιθ y))
        sucLeafTh-β j K₃ K₂ c₃ c₂ eK δ₂ δ₃ lw δᴺ ψ (fsuc (fsuc a) , v) ly = refl

      ----------------------------------------------------------------
      -- The restriction.

      ResTh : (j : ℕᵉ) {Γ : Con} (K₃ : I₃.⟦ Γ ▷W j ⟧C → Set) (K₂ : I₂.⟦ Γ ▷W j ⟧C → Set)
            → Cond₃ {Γ} j K₃ → Cond₂ {Γ} j K₂ → LeafTh {Γ} j K₃ K₂
            → (γ₂ : I₂.⟦ Γ ⟧C) (γ₃ : I₃.⟦ Γ ⟧C) → N.⟦ Γ ⟧Cᴺ γ₂ γ₃ → P₃.IΠ j {Γ} K₃ γ₃ ≃ P₂.IΠ j {Γ} K₂ γ₂
      ResTh zero {Γ} K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ =
        preTh _ _ (λ u → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                           c₃ (((((γ₃ , (fzero , u)) , b) , c) , g) , f) tt)
                  (λ u → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                           c₃ (((((γ₃ , (fsuc fzero , u)) , b) , c) , g) , f) tt)
                  (λ u → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                           c₂ (((((γ₂ , (fzero , u)) , b) , c) , g) , f) tt)
                  (λ u → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                           c₂ (((((γ₂ , (fsuc fzero , u)) , b) , c) , g) , f) tt) λ a la →
          preTh _ _ (λ u → Π-isContr λ c → Π-isContr λ g → Π⊥-contr (λ f → nIT (fst (ιθ a)) (fst f)))
                    (λ u → Π-isContr λ c → Π-isContr λ g → Π⊥-contr (λ f → noSec₃ a la f))
                    (λ u → Π-isContr λ c → Π-isContr λ g → Π⊥-contr (λ f → noIn₂ (fst a) (fst f)))
                    (λ u → Π-isContr λ c → Π-isContr λ g → Π⊥-contr (λ f → noSec₂ a la f)) λ b lb →
            preTh _ _ (λ u → Π⊥-contr (λ g → nIT (fst (ιθ b)) (fst g)))
                      (λ u → Π⊥-contr (λ g → noSec₃ b lb g))
                      (λ u → Π⊥-contr (λ g → noIn₂ (fst b) (fst g)))
                      (λ u → Π⊥-contr (λ g → noSec₂ b lb g)) λ c lc →
              homTh {b} {c} {ιθ c} lb refl _ _ λ g g' gᴺ →
                homTh {a} {b} {ιθ b} la refl _ _ λ f f' fᴺ →
                  eK (((((γ₂ , a) , b) , c) , g) , f) (((((γ₃ , ιθ a) , ιθ b) , ιθ c) , g') , f')
                     (la , lb , lc) (((((γᴺ , refl) , refl) , refl) , gᴺ) , fᴺ)
      ResTh (suc j) {Γ} K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ =
        ResTh j {Γ} (sucK₃ j K₃) (sucK₂ j K₂) (sucCond₃ j K₃ c₃) (sucCond₂ j K₂ c₂) (sucLeafTh j K₃ K₂ c₃ c₂ eK) γ₂ γ₃ γᴺ

      ----------------------------------------------------------------
      -- Read at related uncurried words of lower objects.

      ResThev : (j : ℕᵉ) {Γ : Con} (K₃ : I₃.⟦ Γ ▷W j ⟧C → Set) (K₂ : I₂.⟦ Γ ▷W j ⟧C → Set)
                (c₃ : Cond₃ {Γ} j K₃) (c₂ : Cond₂ {Γ} j K₂) (eK : LeafTh {Γ} j K₃ K₂)
                (γ₂ : I₂.⟦ Γ ⟧C) (γ₃ : I₃.⟦ Γ ⟧C) (γᴺ : N.⟦ Γ ⟧Cᴺ γ₂ γ₃) (u : P₃.IΠ j {Γ} K₃ γ₃)
                (w₂ : W₂.Wd j γ₂) (w₃ : W₃.Wd j γ₃) (wᴺ : V.WdN j γᴺ w₂ w₃) (lw : LowW {Γ} j (W₂.ext j γ₂ w₂))
              → E₂.evI j K₂ γ₂ (fst (ResTh j {Γ} K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ) u) w₂
                ≡ fst (eK (W₂.ext j γ₂ w₂) (W₃.ext j γ₃ w₃) lw (V.extN j γᴺ wᴺ)) (E₃.evI j K₃ γ₃ u w₃)
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u
              ((fsuc (fsuc a) , va) , (fsuc (fsuc b) , vb) , (fsuc (fsuc c) , vc) , g , f)
              (.(fsuc (fsuc a) , va) , .(fsuc (fsuc b) , vb) , .(fsuc (fsuc c) , vc) , .(eHθ (fsuc (fsuc b) , vb) (fsuc (fsuc c) , vc) g) , .(eHθ (fsuc (fsuc a) , va) (fsuc (fsuc b) , vb) f))
              (refl , refl , refl , refl , refl) lw = refl
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u ((fzero , _) , _) w₃ wᴺ (() , _)
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u ((fsuc fzero , _) , _) w₃ wᴺ (() , _)
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u ((fsuc (fsuc a) , _) , (fzero , _) , _) w₃ wᴺ (_ , () , _)
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u ((fsuc (fsuc a) , _) , (fsuc fzero , _) , _) w₃ wᴺ (_ , () , _)
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u ((fsuc (fsuc a) , _) , (fsuc (fsuc b) , _) , (fzero , _) , _) w₃ wᴺ (_ , _ , ())
      ResThev zero K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u ((fsuc (fsuc a) , _) , (fsuc (fsuc b) , _) , (fsuc fzero , _) , _) w₃ wᴺ (_ , _ , ())
      ResThev (suc j) {Γ} K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u (w₂ , (fsuc (fsuc a) , v) , h₂) (w₃ , .(fsuc (fsuc a) , v) , h₃)
              (wᴺ , refl , hᴺ) (lw , ly) =
          happly (happly (ResThev j (sucK₃ j K₃) (sucK₂ j K₂) (sucCond₃ j K₃ c₃) (sucCond₂ j K₂ c₂)
                                  (sucLeafTh j K₃ K₂ c₃ c₂ eK) γ₂ γ₃ γᴺ u w₂ w₃ wᴺ lw) (fsuc (fsuc a) , v)) h₂
        ∙ happly (sucLeafTh-β j K₃ K₂ c₃ c₂ eK (W₂.ext j γ₂ w₂) (W₃.ext j γ₃ w₃) lw (V.extN j γᴺ wᴺ)
                              (E₃.evI j (sucK₃ j K₃) γ₃ u w₃) (fsuc (fsuc a) , v) ly) h₂
        ∙ homTh-β {fsuc (fsuc a) , v} {I₂.⟦ fstW j ⟧o (W₂.ext j γ₂ w₂)} {I₃.⟦ fstW j ⟧o (W₃.ext j γ₃ w₃)} ly
                  (N.⟦ fstW j ⟧oᴺ (V.extN j γᴺ wᴺ))
                  (λ h' → K₃ ((W₃.ext j γ₃ w₃ , (fsuc (fsuc a) , v)) , h'))
                  (λ h → K₂ ((W₂.ext j γ₂ w₂ , (fsuc (fsuc a) , v)) , h))
                  (λ h h' hᴺ' → eK ((W₂.ext j γ₂ w₂ , (fsuc (fsuc a) , v)) , h) ((W₃.ext j γ₃ w₃ , (fsuc (fsuc a) , v)) , h')
                                   (lw , ly) ((V.extN j γᴺ wᴺ , refl) , hᴺ'))
                  (E₃.evI j (sucK₃ j K₃) γ₃ u w₃ (fsuc (fsuc a) , v)) h₂ h₃ hᴺ
      ResThev (suc j) K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u (w₂ , (fzero , _) , h₂) w₃ wᴺ (lw , ())
      ResThev (suc j) K₃ K₂ c₃ c₂ eK γ₂ γ₃ γᴺ u (w₂ , (fsuc fzero , _) , h₂) w₃ wᴺ (lw , ())
