{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At the words whose letter to the second object is θ, a cell of the big
-- cone has the same type of values as a cell of the model at θ.
--
-- Let δ be an inner word of length j, of lower objects.  A word through both
-- objects is δ, then sec with a letter h into δ's root, then the top with a
-- letter l into sec.  After the reordering of Step07 the leaves are
--
--   T′:  K₃ δ = Π (h : sec_{x_θ} → root δ) Π u. B (δ, sec, h, top u, (θ,
--        pθ))
--   T :  K₂ δ = Π (ŝ : ⊤) Π (h : sec_ŝ → root δ) Π u Π (l : top u → sec_ŝ).
--        B (…)
--
-- (K₂ is the T model's stepK∫ j (stepK∫ (suc j) B top) sec on the nose).
--
--   cond₃, cond₂  both leaves are contractible at words rooted at the top
--                 or at sec (no letter from sec into either);
--   homSec        one letter out of sec, into a lower root: precomposition
--                 with eHθ (the identity there), and homSec-β;
--   BodyN         what the body must supply at these words (Step04.NTwθ at
--                 the body tower, once BasePθ holds there);
--   resT2         Step05.ResTh at these leaves.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Setup.FaceEvaluation as CQTh
import Cayley.Comparison.Cube.Tower.Step04 as CQTw
import Cayley.Comparison.Cube.Tower.Step05 as CQL

-- A constant family over a contractible type.
constE : {C X : Set} → isContr C → X ≃ ((c : C) → X)
constE (c₀ , k) = (λ x c → x) , qinv→isEquiv (λ φ → φ c₀) (λ x → refl) (λ φ → funext (λ c → ap φ (k c)))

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

      -- The θ-letter top → sec of T′ (Setup.FaceEvaluation's eHθ at top → sec).
      lθ : (u : ⊤) → HT' (fzero , u) (fsuc fzero , xθ)
      lθ u = θ , CQTh.Sp.AtD.AtL.pθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      ----------------------------------------------------------------
      -- Objects.

      lowRoot : (j : ℕᵉ) {Γ : Con} (δ : I₂.⟦ Γ ▷W j ⟧C) → LowW {Γ} j δ → Low (I₂.⟦ fstW j ⟧o δ)
      lowRoot zero    (((((γ , a) , b) , c) , g) , f) (la , _) = la
      lowRoot (suc j) ((δ , y) , h)                  (_ , ly) = ly

      lowNS : (o : ObT) → Low o → CQTw.Sp.AtD.AtL.NotSec k n hn' X' F' φ' hM t p w θ nIc nIU nIT o
      lowNS (fsuc (fsuc a) , v) lo = tt

      -- No letter out of sec into the top or sec.
      noSecIn₃ : (r : ObT') → TS (fst r) → {s : X' fzero} → HT' (fsuc fzero , s) r → ⊥
      noSecIn₃ (fzero , s')      ts h = nIT (fsuc fzero) (fst h)
      noSecIn₃ (fsuc fzero , s') ts h = GT.noTop fzero (fst h)

      noSecIn₂ : (r : ObT) → TS (fst r) → {s : ⊤} → HT (fsuc fzero , s) r → ⊥
      noSecIn₂ (fzero , s')      ts h = noIn₂ (fsuc fzero) (fst h)
      noSecIn₂ (fsuc fzero , s') ts h = GT.noTop fzero (fst h)

      -- T's letters top → sec are contractible.
      cTS : (u : ⊤) → isContr (HT (fzero , u) (fsuc fzero , tt))
      cTS u = (tt , refl) , λ { (tt , e) → ap (λ z → tt , z) (isProp→isSet (λ _ _ → refl) refl e) }

      ----------------------------------------------------------------
      -- One letter out of sec, into a lower root.

      homSec : {d : ObT} {d' : ObT'} → Low d → (pd : ιθ d ≡ d')
               (P : HT' (fsuc fzero , xθ) d' → Set) (P' : HT (fsuc fzero , tt) d → Set)
             → ((h : HT (fsuc fzero , tt) d) (h' : HT' (fsuc fzero , xθ) d')
                → N.homN {fsuc fzero , tt} {d} {fsuc fzero , xθ} {d'} refl pd h h' → P h' ≃ P' h)
             → ((h' : HT' (fsuc fzero , xθ) d') → P h') ≃ ((h : HT (fsuc fzero , tt) d) → P' h)
      homSec {d} ld refl P P' e =
          Π-base (eHθ (fsuc fzero , tt) d
                 , CQTw.Sp.AtD.AtL.isEqθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT (fsuc fzero , tt) d (lowNS d ld)) P
        ● Π-fib (λ h → e h _ refl)

      homSec-β : {d : ObT} {d' : ObT'} (ld : Low d) (pd : ιθ d ≡ d')
                 (P : HT' (fsuc fzero , xθ) d' → Set) (P' : HT (fsuc fzero , tt) d → Set)
                 (e : (h : HT (fsuc fzero , tt) d) (h' : HT' (fsuc fzero , xθ) d')
                    → N.homN {fsuc fzero , tt} {d} {fsuc fzero , xθ} {d'} refl pd h h' → P h' ≃ P' h)
                 (ψ : (h' : HT' (fsuc fzero , xθ) d') → P h') (h : HT (fsuc fzero , tt) d) (h' : HT' (fsuc fzero , xθ) d')
                 (hᴺ : N.homN {fsuc fzero , tt} {d} {fsuc fzero , xθ} {d'} refl pd h h')
               → fst (homSec ld pd P P' e) ψ h ≡ fst (e h h' hᴺ) (ψ h')
      homSec-β {d} ld refl P P' e ψ h .(eHθ (fsuc fzero , tt) d h) refl = refl

      ----------------------------------------------------------------
      -- The leaves.

      module Leaf2 (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc (suc j))) where

        W₃' : (δ₃ : I₃.⟦ Γ ▷W j ⟧C) → HT' (fsuc fzero , xθ) (I₃.⟦ fstW j ⟧o δ₃) → ⊤ → I₃.⟦ Γ ▷W suc (suc j) ⟧C
        W₃' δ₃ h' u = (((δ₃ , (fsuc fzero , xθ)) , h') , (fzero , u)) , lθ u

        W₂' : (δ₂ : I₂.⟦ Γ ▷W j ⟧C) (ŝ : ⊤) → HT (fsuc fzero , ŝ) (I₂.⟦ fstW j ⟧o δ₂) → (u : ⊤)
            → HT (fzero , u) (fsuc fzero , ŝ) → I₂.⟦ Γ ▷W suc (suc j) ⟧C
        W₂' δ₂ ŝ h u l = (((δ₂ , (fsuc fzero , ŝ)) , h) , (fzero , u)) , l

        K₃ : I₃.⟦ Γ ▷W j ⟧C → Set
        K₃ δ₃ = (h' : HT' (fsuc fzero , xθ) (I₃.⟦ fstW j ⟧o δ₃)) (u : ⊤) → I₃.⟦ B ⟧T (W₃' δ₃ h' u)

        K₂ : I₂.⟦ Γ ▷W j ⟧C → Set
        K₂ δ₂ = (ŝ : ⊤) (h : HT (fsuc fzero , ŝ) (I₂.⟦ fstW j ⟧o δ₂)) (u : ⊤) (l : HT (fzero , u) (fsuc fzero , ŝ))
              → I₂.⟦ B ⟧T (W₂' δ₂ ŝ h u l)

        cond₃ : Cond₃ {Γ} j K₃
        cond₃ δ₃ ts = Π⊥-contr (λ h' → noSecIn₃ (I₃.⟦ fstW j ⟧o δ₃) ts h')

        cond₂ : Cond₂ {Γ} j K₂
        cond₂ δ₂ ts = Π-isContr (λ ŝ → Π⊥-contr (λ h → noSecIn₂ (I₂.⟦ fstW j ⟧o δ₂) ts h))

        -- The body's NatTw data at the Top2 words (the T′ letter top →
        -- sec is lθ, related to every T letter there by refl).
        BodyN : Set
        BodyN = (δ₂ : I₂.⟦ Γ ▷W j ⟧C) (δ₃ : I₃.⟦ Γ ▷W j ⟧C) (lw : LowW {Γ} j δ₂) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ₂ δ₃)
                (h : HT (fsuc fzero , tt) (I₂.⟦ fstW j ⟧o δ₂)) (h' : HT' (fsuc fzero , xθ) (I₃.⟦ fstW j ⟧o δ₃))
                (hᴺ : N.homN {fsuc fzero , tt} {I₂.⟦ fstW j ⟧o δ₂} {fsuc fzero , xθ} {I₃.⟦ fstW j ⟧o δ₃}
                             refl (N.⟦ fstW j ⟧oᴺ δᴺ) h h')
                (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
              → Σ (I₂.⟦ B ⟧T (W₂' δ₂ tt h u l) ≃ I₃.⟦ B ⟧T (W₃' δ₃ h' u))
                  (λ e → (a₂ : I₂.⟦ B ⟧T (W₂' δ₂ tt h u l)) (a₃ : I₃.⟦ B ⟧T (W₃' δ₃ h' u))
                       → N.⟦ B ⟧Tᴺ ((((δᴺ , refl) , hᴺ) , refl) , refl) a₂ a₃ ≃ (fst e a₂ ≡ a₃))

        module _ (nb : BodyN) where

          -- Opaque, as Tower.Step05's sucLeafTh.
          abstract
            leafT2 : LeafTh {Γ} j K₃ K₂
            leafT2 δ₂ δ₃ lw δᴺ =
                homSec {I₂.⟦ fstW j ⟧o δ₂} {I₃.⟦ fstW j ⟧o δ₃} (lowRoot j δ₂ lw) (N.⟦ fstW j ⟧oᴺ δᴺ)
                       (λ h' → (u : ⊤) → I₃.⟦ B ⟧T (W₃' δ₃ h' u))
                       (λ h → (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt)) → I₂.⟦ B ⟧T (W₂' δ₂ tt h u l))
                       (λ h h' hᴺ → Π-fib (λ u → constE (cTS u) ● Π-fib (λ l → ≃-sym (fst (nb δ₂ δ₃ lw δᴺ h h' hᴺ u l)))))
              ● ((λ φ ŝ → φ) , qinv→isEquiv (λ ψ → ψ tt) (λ _ → refl) (λ _ → refl))

            leafT2-β : (δ₂ : I₂.⟦ Γ ▷W j ⟧C) (δ₃ : I₃.⟦ Γ ▷W j ⟧C) (lw : LowW {Γ} j δ₂) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ₂ δ₃)
                       (φ : K₃ δ₃) (h : HT (fsuc fzero , tt) (I₂.⟦ fstW j ⟧o δ₂)) (h' : HT' (fsuc fzero , xθ) (I₃.⟦ fstW j ⟧o δ₃))
                       (hᴺ : N.homN {fsuc fzero , tt} {I₂.⟦ fstW j ⟧o δ₂} {fsuc fzero , xθ} {I₃.⟦ fstW j ⟧o δ₃}
                                    refl (N.⟦ fstW j ⟧oᴺ δᴺ) h h')
                       (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
                     → fst (leafT2 δ₂ δ₃ lw δᴺ) φ tt h u l ≡ inv (fst (nb δ₂ δ₃ lw δᴺ h h' hᴺ u l)) (φ h' u)
            leafT2-β δ₂ δ₃ lw δᴺ φ h h' hᴺ u l =
              happly (happly (homSec-β {I₂.⟦ fstW j ⟧o δ₂} {I₃.⟦ fstW j ⟧o δ₃} (lowRoot j δ₂ lw) (N.⟦ fstW j ⟧oᴺ δᴺ)
                                 (λ h' → (u : ⊤) → I₃.⟦ B ⟧T (W₃' δ₃ h' u))
                                 (λ h → (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt)) → I₂.⟦ B ⟧T (W₂' δ₂ tt h u l))
                                 (λ h h' hᴺ → Π-fib (λ u → constE (cTS u) ● Π-fib (λ l → ≃-sym (fst (nb δ₂ δ₃ lw δᴺ h h' hᴺ u l)))))
                                 φ h h' hᴺ) u) l

          -- The restriction at the Top2 leaves.
          resT2 : (γ₂ : I₂.⟦ Γ ⟧C) (γ₃ : I₃.⟦ Γ ⟧C) → N.⟦ Γ ⟧Cᴺ γ₂ γ₃ → P₃.IΠ j {Γ} K₃ γ₃ ≃ P₂.IΠ j {Γ} K₂ γ₂
          resT2 = ResTh j {Γ} K₃ K₂ cond₃ cond₂ leafT2
