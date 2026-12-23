{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The invariant that relates the cells of the small cone to those of the big
-- cone, and its step from one level to the next.
--
-- The words of the big cone that start at the top object and whose second
-- object is not a face of top dimension form the small cone: this is (R1)
-- for the second peel of the big cone.  It is proved along a square of
-- inclusions of categories of elements, L → U' → T' and L → c → T', by the
-- argument of SecondPeel.LabelConeGlue:
--
--   L    the lower data (degrees ≤ M);
--   U'   the big lower data (X', F', φ': degrees ≤ M + 1);
--   c    the small cone's ⊤-model over Gr M n, at the labels t, p;
--   T'   the big cone's ⊤-model over Gr (M+1) n, at the labels t', p'
--        that Assembly.Labels.labE builds from t, p and the faces' labels w.
--
-- Three towers, each copied once here:
--
--   XB   the big model's (R1) r1big, U' over L (SecondPeel.CanonicalEnds:
--        its points are given, so its relation is made canonical along
--        refl);
--   XT   the big cone's (R1) r1N (suc j), T' over U' (SecondPeel.BigTower);
--   XC   the small cone's (R1) r1N j, c over L (SecondPeel.BigTower).
--
-- The inclusion j : c → T' along jF (Squares.ConeRestriction) is the
-- identity wherever both graphs have letters, except from the top, where the
-- big cone's labels t' (opaque labE) are t only after unfolding labE: there
-- eHj is topE, an opaque ≃-refl, and μj is topμ, an opaque refl.  The
-- triangles A (L → U' → T') and B (L → c → T') share their 1→3 side (fsuc ∘
-- fsuc), as in Squares.Letters; their composites (SqPi.ctxC) and context
-- triangles are referenced with their parameters.
--
-- The rest follows SecondPeel.LabelConeGlue: the relations (R-LU, canonical
-- at both ends along refl, R-UT and R-Lc, relocated, and their composite),
-- their level steps, the opaque invariant Inv₂, and its step InvStep₂.  The
-- U'-point λU is given at every level; the L-point is its image under XB's
-- forward map (Lpt), on the nose at every level.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.SecondPeel.BigConeGlue where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; s<s ; z<s ; fzero ; fsuc ; Fin ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob ; <-irrefl ; deg-bound)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
open import Cayley.Correctness.Translation.Tower using (module Lvl ; tower)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.Labels as Labels
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
import Cayley.Comparison.Naturality.RestParts.Main as R1I
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (C13 ; D23 ; module SqTw)
open import Cayley.Comparison.Naturality.Squares.Composites using (module SqPi ; singl-contr')
open import Cayley.Comparison.Naturality.Squares.ConeRestriction using (jF)
import Cayley.Comparison.Naturality.Squares.Division as Dv
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Comparison.Naturality.RestParts.FaceInstance using (emptyE)
open import Cayley.Comparison.Naturality.Squares.RestLevel using (module TowerJ ; notImTop)
open import Cayley.Comparison.Naturality.SecondPeel.BigTower using (module TowerX)
open import Cayley.Comparison.Naturality.SecondPeel.CanonicalEnds using (module TowerXP)

ap₂ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
ap₂ f refl refl = refl

-- No letter of Gr (M+1) n into the second object from below the top.
lt-le' : {k d m : ℕ} → k < d → d < suc m → k < m
lt-le' z<s     (s<s z<s)     = z<s
lt-le' z<s     (s<s (s<s r)) = z<s
lt-le' (s<s r) (s<s (s<s q)) = s<s (lt-le' r (s<s q))

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module A  = ConePeeling.AtData k n hn' X' F' φ' hM
    module GN = ConeGraphs M n
    module GB = ConeGraphs (suc M) n

    noTopB : (a : Ob (suc M)) → GB.Gr (fsuc a) (fsuc fzero) → ⊥
    noTopB a h = <-irrefl (lt-le' (snd (snd h)) (deg-bound (suc M) a))

    module AtL (t : A.Sm.Ftop) (p : A.Sm.φtop t) (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (A.Qθ θ t))
               (nIc : (a : Ob (suc M)) → GN.Gr a fzero → ⊥) (nIT : (a : Ob (suc (suc M))) → GB.Gr a fzero → ⊥) where

      -- The big cone's labels.
      t' : A.Bg.Ftop
      t' = fst (fst A.labE (t , p , w))

      p' : A.Bg.φtop t'
      p' = snd (fst A.labE (t , p , w))

      -- The towers (the only copies here).
      module XB = TowerXP {M} (LevelZeroSplit.B.Δ≤ M) (LevelZeroSplit.B.Δ≤-comp M) (LevelZeroSplit.B.Δ≤-isSet M)
                              (Models.Qof M X') F' φ' (R1I.noInB k)
      module XT = TowerX {suc M} GB.Gr GB.Gr-comp GB.Gr-isSet A.Bg.Q⊤ (A.Bg.FT t') (A.Bg.φT t' p') nIT
      module XC = TowerX {M} GN.Gr GN.Gr-comp GN.Gr-isSet A.Sm.Q⊤ (A.Sm.FT t) (A.Sm.φT t p) nIc

      ------------------------------------------------------------------
      -- j' : c → T'.

      eWj : (a : Fin (suc (suc M))) → A.Sm.Q⊤ a tt ≃ A.Bg.Q⊤ (jF a) tt
      eWj fzero    = ≃-refl
      eWj (fsuc a) = ≃-refl

      ιj : XC.T.Mb.∫Ob → XT.T.Mb.∫Ob
      ιj o = jF (fst o) , fst (eWj (fst o)) (snd o)

      -- From the top: t' is t after unfolding labE.
      opaque
        unfolding Labels.labE

        topE : (b : Ob M) (w₁ : A.Sm.Q⊤ fzero tt) (w₂ : A.Sm.Q⊤ (fsuc b) tt)
             → XC.T.Mb.∫H (fzero , w₁) (fsuc b , w₂) ≃ XT.T.Mb.∫H (ιj (fzero , w₁)) (ιj (fsuc b , w₂))
        topE b w₁ w₂ = ≃-refl

      eHj : (x y : XC.T.Mb.∫Ob) → XC.T.Mb.∫H x y ≃ XT.T.Mb.∫H (ιj x) (ιj y)
      eHj (fzero , w)  (fzero , w')  = emptyE (λ z → nIc fzero (fst z)) (λ z → nIT fzero (fst z))
      eHj (fzero , w)  (fsuc b , w') = topE b w w'
      eHj (fsuc a , w) (fzero , w')  = emptyE (λ z → nIc (fsuc a) (fst z)) (λ z → nIT (fsuc (fsuc a)) (fst z))
      eHj (fsuc a , w) (fsuc b , w') = ≃-refl

      opaque
        unfolding Labels.labE topE

        topμ : (b c : Ob M) (w₁ : A.Sm.Q⊤ fzero tt) (w₂ : A.Sm.Q⊤ (fsuc b) tt) (w₃ : A.Sm.Q⊤ (fsuc c) tt)
               (g : XC.T.Mb.∫H (fsuc b , w₂) (fsuc c , w₃)) (f : XC.T.Mb.∫H (fzero , w₁) (fsuc b , w₂))
             → fst (eHj (fzero , w₁) (fsuc c , w₃)) (XC.T.Mb.∫m (fzero , w₁) (fsuc b , w₂) (fsuc c , w₃) g f)
               ≡ XT.T.Mb.∫m (ιj (fzero , w₁)) (ιj (fsuc b , w₂)) (ιj (fsuc c , w₃))
                            (fst (eHj (fsuc b , w₂) (fsuc c , w₃)) g) (fst (eHj (fzero , w₁) (fsuc b , w₂)) f)
        topμ b c w₁ w₂ w₃ g f = refl

      μj : (x y z : XC.T.Mb.∫Ob) (g : XC.T.Mb.∫H y z) (f : XC.T.Mb.∫H x y)
         → fst (eHj x z) (XC.T.Mb.∫m x y z g f) ≡ XT.T.Mb.∫m (ιj x) (ιj y) (ιj z) (fst (eHj y z) g) (fst (eHj x y) f)
      μj x               (fzero , w₂)  (fzero , w₃)  g f = ⊥-elim (nIc fzero (fst g))
      μj x               (fsuc b , w₂) (fzero , w₃)  g f = ⊥-elim (nIc (fsuc b) (fst g))
      μj (fzero , w₁)    (fzero , w₂)  (fsuc c , w₃) g f = ⊥-elim (nIc fzero (fst f))
      μj (fsuc a , w₁)   (fzero , w₂)  (fsuc c , w₃) g f = ⊥-elim (nIc (fsuc a) (fst f))
      μj (fzero , w₁)    (fsuc b , w₂) (fsuc c , w₃) g f = topμ b c w₁ w₂ w₃ g f
      μj (fsuc a , w₁)   (fsuc b , w₂) (fsuc c , w₃) g f = refl

      -- Only the top maps into sec.
      noSecT : (x d : XT.T.Mb.∫Ob) → fst d ≡ fsuc fzero → XT.T.Mb.∫H x d → fst x ≡ fzero
      noSecT (fzero , w)  d e h = refl
      noSecT (fsuc a , w) d e h = ⊥-elim (noTopB a (tr (GB.Gr (fsuc a)) e (fst h)))

      -- The second peel's NatI instance.
      module J  = TowerJ {suc M} GB.Gr GB.Gr-comp A.Bg.Q⊤ (A.Bg.FT t') (A.Bg.φT t' p')
                         GN.Gr GN.Gr-comp A.Sm.Q⊤ (A.Sm.FT t) (A.Sm.φT t p) XT.T.hPbT XC.T.hPbT
      module JE = J.Emb eWj eHj μj XT.T.noIn∫ noSecT

      ------------------------------------------------------------------
      -- The shared 1→3 letter relation, L → T' over fsuc ∘ fsuc.

      ι₁₃ : XB.T.Ms.∫Ob → XT.T.Mb.∫Ob
      ι₁₃ a = XT.T.R.ι (XB.T.R.ι a)

      S₁₃ : (a b : XB.T.Ms.∫Ob) → XB.T.Ms.∫H a b → XT.T.Mb.∫H (ι₁₃ a) (ι₁₃ b) → Set
      S₁₃ a b u u' = u ≡ u'

      Sm₁₃ : (a b c : XB.T.Ms.∫Ob) {g' : XB.T.Ms.∫H b c} {g : XT.T.Mb.∫H (ι₁₃ b) (ι₁₃ c)}
             {f' : XB.T.Ms.∫H a b} {f : XT.T.Mb.∫H (ι₁₃ a) (ι₁₃ b)}
           → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (XB.T.Ms.∫m a b c g' f') (XT.T.Mb.∫m (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) g f)
      Sm₁₃ a b c refl refl = refl

      ------------------------------------------------------------------
      -- Triangle A': L → U' → T'.

      TlA : (a b : XB.T.Ms.∫Ob) → Tri (XB.T.R.S a b) (XT.T.R.S (XB.T.R.ι a) (XB.T.R.ι b)) (S₁₃ a b)
      TlA a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TlmA : (a b c : XB.T.Ms.∫Ob) {g₁ : XB.T.Ms.∫H b c} {g₂ : XB.T.Mb.∫H (XB.T.R.ι b) (XB.T.R.ι c)}
             {g₃ : XT.T.Mb.∫H (ι₁₃ b) (ι₁₃ c)}
             {f₁ : XB.T.Ms.∫H a b} {f₂ : XB.T.Mb.∫H (XB.T.R.ι a) (XB.T.R.ι b)} {f₃ : XT.T.Mb.∫H (ι₁₃ a) (ι₁₃ b)}
             {g₁₂ : XB.T.R.S b c g₁ g₂} {g₂₃ : XT.T.R.S (XB.T.R.ι b) (XB.T.R.ι c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
             {f₁₂ : XB.T.R.S a b f₁ f₂} {f₂₃ : XT.T.R.S (XB.T.R.ι a) (XB.T.R.ι b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
           → TlA b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → TlA a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
           → TlA a c (XB.T.Ms.∫m a b c g₁ f₁) (XB.T.Mb.∫m (XB.T.R.ι a) (XB.T.R.ι b) (XB.T.R.ι c) g₂ f₂)
                 (XT.T.Mb.∫m (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) g₃ f₃)
                 (XB.T.R.Sm a b c g₁₂ f₁₂) (XT.T.R.Sm (XB.T.R.ι a) (XB.T.R.ι b) (XB.T.R.ι c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)
      TlmA a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TlCA : (a b : XB.T.Ms.∫Ob) → C13 (TlA a b)
      TlCA a b u₁ u₂ u₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TlDA : (a b : XB.T.Ms.∫Ob) → D23 (TlA a b)
      TlDA a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      F1SA : (a b : XB.T.Ms.∫Ob) (u₁ : XB.T.Ms.∫H a b) → isContr (Σ (XB.T.Mb.∫H (XB.T.R.ι a) (XB.T.R.ι b)) (XB.T.R.S a b u₁))
      F1SA a b u₁ = singl-contr u₁

      ------------------------------------------------------------------
      -- Triangle B': L → c → T', with the same 1→3 side.

      TlB : (a b : XC.T.Ms.∫Ob) → Tri (XC.T.R.S a b) (JE.R.S (XC.T.R.ι a) (XC.T.R.ι b)) (S₁₃ a b)
      TlB a b u₁ u₂ u₃ p₁₂ p₂₃ p₁₃ = p₁₂ ∙ p₂₃ ≡ p₁₃

      TlmB : (a b c : XC.T.Ms.∫Ob) {g₁ : XC.T.Ms.∫H b c} {g₂ : XC.T.Mb.∫H (XC.T.R.ι b) (XC.T.R.ι c)}
             {g₃ : XT.T.Mb.∫H (ι₁₃ b) (ι₁₃ c)}
             {f₁ : XC.T.Ms.∫H a b} {f₂ : XC.T.Mb.∫H (XC.T.R.ι a) (XC.T.R.ι b)} {f₃ : XT.T.Mb.∫H (ι₁₃ a) (ι₁₃ b)}
             {g₁₂ : XC.T.R.S b c g₁ g₂} {g₂₃ : JE.R.S (XC.T.R.ι b) (XC.T.R.ι c) g₂ g₃} {g₁₃ : S₁₃ b c g₁ g₃}
             {f₁₂ : XC.T.R.S a b f₁ f₂} {f₂₃ : JE.R.S (XC.T.R.ι a) (XC.T.R.ι b) f₂ f₃} {f₁₃ : S₁₃ a b f₁ f₃}
           → TlB b c g₁ g₂ g₃ g₁₂ g₂₃ g₁₃ → TlB a b f₁ f₂ f₃ f₁₂ f₂₃ f₁₃
           → TlB a c (XC.T.Ms.∫m a b c g₁ f₁) (XC.T.Mb.∫m (XC.T.R.ι a) (XC.T.R.ι b) (XC.T.R.ι c) g₂ f₂)
                 (XT.T.Mb.∫m (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) g₃ f₃)
                 (XC.T.R.Sm a b c g₁₂ f₁₂) (JE.R.Sm (XC.T.R.ι a) (XC.T.R.ι b) (XC.T.R.ι c) g₂₃ f₂₃) (Sm₁₃ a b c g₁₃ f₁₃)
      TlmB a b c {g₁₂ = refl} {refl} {g₁₃} {refl} {refl} {f₁₃} refl refl = refl

      TlCB : (a b : XC.T.Ms.∫Ob) → C13 (TlB a b)
      TlCB a b u₁ u₂ u₃ p₁₂ p₂₃ = (p₁₂ ∙ p₂₃ , refl) , λ { (r , refl) → refl }

      TlDB : (a b : XC.T.Ms.∫Ob) → D23 (TlB a b)
      TlDB a b u₁ u₂ u₃ refl p₁₃ = (p₁₃ , refl) , λ { (r , refl) → refl }

      F1SB : (a b : XC.T.Ms.∫Ob) (u₁ : XC.T.Ms.∫H a b) → isContr (Σ (XC.T.Mb.∫H (XC.T.R.ι a) (XC.T.R.ι b)) (XC.T.R.S a b u₁))
      F1SB a b u₁ = singl-contr u₁

      ------------------------------------------------------------------
      -- Composites in A' and context triangles of B' (references).

      N₁₃C : (i : ℕᵉ) → XB.T.Ms.I∫.⟦ Γₖ i ⟧C → XT.T.Mb.I∫.⟦ Γₖ i ⟧C → Set
      N₁₃C i = NatI.⟦_⟧Cᴺ ι₁₃ XB.T.Ms.∫H XT.T.Mb.∫H XB.T.Ms.∫m XT.T.Mb.∫m S₁₃ Sm₁₃ (Γₖ i)

      ctxCA : (i : ℕᵉ) {γ₁ : XB.T.Ms.I∫.⟦ Γₖ i ⟧C} {γ₂ : XB.T.Mb.I∫.⟦ Γₖ i ⟧C} {γ₃ : XT.T.Mb.I∫.⟦ Γₖ i ⟧C}
              (γ₁₂ : XB.T.R.N.⟦ Γₖ i ⟧Cᴺ γ₁ γ₂) (γ₂₃ : XT.T.R.N.⟦ Γₖ i ⟧Cᴺ γ₂ γ₃)
            → isContr (Σ (N₁₃C i γ₁ γ₃)
                         (SqPi.⟦_⟧Cᵀ XB.T.R.ι XT.T.R.ι XB.T.Ms.∫H XB.T.Mb.∫H XT.T.Mb.∫H XB.T.Ms.∫m XB.T.Mb.∫m XT.T.Mb.∫m
                                    XB.T.R.S XB.T.R.Sm XT.T.R.S XT.T.R.Sm S₁₃ Sm₁₃ TlA TlmA TlCA TlDA F1SA
                                    (Γₖ i) γ₁ γ₂ γ₃ γ₁₂ γ₂₃))
      ctxCA i γ₁₂ γ₂₃ =
        SqPi.ctxC XB.T.R.ι XT.T.R.ι XB.T.Ms.∫H XB.T.Mb.∫H XT.T.Mb.∫H XB.T.Ms.∫m XB.T.Mb.∫m XT.T.Mb.∫m
                  XB.T.R.S XB.T.R.Sm XT.T.R.S XT.T.R.Sm S₁₃ Sm₁₃ TlA TlmA TlCA TlDA F1SA i γ₁₂ γ₂₃

      TriB : (i : ℕᵉ) (γ₁ : XC.T.Ms.I∫.⟦ Γₖ i ⟧C) (γ₂ : XC.T.Mb.I∫.⟦ Γₖ i ⟧C) (γ₃ : XT.T.Mb.I∫.⟦ Γₖ i ⟧C)
           → XC.T.R.N.⟦ Γₖ i ⟧Cᴺ γ₁ γ₂ → JE.R.N.⟦ Γₖ i ⟧Cᴺ γ₂ γ₃ → N₁₃C i γ₁ γ₃ → Set
      TriB i =
        SqPi.⟦_⟧Cᵀ XC.T.R.ι JE.R.ι XC.T.Ms.∫H XC.T.Mb.∫H XT.T.Mb.∫H XC.T.Ms.∫m XC.T.Mb.∫m XT.T.Mb.∫m
                   XC.T.R.S XC.T.R.Sm JE.R.S JE.R.Sm S₁₃ Sm₁₃ TlB TlmB TlCB TlDB F1SB (Γₖ i)

      module FI = Dv.FsucIm (λ a → A.Sm.Q⊤ a tt)

      ------------------------------------------------------------------
      -- The points: the U'-point λU is given; the L-point is its image
      -- under XB's forward map.

      Lpt : (i : ℕᵉ) (gU : XB.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU) → XB.T.Ts.Pc i gL
      Lpt i gU gL λU = XB.ptS i gU gL λU

      Tpt : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (λU : XB.T.Tb.Pc i gU)
            (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU) → XT.T.Tb.Pc i g
      Tpt i g gU λU π = XT.ptB i g gU (λU , π)

      Cpt : (i : ℕᵉ) (gC : XC.T.Bb.G i) (gU : XB.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
            (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) (Lpt i gU gL λU)) → XC.T.Tb.Pc i gC
      Cpt i gC gU gL λU σ = XC.ptB i gC gL (Lpt i gU gL λU , σ)

      ------------------------------------------------------------------
      -- The relations.

      R-LU : (i : ℕᵉ) (gU : XB.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
           → XB.T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (XB.TR.can i gL (Lpt i gU gL λU))) (fst (XB.canB i gU λU))
      R-LU i gU gL λU = XB.relNBπ i gU gL λU

      R-UT : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (λU : XB.T.Tb.Pc i gU)
             (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU)
           → XT.T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (XT.TR.can i gU λU)) (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))
      R-UT i g gU λU π = XT.TR.relNT i g gU (λU , π)

      R-Lc : (i : ℕᵉ) (gC : XC.T.Bb.G i) (gU : XB.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
             (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) (Lpt i gU gL λU))
           → XC.T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (XC.TR.can i gL (Lpt i gU gL λU))) (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
      R-Lc i gC gU gL λU σ = XC.TR.relNT i gC gL (Lpt i gU gL λU , σ)

      ------------------------------------------------------------------
      -- The level steps.

      stepLc : (i : ℕᵉ) (gC : XC.T.Bb.G (suc i)) (gU : XB.T.Bb.G (suc i)) (gL : XB.T.Bs.G (suc i)) (λU : XB.T.Tb.Pc (suc i) gU)
               (σ'' : XC.CP.Tops (suc i) gC gL (XC.T.r1 (suc i) gC gL) (Lpt (suc i) gU gL λU))
             → fst (R-Lc (suc i) gC gU gL λU σ'') ≡ R-Lc i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')
      stepLc i gC gU gL λU σ'' = XC.TR.relNT-step i gC gL (Lpt (suc i) gU gL λU , σ'')

      stepLU : (i : ℕᵉ) (gU : XB.T.Bb.G (suc i)) (gL : XB.T.Bs.G (suc i)) (λU : XB.T.Tb.Pc (suc i) gU)
             → fst (R-LU (suc i) gU gL λU) ≡ R-LU i (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU)
      stepLU i gU gL λU = XB.relNBπ-step i gU gL λU

      stepUT : (i : ℕᵉ) (g : XT.T.Bb.G (suc i)) (gU : XB.T.Bb.G (suc i)) (λU : XB.T.Tb.Pc (suc i) gU)
               (π'' : XT.CP.Tops (suc i) g gU (XT.T.r1 (suc i) g gU) λU)
             → fst (R-UT (suc i) g gU λU π'') ≡ R-UT i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')
      stepUT i g gU λU π'' = XT.TR.relNT-step i g gU (λU , π'')

      -- The composite L → T', opaque.
      opaque
        R-LT : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
               (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU)
             → N₁₃C i (fst (XB.TR.can i gL (Lpt i gU gL λU))) (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))
        R-LT i g gU gL λU π = fst (fst (ctxCA i (R-LU i gU gL λU) (R-UT i g gU λU π)))

        stepLT : (i : ℕᵉ) (g : XT.T.Bb.G (suc i)) (gU : XB.T.Bb.G (suc i)) (gL : XB.T.Bs.G (suc i)) (λU : XB.T.Tb.Pc (suc i) gU)
                 (π'' : XT.CP.Tops (suc i) g gU (XT.T.r1 (suc i) g gU) λU)
               → fst (R-LT (suc i) g gU gL λU π'') ≡ R-LT i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst π'')
        stepLT i g gU gL λU π'' =
          ap₂ (λ a b → fst (fst (ctxCA i a b))) (stepLU i gU gL λU) (stepUT i g gU λU π'')

      ------------------------------------------------------------------
      -- The invariant (opaque).

      opaque
        Inv₂ : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
               (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU)
               (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) (Lpt i gU gL λU)) → Set
        Inv₂ i g gU gC gL λU π σ =
          Σ (JE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
                               (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))) (λ r →
            TriB i (fst (XC.TR.can i gL (Lpt i gU gL λU))) (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
                   (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))
                   (R-Lc i gC gU gL λU σ) r (R-LT i g gU gL λU π))

      opaque
        unfolding Inv₂

        Inv₂-rel : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
                   (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU)
                   (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) (Lpt i gU gL λU))
                 → Inv₂ i g gU gC gL λU π σ
                 → JE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
                                     (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))
        Inv₂-rel i g gU gC gL λU π σ I = fst I

        Inv₂-tri : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
                   (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU)
                   (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) (Lpt i gU gL λU))
                   (I : Inv₂ i g gU gC gL λU π σ)
                 → TriB i (fst (XC.TR.can i gL (Lpt i gU gL λU))) (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
                          (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))
                          (R-Lc i gC gU gL λU σ) (Inv₂-rel i g gU gC gL λU π σ I) (R-LT i g gU gL λU π)
        Inv₂-tri i g gU gC gL λU π σ I = snd I

        mkInv₂ : (i : ℕᵉ) (g : XT.T.Bb.G i) (gU : XB.T.Bb.G i) (gC : XC.T.Bb.G i) (gL : XB.T.Bs.G i) (λU : XB.T.Tb.Pc i gU)
                 (π : XT.CP.Tops i g gU (XT.T.r1 i g gU) λU)
                 (σ : XC.CP.Tops i gC gL (XC.T.r1 i gC gL) (Lpt i gU gL λU))
                 (r : JE.R.N.⟦ Γₖ i ⟧Cᴺ (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
                                        (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π)))))
               → TriB i (fst (XC.TR.can i gL (Lpt i gU gL λU))) (fst (fst (XC.T.invN i gC gL (Cpt i gC gU gL λU σ))))
                        (fst (fst (XT.T.invN i g gU (Tpt i g gU λU π))))
                        (R-Lc i gC gU gL λU σ) r (R-LT i g gU gL λU π)
               → Inv₂ i g gU gC gL λU π σ
        mkInv₂ i g gU gC gL λU π σ r tr' = r , tr'

        Inv₂-zero : (g : XT.T.Bb.G zero) (gU : XB.T.Bb.G zero) (gC : XC.T.Bb.G zero) (gL : XB.T.Bs.G zero) (λU : XB.T.Tb.Pc zero gU)
                    (π : XT.CP.Tops zero g gU (XT.T.r1 zero g gU) λU)
                    (σ : XC.CP.Tops zero gC gL (XC.T.r1 zero gC gL) (Lpt zero gU gL λU))
                  → Inv₂ zero g gU gC gL λU π σ
        Inv₂-zero g gU gC gL λU π σ = tt , tt

      ------------------------------------------------------------------
      -- The step (SecondPeel.LabelConeGlue.InvStep₂'s text; no aliases in typed
      -- positions, the c-point's top parts σ'' a parameter with hx).

      InvStep₂ : (i : ℕᵉ) (g : XT.T.Bb.G (suc i)) (gU : XB.T.Bb.G (suc i)) (gC : XC.T.Bb.G (suc i)) (gL : XB.T.Bs.G (suc i))
                 (λU : XB.T.Tb.Pc (suc i) gU) (π'' : XT.CP.Tops (suc i) g gU (XT.T.r1 (suc i) g gU) λU)
                 (σ'' : XC.CP.Tops (suc i) gC gL (XC.T.r1 (suc i) gC gL) (Lpt (suc i) gU gL λU))
                 (I : Inv₂ i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL) (fst λU) (fst π'') (fst σ''))
                 (hx : snd σ'' ≡ fst (JE.R1lev₂ i g gC (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))
                                          (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ''))
                                          ( fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                                                  (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))
                                          , fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                                  (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))
                                          , Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                                     (fst λU) (fst π'') (fst σ'') I))
                                (snd (fst (J.S2.sec2 i g (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))) (snd π''))))
               → Inv₂ (suc i) g gU gC gL λU π'' σ''
      InvStep₂ i g gU gC gL λU π'' σ'' I hx =
          mkInv₂ (suc i) g gU gC gL λU π'' σ''
                 (Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL) (fst λU) (fst π'') (fst σ'') I , fst dv)
                 (γT , snd dv)
        where
          γT : TriB i (fst (XC.TR.can i (XB.T.Bs.pr i gL) (Lpt i (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU))))
                      (fst (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                  (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))))
                      (fst (fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                                  (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))))
                      (fst (R-Lc (suc i) gC gU gL λU σ''))
                      (Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL) (fst λU) (fst π'') (fst σ'') I)
                      (fst (R-LT (suc i) g gU gL λU π''))
          γT = trTri (TriB i) (sym (stepLc i gC gU gL λU σ'')) (sym (stepLT i g gU gL λU π''))
                     (Inv₂-tri i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL) (fst λU) (fst π'') (fst σ'') I)

          h : fst (fst (J.Ts.spl i gC (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))
                       (snd (Cpt (suc i) gC gU gL λU σ'')))
              ≡ fst (JE.R1lev₂ i g gC (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))
                               (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ''))
                               ( fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                                       (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))
                               , fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                       (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))
                               , Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                          (fst λU) (fst π'') (fst σ'') I))
                    (snd (fst (J.S2.sec2 i g (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))
                              (fst (fst (J.Tb.spl i g (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))
                                        (snd (Tpt (suc i) g gU λU π''))))))
          h = XC.topInv i gC gL (Lpt (suc i) gU gL λU) (fst σ'') (snd σ'')
            ∙ hx
            ∙ ap (λ z → fst (JE.R1lev₂ i g gC (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))
                                       (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ''))
                                       ( fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                                               (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))
                                       , fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                               (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))
                                       , Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                                  (fst λU) (fst π'') (fst σ'') I))
                            (snd (fst (J.S2.sec2 i g (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))) z)))
                 (sym (XT.topInv i g gU λU (fst π'') (snd π'')))

          dv = Dv.Div.AtCell.divCell XC.T.R.ι JE.R.ι XC.T.Ms.∫H XC.T.Mb.∫H XT.T.Mb.∫H XC.T.Ms.∫m XC.T.Mb.∫m XT.T.Mb.∫m
                 XC.T.R.S XC.T.R.Sm JE.R.S JE.R.Sm S₁₃ Sm₁₃ TlB TlmB TlCB (λ a b u₂ → singl-contr' u₂)
                 FI.embF (FI.cloF XC.T.Mb.∫H XC.T.noIn∫) FI.decF
                 {Γₖ i} {fst (XC.TR.can i (XB.T.Bs.pr i gL) (Lpt i (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU)))}
                 {fst (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                             (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ''))))}
                 {fst (fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                             (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))))}
                 {fst (R-Lc (suc i) gC gU gL λU σ'')}
                 {Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL) (fst λU) (fst π'') (fst σ'') I}
                 {fst (R-LT (suc i) g gU gL λU π'')}
                 γT (Lvl.m (tower i)) (Lvl.B (tower i))
                 (λ δᵀ → snd (SqTw.twCD XC.T.R.ι JE.R.ι XC.T.Ms.∫H XC.T.Mb.∫H XT.T.Mb.∫H XC.T.Ms.∫m XC.T.Mb.∫m XT.T.Mb.∫m
                                       XC.T.R.S XC.T.R.Sm JE.R.S JE.R.Sm S₁₃ Sm₁₃ TlB TlmB TlCB TlDB (NC.bodyTw i) δᵀ))
                 (snd (fst (XC.TR.can (suc i) gL (Lpt (suc i) gU gL λU))))
                 (snd (fst (fst (XC.T.invN (suc i) gC gL (Cpt (suc i) gC gU gL λU σ'')))))
                 (snd (fst (fst (XT.T.invN (suc i) g gU (Tpt (suc i) g gU λU π'')))))
                 (snd (R-Lc (suc i) gC gU gL λU σ'')) (snd (R-LT (suc i) g gU gL λU π''))
                 (λ w₂ w₃ w₂₃ nq →
                    JE.nrelTopK i g gC (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π''))
                                (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ''))
                                (fst (fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                                            (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))))
                                (snd (fst (XT.T.invN i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU)
                                            (Tpt i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (fst λU) (fst π'')))))
                                (fst (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                            (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))))
                                (snd (fst (XC.T.invN i (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL)
                                            (Cpt i (XC.T.Bb.pr i gC) (XB.T.Bb.pr i gU) (XB.T.Bs.pr i gL) (fst λU) (fst σ'')))))
                                (Inv₂-rel i (XT.T.Bb.pr i g) (XB.T.Bb.pr i gU) (XC.T.Bb.pr i gC) (XB.T.Bs.pr i gL) (fst λU) (fst π'') (fst σ'') I)
                                (snd (Tpt (suc i) g gU λU π'')) (snd (Cpt (suc i) gC gU gL λU σ'')) h
                                w₂ w₃ w₂₃ (notImTop _ nq))
