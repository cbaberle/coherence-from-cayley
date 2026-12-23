{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The cone over a top simplex x includes into the big model, by sending its
-- top object to x.
--
--   ι_x : ∫F⊤x → ∫F,   (fzero , tt) ↦ (fzero , x),  the identity over fsuc,
--
-- of the ⊤-model's category of elements at a top simplex x into the big
-- model's, as data of Naturality.Relation.NatI:
--
--   eHx, μx    ι_x on letters: the identity, by cases on the objects
--              (Gr and Δ≤ (M+1) agree at constructor patterns; the
--              letters into fzero are empty on both sides); composition
--              is preserved on the nose except out of the top object,
--              where φ⊤'s funext is undone by happly-funext (hfh);
--   Nx, NTx    the naturality relation (NatI) along ι_x, and its form at
--              identity towers (NatTw).
--
-- The ternary relation for the triangle ι_x ∘ ι⊤ = ι is in
-- TopParts.Triangle: it costs 24 s and 6 GB to check, so we keep it out of
-- the modules that apply this one.
--
-- The ⊤ tower is RestParts.Tower.Tower at Assembly.Cones's top model (as r1N
-- spells it) with its proof of "nothing maps into fzero" a parameter (nI):
-- r1N binds it in a where block, and unification supplies it at the use.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Naturality.TopParts.Inclusion (j : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Assembly.Cones as Cones
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Naturality.RestParts.Tower using (module Tower)
open import Cayley.Comparison.Naturality.RestParts.Main j using (noInB)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.IdentityTowers using (module NatTw)

module PH = PHyp j
open PH using (M)
module Sp = LevelZeroSplit M
module Mo = Models M
module CN = Cones j
module Gn = ConeGraphs M (suc M)

------------------------------------------------------------------------
-- Generic lemmas.

emptyE : {A B : Set} → (A → ⊥) → (B → ⊥) → A ≃ B
emptyE na nb = (λ a → ⊥-elim (na a)) , qinv→isEquiv (λ b → ⊥-elim (nb b)) (λ a → ⊥-elim (na a)) (λ b → ⊥-elim (nb b))

-- happly undoes a double funext.
hfh : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} {f g : (a : A) (b : B a) → C a b}
      (P : (a : A) (b : B a) → f a b ≡ g a b) (a : A) (b : B a)
    → happly (happly (funext (λ a → funext (λ b → P a b))) a) b ≡ P a b
hfh P a b = ap (λ h → happly (h a) b) (happly-funext (λ a → funext (λ b → P a b))) ∙ happly (happly-funext (P a)) b

------------------------------------------------------------------------
-- At big data X, F, φ.

module AtX (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
           (nI : X fzero → (a : Ob (suc M)) → Gn.Gr a fzero → ⊥) where

  -- The big tower, as r1big spells it.
  module Tb = Tower {M} Sp.B.Δ≤ Sp.B.Δ≤-comp Sp.B.Δ≤-isSet (Mo.Qof X) F φ noInB

  -- The cone's lower data, as R1⊤-at spells them.
  module A = CN.AtL (suc M) (Mo.<-suc M) (Sp.rXs X) (Sp.rFs X F) (Sp.rφs X F φ)

  module AtTop (x : X fzero) where

    -- The ⊤ tower at x, as r1N spells it.
    module T⊤ = Tower {M} Gn.Gr Gn.Gr-comp Gn.Gr-isSet A.Q⊤ (A.FT (Sp.rFt X F x)) (A.φT (Sp.rFt X F x) (Sp.rφt X F φ x)) (nI x)

    Ob⊤ ObX : Set
    Ob⊤ = T⊤.Mb.∫Ob
    ObX = Tb.Mb.∫Ob

    ιx : Ob⊤ → ObX
    ιx (fzero , u)  = fzero , x
    ιx (fsuc a , v) = fsuc a , v

    eHx : (a b : Ob⊤) → T⊤.Mb.∫H a b ≃ Tb.Mb.∫H (ιx a) (ιx b)
    eHx (fzero , u)  (fzero , w)  = emptyE (λ h → nI x fzero (fst h)) (λ h → noInB fzero (fst h))
    eHx (fzero , u)  (fsuc b , w) = ≃-refl
    eHx (fsuc a , v) (fzero , w)  = emptyE (λ h → nI x (fsuc a) (fst h)) (λ h → noInB (fsuc a) (fst h))
    eHx (fsuc a , v) (fsuc b , w) = ≃-refl

    μx : (a b c : Ob⊤) (g : T⊤.Mb.∫H b c) (f : T⊤.Mb.∫H a b)
       → fst (eHx a c) (T⊤.Mb.∫m a b c g f) ≡ Tb.Mb.∫m (ιx a) (ιx b) (ιx c) (fst (eHx b c) g) (fst (eHx a b) f)
    μx a           b            (fzero , w)  g f = ⊥-elim (nI x (fst b) (fst g))
    μx a           (fzero , v)  (fsuc c , w) g f = ⊥-elim (nI x (fst a) (fst f))
    μx (fzero , u) (fsuc b , v) (fsuc c , w) (g , ǧ) (f , f̌) =
      ap (λ q → Gn.Gr-comp fzero (fsuc b) (fsuc c) g f , q ∙ (ap (F (fsuc b) (fsuc c) g tt) f̌ ∙ ǧ))
         (hfh {B = λ _ → ⊤} (λ _ _ → Sp.rφt X F φ x b c g f) tt tt)
    μx (fsuc a , u) (fsuc b , v) (fsuc c , w) g f = refl

    Sx : (a b : Ob⊤) → T⊤.Mb.∫H a b → Tb.Mb.∫H (ιx a) (ιx b) → Set
    Sx a b u' u = fst (eHx a b) u' ≡ u

    Smx : (a b c : Ob⊤) {g' : T⊤.Mb.∫H b c} {g : Tb.Mb.∫H (ιx b) (ιx c)} {f' : T⊤.Mb.∫H a b} {f : Tb.Mb.∫H (ιx a) (ιx b)}
        → Sx b c g' g → Sx a b f' f → Sx a c (T⊤.Mb.∫m a b c g' f') (Tb.Mb.∫m (ιx a) (ιx b) (ιx c) g f)
    Smx a b c refl refl = μx a b c _ _

    module Nx  = NatI ιx T⊤.Mb.∫H Tb.Mb.∫H T⊤.Mb.∫m Tb.Mb.∫m Sx Smx
    module NTx = NatTw ιx T⊤.Mb.∫H Tb.Mb.∫H T⊤.Mb.∫m Tb.Mb.∫m Sx Smx eHx (λ a b u' u → ≃-refl)
