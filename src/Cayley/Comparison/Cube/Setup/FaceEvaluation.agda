{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The model at a face θ maps to the big cone by sending its second object to
-- the label of θ, and this map carries naturality data.
--
-- The model T at θ has the second object as an abstract object sec; the big
-- cone T′ has one object for every simplex in that place.  On the letters
-- from the top to sec, ι_θ is not an embedding, since the labels form an
-- arbitrary type; so uniqueness of completion does not apply along it.
--
--   ι_θ : T → T′,   top ↦ top,  sec ↦ (sec, x_θ),  the identity on lower
--
-- from the model T over Gr|θ (RestParts.FaceInstance's T, at the label cone
-- of x_θ = fst (w θ) and q = snd (w θ)) into the big cone's model T′
-- (SecondPeel.BigConeGlue's XT), as data for the naturality relation NatI:
--
--   eHθ    ι_θ on letters, by cases on the objects: empty into the top
--          (and into sec from below the top); top → sec is the θ-letter
--          with pθ : t′ fzero θ ≡ x_θ (opaque: t′ is labE's); top →
--          lower is SecondPeel.BigConeGlue's topE (T's letters there are the
--          small cone's on the nose); sec → lower is evaluation at x_θ,
--          which is the identity (T's sec labels are Ftx x_θ); lower →
--          lower is the identity;
--   μθ     composition, by cases: top → sec → lower is the opaque topSecμ
--          (it uses q = snd (w θ)); top → lower → lower is
--          SecondPeel.BigConeGlue's topμ; sec → lower → lower is
--          TopParts.Inclusion's μx (so the triangles through U′ close by
--          refl); refl on lower;
--   Sθ     the graph of eHθ, Smθ its closure.
--
-- The names are written out with all their parameters, not through copies of
-- the modules.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Setup.FaceEvaluation where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.Labels as Labels
import Cayley.Comparison.Naturality.RestParts.FaceInstance as HTI
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X

-- ap of a constant function.
ap-const : {A B : Set} (b : B) {x y : A} (e : x ≡ y) → ap (λ _ → b) e ≡ refl
ap-const b refl = refl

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

      xθ : X' fzero
      xθ = fst (w θ)

      tz : ConePeeling.AtData.Tp.Ftop k n hn' X' F' φ' hM
      tz = ConePeeling.AtData.Ftx k n hn' X' F' φ' hM xθ

      pz : ConePeeling.AtData.Tp.φtop k n hn' X' F' φ' hM tz
      pz = ConePeeling.AtData.φtx k n hn' X' F' φ' hM xθ

      ----------------------------------------------------------------
      -- T and T′.

      ObT : Set
      ObT = HTI.Sp.AtD.AtTh.T.Mb.∫Ob k n hn' X' F' φ' hM t p θ tz pz (snd (w θ))

      HT : ObT → ObT → Set
      HT = HTI.Sp.AtD.AtTh.T.Mb.∫H k n hn' X' F' φ' hM t p θ tz pz (snd (w θ))

      mT : (a b c : ObT) → HT b c → HT a b → HT a c
      mT = HTI.Sp.AtD.AtTh.T.Mb.∫m k n hn' X' F' φ' hM t p θ tz pz (snd (w θ))

      ObT' : Set
      ObT' = SqH.Sp.AtD.AtL.XT.T.Mb.∫Ob k n hn' X' F' φ' hM t p w nIc nIT

      HT' : ObT' → ObT' → Set
      HT' = SqH.Sp.AtD.AtL.XT.T.Mb.∫H k n hn' X' F' φ' hM t p w nIc nIT

      mT' : (a b c : ObT') → HT' b c → HT' a b → HT' a c
      mT' = SqH.Sp.AtD.AtL.XT.T.Mb.∫m k n hn' X' F' φ' hM t p w nIc nIT

      ----------------------------------------------------------------
      -- ι_θ on objects.

      ιθ : ObT → ObT'
      ιθ (fzero , u)         = fzero , u
      ιθ (fsuc fzero , u)    = fsuc fzero , xθ
      ιθ (fsuc (fsuc a) , v) = fsuc (fsuc a) , v

      -- The θ-letter's path: labE puts x_θ at θ.
      opaque
        unfolding Labels.labE

        pθ : SqH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT fzero θ ≡ xθ
        pθ = refl

      ----------------------------------------------------------------
      -- ι_θ on letters.

      eHθ : (x y : ObT) → HT x y → HT' (ιθ x) (ιθ y)
      eHθ (fzero , u)         (fzero , u')         h = ⊥-elim (fst h)
      eHθ (fzero , u)         (fsuc fzero , u')    h = θ , pθ
      eHθ (fzero , u)         (fsuc (fsuc b) , v)  h = fst (SqH.Sp.AtD.AtL.topE k n hn' X' F' φ' hM t p w nIc nIT b u v) h
      eHθ (fsuc a , u)        (fzero , u')         h = ⊥-elim (fst h)
      eHθ (fsuc fzero , u)    (fsuc fzero , u')    h = ⊥-elim (FaceGraphs.noTop M n θ fzero (fst h))
      eHθ (fsuc fzero , u)    (fsuc (fsuc b) , v)  h = h
      eHθ (fsuc (fsuc a) , u) (fsuc fzero , u')    h = ⊥-elim (FaceGraphs.noTop M n θ (fsuc a) (fst h))
      eHθ (fsuc (fsuc a) , u) (fsuc (fsuc b) , v)  h = h

      ----------------------------------------------------------------
      -- Composition.

      -- top → sec → lower: the θ-letter's path is q = snd (w θ).
      opaque
        unfolding pθ SqH.Sp.AtD.AtL.topE

        topSecμ : (c : Ob M) (w₁ w₂ : ⊤) (w₃ : X' (fsuc c))
                  (g : HT (fsuc fzero , w₂) (fsuc (fsuc c) , w₃)) (f : HT (fzero , w₁) (fsuc fzero , w₂))
                → eHθ (fzero , w₁) (fsuc (fsuc c) , w₃) (mT (fzero , w₁) (fsuc fzero , w₂) (fsuc (fsuc c) , w₃) g f)
                  ≡ mT' (fzero , w₁) (fsuc fzero , xθ) (fsuc (fsuc c) , w₃)
                        (eHθ (fsuc fzero , w₂) (fsuc (fsuc c) , w₃) g) (eHθ (fzero , w₁) (fsuc fzero , w₂) f)
        topSecμ c w₁ w₂ w₃ (g , ǧ) (f , f̌) =
          ap (λ e → Δ₊-comp θ g , happly (happly (funext (λ z → funext (λ _ → snd (w θ) c g))) tt) w₁ ∙ (e ∙ ǧ))
             (ap-const (tz c g) f̌)

      μθ : (x y z : ObT) (g : HT y z) (f : HT x y)
         → eHθ x z (mT x y z g f) ≡ mT' (ιθ x) (ιθ y) (ιθ z) (eHθ y z g) (eHθ x y f)
      μθ x y (fzero , w₃) g f =
        ⊥-elim (HTI.Sp.AtD.AtTh.noInθ k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) (fst y) (fst g))
      μθ x (fzero , w₂) (fsuc c , w₃) g f =
        ⊥-elim (HTI.Sp.AtD.AtTh.noInθ k n hn' X' F' φ' hM t p θ tz pz (snd (w θ)) (fst x) (fst f))
      μθ x (fsuc fzero , w₂) (fsuc fzero , w₃) g f = ⊥-elim (FaceGraphs.noTop M n θ fzero (fst g))
      μθ x (fsuc (fsuc b) , w₂) (fsuc fzero , w₃) g f = ⊥-elim (FaceGraphs.noTop M n θ (fsuc b) (fst g))
      μθ (fsuc a , w₁) (fsuc fzero , w₂) (fsuc (fsuc c) , w₃) g f = ⊥-elim (FaceGraphs.noTop M n θ a (fst f))
      μθ (fzero , w₁) (fsuc fzero , w₂) (fsuc (fsuc c) , w₃) g f = topSecμ c w₁ w₂ w₃ g f
      μθ (fzero , w₁) (fsuc (fsuc b) , w₂) (fsuc (fsuc c) , w₃) g f =
        SqH.Sp.AtD.AtL.topμ k n hn' X' F' φ' hM t p w nIc nIT b c w₁ w₂ w₃ g f
      μθ (fsuc fzero , w₁) (fsuc (fsuc b) , w₂) (fsuc (fsuc c) , w₃) g f =
        R2X.AtX.AtTop.μx k X' F' φ' (λ _ → nIU) xθ (fzero , w₁) (fsuc b , w₂) (fsuc c , w₃) g f
      μθ (fsuc (fsuc a) , w₁) (fsuc (fsuc b) , w₂) (fsuc (fsuc c) , w₃) g f = refl

      ----------------------------------------------------------------
      -- NatI's letter relation: the graph of eHθ.

      Sθ : (a b : ObT) → HT a b → HT' (ιθ a) (ιθ b) → Set
      Sθ a b u' u = eHθ a b u' ≡ u

      Smθ : (a b c : ObT) {g' : HT b c} {g : HT' (ιθ b) (ιθ c)} {f' : HT a b} {f : HT' (ιθ a) (ιθ b)}
          → Sθ b c g' g → Sθ a b f' f → Sθ a c (mT a b c g' f') (mT' (ιθ a) (ιθ b) (ιθ c) g f)
      Smθ a b c refl refl = μθ a b c _ _
