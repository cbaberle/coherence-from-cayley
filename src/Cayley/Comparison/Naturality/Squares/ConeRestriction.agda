{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A Π over the words of the model at a face is the Π over the words of the
-- small cone, if its components at the second object are contractible.
--
-- The ⊤⊤-model at a face θ has two special objects: the top, and a second
-- one, sec, that stands for θ.  The small cone has only the top.  We
-- restrict along j, the embedding of the small cone's category of elements
-- into that of the ⊤⊤-model.
--
-- The big objects are Fin (suc (suc n)): fzero the top, fsuc fzero the
-- second top sec, fsuc (fsuc a) the lower objects; the small objects are
-- Fin (suc n): fzero the top, fsuc a the lower objects.  On objects
--
--   jF fzero = fzero,   jF (fsuc a) = fsuc (fsuc a),
--
-- and over them, as in RestParts.FaceWords.ResW, the small labels W' a lie
-- over the big ones W (jF a) through eW, letters through eH, with μ.  The
-- restriction drops sec: nothing maps into fzero (noIn), and only the top
-- maps into sec (noSec: a letter into sec has its source over fzero).  So a
-- Π over the big objects is the Π over the small ones as soon as its
-- components over sec are contractible (ΠRj), and the leaves need, besides
-- RestParts.FaceWords's condition at fzero, contractibility at a head over
-- sec (Cond): at the binders after the head, a letter into sec forces its
-- source to be over fzero, where the leaf condition applies (sucCond, ResI
-- zero), with no case analysis.
--
--   ΠFinJ         Π over Fin (suc (suc n)) without sec, as a Π over
--                 Fin (suc n) along jF;
--   ResJ.ΠRj      the same over the objects of a category of elements;
--   ResJ.ResI     the restriction of IΠ along j, an equivalence.
--
-- This is RestParts.FaceWords.ResW with ΠR replaced by ΠRj and its condition
-- extended.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.ConeRestriction where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)

------------------------------------------------------------------------
-- j on objects.

jF : {n : ℕ} → Fin (suc n) → Fin (suc (suc n))
jF fzero    = fzero
jF (fsuc a) = fsuc (fsuc a)

jF-sec : {n : ℕ} (a : Fin (suc n)) → jF a ≡ fsuc fzero → ⊥
jF-sec fzero    ()
jF-sec (fsuc a) ()

-- A Π over Fin (suc (suc n)) with a contractible component at sec.
ΠFinJ : {n : ℕ} (P : Fin (suc (suc n)) → Set) → isContr (P (fsuc fzero))
      → ((i : Fin (suc (suc n))) → P i) ≃ ((i : Fin (suc n)) → P (jF i))
ΠFinJ {n} P c = (λ φ i → φ (jF i)) , qinv→isEquiv bwd hη hε
  where
    bwd : ((i : Fin (suc n)) → P (jF i)) → (i : Fin (suc (suc n))) → P i
    bwd ψ fzero           = ψ fzero
    bwd ψ (fsuc fzero)    = fst c
    bwd ψ (fsuc (fsuc i)) = ψ (fsuc i)

    hη' : (φ : (i : Fin (suc (suc n))) → P i) (i : Fin (suc (suc n))) → bwd (λ k → φ (jF k)) i ≡ φ i
    hη' φ fzero           = refl
    hη' φ (fsuc fzero)    = snd c (φ (fsuc fzero))
    hη' φ (fsuc (fsuc i)) = refl

    hη : (φ : (i : Fin (suc (suc n))) → P i) → bwd (λ k → φ (jF k)) ≡ φ
    hη φ = funext (hη' φ)

    hε' : (ψ : (i : Fin (suc n)) → P (jF i)) (i : Fin (suc n)) → bwd ψ (jF i) ≡ ψ i
    hε' ψ fzero    = refl
    hε' ψ (fsuc i) = refl

    hε : (ψ : (i : Fin (suc n)) → P (jF i)) → (λ i → bwd ψ (jF i)) ≡ ψ
    hε ψ = funext (hε' ψ)

------------------------------------------------------------------------
-- The restriction along j.

module ResJ {n : ℕ} (W : Fin (suc (suc n)) → Set) (W' : Fin (suc n) → Set) (eW : (a : Fin (suc n)) → W' a ≃ W (jF a))
            -- the big graph
            (H : Σ (Fin (suc (suc n))) W → Σ (Fin (suc (suc n))) W → Set)
            (m : (a b c : Σ (Fin (suc (suc n))) W) → H b c → H a b → H a c)
            -- the small graph
            (H' : Σ (Fin (suc n)) W' → Σ (Fin (suc n)) W' → Set)
            (m' : (a b c : Σ (Fin (suc n)) W') → H' b c → H' a b → H' a c)
            (eH : (x y : Σ (Fin (suc n)) W')
                → H' x y ≃ H (jF (fst x) , fst (eW (fst x)) (snd x)) (jF (fst y) , fst (eW (fst y)) (snd y)))
            (μ : (x y z : Σ (Fin (suc n)) W') (g : H' y z) (f : H' x y)
               → fst (eH x z) (m' x y z g f)
                 ≡ m (jF (fst x) , fst (eW (fst x)) (snd x)) (jF (fst y) , fst (eW (fst y)) (snd y))
                     (jF (fst z) , fst (eW (fst z)) (snd z))
                     (fst (eH y z) g) (fst (eH x y) f))
            -- nothing maps into the top, and only the top maps into sec
            (noIn : (x : Σ (Fin (suc (suc n))) W) (d : Σ (Fin (suc (suc n))) W) → fst d ≡ fzero → H x d → ⊥)
            (noSec : (x : Σ (Fin (suc (suc n))) W) (d : Σ (Fin (suc (suc n))) W) → fst d ≡ fsuc fzero → H x d → fst x ≡ fzero) where

  Ob Ob' : Set
  Ob  = Σ (Fin (suc (suc n))) W
  Ob' = Σ (Fin (suc n)) W'

  ι : Ob' → Ob
  ι o = jF (fst o) , fst (eW (fst o)) (snd o)

  S : (x y : Ob') → H' x y → H (ι x) (ι y) → Set
  S x y u' u = fst (eH x y) u' ≡ u

  Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
     → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f)
  Sm a b c refl refl = μ a b c _ _

  module N = NatI ι H' H m' m S Sm
  module Ib = IPi H m
  module Is = IPi H' m'
  module I₁ = Interp H' m'
  module I₂ = Interp H m

  -- A Π over the big objects whose components over sec are contractible
  -- is the Π over the small ones; forward map: restriction along ι.
  ΠRj : (P : Ob → Set) → ((ŵ : W (fsuc fzero)) → isContr (P (fsuc fzero , ŵ))) → ((o : Ob) → P o) ≃ ((o' : Ob') → P (ι o'))
  ΠRj P c =
      ((λ φ a ŵ → φ (a , ŵ)) , qinv→isEquiv (λ ψ o → ψ (fst o) (snd o)) (λ _ → refl) (λ _ → refl))
    ● ΠFinJ (λ a → (ŵ : W a) → P (a , ŵ)) (Π-isContr c)
    ● Π-fib (λ a → Π-base (eW a) (λ ŵ → P (jF a , ŵ)))
    ● ((λ ψ o → ψ (fst o) (snd o)) , qinv→isEquiv (λ φ a w → φ (a , w)) (λ _ → refl) (λ _ → refl))

  -- The hom binder over a NatI-related first object.
  homTr : {x : Ob'} {d' : Ob'} {d : Ob} (p : ι d' ≡ d)
          (P : H (ι x) d → Set) (P' : H' x d' → Set)
        → ((h' : H' x d') (h : H (ι x) d) → N.homN refl p h' h → P h ≃ P' h')
        → ((h : H (ι x) d) → P h) ≃ ((h' : H' x d') → P' h')
  homTr {x} {d'} refl P P' e = Π-base (eH x d') P ● Π-fib (λ h' → e h' _ refl)

  homTr-β : {x : Ob'} {d' : Ob'} {d : Ob} (p : ι d' ≡ d)
            (P : H (ι x) d → Set) (P' : H' x d' → Set)
            (e : (h' : H' x d') (h : H (ι x) d) → N.homN refl p h' h → P h ≃ P' h')
            (φ : (h : H (ι x) d) → P h) (h' : H' x d') (h : H (ι x) d) (hᴺ : N.homN refl p h' h)
          → fst (homTr p P P' e) φ h' ≡ fst (e h' h hᴺ) (φ h)
  homTr-β {x} {d'} refl P P' e φ h' .(fst (eH x d') h') refl = refl

  -- The leaves: contractible at a head over the top or over sec, and
  -- related over related words.
  module _ {Γ : Con} where

    Cond : (j : ℕᵉ) → (I₂.⟦ Γ ▷W j ⟧C → Set) → Set
    Cond j Kb = (δ : I₂.⟦ Γ ▷W j ⟧C)
              → (fst (I₂.⟦ fstW j ⟧o δ) ≡ fzero → isContr (Kb δ)) × (fst (I₂.⟦ fstW j ⟧o δ) ≡ fsuc fzero → isContr (Kb δ))

    LeafE : (j : ℕᵉ) → (I₂.⟦ Γ ▷W j ⟧C → Set) → (I₁.⟦ Γ ▷W j ⟧C → Set) → Set
    LeafE j Kb Ks = (δ' : I₁.⟦ Γ ▷W j ⟧C) (δ : I₂.⟦ Γ ▷W j ⟧C) → N.⟦ Γ ▷W j ⟧Cᴺ δ' δ → Kb δ ≃ Ks δ'

  sucKb : (j : ℕᵉ) {Γ : Con} → (I₂.⟦ Γ ▷W suc j ⟧C → Set) → I₂.⟦ Γ ▷W j ⟧C → Set
  sucKb j Kb δ = (x : Ob) (h : H x (I₂.⟦ fstW j ⟧o δ)) → Kb ((δ , x) , h)

  sucKs : (j : ℕᵉ) {Γ : Con} → (I₁.⟦ Γ ▷W suc j ⟧C → Set) → I₁.⟦ Γ ▷W j ⟧C → Set
  sucKs j Ks δ' = (x' : Ob') (h' : H' x' (I₁.⟦ fstW j ⟧o δ')) → Ks ((δ' , x') , h')

  -- A head over fzero: no letter into it.  A head over sec: every
  -- letter into it comes from over fzero, where the leaf is contractible.
  sucCond : (j : ℕᵉ) {Γ : Con} (Kb : I₂.⟦ Γ ▷W suc j ⟧C → Set) → Cond {Γ} (suc j) Kb → Cond {Γ} j (sucKb j Kb)
  sucCond j Kb cK δ =
      (λ t → Π-isContr (λ x → Π⊥-contr (noIn x _ t)))
    , (λ t → Π-isContr (λ x → Π-isContr (λ h → fst (cK ((δ , x) , h)) (noSec x _ t h))))

  sucLeafE : (j : ℕᵉ) {Γ : Con} (Kb : I₂.⟦ Γ ▷W suc j ⟧C → Set) (Ks : I₁.⟦ Γ ▷W suc j ⟧C → Set)
           → Cond {Γ} (suc j) Kb → LeafE {Γ} (suc j) Kb Ks → LeafE {Γ} j (sucKb j Kb) (sucKs j Ks)
  sucLeafE j Kb Ks cK eK δ' δ δᴺ =
      ΠRj (λ x → (h : H x (I₂.⟦ fstW j ⟧o δ)) → Kb ((δ , x) , h))
          (λ ŵ → Π-isContr (λ h → snd (cK ((δ , (fsuc fzero , ŵ)) , h)) refl))
    ● Π-fib (λ x' → homTr (N.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Kb ((δ , ι x') , h)) (λ h' → Ks ((δ' , x') , h'))
                          (λ h' h hᴺ → eK ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ)))

  -- The restriction.
  ResI : (j : ℕᵉ) {Γ : Con} (Kb : I₂.⟦ Γ ▷W j ⟧C → Set) (Ks : I₁.⟦ Γ ▷W j ⟧C → Set)
       → Cond {Γ} j Kb → LeafE {Γ} j Kb Ks
       → (γ' : I₁.⟦ Γ ⟧C) (γ : I₂.⟦ Γ ⟧C) → N.⟦ Γ ⟧Cᴺ γ' γ → Ib.IΠ j {Γ} Kb γ ≃ Is.IΠ j {Γ} Ks γ'
  ResI zero {Γ} Kb Ks cK eK γ' γ γᴺ =
      ΠRj _ (λ ŵ → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                      snd (cK (((((γ , (fsuc fzero , ŵ)) , b) , c) , g) , f)) refl)
    ● Π-fib λ a' →
        ΠRj _ (λ ŵ → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                        fst (cK (((((γ , ι a') , (fsuc fzero , ŵ)) , c) , g) , f)) (noSec (ι a') (fsuc fzero , ŵ) refl f))
      ● Π-fib λ b' →
          ΠRj _ (λ ŵ → Π-isContr λ g → Π⊥-contr (λ f → noIn (ι a') (ι b') (noSec (ι b') (fsuc fzero , ŵ) refl g) f))
        ● Π-fib λ c' →
            Π-base (eH b' c') _
          ● Π-fib λ g' →
              Π-base (eH a' b') _
            ● Π-fib λ f' →
                eK (((((γ' , a') , b') , c') , g') , f')
                   (((((γ , ι a') , ι b') , ι c') , fst (eH b' c') g') , fst (eH a' b') f')
                   (((((γᴺ , refl) , refl) , refl) , refl) , refl)
  ResI (suc j) {Γ} Kb Ks cK eK γ' γ γᴺ =
    ResI j {Γ} (sucKb j Kb) (sucKs j Ks) (sucCond j Kb cK) (sucLeafE j Kb Ks cK eK) γ' γ γᴺ
