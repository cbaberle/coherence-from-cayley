{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (H1) at the joint: the cone of a triangle's label, together with the data
-- through that triangle, ranges over a contractible type.
--
--   h1J-pf : Joint.FaceModel.H1J
--
-- that is, over the labels t, p of the vertices and edges of [n], the pairs
-- of a cone (u, pu) of θ's label and data (q, Θ) through θ are contractible.
--
--   ΘE      Θ t p u pu q ≃ (pu ≡ pu* t p u q): Θ unfolded (opaque
--           unfolding of Joint.FaceModel's Θ); the words whose second letter
--           or first letter is empty split off (Ob 3 at b and c, ΠF2);
--           the letter ι (⊤) and the fat cone (contractible: its root
--           world is ⊤, FCcontr) contracted; each square at the thin
--           cone a path from pu's value (Joint.Square.sqThinE, H2ff), to
--
--   pu*     sym (q c (f g)) ∙ ap (t c) α ∙ p b c g (θ f) ∙ ap (F g) (q b f)
--           (α Gr|θ's associator, any other path in the set Δ₊ will do);
--
--   h1J-pf  (u, q) is a based path space at t ∘ θ, and pu a singleton.
--
-- ΘE is exported: (C) reads it at the restricted cone.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.Joint.FreeFace where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Π-contr ; happly₂E ; pre∙ ; Σ-contr-fib)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc ; Δ₊ ; Δ₊-comp)
open import Cayley.Instances.SimplexStructure using (Δ₊-isSet)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.Joint.FaceModel as JT
open JT using (M ; H1J)
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
open import Cayley.Comparison.Assembly.Joint.Square

------------------------------------------------------------------------
-- Generic.

-- A Π over Fin (k + 2) whose first two factors are contractible.
ΠF2 : {k : ℕ} {P : Fin (suc (suc k)) → Set} → isContr (P fzero) → isContr (P (fsuc fzero))
    → ((b : Fin (suc (suc k))) → P b) ≃ ((b : Fin k) → P (fsuc (fsuc b)))
ΠF2 {k} {P} c₀ c₁ = (λ φ b → φ (fsuc (fsuc b))) , qinv→isEquiv from η (λ _ → refl)
  where
    from : ((b : Fin k) → P (fsuc (fsuc b))) → (b : Fin (suc (suc k))) → P b
    from ψ fzero           = fst c₀
    from ψ (fsuc fzero)    = fst c₁
    from ψ (fsuc (fsuc b)) = ψ b
    η' : (φ : (b : Fin (suc (suc k))) → P b) (b : Fin (suc (suc k))) → from (λ b → φ (fsuc (fsuc b))) b ≡ φ b
    η' φ fzero           = snd c₀ (φ fzero)
    η' φ (fsuc fzero)    = snd c₁ (φ (fsuc fzero))
    η' φ (fsuc (fsuc b)) = refl
    η : (φ : (b : Fin (suc (suc k))) → P b) → from (λ b → φ (fsuc (fsuc b))) ≡ φ
    η φ = funext (η' φ)

-- Four-fold function extensionality.
happly₄E : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} {D : (a : A) (b : B a) → C a b → Set}
           {E : (a : A) (b : B a) (c : C a b) → D a b c → Set}
           {k k' : (a : A) (b : B a) (c : C a b) (d : D a b c) → E a b c d}
         → (k ≡ k') ≃ ((a : A) (b : B a) (c : C a b) (d : D a b c) → k a b c d ≡ k' a b c d)
happly₄E = happly₂E ● Π-fib (λ a → Π-fib (λ b → happly₂E))

------------------------------------------------------------------------
-- At a face θ and lower data.

module AtΘ (n : ℕ) (θ : Δ₊ (suc M) n) (X : Ob M → Set)
           (F : (a b : Ob M) → SL.Δ≤ M a b → RCo.Fam (Ob M) (λ a _ → X a) a b)
           (φ : (a b c : Ob M) (g : SL.Δ≤ M b c) (f : SL.Δ≤ M a b)
              → F a c (SL.Δ≤-comp M a b c g f) ≡ RCo.famcomp (Ob M) (λ a _ → X a) a b c (F b c g) (F a b f)) where

  open JT.AtTheta n θ X F φ
  open FaceGraphs M n θ using (Grθ ; Grθ-comp ; Grθ-assoc ; noTop)

  -- Gr|θ's associator at the words through ι.
  αΔ : (b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b))
     → Δ₊-comp θ (Δ₊-comp f g) ≡ Δ₊-comp (Δ₊-comp θ f) g
  αΔ b c g f = Grθ-assoc (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt

  -- The solution: the restriction of p along θ, corrected by q.
  pu* : (t : Lab) (p : LabP t) (u : LabT) (q : Qθ t u) → LabTP u
  pu* t p u q b c g f =
    sym (q c (Δ₊-comp f g)) ∙ (ap (t c) (αΔ b c g f) ∙ (p b c g (Δ₊-comp θ f) ∙ ap (F b c g tt) (q b f)))

  module AtV (t : Lab) (p : LabP t) (u : LabT) (pu : LabTP u) (q : Qθ t u) where

    module AV = AtValues t p u pu q
    module SQ = SqG Grθ Grθ-comp QTT AV.FTT AV.φTT

    -- Each square at the thin cone: a path from pu's value to pu*'s.
    idxE : (b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b))
         → SQ.sqThin (snd (fst AV.gTT)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt tt
         ≃ (pu b c g f ≡ pu* t p u q b c g f)
    idxE b c g f =
        SQ.sqThinE (snd (fst AV.gTT)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt tt
      ● pre∙ (sym (H2ff (λ (_ : ⊤) (_ : ⊤) → pu b c g f) tt tt))
      ● post∙E (SQ.πstar≡ (snd (fst AV.gTT)) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt tt
                  (H2ff (λ (_ : ⊤) (_ : ⊤) → q c (Δ₊-comp f g)) tt tt)
                  (H2ff (λ (_ : ⊤) (_ : ⊤) → p b c g (Δ₊-comp θ f)) tt tt)
                  (H2ff (λ (_ : ⊤) (_ : ⊤) → q b f) tt tt)
                  (Δ₊-isSet _ _ _ _ (snd (fst AV.gTT) (fsuc fzero) (fsuc (fsuc b)) (fsuc (fsuc c)) g f fzero tt)
                                    (αΔ b c g f)))

    opaque
      unfolding JT.AtTheta.AtValues.Θ

      ΘE₀ : ΘJ t p u pu q ≃ ((b c : Ob M) (g : SL.Δ≤ M b c) (f : G1.Gr fzero (fsuc b)) → pu b c g f ≡ pu* t p u q b c g f)
      ΘE₀ =
          ΠF2 (Π-isContr (λ c → Π-isContr (λ g → empty-isContr (λ f → f))))
              (Π-isContr (λ c → Π-isContr (λ g → empty-isContr (λ f → noTop fzero f))))
        ● Π-fib (λ b →
              ΠF2 (empty-isContr (λ g → g)) (empty-isContr (λ g → noTop (fsuc b) g))
            ● Π-fib (λ c → Π-fib (λ g → Π-fib (λ f →
                  Π⊤
                ● Π-contr (FCcontr (F b c g) (AV.FTT (fsuc fzero) (fsuc (fsuc b)) f) (AV.FTT fzero (fsuc fzero) tt))
                ● idxE b c g f))))

    ΘE : ΘJ t p u pu q ≃ (pu ≡ pu* t p u q)
    ΘE = ΘE₀ ● ≃-sym happly₄E

------------------------------------------------------------------------
-- (H1) at level 0.

h1J-pf : H1J
h1J-pf n θ X F φ t p =
  contr-≃ (reassoc ● Σ-fib (λ uq → Σ-fib (λ pu → A.AtV.ΘE t p (fst uq) pu (snd uq))) ● Σ-contr-fib (λ uq → singl-contr' _))
          (contr-≃ (Σ-fib (λ u → ≃-sym happly₂E)) (singl-contr (λ c g → t c (Δ₊-comp θ g))))
  where
    module A = AtΘ n θ X F φ
    open JT.AtTheta n θ X F φ

    reassoc : Σ (Σ LabT LabTP) (BJ t p)
            ≃ Σ (Σ LabT (Qθ t)) (λ uq → Σ (LabTP (fst uq)) (λ pu → ΘJ t p (fst uq) pu (snd uq)))
    reassoc = (λ { ((u , pu) , q , d) → (u , q) , pu , d })
            , qinv→isEquiv (λ { ((u , q) , pu , d) → (u , pu) , q , d }) (λ _ → refl) (λ _ → refl)
