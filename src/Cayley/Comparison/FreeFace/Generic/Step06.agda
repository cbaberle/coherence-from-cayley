{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- For any notion of free face, the statement of (H1) at the model of a face
-- reduces to one pointwise cell at each canonical word.
--
-- This holds at every level, level 0 included.
--
--   PerWord.gentp   Generic.Step05.TT.GENTP for a package (Arg, PtA,
--                   LiftA) from an unfolding of the ⊤⊤ side into words
--                   (SecR π ≃ Π ι. SL π ι, Top2 π c ≃ Π ι. CL π c ι) and a
--                   statement word by word (PW): at each word ι a point
--                   δ ι, the sec-rooted leaf as PtA (δ ι), and for every
--                   rest part Y the chain leaf as LiftA (δ ι) at the value
--                   of secOf Y at ι; pwOfZ gives PW from PWZ, the same
--                   with a free face Zc Y equal to that value (the
--                   transport is done here, generic in LiftA: at an
--                   instance it unfolded the package's Lift);
--   Unf.unfoldSec   the cells rooted at sec (SrcL over RootLeaf … sec, as
--                   FreeFace.Statement.SecRV and Assembly.SecondObject spell
--                   them): a Π over the words ι = (wd , h)
--                   (Generic.Step01.Wrd, h : H sec (fst wd)) of the
--                   pointwise cell at the canonical word with the lift of
--                   root label the centre (the lifts contract: the root
--                   label lies in a contractible type);
--   Unf.unfoldTop   the next level's top-rooted cells through sec
--                   (Assembly.SecondObject.BodyS at sec, over FibLeaf): the
--                   same Π of the pointwise cell at the canonical chain top
--                   → sec → wd, with the top label, the letter top → sec,
--                   and the chain's cone contracted
--                   (Assembly.PeelingLevel.single).
--
-- Unf is stated for any model with objects top and sec whose labels, and the
-- letters top → sec, form contractible types (at the ⊤⊤-model all three are
-- ⊤), generic in the context and the word length j; at level n of the Cayley
-- side the length is j with Lvl.m (tower n) = suc j.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base ; Π-contr ; trE)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; apᶠ)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
open import Cayley.Comparison.Assembly.PeelingLevel using (module Peel)
open import Cayley.Comparison.Support.FreeFaceProperty using (coeE)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step02 using (module FF)
open import Cayley.Comparison.FreeFace.Generic.Step05 using (module TT)

-- A contractible type, with its centre moved.
recentre : {C : Set} → isContr C → C → isContr C
recentre (c , h) c₀ = c₀ , (λ c' → sym (h c₀) ∙ h c')

cur2 : {A₁ : Set} {A₂ : A₁ → Set} {P : (a₁ : A₁) → A₂ a₁ → Set}
     → ((a₁ : A₁) (a₂ : A₂ a₁) → P a₁ a₂) ≃ ((z : Σ A₁ A₂) → P (fst z) (snd z))
cur2 = (λ k z → k (fst z) (snd z)) , qinv→isEquiv (λ k a₁ a₂ → k (a₁ , a₂)) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The generic core from a statement word by word, for any package.

module PerWord {ℓa : Level} (Arg : Set ℓa) (PtA : Arg → Set) (LiftA : (a : Arg) → PtA a → Set)
               {PcV : Set} (TopV RestV : PcV → Set) {AcV : PcV → Set}
               (splV : (π : PcV) → AcV π ≃ (TopV π × RestV π))
               (SecR : PcV → Set) (secOf : (π : PcV) → RestV π → SecR π)
               (Top2 : (π : PcV) → AcV π → Set)
               (I₀ : PcV → Set) (SL : (π : PcV) → I₀ π → Set)
               (eR : (π : PcV) → SecR π ≃ ((ι : I₀ π) → SL π ι))
               (CL : (π : PcV) → AcV π → I₀ π → Set)
               (eT : (π : PcV) (c : AcV π) → Top2 π c ≃ ((ι : I₀ π) → CL π c ι)) where

  open TT Arg PtA LiftA TopV RestV splV SecR secOf Top2 using (GENTP)

  PW : Set ℓa
  PW = (π : PcV) (X : TopV π) (ι : I₀ π)
     → Σ Arg (λ a → Σ (SL π ι ≃ PtA a) (λ e →
         (Y : RestV π) → CL π (inv (splV π) (X , Y)) ι ≃ LiftA a (fst e (fst (eR π) (secOf π Y) ι))))

  -- PW from a free face Zc whose value at Y is secOf Y's at the word.
  PWZ : Set ℓa
  PWZ = (π : PcV) (X : TopV π) (ι : I₀ π)
      → Σ Arg (λ a → Σ (SL π ι ≃ PtA a) (λ e → Σ (RestV π → SL π ι) (λ Zc →
          ((Y : RestV π) → Zc Y ≡ fst (eR π) (secOf π Y) ι)
          × ((Y : RestV π) → CL π (inv (splV π) (X , Y)) ι ≃ LiftA a (fst e (Zc Y))))))

  pwOfZ : PWZ → PW
  pwOfZ pz π X ι =
      fst (pz π X ι)
    , fst (snd (pz π X ι))
    , (λ Y → snd (snd (snd (snd (pz π X ι)))) Y
           ● trE (λ z → LiftA (fst (pz π X ι)) (fst (fst (snd (pz π X ι))) z)) (fst (snd (snd (snd (pz π X ι)))) Y))

  gentp : PW → GENTP
  gentp pw π X =
      I₀ π
    , (λ ι → fst (pw π X ι))
    , (eR π ● Π-fib (λ ι → fst (snd (pw π X ι))))
    , (λ Y → eT π (inv (splV π) (X , Y)) ● Π-fib (λ ι → snd (snd (pw π X ι)) Y))

------------------------------------------------------------------------
-- The unfoldings, at any model with contractible labels at top and sec.

module Unf {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
           (dec : (x y : Ob) → Dec (x ≡ y)) (top sec : Ob)
           (cTop : isContr (Q top tt)) (cSec : isContr (Q sec tt)) (cθ : isContr (H top sec)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω ; PtTw)
  open Ω using (ΩC ; Ωo)
  open PtWords H m Q F φ using (SrcL ; PtLeaf)
  open Roots H m Q F φ using (RootLeaf)
  module Pl = Peel H m Q F φ dec top
  open Wd H m Q F φ using (Wrd ; fstWrd)

  -- The words through sec, and the chains top → sec → ….
  Ix : ℕᵉ → Set
  Ix j = Σ (Wrd j) (λ wd → H sec (fstWrd j wd))

  sw' : (j : ℕᵉ) → Ix j → Wrd (suc j)
  sw' j (wd , h) = wd , sec , h

  ch : (j : ℕᵉ) → Ix j → Wrd (suc (suc j))
  ch j ι = sw' j ι , top , fst cθ

  c⊤ : isContr ⊤
  c⊤ = tt , (λ _ → refl)

  module At {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where

    open Wd.At H m Q F φ γᵣ ω
    open FF.AtF H m Q F φ γᵣ ω using (rE)

    -- The fat cones of a word through sec form a contractible type.
    lwc : (j : ℕᵉ) (ι : Ix j) → isContr (Lw (suc j) (sw' j ι))
    lwc j ι = recentre (contr-≃ ((λ l → Ωo (fstW (suc j)) (ew (suc j) (sw' j ι) l)) , rE c⊤ (suc j) (sw' j ι)) cSec)
                       (l⁰ (suc j) (sw' j ι) (fst cSec))

    -- The cells rooted at sec.
    unfoldSec : (j : ℕᵉ) (B : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B) (c₁ : I₁.⟦ ΠW (suc j) B ⟧T γ₁)
              → SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B (PtLeaf (suc j) t) sec) γᵣ ⊤ (λ _ → ω) c₁
              ≃ ((ι : Ix j) → PtTw t (Wᵣ (suc j) (sw' j ι)) (Wω (suc j) (sw' j ι) (fst cSec)) (ap₁ (suc j) B c₁ (sw' j ι)))
    unfoldSec j B t c₁ =
        flatB j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B (PtLeaf (suc j) t) sec) c₁
      ● Π-fib (λ wd → Π-base (coeE (apᶠ (H sec) (f₁ j wd))) _
                     ● Π-fib (λ h → Π-contr {D = λ l → PtTw t (Wᵣ (suc j) (wd , sec , h)) (ew (suc j) (wd , sec , h) l)
                                                              (ap₁ (suc j) B c₁ (wd , sec , h))}
                                            (lwc j (wd , h))))
      ● cur2

    -- The chain cones with the top label x, at the centre.
    scc : (j : ℕᵉ) (ι : Ix j)
        → isContr (Σ (Lw (suc (suc j)) (ch j ι)) (λ l → fst (snd l) ≡ fst cTop))
    scc j ι = recentre (Pl.single (suc j) (Wᵣ (suc j) (sw' j ι)) (Lw (suc j) (sw' j ι)) (ew (suc j) (sw' j ι))
                                  (rE c⊤ (suc j) (sw' j ι)) (fst cθ) (fst cTop))
                       (l⁰ (suc (suc j)) (ch j ι) (fst cTop) , refl)

    -- The next level's top-rooted cells through sec.
    unfoldTop : (j : ℕᵉ) (B : Ty (Γ ▷W suc (suc j))) (t : Tw (fstW (suc (suc j))) B)
                (c₁ : I₁.⟦ ΠW (suc (suc j)) B ⟧T γ₁)
              → ((x : Q top tt) → SrcL j (Πo (Π (hom oz (oso (fstW j))) (Πo (Π (hom oz (oso (fstW (suc j)))) B))))
                                        (RootLeaf j (Πo (Π (hom oz (oso (fstW (suc j)))) B)) (Pl.FibLeaf (suc j) B t x) sec)
                                        γᵣ ⊤ (λ _ → ω) c₁)
              ≃ ((ι : Ix j) → PtTw t (Wᵣ (suc (suc j)) (ch j ι)) (Wω (suc (suc j)) (ch j ι) (fst cTop))
                                     (ap₁ (suc (suc j)) B c₁ (ch j ι)))
    unfoldTop j B t c₁ =
        Π-contr {D = λ x → SrcL j (Πo (Π (hom oz (oso (fstW j))) (Πo (Π (hom oz (oso (fstW (suc j)))) B))))
                                  (RootLeaf j (Πo (Π (hom oz (oso (fstW (suc j)))) B)) (Pl.FibLeaf (suc j) B t x) sec)
                                  γᵣ ⊤ (λ _ → ω) c₁}
                cTop
      ● flatB j (Πo (Π (hom oz (oso (fstW j))) (Πo (Π (hom oz (oso (fstW (suc j)))) B))))
              (RootLeaf j (Πo (Π (hom oz (oso (fstW (suc j)))) B)) (Pl.FibLeaf (suc j) B t (fst cTop)) sec) c₁
      ● Π-fib (λ wd → Π-base (coeE (apᶠ (H sec) (f₁ j wd))) _
                     ● Π-fib (λ h →
                         Π-contr {D = λ θ₁ → (l : Lw (suc (suc j)) ((wd , sec , h) , top , θ₁)) → fst (snd l) ≡ fst cTop
                                           → PtTw t (Wᵣ (suc (suc j)) ((wd , sec , h) , top , θ₁))
                                                  (ew (suc (suc j)) ((wd , sec , h) , top , θ₁) l)
                                                  (ap₁ (suc (suc j)) B c₁ ((wd , sec , h) , top , θ₁))}
                                 cθ
                       ● cur2
                       ● Π-contr {D = λ z → PtTw t (Wᵣ (suc (suc j)) (ch j (wd , h))) (ew (suc (suc j)) (ch j (wd , h)) (fst z))
                                                   (ap₁ (suc (suc j)) B c₁ (ch j (wd , h)))}
                                 (scc j (wd , h))))
      ● cur2
