{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At one level, the words of the model at a face that start at the top and
-- whose second object is not the face form the small cone, given a
-- naturality relation below that level.
--
-- The ∫-partner of a cell is the related cell over the category of elements
-- (Elements.Main).
--
-- The big model (H, m, Q, F, φ on Fin (suc (suc n)); top fzero, second
-- object sec = fsuc fzero) is the ⊤⊤-model; the small one (Hs, …, on
-- Fin (suc n), top fzero) is the small cone c's ⊤-model; they are related
-- along j (Squares.ConeRestriction.ResJ: jF fzero = fzero, jF (fsuc a) =
-- fsuc (fsuc a)). The bodies' proofs of propositionality are parameters
-- (hPbT, hPsT), so that the ∫-partners are spelled as the towers that supply
-- the invariant spell them.  Over a NatI relation along j at the level's
-- context and the two bridge relations (Inv, the inputs):
--
--   R1lev₂ i   Assembly.SecondObject's TopR at level i (the ⊤⊤-model's
--              top-rooted words whose second object is not sec) ≃
--              Assembly.PeelingInstance's Top at level i of the small model
--              (its top-rooted words):
--                level 0      r0 = OffL⁻¹ ● core,
--                level n + 1  rS = Π OffL⁻¹ ● gather⁻¹ ● core ● topE,
--              with core = SI⁻¹ (guarded, at the root top) ● ResJ.ResI ●
--              SI (small, at the root top), generic in the word length
--              (Lev.AtPts);
--   nrelTopK i the graph lemma at the top-rooted words: if a small cell's
--              top part is R1lev₂ of a big cell's TopR, their ∫-partners
--              (partT) are NatI-related at every pair of related words
--              whose small root is the top, in the uncurried form that
--              Squares.Division takes as input (TopS: Div.AtCell's `top`).
--              The core is topE∫ (the restriction along j of the big
--              ∫-partner's guarded top part is the small one's), read at
--              related words (ResIev: ResI is evaluation at related words).
--
-- The guard (second object ≠ sec) makes ResJ's leaf condition hold: at a
-- head over sec the guarded leaf is contractible, at a head over the
-- top nothing maps into it.  The words rooted at the lower objects
-- (Squares.Division) are not here.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Squares.RestLevel where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base ; Π-contr)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.SetValuedCoordinates using (IdTop ; bodyIdTop)
open import Cayley.Comparison.Support.RootedWords using (module Split ; ¬-isProp)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Naturality.IdentityTowers using (module NatTw)
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
open import Cayley.Comparison.Naturality.RestParts.Spelling using (module PartF)
open import Cayley.Comparison.Naturality.Squares.ConeRestriction using (jF ; jF-sec ; module ResJ)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN)
open import Cayley.Comparison.Naturality.Squares.RestWords using (module OffM ; module EvW)

-- A root not in the image of fsuc lies over fzero (Div's `top`
-- hypothesis, for the small model's inclusion of the lower data).
notImTop : {n : ℕ} {W : Fin (suc n) → Set} (x : Σ (Fin (suc n)) W)
         → (Σ (Σ (Fin n) (λ a → W (fsuc a))) (λ o → _≡_ {A = Σ (Fin (suc n)) W} (fsuc (fst o) , snd o) x) → ⊥)
         → fst x ≡ fzero
notImTop (fzero , w)  nq = refl
notImTop (fsuc a , w) nq = ⊥-elim (nq ((a , w) , refl))

module TowerJ {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set) (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
              (Q : Fin (suc (suc n)) → ⊤ → Set)
              (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
              (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                 → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
              (Hs : Fin (suc n) → Fin (suc n) → Set) (ms : (a b c : Fin (suc n)) → Hs b c → Hs a b → Hs a c)
              (Qs : Fin (suc n) → ⊤ → Set)
              (Fs : (a b : Fin (suc n)) → Hs a b → RCo.Fam (Fin (suc n)) Qs a b)
              (φs : (a b c : Fin (suc n)) (g : Hs b c) (f : Hs a b)
                  → Fs a c (ms a b c g f) ≡ RCo.famcomp (Fin (suc n)) Qs a b c (Fs b c g) (Fs a b f))
              (hPbT : {Γ : Con} {k : ℕᵉ} {B : Ty (Γ ▷W k)} (t : Tw (fstW k) B) → IdTop t
                    → (w : Interp.⟦_⟧C H m (Γ ▷W k)) → isProp (Interp.⟦_⟧T H m B w))
              (hPsT : {Γ : Con} {k : ℕᵉ} {B : Ty (Γ ▷W k)} (t : Tw (fstW k) B) → IdTop t
                    → (w : Interp.⟦_⟧C Hs ms (Γ ▷W k)) → isProp (Interp.⟦_⟧T Hs ms B w)) where

  module Bb = Base (Fin (suc (suc n))) H m Q
  module Bs = Base (Fin (suc n)) Hs ms Qs
  module Tb = Tele (Fin (suc (suc n))) H m Q F φ finDec fzero
  module Ts = Tele (Fin (suc n)) Hs ms Qs Fs φs finDec fzero
  module S2 = Sec (Fin (suc (suc n))) H m Q F φ finDec fzero (fsuc fzero)

  module Mb  = AtModel H m Q F φ
  module Ms  = AtModel Hs ms Qs Fs φs
  module PFb = PartF H m Q F φ
  module PFs = PartF Hs ms Qs Fs φs
  module Of  = OffM H m Q F φ finDec fzero (fsuc fzero)
  module Eb  = EvW Mb.∫H Mb.∫m
  module Es  = EvW Ms.∫H Ms.∫m
  module Wb  = Words Mb.∫H Mb.∫m
  module Ws  = Words Ms.∫H Ms.∫m

  module Emb (eW : (a : Fin (suc n)) → Qs a tt ≃ Q (jF a) tt)
             (eH : (x y : Ms.∫Ob)
                 → Ms.∫H x y ≃ Mb.∫H (jF (fst x) , fst (eW (fst x)) (snd x)) (jF (fst y) , fst (eW (fst y)) (snd y)))
             (μ : (x y z : Ms.∫Ob) (g : Ms.∫H y z) (f : Ms.∫H x y)
                → fst (eH x z) (Ms.∫m x y z g f)
                  ≡ Mb.∫m (jF (fst x) , fst (eW (fst x)) (snd x)) (jF (fst y) , fst (eW (fst y)) (snd y))
                          (jF (fst z) , fst (eW (fst z)) (snd z)) (fst (eH y z) g) (fst (eH x y) f))
             (noIn∫ : (x d : Mb.∫Ob) → fst d ≡ fzero → Mb.∫H x d → ⊥)
             (noSec : (x d : Mb.∫Ob) → fst d ≡ fsuc fzero → Mb.∫H x d → fst x ≡ fzero) where

    module R  = ResJ {n} (λ a → Q a tt) (λ a → Qs a tt) eW Mb.∫H Mb.∫m Ms.∫H Ms.∫m eH μ noIn∫ noSec
    module NT = NatTw R.ι Ms.∫H Mb.∫H Ms.∫m Mb.∫m R.S R.Sm eH (λ x y u' u → ≃-refl)
    module V  = WordsN R.ι Ms.∫H Mb.∫H Ms.∫m Mb.∫m R.S R.Sm

    ----------------------------------------------------------------------
    -- The restriction along j, read at related uncurried words.

    ResIev : (k : ℕᵉ) {Γ : Con} (Kb : R.I₂.⟦ Γ ▷W k ⟧C → Set) (Ks : R.I₁.⟦ Γ ▷W k ⟧C → Set)
             (cK : R.Cond {Γ} k Kb) (eK : R.LeafE {Γ} k Kb Ks)
             (γ' : R.I₁.⟦ Γ ⟧C) (γ : R.I₂.⟦ Γ ⟧C) (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ' γ) (u : R.Ib.IΠ k {Γ} Kb γ)
             (w' : Ws.Wd k γ') (w : Wb.Wd k γ) (wᴺ : V.WdN k γᴺ w' w)
           → Es.evI k Ks γ' (fst (R.ResI k {Γ} Kb Ks cK eK γ' γ γᴺ) u) w'
             ≡ fst (eK (Ws.ext k γ' w') (Wb.ext k γ w) (V.extN k γᴺ wᴺ)) (Eb.evI k Kb γ u w)
    ResIev zero Kb Ks cK eK γ' γ γᴺ u (a' , b' , c' , g' , f')
           (.(R.ι a') , .(R.ι b') , .(R.ι c') , .(fst (eH b' c') g') , .(fst (eH a' b') f'))
           (refl , refl , refl , refl , refl) = refl
    ResIev (suc j) {Γ} Kb Ks cK eK γ' γ γᴺ u (w' , x' , h') (w , .(R.ι x') , h) (wᴺ , refl , hᴺ) =
        happly (happly (ResIev j (R.sucKb j Kb) (R.sucKs j Ks) (R.sucCond j Kb cK) (R.sucLeafE j Kb Ks cK eK)
                               γ' γ γᴺ u w' w wᴺ) x') h'
      ∙ R.homTr-β (R.N.⟦ fstW j ⟧oᴺ (V.extN j γᴺ wᴺ)) (λ h → Kb ((Wb.ext j γ w , R.ι x') , h))
                  (λ h' → Ks ((Ws.ext j γ' w' , x') , h'))
                  (λ h' h hᴺ → eK ((Ws.ext j γ' w' , x') , h') ((Wb.ext j γ w , R.ι x') , h) ((V.extN j γᴺ wᴺ , refl) , hᴺ))
                  (Eb.evI j (R.sucKb j Kb) γ u w (R.ι x')) h' h hᴺ

    ----------------------------------------------------------------------
    -- The graph form at the top-rooted words (Squares.Division.Div.AtCell's
    -- `top`, with the root condition as fst root ≡ fzero).

    TopS : {Γ : Con} (J : ℕᵉ) (B : Ty (Γ ▷W J)) {γ' : Ms.I∫.⟦ Γ ⟧C} {γ : Mb.I∫.⟦ Γ ⟧C} (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ' γ)
         → Ms.I∫.⟦ ΠW J B ⟧T γ' → Mb.I∫.⟦ ΠW J B ⟧T γ → Set
    TopS J B {γ'} {γ} γᴺ c' c =
      (w₂ : Ws.Wd J γ') (w₃ : Wb.Wd J γ) (w₂₃ : V.WdN J γᴺ w₂ w₃) → fst (Ws.root J γ' w₂) ≡ fzero
      → R.N.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) (Ws.ev J B γ' c' w₂) (Wb.ev J B γ c w₃)

    ----------------------------------------------------------------------
    -- One level: cells of words of length suc k over Γ, with body t.

    module Lev {Γ : Con} (k : ℕᵉ) (B' : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B') (it : IdTop t) where

      Bₒ : Ty (Γ ▷W k)
      Bₒ = Πo (Π (hom oz (oso (fstW k))) B')

      hPb : (w : Mb.I₁.⟦ Γ ▷W suc k ⟧C) → isProp (Mb.I₁.⟦ B' ⟧T w)
      hPb = hPbT {Γ} {suc k} {B'} t it

      hPs : (w : Ms.I₁.⟦ Γ ▷W suc k ⟧C) → isProp (Ms.I₁.⟦ B' ⟧T w)
      hPs = hPsT {Γ} {suc k} {B'} t it

      module Fb = Mb.Full k B' t hPb {Fin (suc (suc n))} (λ y → y)
      module Fs = Ms.Full k B' t hPs {Fin (suc n)} (λ y → y)

      -- The big leaf at the root top, guarded (second object ≠ sec), and
      -- its ∫-form; the small leaf at the root top.
      GT : Mb.Leaf k Bₒ
      GT = Of.Guard k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero)

      GT∫ : Mb.I∫.⟦ Γ ▷W k ⟧C → Set
      GT∫ = Of.G∫ k (Mb.stepK∫ k Mb.I∫.⟦ B' ⟧T fzero)

      siLg : Mb.SIL k Bₒ GT GT∫
      siLg = Of.GSIL k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero) (Mb.stepK∫ k Mb.I∫.⟦ B' ⟧T fzero)
                     (Mb.stepSIL k B' (Mb.PtLeaf (suc k) t) Mb.I∫.⟦ B' ⟧T (Mb.ptSIL (suc k) t hPb) fzero)

      KTs : Ms.I∫.⟦ Γ ▷W k ⟧C → Set
      KTs = Ms.stepK∫ k Ms.I∫.⟦ B' ⟧T fzero

      siLs : Ms.SIL k Bₒ (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero) KTs
      siLs = Ms.stepSIL k B' (Ms.PtLeaf (suc k) t) Ms.I∫.⟦ B' ⟧T (Ms.ptSIL (suc k) t hPs) fzero

      -- ResJ's leaf condition: nothing maps into the top; the guard is
      -- contractible at a head over sec.
      cK : R.Cond {Γ} k GT∫
      cK δ = (λ tz → Π-isContr (λ _ → Π-isContr (λ ŵ → Π⊥-contr (λ h∫ → noIn∫ (fzero , ŵ) (Mb.I∫.⟦ fstW k ⟧o δ) tz h∫))))
           , (λ ts → Π⊥-contr (λ ne → ne ts))

      -- At related words: the guard holds (the head is in j's image), the
      -- label along eW, the letter along homTr, the body along NTw.
      eK : R.LeafE {Γ} k GT∫ KTs
      eK δ' δ δᴺ =
          Π-contr {C = fst (Mb.I∫.⟦ fstW k ⟧o δ) ≡ fsuc fzero → ⊥} {D = λ _ → Mb.stepK∫ k Mb.I∫.⟦ B' ⟧T fzero δ}
                  ((λ p → jF-sec (fst (Ms.I∫.⟦ fstW k ⟧o δ')) (ap fst (R.N.⟦ fstW k ⟧oᴺ δᴺ) ∙ p)) , (λ _ → ¬-isProp _ _))
        ● Π-base (eW fzero) (λ ŵ → (h∫ : Mb.∫H (fzero , ŵ) (Mb.I∫.⟦ fstW k ⟧o δ)) → Mb.I∫.⟦ B' ⟧T ((δ , (fzero , ŵ)) , h∫))
        ● Π-fib (λ ŵ' → R.homTr (R.N.⟦ fstW k ⟧oᴺ δᴺ) (λ h → Mb.I∫.⟦ B' ⟧T ((δ , R.ι (fzero , ŵ')) , h))
                                  (λ h' → Ms.I∫.⟦ B' ⟧T ((δ' , (fzero , ŵ')) , h'))
                                  (λ h' h hᴺ → ≃-sym (fst (NT.NTw t {(δ' , (fzero , ŵ')) , h'} {(δ , R.ι (fzero , ŵ')) , h}
                                                                  ((δᴺ , refl) , hᴺ)))))

      -- At related points.
      module AtPts {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
                   (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
                   {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
                   {ω' : Ms.Ω.ΩC Γ γ₂'}
                   (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
                   (c₁ : Mb.I₁.⟦ ΠW (suc k) B' ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW (suc k) B' ⟧T γ₁') where

        SIg : Mb.IΠ k {Γ} GT∫ γ∫ ≃ Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁
        SIg = Mb.SI k Bₒ GT GT∫ siLg g c₁

        SIs : Ms.IΠ k {Γ} KTs γ∫' ≃ Ms.SrcL k Bₒ (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero) γᵣ' ⊤ (λ _ → ω') c₁'
        SIs = Ms.SI k Bₒ (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero) KTs siLs g' c₁'

        RI : R.Ib.IΠ k {Γ} GT∫ γ∫ ≃ R.Is.IΠ k {Γ} KTs γ∫'
        RI = R.ResI k GT∫ KTs cK eK γ∫' γ∫ γᴺ

        OffT : Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁
             ≃ Split.Off finDec (fsuc fzero)
                         (λ y → Of.RP.RP k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁ y)
        OffT = Of.OffL k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁

        OffX : (x : Q fzero tt)
             → Mb.SrcL k Bₒ (Of.Guard k Bₒ (Of.Pl.FibLeaf k B' t x)) γᵣ ⊤ (λ _ → ω) c₁
             ≃ Split.Off finDec (fsuc fzero) (λ y → Of.RP.RP k Bₒ (Of.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁ y)
        OffX x = Of.OffL k Bₒ (Of.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁

        GA : Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁
           ≃ ((x : Q fzero tt) → Mb.SrcL k Bₒ (Of.Guard k Bₒ (Of.Pl.FibLeaf k B' t x)) γᵣ ⊤ (λ _ → ω) c₁)
        GA = Of.gather k B' t γᵣ ⊤ (λ _ → ω) c₁

        TE : Ms.SrcL k Bₒ (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero) γᵣ' ⊤ (λ _ → ω') c₁'
           ≃ ((x : Qs fzero tt) → Ms.SrcL k Bₒ (Ts.Pl.FibLeaf k B' t x) γᵣ' ⊤ (λ _ → ω') c₁')
        TE = Ts.Pl.topE k B' t γᵣ' ⊤ (λ _ → ω') c₁'

        -- The per-level equivalences.  Opaque.
        abstract
          core : Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁ ≃ Ms.SrcL k Bₒ (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero) γᵣ' ⊤ (λ _ → ω') c₁'
          core = ≃-sym SIg ● RI ● SIs

          core-β : (X : Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁) → fst core X ≡ fst SIs (fst RI (inv SIg X))
          core-β X = refl

          -- Level 0's shape.
          r0 : Split.Off finDec (fsuc fzero)
                         (λ y → Of.RP.RP k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁ y)
             ≃ Ms.SrcL k Bₒ (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero) γᵣ' ⊤ (λ _ → ω') c₁'
          r0 = ≃-sym OffT ● core

          r0-β : (T : Split.Off finDec (fsuc fzero)
                                (λ y → Of.RP.RP k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁ y))
               → fst r0 T ≡ fst core (inv OffT T)
          r0-β T = refl

          -- Level n + 1's shape: a Π over the top label.
          rS : ((x : Q fzero tt) → Split.Off finDec (fsuc fzero)
                                             (λ y → Of.RP.RP k Bₒ (Of.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁ y))
             ≃ ((x : Qs fzero tt) → Ms.SrcL k Bₒ (Ts.Pl.FibLeaf k B' t x) γᵣ' ⊤ (λ _ → ω') c₁')
          rS = Π-fib (λ x → ≃-sym (OffX x)) ● ≃-sym GA ● core ● TE

          rS-β : (T : (x : Q fzero tt) → Split.Off finDec (fsuc fzero)
                                                   (λ y → Of.RP.RP k Bₒ (Of.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁ y))
               → fst rS T ≡ fst TE (fst core (inv GA (λ x → inv (OffX x) (T x))))
          rS-β T = refl

        ------------------------------------------------------------------
        -- The graph lemma at the top-rooted words.

        κ∫g : (δ : Mb.I∫.⟦ Γ ▷W k ⟧C) → Mb.sucK∫ k Mb.I∫.⟦ B' ⟧T δ → GT∫ δ
        κ∫g δ k₀ ne ŵ h∫ = k₀ (fzero , ŵ) h∫

        κs : Ms.LeafMap k Bₒ (Ms.sucLeaf k B' (Ms.PtLeaf (suc k) t)) (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero)
        κs w₁ w₂ wᵣ L ext d₁ k₀ = k₀ fzero

        κ∫s : (δ : Ms.I∫.⟦ Γ ▷W k ⟧C) → Ms.sucK∫ k Ms.I∫.⟦ B' ⟧T δ → KTs δ
        κ∫s δ k₀ ŵ h∫ = k₀ (fzero , ŵ) h∫

        -- SI is natural in the restrictions to the root top (RS; the leaf
        -- squares hold judgmentally).
        lemG : (u : Mb.IΠ (suc k) {Γ} Mb.I∫.⟦ B' ⟧T γ∫)
             → fst SIg (Mb.IΠ-map k {Γ} κ∫g γ∫ u) ≡ Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁ (fst (Fb.SIf g c₁) u)
        lemG u = Mb.RS k Bₒ (Mb.sucLeaf k B' (Mb.PtLeaf (suc k) t)) GT (Mb.sucK∫ k Mb.I∫.⟦ B' ⟧T) GT∫
                       (Mb.sucSIL k B' (Mb.PtLeaf (suc k) t) Mb.I∫.⟦ B' ⟧T (Mb.ptSIL (suc k) t hPb)) siLg
                       (Of.κtop k B' t) κ∫g (λ w₁ w₂ wᵣ L ext ρ d₁ b → refl) g c₁ u

        lemS : (u' : Ms.IΠ (suc k) {Γ} Ms.I∫.⟦ B' ⟧T γ∫')
             → fst SIs (Ms.IΠ-map k {Γ} κ∫s γ∫' u') ≡ Ms.SrcL-map k Bₒ κs γᵣ' ⊤ (λ _ → ω') c₁' (fst (Fs.SIf g' c₁') u')
        lemS u' = Ms.RS k Bₒ (Ms.sucLeaf k B' (Ms.PtLeaf (suc k) t)) (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t) fzero)
                        (Ms.sucK∫ k Ms.I∫.⟦ B' ⟧T) KTs
                        (Ms.sucSIL k B' (Ms.PtLeaf (suc k) t) Ms.I∫.⟦ B' ⟧T (Ms.ptSIL (suc k) t hPs)) siLs κs κ∫s
                        (λ w₁ w₂ wᵣ L ext ρ d₁ b → refl) g' c₁' u'

        -- The restriction along j of the big ∫-cell's guarded top part is
        -- the small ∫-cell's top part.
        topE∫ : (u : Mb.IΠ (suc k) {Γ} Mb.I∫.⟦ B' ⟧T γ∫) (u' : Ms.IΠ (suc k) {Γ} Ms.I∫.⟦ B' ⟧T γ∫')
                (X : Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁)
              → X ≡ Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁ (fst (Fb.SIf g c₁) u)
              → Ms.SrcL-map k Bₒ κs γᵣ' ⊤ (λ _ → ω') c₁' (fst (Fs.SIf g' c₁') u') ≡ fst core X
              → fst RI (Mb.IΠ-map k {Γ} κ∫g γ∫ u) ≡ Ms.IΠ-map k {Γ} κ∫s γ∫' u'
        topE∫ u u' X hX hc =
            ap (fst RI) (sym (inv-η SIg (Mb.IΠ-map k {Γ} κ∫g γ∫ u)))
          ∙ ap (λ z → fst RI (inv SIg z)) (lemG u ∙ sym hX)
          ∙ sym (inv-η SIs (fst RI (inv SIg X)))
          ∙ ap (inv SIs) (sym (core-β X) ∙ sym hc ∙ sym (lemS u'))
          ∙ inv-η SIs (Ms.IΠ-map k {Γ} κ∫s γ∫' u')

        -- Read at related uncurried words with small root over the top.
        topN : (u : Mb.IΠ (suc k) {Γ} Mb.I∫.⟦ B' ⟧T γ∫) (u' : Ms.IΠ (suc k) {Γ} Ms.I∫.⟦ B' ⟧T γ∫')
             → fst RI (Mb.IΠ-map k {Γ} κ∫g γ∫ u) ≡ Ms.IΠ-map k {Γ} κ∫s γ∫' u'
             → (w₂ : Ws.Wd (suc k) γ∫') (w₃ : Wb.Wd (suc k) γ∫) (w₂₃ : V.WdN (suc k) γᴺ w₂ w₃)
             → fst (Ws.root (suc k) γ∫' w₂) ≡ fzero
             → R.N.⟦ B' ⟧Tᴺ (V.extN (suc k) γᴺ w₂₃) (Es.evI (suc k) Ms.I∫.⟦ B' ⟧T γ∫' u' w₂)
                                                     (Eb.evI (suc k) Mb.I∫.⟦ B' ⟧T γ∫ u w₃)
        topN u u' E (v₂ , (fsuc a , ŵ) , h₂) w₃ w₂₃ ()
        topN u u' E (v₂ , (fzero , ŵ) , h₂) (v₃ , .(R.ι (fzero , ŵ)) , h₃) (vᴺ , refl , hᴺ) refl =
          inv (snd NTh b' b) (ap (fst (fst NTh)) eq ∙ inv-ε (fst NTh) b)
          where
            NTh = NT.NTw t {(Ws.ext k γ∫' v₂ , (fzero , ŵ)) , h₂} {(Wb.ext k γ∫ v₃ , R.ι (fzero , ŵ)) , h₃}
                         ((V.extN k γᴺ vᴺ , refl) , hᴺ)

            U' = Es.evI k (Ms.sucK∫ k Ms.I∫.⟦ B' ⟧T) γ∫' u' v₂
            U  = Eb.evI k (Mb.sucK∫ k Mb.I∫.⟦ B' ⟧T) γ∫ u v₃

            b' = U' (fzero , ŵ) h₂
            b  = U (R.ι (fzero , ŵ)) h₃

            full : κ∫s (Ws.ext k γ∫' v₂) U' ≡ fst (eK (Ws.ext k γ∫' v₂) (Wb.ext k γ∫ v₃) (V.extN k γᴺ vᴺ)) (κ∫g (Wb.ext k γ∫ v₃) U)
            full = sym (Es.evI-map k κ∫s γ∫' u' v₂)
                 ∙ ap (λ z → Es.evI k KTs γ∫' z v₂) (sym E)
                 ∙ ResIev k GT∫ KTs cK eK γ∫' γ∫ γᴺ (Mb.IΠ-map k {Γ} κ∫g γ∫ u) v₂ v₃ vᴺ
                 ∙ ap (fst (eK (Ws.ext k γ∫' v₂) (Wb.ext k γ∫ v₃) (V.extN k γᴺ vᴺ))) (Eb.evI-map k κ∫g γ∫ u v₃)

            eq : b' ≡ inv (fst NTh) b
            eq = happly (happly full ŵ) h₂
               ∙ R.homTr-β (R.N.⟦ fstW k ⟧oᴺ (V.extN k γᴺ vᴺ))
                           (λ h → Mb.I∫.⟦ B' ⟧T ((Wb.ext k γ∫ v₃ , R.ι (fzero , ŵ)) , h))
                           (λ h' → Ms.I∫.⟦ B' ⟧T ((Ws.ext k γ∫' v₂ , (fzero , ŵ)) , h'))
                           (λ h' h hᴺ → ≃-sym (fst (NT.NTw t {(Ws.ext k γ∫' v₂ , (fzero , ŵ)) , h'}
                                                           {(Wb.ext k γ∫ v₃ , R.ι (fzero , ŵ)) , h}
                                                           ((V.extN k γᴺ vᴺ , refl) , hᴺ))))
                           (λ h → U (R.ι (fzero , ŵ)) h) h₂ h₃ hᴺ

        -- At the ∫-partners of pointwise cells.
        nrelC : (c : Mb.SrcL (suc k) B' (Mb.PtLeaf (suc k) t) γᵣ ⊤ (λ _ → ω) c₁)
                (c' : Ms.SrcL (suc k) B' (Ms.PtLeaf (suc k) t) γᵣ' ⊤ (λ _ → ω') c₁')
                (X : Mb.SrcL k Bₒ GT γᵣ ⊤ (λ _ → ω) c₁)
              → X ≡ Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁ c
              → fst (Ms.SrcL-Π k Bₒ (Fin (suc n)) (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t)) γᵣ' ⊤ (λ _ → ω') c₁') c' fzero
                ≡ fst core X
              → TopS (suc k) B' γᴺ (Ms.partT (suc k) t (hPsT {Γ} {suc k} {B'} t it) g' c₁' c')
                                   (Mb.partT (suc k) t (hPbT {Γ} {suc k} {B'} t it) g c₁ c)
        nrelC c c' X hX hc w₂ w₃ w₂₃ tz =
          tr (λ z → R.N.⟦ B' ⟧Tᴺ (V.extN (suc k) γᴺ w₂₃) z (Wb.ev (suc k) B' γ∫ C w₃)) (sym (Es.evIE (suc k) B' γ∫' C' w₂))
             (tr (λ z → R.N.⟦ B' ⟧Tᴺ (V.extN (suc k) γᴺ w₂₃) (Es.evI (suc k) Ms.I∫.⟦ B' ⟧T γ∫' u' w₂) z)
                 (sym (Eb.evIE (suc k) B' γ∫ C w₃))
                 (topN u u' (topE∫ u u' X (hX ∙ ap (Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁) (sym eu))
                                         (ap (Ms.SrcL-map k Bₒ κs γᵣ' ⊤ (λ _ → ω') c₁') eu'
                                          ∙ sym (Ms.SrcL-Π-fwd k Bₒ (Fin (suc n)) (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t))
                                                               γᵣ' ⊤ (λ _ → ω') c₁' c' fzero)
                                          ∙ hc))
                       w₂ w₃ w₂₃ tz))
          where
            C  = Mb.partT (suc k) t (hPbT {Γ} {suc k} {B'} t it) g c₁ c
            C' = Ms.partT (suc k) t (hPsT {Γ} {suc k} {B'} t it) g' c₁' c'
            u  = fst (Mb.IΠE (suc k) B' γ∫) C
            u' = fst (Ms.IΠE (suc k) B' γ∫') C'

            eu : fst (Fb.SIf g c₁) u ≡ c
            eu = ap (λ z → fst (Fb.SIf g c₁) (fst (Mb.IΠE (suc k) B' γ∫) z)) (PFb.partT-βF k B' t hPb (λ y → y) g c₁ c)
               ∙ ap (fst (Fb.SIf g c₁)) (inv-ε (Mb.IΠE (suc k) B' γ∫) (inv (Fb.SIf g c₁) c))
               ∙ inv-ε (Fb.SIf g c₁) c

            eu' : fst (Fs.SIf g' c₁') u' ≡ c'
            eu' = ap (λ z → fst (Fs.SIf g' c₁') (fst (Ms.IΠE (suc k) B' γ∫') z)) (PFs.partT-βF k B' t hPs (λ y → y) g' c₁' c')
                ∙ ap (fst (Fs.SIf g' c₁')) (inv-ε (Ms.IΠE (suc k) B' γ∫') (inv (Fs.SIf g' c₁') c'))
                ∙ inv-ε (Fs.SIf g' c₁') c'

        -- Level 0's shape: T is Assembly.SecondObject's TopR of the cell's
        -- top part.
        nrel0 : (c : Mb.SrcL (suc k) B' (Mb.PtLeaf (suc k) t) γᵣ ⊤ (λ _ → ω) c₁)
                (c' : Ms.SrcL (suc k) B' (Ms.PtLeaf (suc k) t) γᵣ' ⊤ (λ _ → ω') c₁')
                (T : Split.Off finDec (fsuc fzero)
                               (λ y → Of.RP.RP k Bₒ (Mb.RootLeaf k B' (Mb.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁ y))
              → T ≡ fst OffT (Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁ c)
              → fst (Ms.SrcL-Π k Bₒ (Fin (suc n)) (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t)) γᵣ' ⊤ (λ _ → ω') c₁') c' fzero
                ≡ fst r0 T
              → TopS (suc k) B' γᴺ (Ms.partT (suc k) t (hPsT {Γ} {suc k} {B'} t it) g' c₁' c')
                                   (Mb.partT (suc k) t (hPbT {Γ} {suc k} {B'} t it) g c₁ c)
        nrel0 c c' T hT h = nrelC c c' (inv OffT T) (ap (inv OffT) hT ∙ inv-η OffT _) (h ∙ r0-β T)

        -- Level n + 1's shape.
        nrelS : (c : Mb.SrcL (suc k) B' (Mb.PtLeaf (suc k) t) γᵣ ⊤ (λ _ → ω) c₁)
                (c' : Ms.SrcL (suc k) B' (Ms.PtLeaf (suc k) t) γᵣ' ⊤ (λ _ → ω') c₁')
                (T : (x : Q fzero tt) → Split.Off finDec (fsuc fzero)
                                                  (λ y → Of.RP.RP k Bₒ (Of.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁ y))
              → ((x : Q fzero tt) (y : Fin (suc (suc n))) (ne : y ≡ fsuc fzero → ⊥)
                 → T x y ne ≡ fst (OffX x) (fst GA (Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁ c) x) y ne)
              → fst TE (fst (Ms.SrcL-Π k Bₒ (Fin (suc n)) (Ms.RootLeaf k B' (Ms.PtLeaf (suc k) t)) γᵣ' ⊤ (λ _ → ω') c₁') c' fzero)
                ≡ fst rS T
              → TopS (suc k) B' γᴺ (Ms.partT (suc k) t (hPsT {Γ} {suc k} {B'} t it) g' c₁' c')
                                   (Mb.partT (suc k) t (hPbT {Γ} {suc k} {B'} t it) g c₁ c)
        nrelS c c' T hT h =
          nrelC c c' X hX
            (sym (inv-η TE _) ∙ ap (inv TE) (h ∙ rS-β T) ∙ inv-η TE _)
          where
            X = inv GA (λ x → inv (OffX x) (T x))

            hX : X ≡ Mb.SrcL-map k Bₒ (Of.κtop k B' t) γᵣ ⊤ (λ _ → ω) c₁ c
            hX = ap (inv GA) (funext (λ x → ap (inv (OffX x)) (funext (λ y → funext (λ ne → hT x y ne))) ∙ inv-η (OffX x) _))
               ∙ inv-η GA _

    ----------------------------------------------------------------------
    -- Generic in the word length K: at
    -- K = Lvl.m (tower i) the conclusion is spelled as the tower's.

    module _ {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
             {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
             (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
             {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
             {ω' : Ms.Ω.ΩC Γ γ₂'}
             (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
             (c₁ : Mb.I₁.⟦ ΠW K B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW K B ⟧T γ₁')
             (c : Mb.SrcL K B (Mb.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁)
             (c' : Ms.SrcL K B (Ms.PtLeaf K t) γᵣ' ⊤ (λ _ → ω') c₁') where

      TopN : Set
      TopN = TopS K B γᴺ (Ms.partT K t (hPsT {Γ} {K} {B} t it) g' c₁' c') (Mb.partT K t (hPbT {Γ} {K} {B} t it) g c₁ c)

    Hyp0 : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
           {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
           (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
           {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
           {ω' : Ms.Ω.ΩC Γ γ₂'}
           (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
           (c₁ : Mb.I₁.⟦ ΠW K B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW K B ⟧T γ₁')
         → Mb.SrcL K B (Mb.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁ → Ms.SrcL K B (Ms.PtLeaf K t) γᵣ' ⊤ (λ _ → ω') c₁' → Set
    Hyp0 zero    B t it g g' γᴺ c₁ c₁' c c' = ⊥
    Hyp0 (suc k) B t it {γᵣ = γᵣ} {ω} g {γᵣ' = γᵣ'} {ω'} g' γᴺ c₁ c₁' c c' =
      Σ (Split.Off finDec (fsuc fzero)
                   (λ y → Of.RP.RP k (Lev.Bₒ k B t it) (Mb.RootLeaf k B (Mb.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁ y))
        (λ T → (T ≡ fst (Lev.AtPts.OffT k B t it g g' γᴺ c₁ c₁')
                        (Mb.SrcL-map k (Lev.Bₒ k B t it) (Of.κtop k B t) γᵣ ⊤ (λ _ → ω) c₁ c))
             × (fst (Ms.SrcL-Π k (Lev.Bₒ k B t it) (Fin (suc n)) (Ms.RootLeaf k B (Ms.PtLeaf (suc k) t)) γᵣ' ⊤ (λ _ → ω') c₁')
                    c' fzero
                ≡ fst (Lev.AtPts.r0 k B t it g g' γᴺ c₁ c₁') T))

    nrel0M : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
             {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
             (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
             {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
             {ω' : Ms.Ω.ΩC Γ γ₂'}
             (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
             (c₁ : Mb.I₁.⟦ ΠW K B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW K B ⟧T γ₁')
             (c : Mb.SrcL K B (Mb.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁) (c' : Ms.SrcL K B (Ms.PtLeaf K t) γᵣ' ⊤ (λ _ → ω') c₁')
           → Hyp0 K B t it g g' γᴺ c₁ c₁' c c' → TopN K B t it g g' γᴺ c₁ c₁' c c'
    nrel0M zero    B t it g g' γᴺ c₁ c₁' c c' ()
    nrel0M (suc k) B t it g g' γᴺ c₁ c₁' c c' (T , hT , h) = Lev.AtPts.nrel0 k B t it g g' γᴺ c₁ c₁' c c' T hT h

    HypS : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
           {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
           (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
           {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
           {ω' : Ms.Ω.ΩC Γ γ₂'}
           (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
           (c₁ : Mb.I₁.⟦ ΠW K B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW K B ⟧T γ₁')
         → Mb.SrcL K B (Mb.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁ → Ms.SrcL K B (Ms.PtLeaf K t) γᵣ' ⊤ (λ _ → ω') c₁' → Set
    HypS zero    B t it g g' γᴺ c₁ c₁' c c' = ⊥
    HypS (suc k) B t it {γᵣ = γᵣ} {ω} g {γᵣ' = γᵣ'} {ω'} g' γᴺ c₁ c₁' c c' =
      Σ ((x : Q fzero tt) → Split.Off finDec (fsuc fzero)
                                      (λ y → Of.RP.RP k (Lev.Bₒ k B t it) (Of.Pl.FibLeaf k B t x) γᵣ ⊤ (λ _ → ω) c₁ y))
        (λ T → ((x : Q fzero tt) (y : Fin (suc (suc n))) (ne : y ≡ fsuc fzero → ⊥)
                → T x y ne ≡ fst (Lev.AtPts.OffX k B t it g g' γᴺ c₁ c₁' x)
                                 (fst (Lev.AtPts.GA k B t it g g' γᴺ c₁ c₁')
                                      (Mb.SrcL-map k (Lev.Bₒ k B t it) (Of.κtop k B t) γᵣ ⊤ (λ _ → ω) c₁ c) x) y ne)
             × (fst (Lev.AtPts.TE k B t it g g' γᴺ c₁ c₁')
                    (fst (Ms.SrcL-Π k (Lev.Bₒ k B t it) (Fin (suc n)) (Ms.RootLeaf k B (Ms.PtLeaf (suc k) t)) γᵣ' ⊤ (λ _ → ω') c₁')
                         c' fzero)
                ≡ fst (Lev.AtPts.rS k B t it g g' γᴺ c₁ c₁') T))

    nrelSM : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
             {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
             (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
             {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
             {ω' : Ms.Ω.ΩC Γ γ₂'}
             (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
             (c₁ : Mb.I₁.⟦ ΠW K B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW K B ⟧T γ₁')
             (c : Mb.SrcL K B (Mb.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁) (c' : Ms.SrcL K B (Ms.PtLeaf K t) γᵣ' ⊤ (λ _ → ω') c₁')
           → HypS K B t it g g' γᴺ c₁ c₁' c c' → TopN K B t it g g' γᴺ c₁ c₁' c c'
    nrelSM zero    B t it g g' γᴺ c₁ c₁' c c' ()
    nrelSM (suc k) B t it g g' γᴺ c₁ c₁' c c' (T , hT , h) = Lev.AtPts.nrelS k B t it g g' γᴺ c₁ c₁' c c' T hT h

    ----------------------------------------------------------------------
    -- The inputs: the ∫-partners of a level's points, with the bridge
    -- relations, NatI-related along j (RestParts.Tower's Inv, along ResJ).

    cpeB : (i : ℕᵉ) (g : Bb.G i) → Tb.Pc i g → Mb.⟦ Γₖ i ⟧Cᴿ (fst g) (fst (snd g))
    cpeB i g π = fst (Mb.CPE i {fst g} {fst (snd g)} {snd (snd g)}) π

    cpeS : (i : ℕᵉ) (g : Bs.G i) → Ts.Pc i g → Ms.⟦ Γₖ i ⟧Cᴿ (fst g) (fst (snd g))
    cpeS i g λ' = fst (Ms.CPE i {fst g} {fst (snd g)} {snd (snd g)}) λ'

    Inv : (i : ℕᵉ) (gb : Bb.G i) (gs : Bs.G i) → Tb.Pc i gb → Ts.Pc i gs → Set
    Inv i gb gs π λ' =
      Σ (Σ (Mb.I∫.⟦ Γₖ i ⟧C) (λ γ∫ → Mb.𝔅C (Γₖ i) γ∫ (fst gb) (fst (snd gb)) (cpeB i gb π) (snd (snd gb)))) (λ Pb →
      Σ (Σ (Ms.I∫.⟦ Γₖ i ⟧C) (λ γ∫' → Ms.𝔅C (Γₖ i) γ∫' (fst gs) (fst (snd gs)) (cpeS i gs λ') (snd (snd gs)))) (λ Ps →
        R.N.⟦ Γₖ i ⟧Cᴺ (fst Ps) (fst Pb)))

    retB : (i : ℕᵉ) (gb : Bb.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) {γ∫ : Mb.I∫.⟦ Γₖ i ⟧C}
         → Mb.𝔅C (Γₖ i) γ∫ (fst (Bb.pr i gb)) (fst (snd (Bb.pr i gb))) (cpeB i (Bb.pr i gb) π) (snd (snd (Bb.pr i gb)))
         → Mb.𝔅C (Γₖ i) γ∫ (fst (fst gb)) (fst (fst (snd gb)))
                  (fst (Mb.CPE i {fst (fst gb)} {fst (fst (snd gb))} {fst (snd (snd gb))}) π) (fst (snd (snd gb)))
    retB i gb π g = g

    retS : (i : ℕᵉ) (gs : Bs.G (suc i)) (λ' : Ts.Pc i (Bs.pr i gs)) {γ∫ : Ms.I∫.⟦ Γₖ i ⟧C}
         → Ms.𝔅C (Γₖ i) γ∫ (fst (Bs.pr i gs)) (fst (snd (Bs.pr i gs))) (cpeS i (Bs.pr i gs) λ') (snd (snd (Bs.pr i gs)))
         → Ms.𝔅C (Γₖ i) γ∫ (fst (fst gs)) (fst (fst (snd gs)))
                  (fst (Ms.CPE i {fst (fst gs)} {fst (fst (snd gs))} {fst (snd (snd gs))}) λ') (fst (snd (snd gs)))
    retS i gs λ' g = g

    ----------------------------------------------------------------------
    -- R1lev₂: the second peel's rest part at each level (the only
    -- definitions by cases on the level, with nrelTopK).

    R1lev₂ : (i : ℕᵉ) (gb : Bb.G (suc i)) (gs : Bs.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) (λ' : Ts.Pc i (Bs.pr i gs))
           → Inv i (Bb.pr i gb) (Bs.pr i gs) π λ' → S2.TopR i gb π ≃ Ts.Top i gs λ'
    R1lev₂ zero    gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ) =
      Lev.AtPts.r0 {Γₖ zero} zero (Lvl.B (tower zero)) (NC.bodyTw zero) (bodyIdTop zero)
                   (retB zero gb π g) (retS zero gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs))
    R1lev₂ (suc i) gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ) =
      Lev.AtPts.rS {Γₖ (suc i)} (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (bodyIdTop (suc i))
                   (retB (suc i) gb π g) (retS (suc i) gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs))

    -- Its graph lemma: if a small cell's top part is R1lev₂ of a big
    -- cell's TopR, their ∫-partners are NatI-related at the top-rooted
    -- words.
    nrelTopK : (i : ℕᵉ) (gb : Bb.G (suc i)) (gs : Bs.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) (λ' : Ts.Pc i (Bs.pr i gs))
               (γ∫ : Mb.I∫.⟦ Γₖ i ⟧C)
               (g : Mb.𝔅C (Γₖ i) γ∫ (fst (Bb.pr i gb)) (fst (snd (Bb.pr i gb))) (cpeB i (Bb.pr i gb) π) (snd (snd (Bb.pr i gb))))
               (γ∫' : Ms.I∫.⟦ Γₖ i ⟧C)
               (g' : Ms.𝔅C (Γₖ i) γ∫' (fst (Bs.pr i gs)) (fst (snd (Bs.pr i gs))) (cpeS i (Bs.pr i gs) λ') (snd (snd (Bs.pr i gs))))
               (γᴺ : R.N.⟦ Γₖ i ⟧Cᴺ γ∫' γ∫)
               (c : Tb.Ac i gb π) (c' : Ts.Ac i gs λ')
             → fst (fst (Ts.spl i gs λ') c')
               ≡ fst (R1lev₂ i gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ)) (snd (fst (S2.sec2 i gb π) (fst (fst (Tb.spl i gb π) c))))
             → TopN (Lvl.m (tower i)) (Lvl.B (tower i)) (NC.bodyTw i) (bodyIdTop i)
                    (retB i gb π g) (retS i gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs)) c c'
    nrelTopK zero    gb gs π λ' γ∫ g γ∫' g' γᴺ c c' h =
      nrel0M (Lvl.m (tower zero)) (Lvl.B (tower zero)) (NC.bodyTw zero) (bodyIdTop zero)
             (retB zero gb π g) (retS zero gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs)) c c'
             ( snd (fst (S2.sec2 zero gb π) (fst (fst (Tb.spl zero gb π) c)))
             , Of.claim0 (Lvl.B (tower zero)) (NC.bodyTw zero) (Tb.cpe zero gb π) ⊤ (λ _ → fst (snd (snd gb))) (snd (fst gb)) c
             , h)
    nrelTopK (suc i) gb gs π λ' γ∫ g γ∫' g' γᴺ c c' h =
      nrelSM (Lvl.m (tower (suc i))) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (bodyIdTop (suc i))
             (retB (suc i) gb π g) (retS (suc i) gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs)) c c'
             ( snd (fst (S2.sec2 (suc i) gb π) (fst (fst (Tb.spl (suc i) gb π) c)))
             , Of.claimS (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (Tb.cpe (suc i) gb π) ⊤
                         (λ _ → fst (snd (snd gb))) (snd (fst gb)) c
             , h)
