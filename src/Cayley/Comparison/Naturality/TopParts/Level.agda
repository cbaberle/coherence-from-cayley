{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (R2) at one level: the top part of the big model is the product, over the
-- top simplices, of the top parts of their cones, given relations between
-- the points below it.
--
-- The top part of a level is its part at the words that start at the top
-- object.  The ∫-partner of a cell is the related cell over the category of
-- elements (Elements.Main).
--
-- At big data X, F, φ (the big tower Tb, the ⊤ towers T⊤ at the top
-- simplices x, ι_x : ∫F⊤x → ∫F, all TopParts.Inclusion's), at a level's
-- points with their ∫-partners and, for every x, an Nx-relation between the
-- ⊤ partner at x and the big one:
--
--   Unc.uncE   an ∫-cell is a function on Squares.Division's uncurried words
--              (forward map evI); swapE, swapEv: a Π inside the leaf
--              moves outside IΠ;
--   ResXev     TopParts.Words's restriction along ι_x, read at related
--              uncurried words (as Squares.RestLevel's ResIev);
--   R2lev i    the top part of the big level i is the product over x of
--              the ⊤ top parts:
--                core = SI⁻¹ (big, root fzero) ● swapE (the top label
--                       outermost) ● Π x (ResX at x ● SI (⊤ at x, root
--                       fzero)),
--                level 0      core,
--                level n + 1  topE⁻¹ ● core ● Π x topE (the ⊤ model's
--                             top label is ⊤);
--   nrelTopK i the graph lemma: if the ⊤ cell's top part at x is
--              R2lev of the big cell's, their ∫-partners (partT) are
--              Nx-related at every pair of related words whose ⊤ root is
--              the top, in Squares.Division's uncurried form (TopS:
--              Div.AtCell's `top` argument after notImTop).  As
--              Squares.RestLevel's nrelTopK: two RS naturalities, core-β,
--              ResXev, homEX-β and NTx.NTw.
--
-- The models are applied directly at the towers' arguments (MbX, Mb⊤:
-- AtModel; PFX, PF⊤: PartF; TlX, Tl⊤: Tele; BbX: Base): the junction
-- of partT-β with Full.SIf through TopParts.Inclusion's tower copies costs
-- over 100 s and 12 GB, at direct applications nothing.  The ∫-partners use
-- the towers' own proofs that the bodies are propositions (Tb.hPbT, T⊤.hPbT;
-- module copies at the same arguments as the (R1) towers'). The definitions
-- by cases on the level are R2lev and nrelTopK only; everything else is
-- generic in the word length.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)

module Cayley.Comparison.Naturality.TopParts.Level (j₀ : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.SetValuedCoordinates using (IdTop ; bodyIdTop)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π⊥-contr)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)
open import Cayley.Comparison.Naturality.Squares.Division using (module Words ; module WordsN)
open import Cayley.Comparison.Naturality.Squares.RestWords using (module EvW)
open import Cayley.Comparison.Naturality.RestParts.Spelling using (module PartF)
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; finDec)
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X
import Cayley.Comparison.Naturality.TopParts.Words as RRes
open import Cayley.Comparison.Naturality.RestParts.Main j₀ using (noInB)

------------------------------------------------------------------------
-- Generic lemmas.

isEquiv-~ : {A B : Set} (e : A ≃ B) (g : A → B) → ((a : A) → fst e a ≡ g a) → isEquiv g
isEquiv-~ e g H = qinv→isEquiv (inv e) (λ a → ap (inv e) (sym (H a)) ∙ inv-η e a) (λ b → sym (H (inv e b)) ∙ inv-ε e b)

cΠ⊤ : {A : Set} → A ≃ ((u : ⊤) → A)
cΠ⊤ = (λ a u → a) , qinv→isEquiv (λ f → f tt) (λ _ → refl) (λ _ → refl)

-- ∫-cells as functions on uncurried words.
module Unc {O : Set} (H : O → O → Set) (m : (a b c : O) → H b c → H a b → H a c) where

  open Interp H m
  open IPi H m
  open Words H m
  open EvW H m

  uncI : (k : ℕᵉ) {Γ : Con} (K : ⟦ Γ ▷W k ⟧C → Set) (γ : ⟦ Γ ⟧C) → isEquiv (evI k K γ)
  uncI zero    K γ = qinv→isEquiv (λ v a b c g f → v (a , b , c , g , f)) (λ _ → refl) (λ _ → refl)
  uncI (suc k) {Γ} K γ =
    isEquiv-~ ((evI k K' γ , uncI k K' γ) ● cur) (evI (suc k) K γ) (λ _ → refl)
    where
      K' : ⟦ Γ ▷W k ⟧C → Set
      K' δ = (x : O) (h : H x (⟦ fstW k ⟧o δ)) → K ((δ , x) , h)

      cur : ((w : Wd k γ) → K' (ext k γ w)) ≃ ((w : Wd (suc k) γ) → K (ext (suc k) γ w))
      cur = (λ v w → v (fst w) (fst (snd w)) (snd (snd w)))
          , qinv→isEquiv (λ v w x h → v (w , x , h)) (λ _ → refl) (λ _ → refl)

  uncE : (k : ℕᵉ) {Γ : Con} (K : ⟦ Γ ▷W k ⟧C → Set) (γ : ⟦ Γ ⟧C) → IΠ k {Γ} K γ ≃ ((w : Wd k γ) → K (ext k γ w))
  uncE k K γ = evI k K γ , uncI k K γ

  -- A Π inside the leaf, moved outside.
  swapE : (k : ℕᵉ) {Γ : Con} {A : Set} (P : A → ⟦ Γ ▷W k ⟧C → Set) (γ : ⟦ Γ ⟧C)
        → IΠ k {Γ} (λ δ → (a : A) → P a δ) γ ≃ ((a : A) → IΠ k {Γ} (P a) γ)
  swapE k {Γ} {A} P γ =
      uncE k (λ δ → (a : A) → P a δ) γ
    ● ((λ v a w → v w a) , qinv→isEquiv (λ v w a → v a w) (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ a → ≃-sym (uncE k (P a) γ))

  swapEv : (k : ℕᵉ) {Γ : Con} {A : Set} (P : A → ⟦ Γ ▷W k ⟧C → Set) (γ : ⟦ Γ ⟧C)
           (u : IΠ k {Γ} (λ δ → (a : A) → P a δ) γ) (a : A) (w : Wd k γ)
         → evI k (P a) γ (fst (swapE k P γ) u a) w ≡ evI k (λ δ → (a : A) → P a δ) γ u w a
  swapEv k P γ u a w = happly (inv-ε (uncE k (P a) γ) (λ w' → evI k (λ δ → (a : _) → P a δ) γ u w' a)) w

------------------------------------------------------------------------
-- At big data X, F, φ.

module X0 = R2X j₀
open X0 using (module Sp ; module Gn ; module Mo)

M : ℕ
M = X0.PH.M

module AtX (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
           (nI : X fzero → (a : Ob (suc M)) → Gn.Gr a fzero → ⊥) where

  open X0.AtX X F φ nI

  -- The big model, applied directly at the big tower's arguments:
  -- comparing SI, SIL or partT spellings through the tower's module
  -- copies (TopParts.Inclusion's Tb) is ruinous (over 100 s and 12 GB per
  -- junction), at direct applications it is free.
  module MbX = AtModel Sp.B.Δ≤ Sp.B.Δ≤-comp (Mo.Qof X) F φ
  module PFX = PartF Sp.B.Δ≤ Sp.B.Δ≤-comp (Mo.Qof X) F φ
  module TlX = Tele (Fin (suc (suc M))) Sp.B.Δ≤ Sp.B.Δ≤-comp (Mo.Qof X) F φ finDec fzero
  module BbX = Base (Fin (suc (suc M))) Sp.B.Δ≤ Sp.B.Δ≤-comp (Mo.Qof X)

  module UX  = Unc MbX.∫H MbX.∫m
  module EX  = EvW MbX.∫H MbX.∫m
  module WX  = Words MbX.∫H MbX.∫m

  -- RestParts.Tower.Tower's cpeB and retB, at the direct application.
  cpeX : (i : ℕᵉ) (g : BbX.G i) → TlX.Pc i g → MbX.⟦ Γₖ i ⟧Cᴿ (fst g) (fst (snd g))
  cpeX i g π = fst (MbX.CPE i {fst g} {fst (snd g)} {snd (snd g)}) π

  retX : (i : ℕᵉ) (gb : BbX.G (suc i)) (π : TlX.Pc i (BbX.pr i gb)) {γ∫ : MbX.I∫.⟦ Γₖ i ⟧C}
       → MbX.𝔅C (Γₖ i) γ∫ (fst (BbX.pr i gb)) (fst (snd (BbX.pr i gb))) (cpeX i (BbX.pr i gb) π) (snd (snd (BbX.pr i gb)))
       → MbX.𝔅C (Γₖ i) γ∫ (fst (fst gb)) (fst (fst (snd gb)))
                 (fst (MbX.CPE i {fst (fst gb)} {fst (fst (snd gb))} {fst (snd (snd gb))}) π) (fst (snd (snd gb)))
  retX i gb π g = g

  -- ⊤ data shared by every top simplex (the ⊤ base does not depend on x).
  module B⊤ = A.B⊤

  ----------------------------------------------------------------------
  -- At a top simplex x.

  module AtX₁ (x : X fzero) where

    open AtTop x public

    -- The ⊤ model at x, applied directly (as MbX).
    module Mb⊤ = AtModel Gn.Gr Gn.Gr-comp A.Q⊤ (A.FT (Sp.rFt X F x)) (A.φT (Sp.rFt X F x) (Sp.rφt X F φ x))
    module PF⊤ = PartF Gn.Gr Gn.Gr-comp A.Q⊤ (A.FT (Sp.rFt X F x)) (A.φT (Sp.rFt X F x) (Sp.rφt X F φ x))
    module Tl⊤ = Tele (Ob (suc M)) Gn.Gr Gn.Gr-comp A.Q⊤ (A.FT (Sp.rFt X F x)) (A.φT (Sp.rFt X F x) (Sp.rφt X F φ x))
                      finDec fzero

    module E⊤  = EvW Mb⊤.∫H Mb⊤.∫m
    module W⊤  = Words Mb⊤.∫H Mb⊤.∫m
    module V   = WordsN ιx Mb⊤.∫H MbX.∫H Mb⊤.∫m MbX.∫m Sx Smx

    cpe⊤ : (i : ℕᵉ) (g : B⊤.G i) → Tl⊤.Pc i g → Mb⊤.⟦ Γₖ i ⟧Cᴿ (fst g) (fst (snd g))
    cpe⊤ i g π = fst (Mb⊤.CPE i {fst g} {fst (snd g)} {snd (snd g)}) π

    ret⊤ : (i : ℕᵉ) (gb : B⊤.G (suc i)) (π : Tl⊤.Pc i (B⊤.pr i gb)) {γ∫ : Mb⊤.I∫.⟦ Γₖ i ⟧C}
         → Mb⊤.𝔅C (Γₖ i) γ∫ (fst (B⊤.pr i gb)) (fst (snd (B⊤.pr i gb))) (cpe⊤ i (B⊤.pr i gb) π) (snd (snd (B⊤.pr i gb)))
         → Mb⊤.𝔅C (Γₖ i) γ∫ (fst (fst gb)) (fst (fst (snd gb)))
                   (fst (Mb⊤.CPE i {fst (fst gb)} {fst (fst (snd gb))} {fst (snd (snd gb))}) π) (fst (snd (snd gb)))
    ret⊤ i gb π g = g

    -- The restriction along ι_x, and its pieces (TopParts.Words).
    ResX : (j : ℕᵉ) {Γ : Con} (Kb : MbX.I∫.⟦ Γ ▷W j ⟧C → Set) (K⊤ : Mb⊤.I∫.⟦ Γ ▷W j ⟧C → Set)
         → Tb.R.Cond {Γ} j Kb
         → ((δ⊤ : Mb⊤.I∫.⟦ Γ ▷W j ⟧C) (δ : MbX.I∫.⟦ Γ ▷W j ⟧C) → Nx.⟦ Γ ▷W j ⟧Cᴺ δ⊤ δ → Kb δ ≃ K⊤ δ⊤)
         → (γ⊤ : Mb⊤.I∫.⟦ Γ ⟧C) (γ : MbX.I∫.⟦ Γ ⟧C) → Nx.⟦ Γ ⟧Cᴺ γ⊤ γ
         → MbX.IΠ j {Γ} Kb γ ≃ Mb⊤.IΠ j {Γ} K⊤ γ⊤
    ResX j {Γ} = RRes.AtX.AtX₁.ResX j₀ X F φ nI x j {Γ}

    -- ResX read at related uncurried words.
    ResXev : (k : ℕᵉ) {Γ : Con} (Kb : MbX.I∫.⟦ Γ ▷W k ⟧C → Set) (K⊤ : Mb⊤.I∫.⟦ Γ ▷W k ⟧C → Set)
             (cb : Tb.R.Cond {Γ} k Kb)
             (eK : (δ⊤ : Mb⊤.I∫.⟦ Γ ▷W k ⟧C) (δ : MbX.I∫.⟦ Γ ▷W k ⟧C) → Nx.⟦ Γ ▷W k ⟧Cᴺ δ⊤ δ → Kb δ ≃ K⊤ δ⊤)
             (γ⊤ : Mb⊤.I∫.⟦ Γ ⟧C) (γ : MbX.I∫.⟦ Γ ⟧C) (γᴺ : Nx.⟦ Γ ⟧Cᴺ γ⊤ γ) (u : MbX.IΠ k {Γ} Kb γ)
             (w⊤ : W⊤.Wd k γ⊤) (w : WX.Wd k γ) (wᴺ : V.WdN k γᴺ w⊤ w)
           → E⊤.evI k K⊤ γ⊤ (fst (ResX k {Γ} Kb K⊤ cb eK γ⊤ γ γᴺ) u) w⊤
             ≡ fst (eK (W⊤.ext k γ⊤ w⊤) (WX.ext k γ w) (V.extN k γᴺ wᴺ)) (EX.evI k Kb γ u w)
    ResXev zero Kb K⊤ cb eK γ⊤ γ γᴺ u (a , b , c , g , f)
           (.(ιx a) , .(ιx b) , .(ιx c) , .(fst (eHx b c) g) , .(fst (eHx a b) f))
           (refl , refl , refl , refl , refl) = refl
    ResXev (suc j) {Γ} Kb K⊤ cb eK γ⊤ γ γᴺ u (w⊤ , y⊤ , h⊤) (w , .(ιx y⊤) , h) (wᴺ , refl , hᴺ) =
        happly (happly (ResXev j (Tb.R.sucKb j Kb) (T⊤.R.sucKb j K⊤) (Tb.R.sucCond j Kb cb)
                               (RRes.AtX.AtX₁.sucLeafX j₀ X F φ nI x j Kb K⊤ cb eK)
                               γ⊤ γ γᴺ u w⊤ w wᴺ) y⊤) h⊤
      ∙ happly (RRes.AtX.AtX₁.sucLeafX-β j₀ X F φ nI x j Kb K⊤ cb eK (W⊤.ext j γ⊤ w⊤) (WX.ext j γ w) (V.extN j γᴺ wᴺ)
                                          (EX.evI j (Tb.R.sucKb j Kb) γ u w) y⊤) h⊤
      ∙ RRes.AtX.AtX₁.homEX-β j₀ X F φ nI x {y⊤} {Mb⊤.I∫.⟦ fstW j ⟧o (W⊤.ext j γ⊤ w⊤)} {MbX.I∫.⟦ fstW j ⟧o (WX.ext j γ w)}
          (Nx.⟦ fstW j ⟧oᴺ (V.extN j γᴺ wᴺ))
          (λ h' → Kb ((WX.ext j γ w , ιx y⊤) , h')) (λ h⊤' → K⊤ ((W⊤.ext j γ⊤ w⊤ , y⊤) , h⊤'))
          (λ h⊤' h' hᴺ' → eK ((W⊤.ext j γ⊤ w⊤ , y⊤) , h⊤') ((WX.ext j γ w , ιx y⊤) , h') ((V.extN j γᴺ wᴺ , refl) , hᴺ'))
          (EX.evI j (Tb.R.sucKb j Kb) γ u w (ιx y⊤)) h⊤ h hᴺ

    -- A level's ⊤ point at x: its ∫-partner with the bridge relation,
    -- Nx-related to the big partner (the invariant's data at x).
    DataL : (i : ℕᵉ) (gb⊤ : B⊤.G i) → Tl⊤.Pc i gb⊤ → MbX.I∫.⟦ Γₖ i ⟧C → Set
    DataL i gb⊤ π⊤ γ∫ =
      Σ (Σ (Mb⊤.I∫.⟦ Γₖ i ⟧C) (λ γ∫' → Mb⊤.𝔅C (Γₖ i) γ∫' (fst gb⊤) (fst (snd gb⊤)) (cpe⊤ i gb⊤ π⊤) (snd (snd gb⊤))))
        (λ P → Nx.⟦ Γₖ i ⟧Cᴺ (fst P) γ∫)

    -- The same at any context, with the relational point as a component.
    Data : {Γ : Con} → B⊤.I₁.⟦ Γ ⟧C → (γ₂' : B⊤.I₂.⟦ Γ ⟧C) → B⊤.Ω.ΩC Γ γ₂' → MbX.I∫.⟦ Γ ⟧C → Set
    Data {Γ} γ₁' γ₂' ω' γ∫ =
      Σ (Mb⊤.⟦ Γ ⟧Cᴿ γ₁' γ₂') (λ γᵣ' →
      Σ (Σ (Mb⊤.I∫.⟦ Γ ⟧C) (λ γ∫' → Mb⊤.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω')) (λ P →
        Nx.⟦ Γ ⟧Cᴺ (fst P) γ∫))

    -- One level up, spelled as the ⊤ Tele's Top spells the relational
    -- point (ret⊤, as RestParts.Tower's R1lev).
    toD : (i : ℕᵉ) (gb⊤ : B⊤.G (suc i)) (π⊤ : Tl⊤.Pc i (B⊤.pr i gb⊤)) {γ∫ : MbX.I∫.⟦ Γₖ i ⟧C}
        → DataL i (B⊤.pr i gb⊤) π⊤ γ∫
        → Data {Γₖ i} (fst (fst gb⊤)) (fst (fst (snd gb⊤))) (fst (snd (snd gb⊤))) γ∫
    toD i gb⊤ π⊤ ((γ∫' , g') , γᴺ) =
      fst (Mb⊤.CPE i {fst (fst gb⊤)} {fst (fst (snd gb⊤))} {fst (snd (snd gb⊤))}) π⊤ , (γ∫' , ret⊤ i gb⊤ π⊤ g') , γᴺ

    -- The graph form at the top-rooted words (Squares.Division.Div.AtCell's
    -- `top`, with the root condition as fst root ≡ fzero).
    TopS : {Γ : Con} (J : ℕᵉ) (B : Ty (Γ ▷W J)) {γ' : Mb⊤.I∫.⟦ Γ ⟧C} {γ : MbX.I∫.⟦ Γ ⟧C} (γᴺ : Nx.⟦ Γ ⟧Cᴺ γ' γ)
         → Mb⊤.I∫.⟦ ΠW J B ⟧T γ' → MbX.I∫.⟦ ΠW J B ⟧T γ → Set
    TopS J B {γ'} {γ} γᴺ c' c =
      (w₂ : W⊤.Wd J γ') (w₃ : WX.Wd J γ) (w₂₃ : V.WdN J γᴺ w₂ w₃) → fst (W⊤.root J γ' w₂) ≡ fzero
      → Nx.⟦ B ⟧Tᴺ (V.extN J γᴺ w₂₃) (W⊤.ev J B γ' c' w₂) (WX.ev J B γ c w₃)

  ----------------------------------------------------------------------
  -- One level: cells of words of length suc k over Γ, with body t.

  module Lev {Γ : Con} (k : ℕᵉ) (B' : Ty (Γ ▷W suc k)) (t : Tw (fstW (suc k)) B') (it : IdTop t) where

    Bₒ : Ty (Γ ▷W k)
    Bₒ = Πo (Π (hom oz (oso (fstW k))) B')

    hPb : (w : MbX.I₁.⟦ Γ ▷W suc k ⟧C) → isProp (MbX.I₁.⟦ B' ⟧T w)
    hPb = Tb.hPbT {Γ} {suc k} {B'} t it

    module Fb = MbX.Full k B' t hPb {Fin (suc (suc M))} (λ y → y)

    -- The big leaf at the root top, its ∫-form, and its part at x.
    KTX : MbX.I∫.⟦ Γ ▷W k ⟧C → Set
    KTX = MbX.stepK∫ k MbX.I∫.⟦ B' ⟧T fzero

    Kx : X fzero → MbX.I∫.⟦ Γ ▷W k ⟧C → Set
    Kx x δ = (h∫ : MbX.∫H (fzero , x) (MbX.I∫.⟦ fstW k ⟧o δ)) → MbX.I∫.⟦ B' ⟧T ((δ , (fzero , x)) , h∫)

    siLX : MbX.SIL k Bₒ (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t) fzero) KTX
    siLX = MbX.stepSIL k B' (MbX.PtLeaf (suc k) t) MbX.I∫.⟦ B' ⟧T (MbX.ptSIL (suc k) t hPb) fzero

    κtop : MbX.LeafMap k Bₒ (MbX.sucLeaf k B' (MbX.PtLeaf (suc k) t)) (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t) fzero)
    κtop w₁ w₂ wᵣ L ext d₁ k₀ = k₀ fzero

    κ∫g : (δ : MbX.I∫.⟦ Γ ▷W k ⟧C) → MbX.sucK∫ k MbX.I∫.⟦ B' ⟧T δ → KTX δ
    κ∫g δ k₀ ŵ h∫ = k₀ (fzero , ŵ) h∫

    ------------------------------------------------------------------
    -- At related points: the big point, and the ⊤ data at every x.

    module AtPts {γ∫ : MbX.I∫.⟦ Γ ⟧C} {γ₁ : MbX.I₁.⟦ Γ ⟧C} {γ₂ : MbX.I₂.⟦ Γ ⟧C} {γᵣ : MbX.⟦ Γ ⟧Cᴿ γ₁ γ₂}
                 {ω : MbX.Ω.ΩC Γ γ₂}
                 (g : MbX.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : MbX.I₁.⟦ ΠW (suc k) B' ⟧T γ₁)
                 {γ₁' : B⊤.I₁.⟦ Γ ⟧C} {γ₂' : B⊤.I₂.⟦ Γ ⟧C} {ω' : B⊤.Ω.ΩC Γ γ₂'}
                 (c₁' : B⊤.I₁.⟦ ΠW (suc k) B' ⟧T γ₁')
                 (D : (x : X fzero) → AtX₁.Data x γ₁' γ₂' ω' γ∫) where

      SrcX : Set
      SrcX = MbX.SrcL k Bₒ (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t) fzero) γᵣ ⊤ (λ _ → ω) c₁

      -- A big cell, its top-rooted part, and its ∫-partner.
      SrcFX : Set
      SrcFX = MbX.SrcL (suc k) B' (MbX.PtLeaf (suc k) t) γᵣ ⊤ (λ _ → ω) c₁

      topX : SrcFX → SrcX
      topX c = fst (MbX.SrcL-Π k Bₒ (Fin (suc (suc M))) (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t)) γᵣ ⊤ (λ _ → ω) c₁) c fzero

      partX : SrcFX → MbX.I∫.⟦ ΠW (suc k) B' ⟧T γ∫
      partX c = MbX.partT (suc k) t hPb g c₁ c

      SIg : MbX.IΠ k {Γ} KTX γ∫ ≃ SrcX
      SIg = MbX.SI k Bₒ (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t) fzero) KTX siLX g c₁

      SW : MbX.IΠ k {Γ} KTX γ∫ ≃ ((x : X fzero) → MbX.IΠ k {Γ} (Kx x) γ∫)
      SW = UX.swapE k {Γ} Kx γ∫

      -- SI is natural in the restriction to the root top.
      lemG : (u : MbX.IΠ (suc k) {Γ} MbX.I∫.⟦ B' ⟧T γ∫)
           → fst SIg (MbX.IΠ-map k {Γ} κ∫g γ∫ u) ≡ MbX.SrcL-map k Bₒ κtop γᵣ ⊤ (λ _ → ω) c₁ (fst (Fb.SIf g c₁) u)
      lemG u = MbX.RS k Bₒ (MbX.sucLeaf k B' (MbX.PtLeaf (suc k) t)) (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t) fzero)
                        (MbX.sucK∫ k MbX.I∫.⟦ B' ⟧T) KTX
                        (MbX.sucSIL k B' (MbX.PtLeaf (suc k) t) MbX.I∫.⟦ B' ⟧T (MbX.ptSIL (suc k) t hPb)) siLX κtop κ∫g
                        (λ w₁ w₂ wᵣ L ext ρ d₁ b → refl) g c₁ u

      eu : (c : SrcFX) → fst (Fb.SIf g c₁) (fst (MbX.IΠE (suc k) B' γ∫) (partX c)) ≡ c
      eu c = ap (λ z → fst (Fb.SIf g c₁) (fst (MbX.IΠE (suc k) B' γ∫) z)) (PFX.partT-βF k B' t hPb (λ y → y) g c₁ c)
           ∙ ap (fst (Fb.SIf g c₁)) (inv-ε (MbX.IΠE (suc k) B' γ∫) (inv (Fb.SIf g c₁) c))
           ∙ inv-ε (Fb.SIf g c₁) c

      ----------------------------------------------------------------
      -- At a top simplex.

      module Px (x : X fzero) where

        open AtX₁ x

        γᵣ' : Mb⊤.⟦ Γ ⟧Cᴿ γ₁' γ₂'
        γᵣ' = fst (D x)

        γ∫' : Mb⊤.I∫.⟦ Γ ⟧C
        γ∫' = fst (fst (snd (D x)))

        g' : Mb⊤.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω'
        g' = snd (fst (snd (D x)))

        γᴺ : Nx.⟦ Γ ⟧Cᴺ γ∫' γ∫
        γᴺ = snd (snd (D x))

        hP⊤ : (w : Mb⊤.I₁.⟦ Γ ▷W suc k ⟧C) → isProp (Mb⊤.I₁.⟦ B' ⟧T w)
        hP⊤ = T⊤.hPbT {Γ} {suc k} {B'} t it

        module Fs = Mb⊤.Full k B' t hP⊤ {Fin (suc (suc M))} (λ y → y)

        KT⊤ : Mb⊤.I∫.⟦ Γ ▷W k ⟧C → Set
        KT⊤ = Mb⊤.stepK∫ k Mb⊤.I∫.⟦ B' ⟧T fzero

        siL⊤ : Mb⊤.SIL k Bₒ (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t) fzero) KT⊤
        siL⊤ = Mb⊤.stepSIL k B' (Mb⊤.PtLeaf (suc k) t) Mb⊤.I∫.⟦ B' ⟧T (Mb⊤.ptSIL (suc k) t hP⊤) fzero

        -- ResX's leaf condition: nothing maps into the top.
        cKx : Tb.R.Cond {Γ} k (Kx x)
        cKx δ tz = Π⊥-contr (λ h∫ → noInB fzero (tr (Sp.B.Δ≤ fzero) tz (fst h∫)))

        -- Over related words: the top label (⊤), the letter along homEX,
        -- the body along NTx.NTw.
        eKx : (δ⊤ : Mb⊤.I∫.⟦ Γ ▷W k ⟧C) (δ : MbX.I∫.⟦ Γ ▷W k ⟧C) → Nx.⟦ Γ ▷W k ⟧Cᴺ δ⊤ δ → Kx x δ ≃ KT⊤ δ⊤
        eKx δ⊤ δ δᴺ =
            cΠ⊤
          ● Π-fib (λ u → RRes.AtX.AtX₁.homEX j₀ X F φ nI x {fzero , u} {Mb⊤.I∫.⟦ fstW k ⟧o δ⊤} {MbX.I∫.⟦ fstW k ⟧o δ}
                           (Nx.⟦ fstW k ⟧oᴺ δᴺ)
                           (λ h → MbX.I∫.⟦ B' ⟧T ((δ , ιx (fzero , u)) , h))
                           (λ h⊤ → Mb⊤.I∫.⟦ B' ⟧T ((δ⊤ , (fzero , u)) , h⊤))
                           (λ h⊤ h hᴺ → ≃-sym (fst (NTx.NTw t {(δ⊤ , (fzero , u)) , h⊤} {(δ , ιx (fzero , u)) , h}
                                                           ((δᴺ , refl) , hᴺ)))))

        Tgt : Set
        Tgt = Mb⊤.SrcL k Bₒ (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t) fzero) γᵣ' ⊤ (λ _ → ω') c₁'

        RIx : MbX.IΠ k {Γ} (Kx x) γ∫ ≃ Mb⊤.IΠ k {Γ} KT⊤ γ∫'
        RIx = ResX k (Kx x) KT⊤ cKx eKx γ∫' γ∫ γᴺ

        SIs : Mb⊤.IΠ k {Γ} KT⊤ γ∫' ≃ Tgt
        SIs = Mb⊤.SI k Bₒ (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t) fzero) KT⊤ siL⊤ g' c₁'

        coreX : MbX.IΠ k {Γ} (Kx x) γ∫ ≃ Tgt
        coreX = RIx ● SIs

        TE : Tgt ≃ ((u : ⊤) → Mb⊤.SrcL k Bₒ (Tl⊤.Pl.FibLeaf k B' t u) γᵣ' ⊤ (λ _ → ω') c₁')
        TE = Tl⊤.Pl.topE k B' t γᵣ' ⊤ (λ _ → ω') c₁'

        -- A ⊤ cell, its top-rooted part, and its ∫-partner.
        SrcF⊤ : Set
        SrcF⊤ = Mb⊤.SrcL (suc k) B' (Mb⊤.PtLeaf (suc k) t) γᵣ' ⊤ (λ _ → ω') c₁'

        top⊤ : SrcF⊤ → Tgt
        top⊤ c' = fst (Mb⊤.SrcL-Π k Bₒ (Fin (suc (suc M))) (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t)) γᵣ' ⊤ (λ _ → ω') c₁') c' fzero

        part⊤ : SrcF⊤ → Mb⊤.I∫.⟦ ΠW (suc k) B' ⟧T γ∫'
        part⊤ c' = Mb⊤.partT (suc k) t hP⊤ g' c₁' c'

        --------------------------------------------------------------
        -- The graph lemma at the top-rooted words.

        κs : Mb⊤.LeafMap k Bₒ (Mb⊤.sucLeaf k B' (Mb⊤.PtLeaf (suc k) t)) (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t) fzero)
        κs w₁ w₂ wᵣ L ext d₁ k₀ = k₀ fzero

        κ∫s : (δ : Mb⊤.I∫.⟦ Γ ▷W k ⟧C) → Mb⊤.sucK∫ k Mb⊤.I∫.⟦ B' ⟧T δ → KT⊤ δ
        κ∫s δ k₀ u h∫ = k₀ (fzero , u) h∫

        lemS : (u' : Mb⊤.IΠ (suc k) {Γ} Mb⊤.I∫.⟦ B' ⟧T γ∫')
             → fst SIs (Mb⊤.IΠ-map k {Γ} κ∫s γ∫' u') ≡ Mb⊤.SrcL-map k Bₒ κs γᵣ' ⊤ (λ _ → ω') c₁' (fst (Fs.SIf g' c₁') u')
        lemS u' = Mb⊤.RS k Bₒ (Mb⊤.sucLeaf k B' (Mb⊤.PtLeaf (suc k) t)) (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t) fzero)
                          (Mb⊤.sucK∫ k Mb⊤.I∫.⟦ B' ⟧T) KT⊤
                          (Mb⊤.sucSIL k B' (Mb⊤.PtLeaf (suc k) t) Mb⊤.I∫.⟦ B' ⟧T (Mb⊤.ptSIL (suc k) t hP⊤)) siL⊤ κs κ∫s
                          (λ w₁ w₂ wᵣ L ext ρ d₁ b → refl) g' c₁' u'

        -- The restriction along ι_x of the big ∫-cell's top part at x is
        -- the ⊤ ∫-cell's top part.
        topE∫ : (u : MbX.IΠ (suc k) {Γ} MbX.I∫.⟦ B' ⟧T γ∫) (u' : Mb⊤.IΠ (suc k) {Γ} Mb⊤.I∫.⟦ B' ⟧T γ∫')
                (Xt : SrcX)
              → Xt ≡ MbX.SrcL-map k Bₒ κtop γᵣ ⊤ (λ _ → ω) c₁ (fst (Fb.SIf g c₁) u)
              → Mb⊤.SrcL-map k Bₒ κs γᵣ' ⊤ (λ _ → ω') c₁' (fst (Fs.SIf g' c₁') u') ≡ fst SIs (fst RIx (fst SW (inv SIg Xt) x))
              → fst RIx (fst SW (MbX.IΠ-map k {Γ} κ∫g γ∫ u) x) ≡ Mb⊤.IΠ-map k {Γ} κ∫s γ∫' u'
        topE∫ u u' Xt hX hc =
            ap (λ z → fst RIx (fst SW z x)) (sym (inv-η SIg (MbX.IΠ-map k {Γ} κ∫g γ∫ u)) ∙ ap (inv SIg) (lemG u ∙ sym hX))
          ∙ sym (inv-η SIs (fst RIx (fst SW (inv SIg Xt) x)))
          ∙ ap (inv SIs) (sym hc ∙ sym (lemS u'))
          ∙ inv-η SIs (Mb⊤.IΠ-map k {Γ} κ∫s γ∫' u')

        -- Read at related uncurried words whose ⊤ root is the top.
        topN : (u : MbX.IΠ (suc k) {Γ} MbX.I∫.⟦ B' ⟧T γ∫) (u' : Mb⊤.IΠ (suc k) {Γ} Mb⊤.I∫.⟦ B' ⟧T γ∫')
             → fst RIx (fst SW (MbX.IΠ-map k {Γ} κ∫g γ∫ u) x) ≡ Mb⊤.IΠ-map k {Γ} κ∫s γ∫' u'
             → (w₂ : W⊤.Wd (suc k) γ∫') (w₃ : WX.Wd (suc k) γ∫) (w₂₃ : V.WdN (suc k) γᴺ w₂ w₃)
             → fst (W⊤.root (suc k) γ∫' w₂) ≡ fzero
             → Nx.⟦ B' ⟧Tᴺ (V.extN (suc k) γᴺ w₂₃) (E⊤.evI (suc k) Mb⊤.I∫.⟦ B' ⟧T γ∫' u' w₂)
                                                    (EX.evI (suc k) MbX.I∫.⟦ B' ⟧T γ∫ u w₃)
        topN u u' E (v₂ , (fsuc a , ŵ) , h₂) w₃ w₂₃ ()
        topN u u' E (v₂ , (fzero , u₀) , h₂) (v₃ , .(ιx (fzero , u₀)) , h₃) (vᴺ , refl , hᴺ) refl =
          inv (snd NTh b' b) (ap (fst (fst NTh)) eq ∙ inv-ε (fst NTh) b)
          where
            NTh = NTx.NTw t {(W⊤.ext k γ∫' v₂ , (fzero , u₀)) , h₂} {(WX.ext k γ∫ v₃ , ιx (fzero , u₀)) , h₃}
                          ((V.extN k γᴺ vᴺ , refl) , hᴺ)

            U' = E⊤.evI k (Mb⊤.sucK∫ k Mb⊤.I∫.⟦ B' ⟧T) γ∫' u' v₂
            U  = EX.evI k (MbX.sucK∫ k MbX.I∫.⟦ B' ⟧T) γ∫ u v₃

            b' = U' (fzero , u₀) h₂
            b  = U (ιx (fzero , u₀)) h₃

            full : κ∫s (W⊤.ext k γ∫' v₂) U'
                 ≡ fst (eKx (W⊤.ext k γ∫' v₂) (WX.ext k γ∫ v₃) (V.extN k γᴺ vᴺ)) (λ h → U (fzero , x) h)
            full = sym (E⊤.evI-map k κ∫s γ∫' u' v₂)
                 ∙ ap (λ z → E⊤.evI k KT⊤ γ∫' z v₂) (sym E)
                 ∙ ResXev k (Kx x) KT⊤ cKx eKx γ∫' γ∫ γᴺ (fst SW (MbX.IΠ-map k {Γ} κ∫g γ∫ u) x) v₂ v₃ vᴺ
                 ∙ ap (fst (eKx (W⊤.ext k γ∫' v₂) (WX.ext k γ∫ v₃) (V.extN k γᴺ vᴺ)))
                      (UX.swapEv k {Γ} Kx γ∫ (MbX.IΠ-map k {Γ} κ∫g γ∫ u) x v₃
                       ∙ happly (EX.evI-map k κ∫g γ∫ u v₃) x)

            eq : b' ≡ inv (fst NTh) b
            eq = happly (happly full u₀) h₂
               ∙ RRes.AtX.AtX₁.homEX-β j₀ X F φ nI x {fzero , u₀} {Mb⊤.I∫.⟦ fstW k ⟧o (W⊤.ext k γ∫' v₂)}
                   {MbX.I∫.⟦ fstW k ⟧o (WX.ext k γ∫ v₃)}
                   (Nx.⟦ fstW k ⟧oᴺ (V.extN k γᴺ vᴺ))
                   (λ h → MbX.I∫.⟦ B' ⟧T ((WX.ext k γ∫ v₃ , ιx (fzero , u₀)) , h))
                   (λ h⊤ → Mb⊤.I∫.⟦ B' ⟧T ((W⊤.ext k γ∫' v₂ , (fzero , u₀)) , h⊤))
                   (λ h⊤ h hᴺ' → ≃-sym (fst (NTx.NTw t {(W⊤.ext k γ∫' v₂ , (fzero , u₀)) , h⊤}
                                                       {(WX.ext k γ∫ v₃ , ιx (fzero , u₀)) , h}
                                                       ((V.extN k γᴺ vᴺ , refl) , hᴺ'))))
                   (λ h → U (fzero , x) h) h₂ h₃ hᴺ

        -- At the ∫-partners of pointwise cells.
        nrelC : (c : SrcFX) (c' : SrcF⊤) (Xt : SrcX)
              → Xt ≡ MbX.SrcL-map k Bₒ κtop γᵣ ⊤ (λ _ → ω) c₁ c
              → top⊤ c' ≡ fst SIs (fst RIx (fst SW (inv SIg Xt) x))
              → TopS (suc k) B' γᴺ (part⊤ c') (partX c)
        nrelC c c' Xt hX hc w₂ w₃ w₂₃ tz =
          tr (λ z → Nx.⟦ B' ⟧Tᴺ (V.extN (suc k) γᴺ w₂₃) z (WX.ev (suc k) B' γ∫ (partX c) w₃))
             (sym (E⊤.evIE (suc k) B' γ∫' (part⊤ c') w₂))
             (tr (λ z → Nx.⟦ B' ⟧Tᴺ (V.extN (suc k) γᴺ w₂₃) (E⊤.evI (suc k) Mb⊤.I∫.⟦ B' ⟧T γ∫' u' w₂) z)
                 (sym (EX.evIE (suc k) B' γ∫ (partX c) w₃))
                 (topN u u' (topE∫ u u' Xt (hX ∙ ap (MbX.SrcL-map k Bₒ κtop γᵣ ⊤ (λ _ → ω) c₁) (sym (eu c)))
                                     (ap (Mb⊤.SrcL-map k Bₒ κs γᵣ' ⊤ (λ _ → ω') c₁') eu'
                                      ∙ sym (Mb⊤.SrcL-Π-fwd k Bₒ (Fin (suc (suc M))) (Mb⊤.RootLeaf k B' (Mb⊤.PtLeaf (suc k) t))
                                                               γᵣ' ⊤ (λ _ → ω') c₁' c' fzero)
                                      ∙ hc))
                       w₂ w₃ w₂₃ tz))
          where
            u  = fst (MbX.IΠE (suc k) B' γ∫) (partX c)
            u' = fst (Mb⊤.IΠE (suc k) B' γ∫') (part⊤ c')

            eu' : fst (Fs.SIf g' c₁') u' ≡ c'
            eu' = ap (λ z → fst (Fs.SIf g' c₁') (fst (Mb⊤.IΠE (suc k) B' γ∫') z)) (PF⊤.partT-βF k B' t hP⊤ (λ y → y) g' c₁' c')
                ∙ ap (fst (Fs.SIf g' c₁')) (inv-ε (Mb⊤.IΠE (suc k) B' γ∫') (inv (Fs.SIf g' c₁') c'))
                ∙ inv-ε (Fs.SIf g' c₁') c'

      ----------------------------------------------------------------
      -- The per-level equivalences.

      Tgt : X fzero → Set
      Tgt x = Px.Tgt x

      -- Opaque.
      abstract
        core : SrcX ≃ ((x : X fzero) → Tgt x)
        core = ≃-sym SIg ● SW ● Π-fib Px.coreX

        core-β : (T : SrcX) (x : X fzero) → fst core T x ≡ fst (Px.SIs x) (fst (Px.RIx x) (fst SW (inv SIg T) x))
        core-β T x = refl

      -- Level 0's shape.
      r0 : SrcX ≃ ((x : X fzero) → Tgt x)
      r0 = core

      -- Level n + 1's shape: the top labels outermost.
      TEX : SrcX ≃ ((x : X fzero) → MbX.SrcL k Bₒ (TlX.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁)
      TEX = TlX.Pl.topE k B' t γᵣ ⊤ (λ _ → ω) c₁

      rS : ((x : X fzero) → MbX.SrcL k Bₒ (TlX.Pl.FibLeaf k B' t x) γᵣ ⊤ (λ _ → ω) c₁)
         ≃ ((x : X fzero) → (u : ⊤) → AtX₁.Mb⊤.SrcL x k Bₒ (AtX₁.Tl⊤.Pl.FibLeaf x k B' t u) (Px.γᵣ' x) ⊤ (λ _ → ω') c₁')
      rS = ≃-sym TEX ● core ● Π-fib Px.TE

      -- The graph lemma at the two shapes.
      nrel0 : (x : X fzero) (c : SrcFX) (c' : Px.SrcF⊤ x)
            → Px.top⊤ x c' ≡ fst r0 (topX c) x
            → AtX₁.TopS x (suc k) B' (Px.γᴺ x) (Px.part⊤ x c') (partX c)
      nrel0 x c c' h =
        Px.nrelC x c c' (topX c)
          (MbX.SrcL-Π-fwd k Bₒ (Fin (suc (suc M))) (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t)) γᵣ ⊤ (λ _ → ω) c₁ c fzero)
          (h ∙ core-β (topX c) x)

      nrelS : (x : X fzero) (c : SrcFX) (c' : Px.SrcF⊤ x)
            → fst (Px.TE x) (Px.top⊤ x c') ≡ fst rS (fst TEX (topX c)) x
            → AtX₁.TopS x (suc k) B' (Px.γᴺ x) (Px.part⊤ x c') (partX c)
      nrelS x c c' h =
        Px.nrelC x c c' Xt
          (inv-η TEX (topX c)
           ∙ MbX.SrcL-Π-fwd k Bₒ (Fin (suc (suc M))) (MbX.RootLeaf k B' (MbX.PtLeaf (suc k) t)) γᵣ ⊤ (λ _ → ω) c₁ c fzero)
          ( sym (inv-η (Px.TE x) (Px.top⊤ x c'))
          ∙ ap (inv (Px.TE x)) h
          ∙ inv-η (Px.TE x) (fst core Xt x)
          ∙ core-β Xt x)
        where
          Xt = inv TEX (fst TEX (topX c))

  ----------------------------------------------------------------------
  -- Generic in the word length K: at
  -- K = Lvl.m (tower i) the conclusion is spelled as the tower's.

  module _ {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
           {γ∫ : MbX.I∫.⟦ Γ ⟧C} {γ₁ : MbX.I₁.⟦ Γ ⟧C} {γ₂ : MbX.I₂.⟦ Γ ⟧C} {γᵣ : MbX.⟦ Γ ⟧Cᴿ γ₁ γ₂}
           {ω : MbX.Ω.ΩC Γ γ₂}
           (g : MbX.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : MbX.I₁.⟦ ΠW K B ⟧T γ₁)
           {γ₁' : B⊤.I₁.⟦ Γ ⟧C} {γ₂' : B⊤.I₂.⟦ Γ ⟧C} {ω' : B⊤.Ω.ΩC Γ γ₂'} (c₁' : B⊤.I₁.⟦ ΠW K B ⟧T γ₁')
           (D : (x : X fzero) → AtX₁.Data x γ₁' γ₂' ω' γ∫) (x : X fzero)
           (c : MbX.SrcL K B (MbX.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁)
           (c' : AtX₁.Mb⊤.SrcL x K B (AtX₁.Mb⊤.PtLeaf x K t) (fst (D x)) ⊤ (λ _ → ω') c₁') where

    TopN : Set
    TopN = AtX₁.TopS x K B (snd (snd (D x)))
                     (AtX₁.Mb⊤.partT x K t (AtX₁.T⊤.hPbT x {Γ} {K} {B} t it) (snd (fst (snd (D x)))) c₁' c')
                     (MbX.partT K t (Tb.hPbT {Γ} {K} {B} t it) g c₁ c)

  Hyp0 HypS : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
              {γ∫ : MbX.I∫.⟦ Γ ⟧C} {γ₁ : MbX.I₁.⟦ Γ ⟧C} {γ₂ : MbX.I₂.⟦ Γ ⟧C} {γᵣ : MbX.⟦ Γ ⟧Cᴿ γ₁ γ₂}
              {ω : MbX.Ω.ΩC Γ γ₂}
              (g : MbX.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : MbX.I₁.⟦ ΠW K B ⟧T γ₁)
              {γ₁' : B⊤.I₁.⟦ Γ ⟧C} {γ₂' : B⊤.I₂.⟦ Γ ⟧C} {ω' : B⊤.Ω.ΩC Γ γ₂'} (c₁' : B⊤.I₁.⟦ ΠW K B ⟧T γ₁')
              (D : (x : X fzero) → AtX₁.Data x γ₁' γ₂' ω' γ∫) (x : X fzero)
              (c : MbX.SrcL K B (MbX.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁)
              (c' : AtX₁.Mb⊤.SrcL x K B (AtX₁.Mb⊤.PtLeaf x K t) (fst (D x)) ⊤ (λ _ → ω') c₁')
            → Set
  Hyp0 zero    B t it g c₁ c₁' D x c c' = ⊥
  Hyp0 (suc k) B t it g c₁ c₁' D x c c' =
    Lev.AtPts.Px.top⊤ k B t it g c₁ c₁' D x c'
    ≡ fst (Lev.AtPts.r0 k B t it g c₁ c₁' D) (Lev.AtPts.topX k B t it g c₁ c₁' D c) x
  HypS zero    B t it g c₁ c₁' D x c c' = ⊥
  HypS (suc k) B t it g c₁ c₁' D x c c' =
    fst (Lev.AtPts.Px.TE k B t it g c₁ c₁' D x) (Lev.AtPts.Px.top⊤ k B t it g c₁ c₁' D x c')
    ≡ fst (Lev.AtPts.rS k B t it g c₁ c₁' D) (fst (Lev.AtPts.TEX k B t it g c₁ c₁' D) (Lev.AtPts.topX k B t it g c₁ c₁' D c)) x

  nrel0M nrelSM : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
                  {γ∫ : MbX.I∫.⟦ Γ ⟧C} {γ₁ : MbX.I₁.⟦ Γ ⟧C} {γ₂ : MbX.I₂.⟦ Γ ⟧C} {γᵣ : MbX.⟦ Γ ⟧Cᴿ γ₁ γ₂}
                  {ω : MbX.Ω.ΩC Γ γ₂}
                  (g : MbX.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : MbX.I₁.⟦ ΠW K B ⟧T γ₁)
                  {γ₁' : B⊤.I₁.⟦ Γ ⟧C} {γ₂' : B⊤.I₂.⟦ Γ ⟧C} {ω' : B⊤.Ω.ΩC Γ γ₂'} (c₁' : B⊤.I₁.⟦ ΠW K B ⟧T γ₁')
                  (D : (x : X fzero) → AtX₁.Data x γ₁' γ₂' ω' γ∫) (x : X fzero)
                  (c : MbX.SrcL K B (MbX.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁)
                  (c' : AtX₁.Mb⊤.SrcL x K B (AtX₁.Mb⊤.PtLeaf x K t) (fst (D x)) ⊤ (λ _ → ω') c₁')
                → Set
  nrel0M K B t it g c₁ c₁' D x c c' = Hyp0 K B t it g c₁ c₁' D x c c' → TopN K B t it g c₁ c₁' D x c c'
  nrelSM K B t it g c₁ c₁' D x c c' = HypS K B t it g c₁ c₁' D x c c' → TopN K B t it g c₁ c₁' D x c c'

  nrel0P : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
           {γ∫ : MbX.I∫.⟦ Γ ⟧C} {γ₁ : MbX.I₁.⟦ Γ ⟧C} {γ₂ : MbX.I₂.⟦ Γ ⟧C} {γᵣ : MbX.⟦ Γ ⟧Cᴿ γ₁ γ₂}
           {ω : MbX.Ω.ΩC Γ γ₂}
           (g : MbX.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : MbX.I₁.⟦ ΠW K B ⟧T γ₁)
           {γ₁' : B⊤.I₁.⟦ Γ ⟧C} {γ₂' : B⊤.I₂.⟦ Γ ⟧C} {ω' : B⊤.Ω.ΩC Γ γ₂'} (c₁' : B⊤.I₁.⟦ ΠW K B ⟧T γ₁')
           (D : (x : X fzero) → AtX₁.Data x γ₁' γ₂' ω' γ∫) (x : X fzero)
           (c : MbX.SrcL K B (MbX.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁)
           (c' : AtX₁.Mb⊤.SrcL x K B (AtX₁.Mb⊤.PtLeaf x K t) (fst (D x)) ⊤ (λ _ → ω') c₁')
         → nrel0M K B t it g c₁ c₁' D x c c'
  nrel0P zero    B t it g c₁ c₁' D x c c' ()
  nrel0P (suc k) B t it g c₁ c₁' D x c c' h = Lev.AtPts.nrel0 k B t it g c₁ c₁' D x c c' h

  nrelSP : {Γ : Con} (K : ℕᵉ) (B : Ty (Γ ▷W K)) (t : Tw (fstW K) B) (it : IdTop t)
           {γ∫ : MbX.I∫.⟦ Γ ⟧C} {γ₁ : MbX.I₁.⟦ Γ ⟧C} {γ₂ : MbX.I₂.⟦ Γ ⟧C} {γᵣ : MbX.⟦ Γ ⟧Cᴿ γ₁ γ₂}
           {ω : MbX.Ω.ΩC Γ γ₂}
           (g : MbX.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : MbX.I₁.⟦ ΠW K B ⟧T γ₁)
           {γ₁' : B⊤.I₁.⟦ Γ ⟧C} {γ₂' : B⊤.I₂.⟦ Γ ⟧C} {ω' : B⊤.Ω.ΩC Γ γ₂'} (c₁' : B⊤.I₁.⟦ ΠW K B ⟧T γ₁')
           (D : (x : X fzero) → AtX₁.Data x γ₁' γ₂' ω' γ∫) (x : X fzero)
           (c : MbX.SrcL K B (MbX.PtLeaf K t) γᵣ ⊤ (λ _ → ω) c₁)
           (c' : AtX₁.Mb⊤.SrcL x K B (AtX₁.Mb⊤.PtLeaf x K t) (fst (D x)) ⊤ (λ _ → ω') c₁')
         → nrelSM K B t it g c₁ c₁' D x c c'
  nrelSP zero    B t it g c₁ c₁' D x c c' ()
  nrelSP (suc k) B t it g c₁ c₁' D x c c' h = Lev.AtPts.nrelS k B t it g c₁ c₁' D x c c' h

  ----------------------------------------------------------------------
  -- (R2) at each level, and its graph lemma: the only definitions by
  -- cases on the level.

  -- The big point's ∫-partner with its bridge relation (RestParts.Tower.Inv's
  -- first component).
  PartX : (i : ℕᵉ) (gb : BbX.G i) → TlX.Pc i gb → Set
  PartX i gb π = Σ (MbX.I∫.⟦ Γₖ i ⟧C) (λ γ∫ → MbX.𝔅C (Γₖ i) γ∫ (fst gb) (fst (snd gb)) (cpeX i gb π) (snd (snd gb)))

  R2lev : (i : ℕᵉ) (gb : BbX.G (suc i)) (gb⊤ : B⊤.G (suc i))
          (π : TlX.Pc i (BbX.pr i gb)) (π⊤ : (x : X fzero) → AtX₁.Tl⊤.Pc x i (B⊤.pr i gb⊤))
          (PX : PartX i (BbX.pr i gb) π)
          (P⊤ : (x : X fzero) → AtX₁.DataL x i (B⊤.pr i gb⊤) (π⊤ x) (fst PX))
        → TlX.Top i gb π ≃ ((x : X fzero) → AtX₁.Tl⊤.Top x i gb⊤ (π⊤ x))
  R2lev zero gb gb⊤ π π⊤ (γ∫ , g) P⊤ =
    Lev.AtPts.r0 {Γₖ zero} zero (Lvl.B (tower zero)) (NC.bodyTw zero) (bodyIdTop zero)
                 (retX zero gb π g) (snd (fst gb)) (snd (fst gb⊤)) (λ x → AtX₁.toD x zero gb⊤ (π⊤ x) (P⊤ x))
  R2lev (suc i) gb gb⊤ π π⊤ (γ∫ , g) P⊤ =
    Lev.AtPts.rS {Γₖ (suc i)} (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (bodyIdTop (suc i))
                 (retX (suc i) gb π g) (snd (fst gb)) (snd (fst gb⊤)) (λ x → AtX₁.toD x (suc i) gb⊤ (π⊤ x) (P⊤ x))

  -- Its graph lemma: if the ⊤ cell's top part at x is R2lev of the big
  -- cell's, their ∫-partners are Nx-related at the top-rooted words.
  nrelTopK : (i : ℕᵉ) (gb : BbX.G (suc i)) (gb⊤ : B⊤.G (suc i))
             (π : TlX.Pc i (BbX.pr i gb)) (π⊤ : (x : X fzero) → AtX₁.Tl⊤.Pc x i (B⊤.pr i gb⊤))
             (γ∫ : MbX.I∫.⟦ Γₖ i ⟧C)
             (g : MbX.𝔅C (Γₖ i) γ∫ (fst (BbX.pr i gb)) (fst (snd (BbX.pr i gb)))
                           (cpeX i (BbX.pr i gb) π) (snd (snd (BbX.pr i gb))))
             (P⊤ : (x : X fzero) → AtX₁.DataL x i (B⊤.pr i gb⊤) (π⊤ x) γ∫)
             (c : TlX.Ac i gb π) (x : X fzero) (c' : AtX₁.Tl⊤.Ac x i gb⊤ (π⊤ x))
           → fst (fst (AtX₁.Tl⊤.spl x i gb⊤ (π⊤ x)) c')
             ≡ fst (R2lev i gb gb⊤ π π⊤ (γ∫ , g) P⊤) (fst (fst (TlX.spl i gb π) c)) x
           → TopN (Lvl.m (tower i)) (Lvl.B (tower i)) (NC.bodyTw i) (bodyIdTop i)
                  (retX i gb π g) (snd (fst gb)) (snd (fst gb⊤)) (λ x → AtX₁.toD x i gb⊤ (π⊤ x) (P⊤ x)) x c c'
  nrelTopK zero    gb gb⊤ π π⊤ γ∫ g P⊤ c x c' h =
    nrel0P (Lvl.m (tower zero)) (Lvl.B (tower zero)) (NC.bodyTw zero) (bodyIdTop zero)
           (retX zero gb π g) (snd (fst gb)) (snd (fst gb⊤)) (λ x → AtX₁.toD x zero gb⊤ (π⊤ x) (P⊤ x)) x c c' h
  nrelTopK (suc i) gb gb⊤ π π⊤ γ∫ g P⊤ c x c' h =
    nrelSP (Lvl.m (tower (suc i))) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (bodyIdTop (suc i))
           (retX (suc i) gb π g) (snd (fst gb)) (snd (fst gb⊤)) (λ x → AtX₁.toD x (suc i) gb⊤ (π⊤ x) (P⊤ x)) x c c' h
