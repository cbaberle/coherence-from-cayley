{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relational cell restricted to the words that start at the top object
-- depends only on the top part of a level-0 cell, in any model.
--
-- At level 0 the free face's datum reads the relational cell r = E⁻¹ c (E =
-- CayleySide.LetterContraction's CellE then CayleySide.PointwiseCells's
-- CellPE, at the pointwise cell c) only through its values at words rooted
-- at the top object (the four words of LevelZero.Body's V, rooted at κ₀'s
-- new root).  Here, for any model with decidable objects, any context Γ and
-- body B over Γ ▷W 1 with an identity-tower template t:
--
--   RelW0 Lf     the relational Π over a length-0 word (objects with
--                paths, letters with their relations), with leaf Lf;
--   RootP x₀, rootP
--                the pointwise cells at words rooted at x₀, and a cell's
--                part there (Support.RootedWords.rootE);
--   Root x₀      at any root object x₀ (top for R-locality, sec for the
--                free face):
--     LfT, BrT   the leaf at words rooted at x₀, uncontracted (the Π's
--                relation at x₀, x₀, refl) and contracted
--                (CayleySide.LetterContraction's sucRel at x = x₀);
--     ρ r        the restriction of a relational cell to words rooted at
--                x₀ (application at x₀, x₀, refl);
--     Ex         RelW0 LfT ≃ RootP x₀: the letters contracted (as
--                CayleySide.LetterContraction.SrcE), then
--                CayleySide.PointwiseCells.SrcLE at the root-x₀ leaf
--                (CayleySide.PointwiseCells's sucHyp at x = x₀);
--     ρloc       ρ (E⁻¹ c) ≡ Ex⁻¹ (rootP c x₀): by the forward maps and the
--                equivalences' η and ε, with no inverse computed;
--   E_top, ρloc' at top, through the split: at c = sepE⁻¹ (X , Y),
--                Root.ρ top (E⁻¹ c) ≡ E_top⁻¹ X, whatever Y.
--
-- So the restricted relational cell is a function of the top part X
-- alone (E_top⁻¹ X), whatever the rest part Y.  At the ⊤⊤-model, with
-- Γ = Γₖ 0, B = Lvl.B (tower 0), t = NC.bodyTw 0, the chain's relational
-- cell (snd of LevelZero.Step07's cpek 1 g (π , c)) is inv E c, and
-- Assembly.PeelingInstance.Tele's spl zero is spl, both on the nose.  To use
-- this for ⟦ dX ∘ κ₀ ⟧ᴿ one needs the factorisation of dX ∘ κ₀ through the
-- restricted cell (LevelZero.Step05): its components are coercions stuck on
-- lazyᶠ (dX's conversions) applied at the whole relational point, so they
-- cannot be spelled as a tuple.
--
-- Generic in the model, the context, and the body.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (ΠJ ; ΠoJ)
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords ; rootS)
open import Cayley.Comparison.Support.RootedWords using (module Roots ; module Split)

module Loc {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
           (Q : Ob → ⊤ → Set)
           (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
           (φ : (a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
           (dec : (x y : Ob) → Dec (x ≡ y)) (top : Ob) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (Fᴿ ; rᴿ ; ΠhomJ ; SrcF ; SrcE)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; ΩT ; Ωo)
  open PtWords H m Q F φ using (LS ; extS ; hᴿ ; Hyp ; SrcL ; SrcLE ; PtLeaf ; PtHyp)
  open Roots H m Q F φ using (RootLeaf ; rootE ; module Sep)
  open Sep dec top using (sepE)
  open Split dec top using (Off)

  module At {Γ : Con} (B : Ty (Γ ▷W suc zero)) (t : Tw (fstW (suc zero)) B)
            {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω₀ : ΩC Γ γ₂)
            (c₁ : I₁.⟦ ΠW (suc zero) B ⟧T γ₁) (c₂ : I₂.⟦ ΠW (suc zero) B ⟧T γ₂)
            (č : ΩT (ΠW (suc zero) B) ω₀ c₂) where

    B₀ : Ty (Γ ▷W zero)
    B₀ = Πo (Π (hom oz (oso (fstW zero))) B)

    -- The pointwise cells, and the relational cells as them (CellE ●
    -- CellPE at level 0, spelled through SrcE and SrcLE).
    Cell : Set
    Cell = SrcL (suc zero) B (PtLeaf (suc zero) t) γᵣ ⊤ (λ _ → ω₀) c₁

    E : ⟦ ΠW (suc zero) B ⟧Tᴿ γᵣ c₁ c₂ ≃ Cell
    E = SrcE (suc zero) B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) γᵣ c₁ c₂
      ● SrcLE (suc zero) B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (PtLeaf (suc zero) t) (PtHyp (suc zero) t)
              γᵣ ⊤ (tt , λ _ → refl) (λ _ → ω₀) c₁ c₂ (λ _ → č)

    -- The root outermost (Support.RootedWords.rootE), and the split by root at top.
    RootP : Ob → Set
    RootP x₀ = SrcL zero B₀ (RootLeaf zero B (PtLeaf (suc zero) t) x₀) γᵣ ⊤ (λ _ → ω₀) c₁

    rootP : Cell → (x₀ : Ob) → RootP x₀
    rootP c = fst (rootE zero B (PtLeaf (suc zero) t) γᵣ ⊤ (λ _ → ω₀) c₁) c

    TopP RestP : Set
    TopP  = RootP top
    RestP = Off RootP

    spl : Cell ≃ (TopP × RestP)
    spl = sepE zero B (PtLeaf (suc zero) t) γᵣ ⊤ (λ _ → ω₀) c₁

    ------------------------------------------------------------------
    -- Relational cells at length-0 words, with any leaf.

    RelW0 : RelF ⟦ Γ ▷W zero ⟧Cᴿ I₁.⟦ B₀ ⟧T I₂.⟦ B₀ ⟧T → Set
    RelW0 Lf =
      (a₁ a₂ : Ob) (aᵣ : a₁ ≡ a₂) (b₁ b₂ : Ob) (bᵣ : b₁ ≡ b₂) (e₁ e₂ : Ob) (eᵣ : e₁ ≡ e₂)
      (g₁ : H b₁ e₁) (g₂ : RCo.Fam Ob Q b₂ e₂) (gᵣ : homR bᵣ eᵣ g₁ g₂)
      (f₁ : H a₁ b₁) (f₂ : RCo.Fam Ob Q a₂ b₂) (fᵣ : homR aᵣ bᵣ f₁ f₂)
      → Lf (((((γ₁ , a₁) , b₁) , e₁) , g₁) , f₁) (((((γ₂ , a₂) , b₂) , e₂) , g₂) , f₂)
           (((((γᵣ , aᵣ) , bᵣ) , eᵣ) , gᵣ) , fᵣ) (c₁ a₁ b₁ e₁ g₁ f₁) (c₂ a₂ b₂ e₂ g₂ f₂)

    ------------------------------------------------------------------
    -- At the words rooted at any object x₀.

    module Root (x₀ : Ob) where

      -- The leaf at words rooted at x₀: uncontracted, and contracted.
      LfT BrT : RelF ⟦ Γ ▷W zero ⟧Cᴿ I₁.⟦ B₀ ⟧T I₂.⟦ B₀ ⟧T
      LfT w₁ w₂ wᵣ d₁ d₂ = ⟦ Π (hom oz (oso (fstW zero))) B ⟧Tᴿ {w₁ , x₀} {w₂ , x₀} (wᵣ , refl) (d₁ x₀) (d₂ x₀)
      BrT w₁ w₂ wᵣ d₁ d₂ =
        (h : H x₀ (I₁.⟦ fstW zero ⟧o w₁))
        → ⟦ B ⟧Tᴿ {(w₁ , x₀) , h} {(w₂ , x₀) , Fᴿ refl (⟦ fstW zero ⟧oᴿ wᵣ) h} ((wᵣ , refl) , rᴿ refl (⟦ fstW zero ⟧oᴿ wᵣ) h)
                 (d₁ x₀ h) (d₂ x₀ (Fᴿ refl (⟦ fstW zero ⟧oᴿ wᵣ) h))

      -- The restriction to words rooted at x₀.
      ρ : ⟦ ΠW (suc zero) B ⟧Tᴿ γᵣ c₁ c₂ → RelW0 LfT
      ρ r a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ = r a₁ a₂ aᵣ b₁ b₂ bᵣ e₁ e₂ eᵣ g₁ g₂ gᵣ f₁ f₂ fᵣ x₀ x₀ refl

      -- The letters contracted (CayleySide.LetterContraction.SrcE's zero
      -- clause, with the root-x₀ leaf of its suc clause).
      hc : (w₁ : I₁.⟦ Γ ▷W zero ⟧C) (w₂ : I₂.⟦ Γ ▷W zero ⟧C) (wᵣ : ⟦ Γ ▷W zero ⟧Cᴿ w₁ w₂)
           (d₁ : I₁.⟦ B₀ ⟧T w₁) (d₂ : I₂.⟦ B₀ ⟧T w₂) → LfT w₁ w₂ wᵣ d₁ d₂ ≃ BrT w₁ w₂ wᵣ d₁ d₂
      hc w₁ w₂ wᵣ d₁ d₂ = Π-fib (λ h → ΠhomJ refl (⟦ fstW zero ⟧oᴿ wᵣ) h _ ● ≃-refl)

      Ec : RelW0 LfT ≃ SrcF zero B₀ BrT γᵣ c₁ c₂
      Ec = ΠoJ _ ● Π-fib (λ a → ΠoJ _ ● Π-fib (λ b → ΠoJ _ ● Π-fib (λ e →
             Π-fib (λ g → ΠJ _ ● Π-fib (λ f → ΠJ _ ●
               hc (((((γ₁ , a) , b) , e) , g) , f) (((((γ₂ , a) , b) , e) , F b e g) , F a b f)
                  (((((γᵣ , refl) , refl) , refl) , refl) , refl) (c₁ a b e g f) (c₂ a b e (F b e g) (F a b f)))))))

      -- The pointwise reading at the root-x₀ leaf
      -- (CayleySide.PointwiseCells's sucHyp at x = x₀).
      hypT : Hyp zero B₀ BrT (RootLeaf zero B (PtLeaf (suc zero) t) x₀)
      hypT w₁ w₂ wᵣ L ext rE d₁ d₂ ď =
        Π-fib λ h →
          PtHyp (suc zero) t ((w₁ , x₀) , h) ((w₂ , x₀) , hᴿ zero wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW zero ⟧oᴿ wᵣ) h)
                (LS L ext (fstW zero) (hᴿ zero wᵣ h)) (extS zero ext (hᴿ zero wᵣ h))
                (rootS (λ l → Ωo (fstW zero) (ext l)) rE (λ ŵx → hᴿ zero wᵣ h tt ŵx))
                (d₁ x₀ h) (d₂ x₀ (hᴿ zero wᵣ h))
                (λ l' → ď (fst l') x₀ (fst (snd l')) (hᴿ zero wᵣ h) (snd (snd l')))

      Ex : RelW0 LfT ≃ RootP x₀
      Ex = Ec ● SrcLE zero B₀ BrT (RootLeaf zero B (PtLeaf (suc zero) t) x₀) hypT
                      γᵣ ⊤ (tt , λ _ → refl) (λ _ → ω₀) c₁ c₂ (λ _ → č)

      -- Locality: the restricted relational cell is Ex⁻¹ of the root-x₀
      -- part of the pointwise cell.
      ρloc : (c : Cell) → ρ (inv E c) ≡ inv Ex (rootP c x₀)
      ρloc c = sym (inv-η Ex (ρ (inv E c))) ∙ ap (λ c' → inv Ex (rootP c' x₀)) (inv-ε E c)

    ------------------------------------------------------------------
    -- At top, through the split: the restricted cell reads only X.

    E_top : RelW0 (Root.LfT top) ≃ TopP
    E_top = Root.Ex top

    ρloc' : (X : TopP) (Y : RestP) → Root.ρ top (inv E (inv spl (X , Y))) ≡ inv E_top X
    ρloc' X Y = Root.ρloc top (inv spl (X , Y)) ∙ ap (λ z → inv E_top (fst z)) (inv-ε spl (X , Y))
