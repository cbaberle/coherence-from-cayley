{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The part of a cell at the words through both top objects, the top and the
-- second, written as a product over words in the category of elements.
--
-- The form is generic, and is used both at the big cone T′ and at T for
-- every face.
--
-- At a level whose words have length K + 1 (body B, tower t), the Top2
-- part is
--
--   TopF K   (x : Q top tt) → RP K Bₒ (FibLeaf K B t x) … sec
--            (Assembly.SecondObject.Top2 (suc n), K = Lvl.m (tower n));
--   TopRt K  RP K Bₒ (RootLeaf K B (PtLeaf (suc K) t) top) … sec
--            (Assembly.SecondObject.Top2 zero, K = 0);
--
--   teF K    TopRt K ≃ TopF K: topLeafE under the words and under
--            sec's letter, the top label outermost;
--   Int K    the ∫ form: at K = j + 1 the IΠ over the inner words of stepK∫
--            j (stepK∫ (j + 1) ⟦B⟧ top) sec; at K = 0 the Π over sec's label
--            and b c g f of stepK∫ 0 ⟦B⟧ top (the form of Step07.leafShZ);
--   siRt K   Int K ≃ TopRt K: SI with stepSIL applied twice (the roots
--            top, then sec); at K = 0, SI zero's text with a = sec.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
open import Cayley.Comparison.Assembly.PeelingLevel using () renaming (module Peel to B1P)
open import Cayley.Comparison.Assembly.SecondObject using (module RootP)

------------------------------------------------------------------------
-- Swaps.

swap1 : {A X : Set} {P : A → X → Set} → ((a : A) (x : X) → P a x) ≃ ((x : X) (a : A) → P a x)
swap1 = (λ φ x a → φ a x) , qinv→isEquiv (λ ψ a x → ψ x a) (λ _ → refl) (λ _ → refl)

swap4 : {A₁ : Set} {A₂ : A₁ → Set} {A₃ : (a₁ : A₁) → A₂ a₁ → Set}
        {A₄ : (a₁ : A₁) (a₂ : A₂ a₁) → A₃ a₁ a₂ → Set} {X : Set}
        {P : (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) → A₄ a₁ a₂ a₃ → X → Set}
      → ((a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) (x : X) → P a₁ a₂ a₃ a₄ x)
        ≃ ((x : X) (a₁ : A₁) (a₂ : A₂ a₁) (a₃ : A₃ a₁ a₂) (a₄ : A₄ a₁ a₂ a₃) → P a₁ a₂ a₃ a₄ x)
swap4 = (λ φ x a₁ a₂ a₃ a₄ → φ a₁ a₂ a₃ a₄ x)
      , qinv→isEquiv (λ ψ a₁ a₂ a₃ a₄ x → ψ x a₁ a₂ a₃ a₄) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- At a Sec instance.

module Rd {Ob' : Set} (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c)
          (Q : Ob' → ⊤ → Set) (F : (a b : Ob') → H a b → RCo.Fam Ob' Q a b)
          (φ : (a b c : Ob') (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ RCo.famcomp Ob' Q a b c (F b c g) (F a b f))
          (dec : (x y : Ob') → Dec (x ≡ y)) (top sec : Ob') where

  open AtModel H m Q F φ
  open B1P H m Q F φ dec top using (FibLeaf ; topLeafE)
  open RootP H m Q F φ using (RP)

  Bₒ : {Γ : Con} (K : ℕᵉ) → Ty (Γ ▷W suc K) → Ty (Γ ▷W K)
  Bₒ K B = Πo (Π (hom oz (oso (fstW K))) B)

  -- The ∫ form.
  Int : {Γ : Con} (γ∫ : I∫.⟦ Γ ⟧C) (K : ℕᵉ) → Ty (Γ ▷W suc K) → Set
  Int {Γ} γ∫ zero    B = (ŝ : Q sec tt) (b c : ∫Ob) (gg : ∫H b c) (ff : ∫H (sec , ŝ) b)
                       → stepK∫ zero {Γ} I∫.⟦ B ⟧T top (((((γ∫ , (sec , ŝ)) , b) , c) , gg) , ff)
  Int {Γ} γ∫ (suc j) B = IΠ j {Γ} (stepK∫ j {Γ} (stepK∫ (suc j) {Γ} I∫.⟦ B ⟧T top) sec) γ∫

  module AtPt {Γ : Con} {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
              (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) where

    TopRt : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) → I₁.⟦ ΠW (suc K) B ⟧T γ₁ → Set
    TopRt K B t c₁ = RP K (Bₒ K B) (RootLeaf K B (PtLeaf (suc K) t) top) γᵣ ⊤ (λ _ → ω) c₁ sec

    TopF : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) → I₁.⟦ ΠW (suc K) B ⟧T γ₁ → Set
    TopF K B t c₁ = (x : Q top tt) → RP K (Bₒ K B) (FibLeaf K B t x) γᵣ ⊤ (λ _ → ω) c₁ sec

    -- The root top, then sec.
    siRt : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B)
           (hP : (w : I₁.⟦ Γ ▷W suc K ⟧C) → isProp (I₁.⟦ B ⟧T w)) (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁)
         → Int γ∫ K B ≃ TopRt K B t c₁
    siRt zero B t hP c₁ =
        reord₀
      ● Π-fib λ b → Π-fib λ c → Π-fib λ gg → Π-fib λ ff →
          stepSIL zero B (PtLeaf (suc zero) t) I∫.⟦ B ⟧T (ptSIL (suc zero) t hP) top
            (((((γ₁ , sec) , b) , c) , gg) , ff) (((((γ₂ , sec) , b) , c) , F b c gg) , F sec b ff)
            (((((γᵣ , refl) , refl) , refl) , refl) , refl)
            (LZ ⊤ (F b c gg) (F sec b ff)) (extZ (λ _ → ω) (F b c gg) (F sec b ff)) (ρ₀ g sec b c gg ff) (c₁ sec b c gg ff)
      where
        reord₀ : Int γ∫ zero B ≃ ((b c : Ob') (gg : H b c) (ff : H sec b) (l : LZ ⊤ (F b c gg) (F sec b ff))
                              → stepK∫ zero {Γ} I∫.⟦ B ⟧T top (fst (ρ₀ g sec b c gg ff l)))
        reord₀ = (λ k b c gg ff l → k (fst (snd l)) (b , fst (snd (snd l))) (c , fst (snd (snd (snd l))))
                                        (gg , fst (snd (snd (snd (snd l))))) (ff , snd (snd (snd (snd (snd l))))))
               , qinv→isEquiv (λ k ŝ b∫ c∫ g∫ f∫ → k (fst b∫) (fst c∫) (fst g∫) (fst f∫)
                                                     (tt , ŝ , snd b∫ , snd c∫ , snd g∫ , snd f∫))
                              (λ _ → refl) (λ _ → refl)
    siRt (suc j) B t hP c₁ =
      SI j (Πo (Π (hom oz (oso (fstW j))) (Bₒ (suc j) B)))
         (RootLeaf j (Bₒ (suc j) B) (RootLeaf (suc j) B (PtLeaf (suc (suc j)) t) top) sec)
         (stepK∫ j (stepK∫ (suc j) I∫.⟦ B ⟧T top) sec)
         (stepSIL j (Bₒ (suc j) B) (RootLeaf (suc j) B (PtLeaf (suc (suc j)) t) top) (stepK∫ (suc j) I∫.⟦ B ⟧T top)
                  (stepSIL (suc j) B (PtLeaf (suc (suc j)) t) I∫.⟦ B ⟧T (ptSIL (suc (suc j)) t hP) top) sec)
         g c₁

    -- The top label outermost.
    teF : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁)
        → TopRt K B t c₁ ≃ TopF K B t c₁
    teF zero B t c₁ =
        Π-fib (λ b → Π-fib λ c → Π-fib λ gg → Π-fib λ ff →
          topLeafE zero B t (((((γ₁ , sec) , b) , c) , gg) , ff) (((((γ₂ , sec) , b) , c) , F b c gg) , F sec b ff)
                   (((((γᵣ , refl) , refl) , refl) , refl) , refl)
                   (LZ ⊤ (F b c gg) (F sec b ff)) (extZ (λ _ → ω) (F b c gg) (F sec b ff)) (c₁ sec b c gg ff))
      ● swap4
    teF (suc j) B t c₁ =
        SrcL-fib j B₂ (RootLeaf j Bo (RootLeaf (suc j) B (PtLeaf (suc (suc j)) t) top) sec)
                 (λ w₁ w₂ wᵣ L ext d₁ → (x : Q top tt) → RootLeaf j Bo (FibLeaf (suc j) B t x) sec w₁ w₂ wᵣ L ext d₁)
                 (λ w₁ w₂ wᵣ L ext d₁ →
                      Π-fib (λ h → topLeafE (suc j) B t ((w₁ , sec) , h) ((w₂ , sec) , hᴿ j wᵣ h)
                                             ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
                                             (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h)) (d₁ sec h))
                    ● swap1)
                 γᵣ ⊤ (λ _ → ω) c₁
      ● SrcL-Π j B₂ (Q top tt) (λ x → RootLeaf j Bo (FibLeaf (suc j) B t x) sec) γᵣ ⊤ (λ _ → ω) c₁
      where
        Bo : Ty (Γ ▷W suc j)
        Bo = Bₒ (suc j) B
        B₂ : Ty (Γ ▷W j)
        B₂ = Πo (Π (hom oz (oso (fstW j))) Bo)
