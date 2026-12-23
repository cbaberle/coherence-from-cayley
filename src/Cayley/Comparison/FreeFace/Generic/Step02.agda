{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The Cayley side's equivalences between cells, which are products over
-- words, can be computed at one canonical word at a time.
--
--   apᴿ        a relational cell applied to the canonical relational
--              word;
--   srcE-fwd   CayleySide.LetterContraction's SrcE (the letters contracted)
--              at a word: the relational cell at the canonical word, through
--              hyp;
--   rE, ď      the root equivalences and target lifts SrcLE threads to
--              its leaves, at the canonical word;
--   srcLE-fwd  CayleySide.PointwiseCells's SrcLE at a word: hyp at the
--              canonical word;
--   srcLfib-inv, srcLΠ-inv
--              the inverses of Support.RootedWords's SrcL-fib and SrcL-Π at
--              a word (so those of rootE and Assembly.PeelingLevel's topE).
--
-- Each by induction on the word length; the hypotheses SrcE and SrcLE
-- thread to their recursive calls are restated verbatim (hypE',
-- sucHyp'), as are SrcL-Π's swap (swap2').
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Generic.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (ΠoJ)
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords ; rootS)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)

swap2' : {A₁ : Set} {A₂ : A₁ → Set} {X : Set} {P : (a₁ : A₁) → A₂ a₁ → X → Set}
       → ((a₁ : A₁) (a₂ : A₂ a₁) (x : X) → P a₁ a₂ x) ≃ ((x : X) (a₁ : A₁) (a₂ : A₂ a₁) → P a₁ a₂ x)
swap2' = (λ φ x a₁ a₂ → φ a₁ a₂ x) , qinv→isEquiv (λ ψ a₁ a₂ x → ψ x a₁ a₂) (λ _ → refl) (λ _ → refl)

module FF {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (Fᴿ ; rᴿ ; SrcF ; sucRel ; SrcE ; ΠhomJ)
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC ; ΩT ; Ωo)
  open PtWords H m Q F φ using (LS ; extS ; hᴿ ; Leaf ; SrcL ; sucLeaf ; Hyp ; SrcLE ; rootZ)
  open Roots H m Q F φ using (SrcL-fib ; SrcL-Π)
  open Wd H m Q F φ using (Wrd)

  -- One letter of SrcE, at the centre.
  ΠhomJ-β : {x y₁ y₂ : Ob} (q : y₁ ≡ y₂) (u : H x y₁) (R : (v : RCo.Fam Ob Q x y₂) → homR refl q u v → Set)
            (k : (v : RCo.Fam Ob Q x y₂) (r : homR refl q u v) → R v r)
          → fst (ΠhomJ refl q u R) k ≡ k (Fᴿ refl q u) (rᴿ refl q u)
  ΠhomJ-β refl u R k = refl

  -- The recursive hypotheses of SrcE and SrcLE, restated.
  hypE' : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
          (hyp : (w₁ : I₁.⟦ Γ ▷W suc j ⟧C) (w₂ : I₂.⟦ Γ ▷W suc j ⟧C) (wᵣ : ⟦ Γ ▷W suc j ⟧Cᴿ w₁ w₂)
                 (d₁ : I₁.⟦ B ⟧T w₁) (d₂ : I₂.⟦ B ⟧T w₂) → ⟦ B ⟧Tᴿ wᵣ d₁ d₂ ≃ Bᴿ w₁ w₂ wᵣ d₁ d₂)
          (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
          (d₁ : I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T w₁) (d₂ : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T w₂)
        → ⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧Tᴿ wᵣ d₁ d₂ ≃ sucRel j B Bᴿ w₁ w₂ wᵣ d₁ d₂
  hypE' j B Bᴿ hyp w₁ w₂ wᵣ d₁ d₂ =
    ΠoJ _ ● Π-fib (λ x → Π-fib (λ h → ΠhomJ refl (⟦ fstW j ⟧oᴿ wᵣ) h _ ● hyp _ _ _ _ _))

  sucHyp' : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
            (K : Leaf (suc j) B) → Hyp (suc j) B Bᴿ K
          → Hyp j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (sucLeaf j B K)
  sucHyp' j B Bᴿ K hyp w₁ w₂ wᵣ L ext rE d₁ d₂ ď =
    Π-fib λ x → Π-fib λ h →
      hyp ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
          (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h))
          (rootS (λ l → Ωo (fstW j) (ext l)) rE (λ ŵx → hᴿ j wᵣ h tt ŵx))
          (d₁ x h) (d₂ x (hᴿ j wᵣ h))
          (λ l' → ď (fst l') x (fst (snd l')) (hᴿ j wᵣ h) (snd (snd l')))

  module AtF {Γ : Con} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂) where

    open Wd.At H m Q F φ γᵣ ω

    -- A relational cell at the canonical relational word.
    apᴿ : (j : ℕᵉ) (B : Ty (Γ ▷W j)) {c₁ : I₁.⟦ ΠW j B ⟧T γ₁} {c₂ : I₂.⟦ ΠW j B ⟧T γ₂}
        → ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂ → (wd : Wrd j) → ⟦ B ⟧Tᴿ (Wᵣ j wd) (ap₁ j B c₁ wd) (ap₂ j B c₂ wd)
    apᴿ zero    B cᵣ (a , b , c , g , f) = cᵣ a a refl b b refl c c refl g (F b c g) refl f (F a b f) refl
    apᴿ (suc j) B cᵣ (wd , x , h)        =
      apᴿ j (Πo (Π (hom oz (oso (fstW j))) B)) cᵣ wd x x refl (lt j wd x h) (hᴿ j (Wᵣ j wd) (lt j wd x h))
          (rᴿ refl (⟦ fstW j ⟧oᴿ (Wᵣ j wd)) (lt j wd x h))

    srcE-fwd : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
               (hyp : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
                      (d₁ : I₁.⟦ B ⟧T w₁) (d₂ : I₂.⟦ B ⟧T w₂) → ⟦ B ⟧Tᴿ wᵣ d₁ d₂ ≃ Bᴿ w₁ w₂ wᵣ d₁ d₂)
               (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (cᵣ : ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂) (wd : Wrd j)
             → fst (flatF j B Bᴿ c₁ c₂) (fst (SrcE j B Bᴿ hyp γᵣ c₁ c₂) cᵣ) wd
             ≡ fst (hyp (W₁ j wd) (W₂ j wd) (Wᵣ j wd) (ap₁ j B c₁ wd) (ap₂ j B c₂ wd)) (apᴿ j B cᵣ wd)
    srcE-fwd zero    B Bᴿ hyp c₁ c₂ cᵣ (a , b , c , g , f) = refl
    srcE-fwd (suc j) B Bᴿ hyp c₁ c₂ cᵣ (wd , x , h) =
        ap (λ k → k x (lt j wd x h))
           (srcE-fwd j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (hypE' j B Bᴿ hyp) c₁ c₂ cᵣ wd)
      ∙ ap (fst (hyp _ _ _ _ _))
           (ΠhomJ-β (⟦ fstW j ⟧oᴿ (Wᵣ j wd)) (lt j wd x h) _
                    (λ v r → apᴿ j (Πo (Π (hom oz (oso (fstW j))) B)) cᵣ wd x x refl (lt j wd x h) v r))

    -- The root equivalences and the target lifts at the canonical word,
    -- as SrcLE threads them.
    rE : (c₀ : isContr ⊤) (j : ℕᵉ) (wd : Wrd j) → isEquiv (λ l → Ωo (fstW j) (ew j wd l))
    rE c₀ zero    (a , b , c , g , f) = rootZ ⊤ c₀ (F b c g) (F a b f)
    rE c₀ (suc j) (wd , x , h)        =
      rootS (λ l → Ωo (fstW j) (ew j wd l)) (rE c₀ j wd) (λ ŵx → hᴿ j (Wᵣ j wd) (lt j wd x h) tt ŵx)

    ď : (j : ℕᵉ) (B : Ty (Γ ▷W j)) {c₂ : I₂.⟦ ΠW j B ⟧T γ₂} (č : (l₀ : ⊤) → ΩT (ΠW j B) ω c₂)
        (wd : Wrd j) (l : Lw j wd) → ΩT B (ew j wd l) (ap₂ j B c₂ wd)
    ď zero    B č (a , b , c , g , f) l =
      č (fst l) a (fst (snd l)) b (fst (snd (snd l))) c (fst (snd (snd (snd l))))
        (F b c g) (fst (snd (snd (snd (snd l))))) (F a b f) (snd (snd (snd (snd (snd l)))))
    ď (suc j) B č (wd , x , h)        l' =
      ď j (Πo (Π (hom oz (oso (fstW j))) B)) č wd (fst l') x (fst (snd l')) (hᴿ j (Wᵣ j wd) (lt j wd x h)) (snd (snd l'))

    srcLE-fwd : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T) (K : Leaf j B)
                (hyp : Hyp j B Bᴿ K) (c₀ : isContr ⊤) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂)
                (č : (l₀ : ⊤) → ΩT (ΠW j B) ω c₂) (s : SrcF j B Bᴿ γᵣ c₁ c₂) (wd : Wrd j)
              → fst (flatB j B K c₁) (fst (SrcLE j B Bᴿ K hyp γᵣ ⊤ c₀ (λ _ → ω) c₁ c₂ č) s) wd
              ≡ fst (hyp (W₁ j wd) (W₂ j wd) (Wᵣ j wd) (Lw j wd) (ew j wd) (rE c₀ j wd)
                         (ap₁ j B c₁ wd) (ap₂ j B c₂ wd) (ď j B č wd))
                    (fst (flatF j B Bᴿ c₁ c₂) s wd)
    srcLE-fwd zero    B Bᴿ K hyp c₀ c₁ c₂ č s (a , b , c , g , f) = refl
    srcLE-fwd (suc j) B Bᴿ K hyp c₀ c₁ c₂ č s (wd , x , h) =
      ap (λ k → k x (lt j wd x h))
         (srcLE-fwd j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (sucLeaf j B K)
                    (sucHyp' j B Bᴿ K hyp) c₀ c₁ c₂ č s wd)

    -- The inverses of SrcL-fib and SrcL-Π at a word.
    srcLfib-inv : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (K K' : Leaf j B)
                  (e : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
                       (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) (d₁ : I₁.⟦ B ⟧T w₁)
                       → K w₁ w₂ wᵣ L ext d₁ ≃ K' w₁ w₂ wᵣ L ext d₁)
                  (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (s : SrcL j B K' γᵣ ⊤ (λ _ → ω) c₁) (wd : Wrd j)
                → fst (flatB j B K c₁) (inv (SrcL-fib j B K K' e γᵣ ⊤ (λ _ → ω) c₁) s) wd
                ≡ inv (e (W₁ j wd) (W₂ j wd) (Wᵣ j wd) (Lw j wd) (ew j wd) (ap₁ j B c₁ wd)) (fst (flatB j B K' c₁) s wd)
    srcLfib-inv zero    B K K' e c₁ s (a , b , c , g , f) = refl
    srcLfib-inv (suc j) B K K' e c₁ s (wd , x , h) =
      ap (λ k → k x (lt j wd x h))
         (srcLfib-inv j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucLeaf j B K')
                      (λ w₁ w₂ wᵣ L ext d₁ → Π-fib λ x → Π-fib λ h → e _ _ _ _ _ _) c₁ s wd)

    srcLΠ-inv : (j : ℕᵉ) (B : Ty (Γ ▷W j)) (X : Set) (K : X → Leaf j B) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
                (ψ : (x : X) → SrcL j B (K x) γᵣ ⊤ (λ _ → ω) c₁) (wd : Wrd j)
              → fst (flatB j B (λ w₁ w₂ wᵣ L ext d₁ → (x : X) → K x w₁ w₂ wᵣ L ext d₁) c₁)
                    (inv (SrcL-Π j B X K γᵣ ⊤ (λ _ → ω) c₁) ψ) wd
              ≡ (λ x → fst (flatB j B (K x) c₁) (ψ x) wd)
    srcLΠ-inv zero    B X K c₁ ψ (a , b , c , g , f) = refl
    srcLΠ-inv (suc j) B X K c₁ ψ (wd , x , h) =
      ap (λ k → k x (lt j wd x h))
         (  srcLfib-inv j (Πo (Π (hom oz (oso (fstW j))) B))
                        (sucLeaf j B (λ w₁ w₂ wᵣ L ext d₁ → (x' : X) → K x' w₁ w₂ wᵣ L ext d₁))
                        (λ w₁ w₂ wᵣ L ext d₁ → (x' : X) → sucLeaf j B (K x') w₁ w₂ wᵣ L ext d₁)
                        (λ w₁ w₂ wᵣ L ext d₁ → swap2') c₁
                        (inv (SrcL-Π j (Πo (Π (hom oz (oso (fstW j))) B)) X (λ x' → sucLeaf j B (K x')) γᵣ ⊤ (λ _ → ω) c₁) ψ) wd
          ∙ ap (inv swap2') (srcLΠ-inv j (Πo (Π (hom oz (oso (fstW j))) B)) X (λ x' → sucLeaf j B (K x')) c₁ ψ wd))
