{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The Cayley side's pointwise cells are the cells read in the category of
-- elements, and the five-sided relation is the graph of this correspondence.
--
-- At a point (γ₁, γ₂, γᵣ, ω) of the Cayley side with a related ∫-point
-- (γ∫, g) (Elements.Relation.𝔅C), for one family graph F : H → Fam Q:
--
--   HL, HLr       an ∫-letter is a source letter with a path from its
--                 face of the label (the lift of
--                 CayleySide.PointwiseCells.LS), over a first object related
--                 by any paths; and the bridge's homB relates them (by J:
--                 the identity at refl);
--   SI            IΠ j K∫ γ∫ ≃ SrcL j B K γᵣ ⊤ (λ _ → ω) c₁: the ∫-words
--                 are the source words with their lifts, given the same
--                 at every leaf over related ∫-points (SIL); forward
--                 map: precomposition, then the leaves;
--   stepSIL, sucSIL, ptSIL
--                 the leaf hypotheses one letter up (at a fixed root:
--                 Support.RootedWords's RootLeaf), and at the towers (the
--                 bridge's TwE, with propositional sources);
--   SrcL-map, SrcL-Π-fwd, RS
--                 leaf maps under SrcL's words, Support.RootedWords.SrcL-Π's
--                 forward map is one, and SI is natural in leaf maps;
--   GL            if SI of an ∫-cell is CayleySide.PointwiseCells's
--                 pointwise reading (SrcLE after
--                 CayleySide.LetterContraction.SrcE) of a relational cell,
--                 the two are related by the bridge at ΠW j B (given the
--                 same at the leaves: GLL, ptGLL at the towers).
--
-- So the cell over ∫F that is related to a pointwise cell is SI⁻¹ of it, and
-- it is the only one (Elements.Main).  SrcE's and SrcLE's hypotheses one
-- letter up are local to CayleySide.LetterContraction and
-- CayleySide.PointwiseCells, so they are restated here (HE', HL'); they are
-- the same terms.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.PointwiseCells where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.RelationalModel using (RelF)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (ΠoJ)
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords ; rootS)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
open import Cayley.Comparison.Naturality.Elements.SigmaOverProposition using (Σ-prop-base)
open import Cayley.Comparison.Naturality.Elements.Relation using (module Bridge)
open import Cayley.Comparison.Naturality.Elements.IdentityTowers using (module BridgeTw)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)

module AtModel {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
               (Q : Ob → ⊤ → Set)
               (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
               (φ : (a b c : Ob) (g : H b c) (f : H a b)
                  → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  -- Re-exported, so that users spell every name as the lemmas below do
  -- (comparing two spellings of a function-typed argument
  -- η-expands and unfolds it).
  open Bridge H m Q F φ public
  open Ω public using (ΩC ; ΩT ; Ωo)
  open BridgeTw H m Q F φ public using (TwE)
  open Pointwise H m Q F φ public using (PtTw ; CmpTw ; ΦE)
  open PtWords H m Q F φ public
    using (Leaf ; LZ ; extZ ; rootZ ; LS ; extS ; hᴿ ; sucLeaf ; SrcL ; Hyp ; SrcLE ; PtLeaf ; PtHyp ; CPE ; CellP ; CellPE)
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ public using (Fᴿ ; rᴿ ; sucRel ; SrcE ; ΠhomJ ; CellE)
  open Roots H m Q F φ public using (SrcL-fib ; SrcL-Π ; RootLeaf)
  open IPi ∫H ∫m public using (IΠ ; IΠE ; IΠ-map)

  ----------------------------------------------------------------------
  -- One letter: an ∫-letter is a source letter with a lift path.

  HL : {x : Ob} (ŵx : Q x tt) {d₁ d₂ : Ob} (dᵣ : d₁ ≡ d₂) {d∫ : ∫Ob} {d̂ : Q d₂ tt} (db : BO d∫ d₁ d₂ dᵣ d̂)
     → Σ (H x d₁) (λ h → Fᴿ refl dᵣ h tt ŵx ≡ d̂) ≃ ∫H (x , ŵx) d∫
  HL ŵx refl refl = ≃-refl

  HLr : {x : Ob} (ŵx : Q x tt) {d₁ d₂ : Ob} (dᵣ : d₁ ≡ d₂) {d∫ : ∫Ob} {d̂ : Q d₂ tt} (db : BO d∫ d₁ d₂ dᵣ d̂)
        (h : H x d₁) (p : Fᴿ refl dᵣ h tt ŵx ≡ d̂)
      → homB {c∫ = x , ŵx} refl refl dᵣ db (fst (HL ŵx dᵣ db) (h , p)) h (Fᴿ refl dᵣ h) (rᴿ refl dᵣ h) p
  HLr ŵx refl refl h p = refl

  homB-elim : {x : Ob} (ŵx : Q x tt) {d₁ d₂ : Ob} (dᵣ : d₁ ≡ d₂) {d∫ : ∫Ob} {d̂ : Q d₂ tt} (db : BO d∫ d₁ d₂ dᵣ d̂)
              (R : (h∫ : ∫H (x , ŵx) d∫) (h₁ : H x d₁) (h₂ : Fam x d₂) (hᵣ : homR refl dᵣ h₁ h₂) (ȟ : h₂ tt ŵx ≡ d̂)
                 → homB {c∫ = x , ŵx} refl refl dᵣ db h∫ h₁ h₂ hᵣ ȟ → Set)
            → ((h₁ : H x d₁) (ȟ : Fᴿ refl dᵣ h₁ tt ŵx ≡ d̂)
               → R (fst (HL ŵx dᵣ db) (h₁ , ȟ)) h₁ (Fᴿ refl dᵣ h₁) (rᴿ refl dᵣ h₁) ȟ (HLr ŵx dᵣ db h₁ ȟ))
            → (h∫ : ∫H (x , ŵx) d∫) (h₁ : H x d₁) (h₂ : Fam x d₂) (hᵣ : homR refl dᵣ h₁ h₂) (ȟ : h₂ tt ŵx ≡ d̂)
              (h𝔅 : homB {c∫ = x , ŵx} refl refl dᵣ db h∫ h₁ h₂ hᵣ ȟ) → R h∫ h₁ h₂ hᵣ ȟ h𝔅
  homB-elim {x} ŵx {d₂ = d} refl refl R k .(h₁ , ȟ) h₁ .(F x d h₁) refl ȟ refl = k h₁ ȟ

  ΠhomJ-β : {x₁ x₂ y₁ y₂ : Ob} (p : x₁ ≡ x₂) (q : y₁ ≡ y₂) (u : H x₁ y₁) (R : (v : Fam x₂ y₂) → homR p q u v → Set)
            (k : (v : Fam x₂ y₂) (r : homR p q u v) → R v r) → fst (ΠhomJ p q u R) k ≡ k (Fᴿ p q u) (rᴿ p q u)
  ΠhomJ-β refl refl u R k = refl

  ----------------------------------------------------------------------
  -- The leaf hypothesis, and its steps.

  SIL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → Leaf j B → (I∫.⟦ Γ ▷W j ⟧C → Set) → Set₁
  SIL j {Γ} B K K∫ =
    (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂) (L : Set) (ext : L → ΩC (Γ ▷W j) w₂)
    (ρ : (l : L) → Σ (I∫.⟦ Γ ▷W j ⟧C) (λ δ → 𝔅C (Γ ▷W j) δ w₁ w₂ wᵣ (ext l))) (d₁ : I₁.⟦ B ⟧T w₁)
    → ((l : L) → K∫ (fst (ρ l))) ≃ K w₁ w₂ wᵣ L ext d₁

  -- The related ∫-points one letter up.
  ρS : (j : ℕᵉ) {Γ : Con} {w₁ : I₁.⟦ Γ ▷W j ⟧C} {w₂ : I₂.⟦ Γ ▷W j ⟧C} {wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂} {L : Set}
       {ext : L → ΩC (Γ ▷W j) w₂}
       (ρ : (l : L) → Σ (I∫.⟦ Γ ▷W j ⟧C) (λ δ → 𝔅C (Γ ▷W j) δ w₁ w₂ wᵣ (ext l)))
       (x : Ob) (h : H x (I₁.⟦ fstW j ⟧o w₁)) (l' : LS L ext (fstW j) (hᴿ j wᵣ h))
     → Σ (I∫.⟦ Γ ▷W suc j ⟧C)
         (λ δ → 𝔅C (Γ ▷W suc j) δ ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
                   (extS j ext (hᴿ j wᵣ h) l'))
  ρS j {wᵣ = wᵣ} ρ x h l' =
      ( (fst (ρ (fst l')) , (x , fst (snd l')))
      , fst (HL (fst (snd l')) (⟦ fstW j ⟧oᴿ wᵣ) (𝔅o (fstW j) (snd (ρ (fst l'))))) (h , snd (snd l')))
    , ( (snd (ρ (fst l')) , refl)
      , HLr (fst (snd l')) (⟦ fstW j ⟧oᴿ wᵣ) (𝔅o (fstW j) (snd (ρ (fst l')))) h (snd (snd l')))

  stepK∫ : (j : ℕᵉ) {Γ : Con} → (I∫.⟦ Γ ▷W suc j ⟧C → Set) → Ob → I∫.⟦ Γ ▷W j ⟧C → Set
  stepK∫ j K∫ x δ = (ŵ : Q x tt) (h∫ : ∫H (x , ŵ) (I∫.⟦ fstW j ⟧o δ)) → K∫ ((δ , (x , ŵ)) , h∫)

  sucK∫ : (j : ℕᵉ) {Γ : Con} → (I∫.⟦ Γ ▷W suc j ⟧C → Set) → I∫.⟦ Γ ▷W j ⟧C → Set
  sucK∫ j K∫ δ = (x∫ : ∫Ob) (h∫ : ∫H x∫ (I∫.⟦ fstW j ⟧o δ)) → K∫ ((δ , x∫) , h∫)

  stepSIL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (K : Leaf (suc j) B) (K∫ : I∫.⟦ Γ ▷W suc j ⟧C → Set)
          → SIL (suc j) B K K∫ → (x : Ob)
          → SIL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K x) (stepK∫ j K∫ x)
  stepSIL j {Γ} B K K∫ siL x w₁ w₂ wᵣ L ext ρ d₁ =
      Π-fib (λ l → Π-fib (λ ŵ →
          Π-base (HL ŵ (⟦ fstW j ⟧oᴿ wᵣ) (𝔅o (fstW j) (snd (ρ l)))) (λ h∫ → K∫ ((fst (ρ l) , (x , ŵ)) , h∫))
        ● curry))
    ● reord
    ● Π-fib (λ h → siL ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
                      (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h)) (ρS j ρ x h) (d₁ x h))
    where
      D : (h : H x (I₁.⟦ fstW j ⟧o w₁)) → LS L ext (fstW j) (hᴿ j wᵣ h) → Set
      D h l' = K∫ (fst (ρS j ρ x h l'))

      curry : {ŵ : Q x tt} {l : L}
            → ((hp : Σ (H x (I₁.⟦ fstW j ⟧o w₁)) (λ h → hᴿ j wᵣ h tt ŵ ≡ Ωo (fstW j) (ext l))) → D (fst hp) (l , ŵ , snd hp))
            ≃ ((h : H x (I₁.⟦ fstW j ⟧o w₁)) (p : hᴿ j wᵣ h tt ŵ ≡ Ωo (fstW j) (ext l)) → D h (l , ŵ , p))
      curry = (λ k h p → k (h , p)) , qinv→isEquiv (λ k hp → k (fst hp) (snd hp)) (λ _ → refl) (λ _ → refl)

      reord : ((l : L) (ŵ : Q x tt) (h : H x (I₁.⟦ fstW j ⟧o w₁)) (p : hᴿ j wᵣ h tt ŵ ≡ Ωo (fstW j) (ext l)) → D h (l , ŵ , p))
            ≃ ((h : H x (I₁.⟦ fstW j ⟧o w₁)) (l' : LS L ext (fstW j) (hᴿ j wᵣ h)) → D h l')
      reord = (λ k h l' → k (fst l') (fst (snd l')) h (snd (snd l')))
            , qinv→isEquiv (λ k l ŵ h p → k h (l , ŵ , p)) (λ _ → refl) (λ _ → refl)

  sucSIL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (K : Leaf (suc j) B) (K∫ : I∫.⟦ Γ ▷W suc j ⟧C → Set)
         → SIL (suc j) B K K∫ → SIL j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucK∫ j K∫)
  sucSIL j {Γ} B K K∫ siL w₁ w₂ wᵣ L ext ρ d₁ =
    reord ● Π-fib (λ x → stepSIL j B K K∫ siL x w₁ w₂ wᵣ L ext ρ d₁)
    where
      reord : ((l : L) → sucK∫ j K∫ (fst (ρ l))) ≃ ((x : Ob) (l : L) → stepK∫ j K∫ x (fst (ρ l)))
      reord = (λ k x l ŵ h → k l (x , ŵ) h) , qinv→isEquiv (λ k l x∫ h → k (fst x∫) l (snd x∫) h) (λ _ → refl) (λ _ → refl)

  -- At the towers: TwE, with propositional sources.
  ptSIL : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B) → ((w : I₁.⟦ Γ ▷W j ⟧C) → isProp (I₁.⟦ B ⟧T w))
        → SIL j B (PtLeaf j t) I∫.⟦ B ⟧T
  ptSIL j t hP w₁ w₂ wᵣ L ext ρ d₁ =
    Π-fib (λ l → fst (TwE t (snd (ρ l))) ● Σ-prop-base (PtTw t wᵣ (ext l)) (hP w₁) d₁)

  ----------------------------------------------------------------------
  -- SI.

  -- The related ∫-points of the words of length zero.
  ρ₀ : {Γ : Con} {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
       (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (a b c : Ob) (gg : H b c) (ff : H a b) (l : LZ ⊤ (F b c gg) (F a b ff))
     → Σ (I∫.⟦ Γ ▷W zero ⟧C) (λ δ → 𝔅C (Γ ▷W zero) δ (((((γ₁ , a) , b) , c) , gg) , ff)
                                       (((((γ₂ , a) , b) , c) , F b c gg) , F a b ff)
                                       (((((γᵣ , refl) , refl) , refl) , refl) , refl)
                                       (extZ (λ _ → ω) (F b c gg) (F a b ff) l))
  ρ₀ {γ∫ = γ∫} g a b c gg ff l =
      (((((γ∫ , (a , fst (snd l))) , (b , fst (snd (snd l)))) , (c , fst (snd (snd (snd l)))))
        , (gg , fst (snd (snd (snd (snd l)))))) , (ff , snd (snd (snd (snd (snd l))))))
    , (((((g , refl) , refl) , refl) , refl) , refl)

  SI : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K : Leaf j B) (K∫ : I∫.⟦ Γ ▷W j ⟧C → Set) → SIL j B K K∫
     → {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
       (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
     → IΠ j {Γ} K∫ γ∫ ≃ SrcL j B K γᵣ ⊤ (λ _ → ω) c₁
  SI zero {Γ} B K K∫ siL {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g c₁ =
      reord
    ● Π-fib λ a → Π-fib λ b → Π-fib λ c → Π-fib λ gg → Π-fib λ ff →
        siL (((((γ₁ , a) , b) , c) , gg) , ff) (((((γ₂ , a) , b) , c) , F b c gg) , F a b ff)
            (((((γᵣ , refl) , refl) , refl) , refl) , refl)
            (LZ ⊤ (F b c gg) (F a b ff)) (extZ (λ _ → ω) (F b c gg) (F a b ff)) (ρ₀ g a b c gg ff) (c₁ a b c gg ff)
    where
      reord : IΠ zero {Γ} K∫ γ∫
            ≃ ((a b c : Ob) (gg : H b c) (ff : H a b) (l : LZ ⊤ (F b c gg) (F a b ff)) → K∫ (fst (ρ₀ g a b c gg ff l)))
      reord = (λ k a b c gg ff l → k (a , fst (snd l)) (b , fst (snd (snd l))) (c , fst (snd (snd (snd l))))
                                     (gg , fst (snd (snd (snd (snd l))))) (ff , snd (snd (snd (snd (snd l))))))
            , qinv→isEquiv (λ k a∫ b∫ c∫ g∫ f∫ → k (fst a∫) (fst b∫) (fst c∫) (fst g∫) (fst f∫)
                                                     (tt , snd a∫ , snd b∫ , snd c∫ , snd g∫ , snd f∫))
                           (λ _ → refl) (λ _ → refl)
  SI (suc j) B K K∫ siL g c₁ =
    SI j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucK∫ j K∫) (sucSIL j B K K∫ siL) g c₁

  ----------------------------------------------------------------------
  -- Leaf maps under the words.

  LeafMap : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → Leaf j B → Leaf j B → Set₁
  LeafMap j {Γ} B K K' =
    (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂) (L : Set) (ext : L → ΩC (Γ ▷W j) w₂)
    (d₁ : I₁.⟦ B ⟧T w₁) → K w₁ w₂ wᵣ L ext d₁ → K' w₁ w₂ wᵣ L ext d₁

  sucMap : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) {K K' : Leaf (suc j) B}
         → LeafMap (suc j) B K K' → LeafMap j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucLeaf j B K')
  sucMap j B κ w₁ w₂ wᵣ L ext d₁ y x h = κ _ _ _ _ _ _ (y x h)

  SrcL-map : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {K K' : Leaf j B} → LeafMap j B K K'
           → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
             (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
           → SrcL j B K γᵣ L₀ ext₀ c₁ → SrcL j B K' γᵣ L₀ ext₀ c₁
  SrcL-map zero    B κ γᵣ L₀ ext₀ c₁ x = λ a b c g f → κ _ _ _ _ _ _ (x a b c g f)
  SrcL-map (suc j) B {K} {K'} κ γᵣ L₀ ext₀ c₁ x =
    SrcL-map j (Πo (Π (hom oz (oso (fstW j))) B)) {sucLeaf j B K} {sucLeaf j B K'} (sucMap j B κ) γᵣ L₀ ext₀ c₁ x

  SrcL-map-∘ : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) {K K' K'' : Leaf j B} (κ : LeafMap j B K' K'') (κ' : LeafMap j B K K')
               {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
               (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (x : SrcL j B K γᵣ L₀ ext₀ c₁)
             → SrcL-map j B κ γᵣ L₀ ext₀ c₁ (SrcL-map j B κ' γᵣ L₀ ext₀ c₁ x)
               ≡ SrcL-map j B {K} {K''} (λ w₁ w₂ wᵣ L ext d₁ k → κ w₁ w₂ wᵣ L ext d₁ (κ' w₁ w₂ wᵣ L ext d₁ k)) γᵣ L₀ ext₀ c₁ x
  SrcL-map-∘ zero    B κ κ' γᵣ L₀ ext₀ c₁ x = refl
  SrcL-map-∘ (suc j) B {K} {K'} {K''} κ κ' γᵣ L₀ ext₀ c₁ x =
    SrcL-map-∘ j (Πo (Π (hom oz (oso (fstW j))) B)) {sucLeaf j B K} {sucLeaf j B K'} {sucLeaf j B K''}
               (sucMap j B κ) (sucMap j B κ') γᵣ L₀ ext₀ c₁ x

  SL-fib-map : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K K' : Leaf j B)
               (e : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
                    (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) (d₁ : I₁.⟦ B ⟧T w₁)
                  → K w₁ w₂ wᵣ L ext d₁ ≃ K' w₁ w₂ wᵣ L ext d₁)
               {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
               (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (x : SrcL j B K γᵣ L₀ ext₀ c₁)
             → fst (SrcL-fib j B K K' e γᵣ L₀ ext₀ c₁) x
               ≡ SrcL-map j B (λ w₁ w₂ wᵣ L ext d₁ → fst (e w₁ w₂ wᵣ L ext d₁)) γᵣ L₀ ext₀ c₁ x
  SL-fib-map zero    B K K' e γᵣ L₀ ext₀ c₁ x = refl
  SL-fib-map (suc j) B K K' e γᵣ L₀ ext₀ c₁ x =
    SL-fib-map j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucLeaf j B K')
               (λ w₁ w₂ wᵣ L ext d₁ → Π-fib λ x → Π-fib λ h → e _ _ _ _ _ _) γᵣ L₀ ext₀ c₁ x

  -- Support.RootedWords.SrcL-Π's forward map: evaluation at the index, under the
  -- words.
  SrcL-Π-fwd : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (X : Set) (K : X → Leaf j B)
               {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
               (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (y : SrcL j B (λ w₁ w₂ wᵣ L ext d₁ → (x : X) → K x w₁ w₂ wᵣ L ext d₁) γᵣ L₀ ext₀ c₁)
               (x : X)
             → fst (SrcL-Π j B X K γᵣ L₀ ext₀ c₁) y x
               ≡ SrcL-map j B (λ w₁ w₂ wᵣ L ext d₁ k → k x) γᵣ L₀ ext₀ c₁ y
  SrcL-Π-fwd zero    B X K γᵣ L₀ ext₀ c₁ y x = refl
  SrcL-Π-fwd (suc j) B X K γᵣ L₀ ext₀ c₁ y x =
      SrcL-Π-fwd j B' X (λ x → sucLeaf j B (K x)) γᵣ L₀ ext₀ c₁ (fst (SrcL-fib j B' K₁ K₂ sw γᵣ L₀ ext₀ c₁) y) x
    ∙ ap (SrcL-map j B' (λ w₁ w₂ wᵣ L ext d₁ k → k x) γᵣ L₀ ext₀ c₁) (SL-fib-map j B' K₁ K₂ sw γᵣ L₀ ext₀ c₁ y)
    ∙ SrcL-map-∘ j B' {K₁} {K₂} (λ w₁ w₂ wᵣ L ext d₁ k → k x) (λ w₁ w₂ wᵣ L ext d₁ → fst (sw w₁ w₂ wᵣ L ext d₁))
                 γᵣ L₀ ext₀ c₁ y
    where
      B' = Πo (Π (hom oz (oso (fstW j))) B)
      K₁ = sucLeaf j B (λ w₁ w₂ wᵣ L ext d₁ → (x : X) → K x w₁ w₂ wᵣ L ext d₁)
      K₂ = λ w₁ w₂ wᵣ L ext d₁ → (x : X) → sucLeaf j B (K x) w₁ w₂ wᵣ L ext d₁
      sw = λ w₁ w₂ wᵣ L ext d₁ →
             ((λ φ x a₁ a₂ → φ a₁ a₂ x) , qinv→isEquiv (λ ψ a₁ a₂ x → ψ x a₁ a₂) (λ _ → refl) (λ _ → refl))

  -- SI is natural in leaf maps.
  RS : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K K' : Leaf j B) (K∫ K∫' : I∫.⟦ Γ ▷W j ⟧C → Set)
       (siL : SIL j B K K∫) (siL' : SIL j B K' K∫')
       (κ : LeafMap j B K K') (κ∫ : (δ : I∫.⟦ Γ ▷W j ⟧C) → K∫ δ → K∫' δ)
       (cpt : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂) (L : Set)
              (ext : L → ΩC (Γ ▷W j) w₂)
              (ρ : (l : L) → Σ (I∫.⟦ Γ ▷W j ⟧C) (λ δ → 𝔅C (Γ ▷W j) δ w₁ w₂ wᵣ (ext l))) (d₁ : I₁.⟦ B ⟧T w₁)
              (b : (l : L) → K∫ (fst (ρ l)))
            → fst (siL' w₁ w₂ wᵣ L ext ρ d₁) (λ l → κ∫ _ (b l)) ≡ κ w₁ w₂ wᵣ L ext d₁ (fst (siL w₁ w₂ wᵣ L ext ρ d₁) b))
       {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
       (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (x : IΠ j {Γ} K∫ γ∫)
     → fst (SI j B K' K∫' siL' g c₁) (IΠ-map j {Γ} κ∫ γ∫ x)
       ≡ SrcL-map j B κ γᵣ ⊤ (λ _ → ω) c₁ (fst (SI j B K K∫ siL g c₁) x)
  RS zero B K K' K∫ K∫' siL siL' κ κ∫ cpt {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g c₁ x =
    funext λ a → funext λ b → funext λ c → funext λ gg → funext λ ff →
      cpt (((((γ₁ , a) , b) , c) , gg) , ff) (((((γ₂ , a) , b) , c) , F b c gg) , F a b ff)
          (((((γᵣ , refl) , refl) , refl) , refl) , refl)
          (LZ ⊤ (F b c gg) (F a b ff)) (extZ (λ _ → ω) (F b c gg) (F a b ff)) (ρ₀ g a b c gg ff) (c₁ a b c gg ff)
          (λ l → x (a , fst (snd l)) (b , fst (snd (snd l))) (c , fst (snd (snd (snd l))))
                   (gg , fst (snd (snd (snd (snd l))))) (ff , snd (snd (snd (snd (snd l))))))
  RS (suc j) {Γ} B K K' K∫ K∫' siL siL' κ κ∫ cpt g c₁ x =
    RS j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) (sucLeaf j B K') (sucK∫ j K∫) (sucK∫ j K∫')
       (sucSIL j B K K∫ siL) (sucSIL j B K' K∫' siL') (sucMap j B κ) (λ δ k x∫ h∫ → κ∫ _ (k x∫ h∫))
       (λ w₁ w₂ wᵣ L ext ρ d₁ b → funext λ x → funext λ h →
          cpt ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
              (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h)) (ρS j ρ x h) (d₁ x h)
              (λ l' → b (fst l') (x , fst (snd l'))
                        (fst (HL (fst (snd l')) (⟦ fstW j ⟧oᴿ wᵣ) (𝔅o (fstW j) (snd (ρ (fst l'))))) (h , snd (snd l')))))
       g c₁ x

  ----------------------------------------------------------------------
  -- The graph lemma.

  HypE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T → Set
  HypE j {Γ} B Bᴿ = (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
                    (d₁ : I₁.⟦ B ⟧T w₁) (d₂ : I₂.⟦ B ⟧T w₂) → ⟦ B ⟧Tᴿ wᵣ d₁ d₂ ≃ Bᴿ w₁ w₂ wᵣ d₁ d₂

  -- SrcE's and SrcLE's hypotheses one letter up (as
  -- CayleySide.LetterContraction.SrcE's local hyp' and
  -- CayleySide.PointwiseCells's private sucHyp).
  HE' : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
      → HypE (suc j) B Bᴿ → HypE j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ)
  HE' j B Bᴿ hyp w₁ w₂ wᵣ d₁ d₂ =
    ΠoJ _ ● Π-fib (λ x → Π-fib (λ h → ΠhomJ refl (⟦ fstW j ⟧oᴿ wᵣ) h _ ● hyp _ _ _ _ _))

  HL' : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
        (K : Leaf (suc j) B) → Hyp (suc j) B Bᴿ K
      → Hyp j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (sucLeaf j B K)
  HL' j B Bᴿ K hyp w₁ w₂ wᵣ L ext rE d₁ d₂ ď =
    Π-fib λ x → Π-fib λ h →
      hyp ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
          (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h))
          (rootS (λ l → Ωo (fstW j) (ext l)) rE (λ ŵx → hᴿ j wᵣ h tt ŵx))
          (d₁ x h) (d₂ x (hᴿ j wᵣ h))
          (λ l' → ď (fst l') x (fst (snd l')) (hᴿ j wᵣ h) (snd (snd l')))

  GLL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
        (hE : HypE j B Bᴿ) (K : Leaf j B) (hL : Hyp j B Bᴿ K) (siL : SIL j B K I∫.⟦ B ⟧T) → Set₁
  GLL j {Γ} B Bᴿ hE K hL siL =
    (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂) (L : Set) (ext : L → ΩC (Γ ▷W j) w₂)
    (rE : isEquiv (λ l → Ωo (fstW j) (ext l)))
    (ρ : (l : L) → Σ (I∫.⟦ Γ ▷W j ⟧C) (λ δ → 𝔅C (Γ ▷W j) δ w₁ w₂ wᵣ (ext l)))
    (b∫ : (l : L) → I∫.⟦ B ⟧T (fst (ρ l))) (d₁ : I₁.⟦ B ⟧T w₁) (b₂ : I₂.⟦ B ⟧T w₂) (bᵣ : ⟦ B ⟧Tᴿ wᵣ d₁ b₂)
    (ǎ : (l : L) → ΩT B (ext l) b₂)
    → fst (siL w₁ w₂ wᵣ L ext ρ d₁) b∫ ≡ fst (hL w₁ w₂ wᵣ L ext rE d₁ b₂ ǎ) (fst (hE w₁ w₂ wᵣ d₁ b₂) bᵣ)
    → (l : L) → 𝔅T B (snd (ρ l)) (b∫ l) d₁ b₂ bᵣ (ǎ l)

  sucGLL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
           (hE : HypE (suc j) B Bᴿ) (K : Leaf (suc j) B) (hL : Hyp (suc j) B Bᴿ K) (siL : SIL (suc j) B K I∫.⟦ B ⟧T)
         → GLL (suc j) B Bᴿ hE K hL siL
         → GLL j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (HE' j B Bᴿ hE) (sucLeaf j B K) (HL' j B Bᴿ K hL)
               (sucSIL j B K I∫.⟦ B ⟧T siL)
  sucGLL j {Γ} B Bᴿ hE K hL siL glL w₁ w₂ wᵣ L ext rE ρ b∫ d₁ b₂ bᵣ ǎ e l .(x , x̂) x .x refl x̂ refl =
    homB-elim x̂ (⟦ fstW j ⟧oᴿ wᵣ) (𝔅o (fstW j) (snd (ρ l)))
      (λ h∫ h₁ h₂ hᵣ ȟ h𝔅 → 𝔅T B {γᵣ = (wᵣ , refl) , hᵣ} ((snd (ρ l) , refl) , h𝔅) (b∫ l (x , x̂) h∫) (d₁ x h₁) (b₂ x h₂)
                                (bᵣ x x refl h₁ h₂ hᵣ) (ǎ l x x̂ h₂ ȟ))
      (λ h₁ ȟ → glL ((w₁ , x) , h₁) ((w₂ , x) , hᴿ j wᵣ h₁) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h₁)
                    (LS L ext (fstW j) (hᴿ j wᵣ h₁)) (extS j ext (hᴿ j wᵣ h₁))
                    (rootS (λ l → Ωo (fstW j) (ext l)) rE (λ ŵx → hᴿ j wᵣ h₁ tt ŵx))
                    (ρS j ρ x h₁)
                    (λ l' → b∫ (fst l') (x , fst (snd l'))
                              (fst (HL (fst (snd l')) (⟦ fstW j ⟧oᴿ wᵣ) (𝔅o (fstW j) (snd (ρ (fst l'))))) (h₁ , snd (snd l'))))
                    (d₁ x h₁) (b₂ x (hᴿ j wᵣ h₁)) (bᵣ x x refl h₁ (hᴿ j wᵣ h₁) (rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h₁))
                    (λ l' → ǎ (fst l') x (fst (snd l')) (hᴿ j wᵣ h₁) (snd (snd l')))
                    (e' h₁) (l , x̂ , ȟ))
    where
      e' : (h₁ : H x (I₁.⟦ fstW j ⟧o w₁)) → _
      e' h₁ = happly (happly e x) h₁
            ∙ ap (λ z → fst (hL ((w₁ , x) , h₁) ((w₂ , x) , hᴿ j wᵣ h₁) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h₁)
                                (LS L ext (fstW j) (hᴿ j wᵣ h₁)) (extS j ext (hᴿ j wᵣ h₁))
                                (rootS (λ l → Ωo (fstW j) (ext l)) rE (λ ŵx → hᴿ j wᵣ h₁ tt ŵx))
                                (d₁ x h₁) (b₂ x (hᴿ j wᵣ h₁))
                                (λ l' → ǎ (fst l') x (fst (snd l')) (hᴿ j wᵣ h₁) (snd (snd l'))))
                            (fst (hE ((w₁ , x) , h₁) ((w₂ , x) , hᴿ j wᵣ h₁)
                                     ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h₁) (d₁ x h₁) (b₂ x (hᴿ j wᵣ h₁))) z))
                 (ΠhomJ-β refl (⟦ fstW j ⟧oᴿ wᵣ) h₁ _ (bᵣ x x refl h₁))

  GL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
       (hE : HypE j B Bᴿ) (K : Leaf j B) (hL : Hyp j B Bᴿ K) (siL : SIL j B K I∫.⟦ B ⟧T) → GLL j B Bᴿ hE K hL siL
     → {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
       (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
       (c∫ : I∫.⟦ ΠW j B ⟧T γ∫) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (cᵣ : ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂)
       (č : ΩT (ΠW j B) ω c₂)
     → fst (SI j B K I∫.⟦ B ⟧T siL g c₁) (fst (IΠE j B γ∫) c∫)
       ≡ fst (SrcLE j B Bᴿ K hL γᵣ ⊤ (tt , λ _ → refl) (λ _ → ω) c₁ c₂ (λ _ → č)) (fst (SrcE j B Bᴿ hE γᵣ c₁ c₂) cᵣ)
     → 𝔅T (ΠW j B) g c∫ c₁ c₂ cᵣ č
  GL zero {Γ} B Bᴿ hE K hL siL glL {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g c∫ c₁ c₂ cᵣ č e
     .(a , â) a .a refl â refl .(b , b̂) b .b refl b̂ refl .(c , ĉ) c .c refl ĉ refl
     .(gg , ǧ) gg .(F b c gg) refl ǧ refl .(ff , f̌) ff .(F a b ff) refl f̌ refl =
    glL (((((γ₁ , a) , b) , c) , gg) , ff) (((((γ₂ , a) , b) , c) , F b c gg) , F a b ff)
        (((((γᵣ , refl) , refl) , refl) , refl) , refl)
        (LZ ⊤ (F b c gg) (F a b ff)) (extZ (λ _ → ω) (F b c gg) (F a b ff))
        (rootZ ⊤ (tt , λ _ → refl) (F b c gg) (F a b ff))
        (ρ₀ g a b c gg ff)
        (λ l → c∫ (a , fst (snd l)) (b , fst (snd (snd l))) (c , fst (snd (snd (snd l))))
                  (gg , fst (snd (snd (snd (snd l))))) (ff , snd (snd (snd (snd (snd l))))))
        (c₁ a b c gg ff) (c₂ a b c (F b c gg) (F a b ff))
        (cᵣ a a refl b b refl c c refl gg (F b c gg) refl ff (F a b ff) refl)
        (λ l → č a (fst (snd l)) b (fst (snd (snd l))) c (fst (snd (snd (snd l))))
                 (F b c gg) (fst (snd (snd (snd (snd l))))) (F a b ff) (snd (snd (snd (snd (snd l))))))
        (happly (happly (happly (happly (happly e a) b) c) gg) ff)
        (tt , â , b̂ , ĉ , ǧ , f̌)
  GL (suc j) B Bᴿ hE K hL siL glL g c∫ c₁ c₂ cᵣ č e =
    GL j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (HE' j B Bᴿ hE) (sucLeaf j B K) (HL' j B Bᴿ K hL)
       (sucSIL j B K I∫.⟦ B ⟧T siL) (sucGLL j B Bᴿ hE K hL siL glL) g c∫ c₁ c₂ cᵣ č e

  -- At the towers.
  ptGLL : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B) (hP : (w : I₁.⟦ Γ ▷W j ⟧C) → isProp (I₁.⟦ B ⟧T w))
        → GLL j B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) (PtLeaf j t) (PtHyp j t) (ptSIL j t hP)
  ptGLL j t hP w₁ w₂ wᵣ L ext rE ρ b∫ d₁ b₂ bᵣ ǎ e l =
    inv (snd (TwE t (snd (ρ l))) (b∫ l) d₁ b₂ bᵣ (ǎ l))
        ( sym (inv-η (Σ-prop-base (PtTw t wᵣ (ext l)) (hP w₁) d₁) (fst (fst (TwE t (snd (ρ l)))) (b∫ l)))
        ∙ ap (inv (Σ-prop-base (PtTw t wᵣ (ext l)) (hP w₁) d₁)) (happly e l))

  ----------------------------------------------------------------------
  -- The ∫-partner of a pointwise cell, and its relation to the Cayley side's
  -- relational cell (CayleySide.PointwiseCells.CPE's CellE ● CellPE, spelled
  -- generically).

  CEt : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B)
        {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (ω : ΩC Γ γ₂)
        (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (č : ΩT (ΠW j B) ω c₂)
      → ⟦ ΠW j B ⟧Tᴿ γᵣ c₁ c₂ ≃ SrcL j B (PtLeaf j t) γᵣ ⊤ (λ _ → ω) c₁
  CEt j {B = B} t γᵣ ω c₁ c₂ č =
      SrcE j B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) γᵣ c₁ c₂
    ● SrcLE j B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (PtLeaf j t) (PtHyp j t) γᵣ ⊤ (tt , λ _ → refl) (λ _ → ω) c₁ c₂ (λ _ → č)

  -- Opaque: at a closed level its values compute,
  -- and types that mention them would be compared by evaluating them.
  abstract
    partT : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B) (hP : (w : I₁.⟦ Γ ▷W j ⟧C) → isProp (I₁.⟦ B ⟧T w))
            {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
            (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
          → SrcL j B (PtLeaf j t) γᵣ ⊤ (λ _ → ω) c₁ → I∫.⟦ ΠW j B ⟧T γ∫
    partT j {B = B} t hP {γ∫} g c₁ c = inv (IΠE j B γ∫) (inv (SI j B (PtLeaf j t) I∫.⟦ B ⟧T (ptSIL j t hP) g c₁) c)

    partT-β : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B) (hP : (w : I₁.⟦ Γ ▷W j ⟧C) → isProp (I₁.⟦ B ⟧T w))
              {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
              (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c : SrcL j B (PtLeaf j t) γᵣ ⊤ (λ _ → ω) c₁)
            → partT j t hP g c₁ c ≡ inv (IΠE j B γ∫) (inv (SI j B (PtLeaf j t) I∫.⟦ B ⟧T (ptSIL j t hP) g c₁) c)
    partT-β j t hP g c₁ c = refl

  partRel : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B) (hP : (w : I₁.⟦ Γ ▷W j ⟧C) → isProp (I₁.⟦ B ⟧T w))
            {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
            (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (č : ΩT (ΠW j B) ω c₂)
            (c : SrcL j B (PtLeaf j t) γᵣ ⊤ (λ _ → ω) c₁)
          → 𝔅T (ΠW j B) g (partT j t hP g c₁ c) c₁ c₂ (inv (CEt j t γᵣ ω c₁ c₂ č) c) č
  partRel j {B = B} t hP {γ∫} {γᵣ = γᵣ} {ω} g c₁ c₂ č c =
    GL j B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (λ _ _ _ _ _ → ≃-refl) (PtLeaf j t) (PtHyp j t) (ptSIL j t hP) (ptGLL j t hP)
       g (partT j t hP g c₁ c) c₁ c₂ (inv (CEt j t γᵣ ω c₁ c₂ č) c) č
       ( ap (λ z → fst (SI j B (PtLeaf j t) I∫.⟦ B ⟧T (ptSIL j t hP) g c₁) (fst (IΠE j B γ∫) z)) (partT-β j t hP g c₁ c)
       ∙ ap (fst (SI j B (PtLeaf j t) I∫.⟦ B ⟧T (ptSIL j t hP) g c₁))
            (inv-ε (IΠE j B γ∫) (inv (SI j B (PtLeaf j t) I∫.⟦ B ⟧T (ptSIL j t hP) g c₁) c))
       ∙ inv-ε (SI j B (PtLeaf j t) I∫.⟦ B ⟧T (ptSIL j t hP) g c₁) c
       ∙ sym (inv-ε (CEt j t γᵣ ω c₁ c₂ č) c))

  -- At the Cayley side's cells, spelled as CayleySide.PointwiseCells.CPE
  -- spells the relational cell (CellE ● CellPE), so that users compare it
  -- syntactically.
  partRelK : (k : ℕᵉ) (hP : (w : I₁.⟦ Γₖ k ▷W Lvl.m (tower k) ⟧C) → isProp (I₁.⟦ Lvl.B (tower k) ⟧T w))
             {γ∫ : I∫.⟦ Γₖ k ⟧C} {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} {γᵣ : ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂} {ω : ΩC (Γₖ k) γ₂}
             (g : 𝔅C (Γₖ k) γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ Aₖ k ⟧T γ₁) (c₂ : I₂.⟦ Aₖ k ⟧T γ₂) (č : ΩT (Aₖ k) ω c₂)
             (c : CellP k γᵣ ω c₁)
           → 𝔅T (Aₖ k) g (partT (Lvl.m (tower k)) (NC.bodyTw k) hP g c₁ c) c₁ c₂
                (inv (CellE k γᵣ c₁ c₂ ● CellPE k γᵣ ω c₁ c₂ č) c) č
  partRelK k hP g c₁ c₂ č c = partRel (Lvl.m (tower k)) (NC.bodyTw k) hP g c₁ c₂ č c

  ----------------------------------------------------------------------
  -- A level's full cell, and its rest part (the roots in the image of
  -- ι₀), spelled once here for the users of this module: SIf is SI at
  -- suc j, as the Cayley side's cells and partT spell it, and RSf is RS with
  -- the full cell in that spelling (comparing SI (suc j) … with SI j … at
  -- aliases of its function-typed arguments unfolds them).

  module Full (j : ℕᵉ) {Γ : Con} (B' : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B')
              (hP : (w : I₁.⟦ Γ ▷W suc j ⟧C) → isProp (I₁.⟦ B' ⟧T w)) {Y : Set} (ι₀ : Y → Ob) where

    Bₒ : Ty (Γ ▷W j)
    Bₒ = Πo (Π (hom oz (oso (fstW j))) B')

    Kr : Leaf j Bₒ
    Kr w₁ w₂ wᵣ L ext d₁ = (y : Y) → RootLeaf j B' (PtLeaf (suc j) t) (ι₀ y) w₁ w₂ wᵣ L ext d₁

    K∫r : I∫.⟦ Γ ▷W j ⟧C → Set
    K∫r δ = (y : Y) → stepK∫ j I∫.⟦ B' ⟧T (ι₀ y) δ

    siLr : SIL j Bₒ Kr K∫r
    siLr w₁ w₂ wᵣ L ext ρ d₁ =
        ((λ k y l → k l y) , qinv→isEquiv (λ k l y → k y l) (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ y → stepSIL j B' (PtLeaf (suc j) t) I∫.⟦ B' ⟧T (ptSIL (suc j) t hP) (ι₀ y) w₁ w₂ wᵣ L ext ρ d₁)

    κ : LeafMap j Bₒ (sucLeaf j B' (PtLeaf (suc j) t)) Kr
    κ w₁ w₂ wᵣ L ext d₁ k y = k (ι₀ y)

    κ∫ : (δ : I∫.⟦ Γ ▷W j ⟧C) → sucK∫ j I∫.⟦ B' ⟧T δ → K∫r δ
    κ∫ δ k y ŵ h∫ = k (ι₀ y , ŵ) h∫

    module _ {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
             (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) (c₁ : I₁.⟦ ΠW (suc j) B' ⟧T γ₁) where

      SIf : IΠ (suc j) {Γ} I∫.⟦ B' ⟧T γ∫ ≃ SrcL (suc j) B' (PtLeaf (suc j) t) γᵣ ⊤ (λ _ → ω) c₁
      SIf = SI (suc j) B' (PtLeaf (suc j) t) I∫.⟦ B' ⟧T (ptSIL (suc j) t hP) g c₁

      SIr : IΠ j {Γ} K∫r γ∫ ≃ SrcL j Bₒ Kr γᵣ ⊤ (λ _ → ω) c₁
      SIr = SI j Bₒ Kr K∫r siLr g c₁

      RSf : (x : IΠ (suc j) {Γ} I∫.⟦ B' ⟧T γ∫)
          → fst SIr (IΠ-map j {Γ} κ∫ γ∫ x) ≡ SrcL-map j Bₒ κ γᵣ ⊤ (λ _ → ω) c₁ (fst SIf x)
      RSf x = RS j Bₒ (sucLeaf j B' (PtLeaf (suc j) t)) Kr (sucK∫ j I∫.⟦ B' ⟧T) K∫r
                 (sucSIL j B' (PtLeaf (suc j) t) I∫.⟦ B' ⟧T (ptSIL (suc j) t hP)) siLr κ κ∫
                 (λ w₁ w₂ wᵣ L ext ρ d₁ b → refl) g c₁ x
