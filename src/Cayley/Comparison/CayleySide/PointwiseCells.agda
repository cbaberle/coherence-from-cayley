{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, a relational cell along a map into a family graph is
-- equivalent to a cell read at points, over cones of labels and paths.
--
-- Along F : H → Fam Q (Q : Ob → ⊤ → Set), a relational cell with its letters
-- contracted (CayleySide.LetterContraction.CellR) is read pointwise over the
-- source words and the Ω lifts of their target words
-- (CayleySide.PointwiseGeneric):
--
--   SrcL j B K γᵣ L₀ ext₀ c₁   Π over the source word (as
--                              CayleySide.LetterContraction.SrcF),
--                              accumulating the type of Ω lifts of the
--                              target word, a fat cone: for each object a
--                              free label ŵ, for each letter a path F u tt ŵ
--                              ≡ ŵ' (LZ, LS), with its extension to the Ω
--                              interpretation (extZ, extS); the leaf K
--                              receives the word and its lifts;
--   rootZ, rootS               the label of the word's first object (its
--                              root) is an equivalence from the lifts:
--                              each other label, with its path, is a
--                              singleton (fat and thin cones agree);
--   SrcLE                      SrcF j B Bᴿ γᵣ c₁ c₂ ≃ SrcL j B K γᵣ L₀ ext₀
--                              c₁, given Bᴿ ≃ K at every leaf whose lifts
--                              have the root equivalence, with the target
--                              cell's Ω lift č threaded to the leaves;
--   CellP k, CellPE k          the pointwise cell at level k (leaf:
--                              CayleySide.PointwiseGeneric.PtTw of the body,
--                              at every lift), and CellR k γᵣ c₁ c₂ ≃ CellP
--                              k γᵣ ω₀ c₁, for any target cell c₂ with Ω
--                              lift č over ω₀;
--   Cellsᴾ k, CPE k            the pointwise cells of the signature
--                              context, telescoped by level, and
--                              CPE k : Cellsᴾ k γ₁ γ₂ ω₂ ≃ ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂.
--
-- The pointwise cell type depends only on the source cell and the
-- relational data below it (not on the target cell or its lift); the
-- target cell and its lift enter the equivalence only.  Generic in the word
-- length and the level.
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.PointwiseCells where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Π-fib ; Σ-contr-fib)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; RelF)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.CayleySide.LetterContraction using (module Letters)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)

------------------------------------------------------------------------
-- Root equivalences.

-- A singleton over an equivalence: the new label, with a path from its
-- face to the old root, determines the old lifts.
rootS : {L A B : Set} (root : L → A) → isEquiv root → (h : B → A)
      → isEquiv (λ (z : Σ L (λ l → Σ B (λ b → h b ≡ root l))) → fst (snd z))
rootS {L} {A} {B} root rE h =
  snd ( ( (λ z → fst (snd z) , fst z , snd (snd z))
        , qinv→isEquiv (λ z → fst (snd z) , fst z , snd (snd z)) (λ _ → refl) (λ _ → refl))
      ● Σ-contr-fib (λ b → contr-≃ (Σ-base (root , rE) (λ a → h b ≡ a)) (singl-contr (h b))))

module PtWords {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
               (Q : Ob → ⊤ → Set)
               (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
               (φ : (a b c : Ob) (g : H b c) (f : H a b)
                  → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Letters H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ
  open Ω using (ΩC ; ΩT ; Ωo)

  ----------------------------------------------------------------------
  -- The lifts of a target word.

  -- The first letters g f of a word, over lifts L₀ of the base.
  LZ : (L₀ : Set) {a b c : Ob} (g₂ : RCo.Fam Ob Q b c) (f₂ : RCo.Fam Ob Q a b) → Set
  LZ L₀ {a} {b} {c} g₂ f₂ =
    Σ L₀ (λ _ → Σ (Q a tt) (λ ŵa → Σ (Q b tt) (λ ŵb → Σ (Q c tt) (λ ŵc → (g₂ tt ŵb ≡ ŵc) × (f₂ tt ŵa ≡ ŵb)))))

  extZ : {Γ : Con} {γ₂ : I₂.⟦ Γ ⟧C} {L₀ : Set} (ext₀ : L₀ → ΩC Γ γ₂) {a b c : Ob}
         (g₂ : RCo.Fam Ob Q b c) (f₂ : RCo.Fam Ob Q a b)
       → LZ L₀ g₂ f₂ → ΩC (Γ ▷W zero) (((((γ₂ , a) , b) , c) , g₂) , f₂)
  extZ ext₀ g₂ f₂ l =
    (((((ext₀ (fst l) , fst (snd l)) , fst (snd (snd l))) , fst (snd (snd (snd l))))
      , fst (snd (snd (snd (snd l))))) , snd (snd (snd (snd (snd l)))))

  rootZ : (L₀ : Set) → isContr L₀ → {a b c : Ob} (g₂ : RCo.Fam Ob Q b c) (f₂ : RCo.Fam Ob Q a b)
        → isEquiv (λ (l : LZ L₀ g₂ f₂) → fst (snd l))
  rootZ L₀ c₀ g₂ f₂ =
    qinv→isEquiv (λ ŵa → fst c₀ , ŵa , f₂ tt ŵa , g₂ tt (f₂ tt ŵa) , refl , refl) hη (λ _ → refl)
    where
      hη : (l : LZ L₀ g₂ f₂) → (fst c₀ , fst (snd l) , f₂ tt (fst (snd l)) , g₂ tt (f₂ tt (fst (snd l))) , refl , refl) ≡ l
      hη (l₀ , ŵa , _ , _ , refl , refl) = ap (λ z → z , ŵa , f₂ tt ŵa , g₂ tt (f₂ tt ŵa) , refl , refl) (snd c₀ l₀)

  -- One more letter h₂ : x → (the root), over lifts L of the word.
  LS : (L : Set) {Γ' : Con} {w₂ : I₂.⟦ Γ' ⟧C} (ext : L → ΩC Γ' w₂) (rt : Obj Γ') {x : Ob}
       (h₂ : RCo.Fam Ob Q x (I₂.⟦ rt ⟧o w₂)) → Set
  LS L ext rt {x} h₂ = Σ L (λ l → Σ (Q x tt) (λ ŵx → h₂ tt ŵx ≡ Ωo rt (ext l)))

  extS : {L : Set} (j : ℕᵉ) {Γ : Con} {w₂ : I₂.⟦ Γ ▷W j ⟧C} (ext : L → ΩC (Γ ▷W j) w₂) {x : Ob}
         (h₂ : RCo.Fam Ob Q x (I₂.⟦ fstW j ⟧o w₂))
       → LS L ext (fstW j) h₂ → ΩC (Γ ▷W suc j) ((w₂ , x) , h₂)
  extS j ext h₂ l' = (ext (fst l') , fst (snd l')) , snd (snd l')

  ----------------------------------------------------------------------
  -- Π over source words, with the lifts of the target words.

  Leaf : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → Set₁
  Leaf j {Γ} B = (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
                 (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) → I₁.⟦ B ⟧T w₁ → Set

  -- The target of the new letter of a word of length j + 1.
  hᴿ : (j : ℕᵉ) {Γ : Con} {w₁ : I₁.⟦ Γ ▷W j ⟧C} {w₂ : I₂.⟦ Γ ▷W j ⟧C} (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂) {x : Ob}
     → H x (I₁.⟦ fstW j ⟧o w₁) → RCo.Fam Ob Q x (I₂.⟦ fstW j ⟧o w₂)
  hᴿ j wᵣ h = Fᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h

  sucLeaf : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) → Leaf (suc j) B → Leaf j (Πo (Π (hom oz (oso (fstW j))) B))
  sucLeaf j B K w₁ w₂ wᵣ L ext d₁ =
    (x : Ob) (h : H x (I₁.⟦ fstW j ⟧o w₁))
    → K ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
        (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h)) (d₁ x h)

  SrcL : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → Leaf j B
       → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
       → I₁.⟦ ΠW j B ⟧T γ₁ → Set
  SrcL zero    B K {γ₁} {γ₂} γᵣ L₀ ext₀ c₁ =
    (a b c : Ob) (g : H b c) (f : H a b)
    → K (((((γ₁ , a) , b) , c) , g) , f) (((((γ₂ , a) , b) , c) , F b c g) , F a b f)
        (((((γᵣ , refl) , refl) , refl) , refl) , refl)
        (LZ L₀ (F b c g) (F a b f)) (extZ ext₀ (F b c g) (F a b f)) (c₁ a b c g f)
  SrcL (suc j) B K γᵣ L₀ ext₀ c₁ = SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (sucLeaf j B K) γᵣ L₀ ext₀ c₁

  -- A body relation and a leaf agree, at every leaf with the root
  -- equivalence and the target value's lifts.
  Hyp : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) → RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T → Leaf j B → Set₁
  Hyp j {Γ} B Bᴿ K =
    (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂)
    (L : Set) (ext : L → ΩC (Γ ▷W j) w₂) → isEquiv (λ l → Ωo (fstW j) (ext l))
    → (b₁ : I₁.⟦ B ⟧T w₁) (b₂ : I₂.⟦ B ⟧T w₂) (ǎ : (l : L) → ΩT B (ext l) b₂)
    → Bᴿ w₁ w₂ wᵣ b₁ b₂ ≃ K w₁ w₂ wᵣ L ext b₁

  private
    sucHyp : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc j)) (Bᴿ : RelF ⟦ Γ ▷W suc j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T)
             (K : Leaf (suc j) B) → Hyp (suc j) B Bᴿ K
           → Hyp j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (sucLeaf j B K)
    sucHyp j B Bᴿ K hyp w₁ w₂ wᵣ L ext rE d₁ d₂ ď =
      Π-fib λ x → Π-fib λ h →
        hyp ((w₁ , x) , h) ((w₂ , x) , hᴿ j wᵣ h) ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
            (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h))
            (rootS (λ l → Ωo (fstW j) (ext l)) rE (λ ŵx → hᴿ j wᵣ h tt ŵx))
            (d₁ x h) (d₂ x (hᴿ j wᵣ h))
            (λ l' → ď (fst l') x (fst (snd l')) (hᴿ j wᵣ h) (snd (snd l')))

  SrcLE : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (Bᴿ : RelF ⟦ Γ ▷W j ⟧Cᴿ I₁.⟦ B ⟧T I₂.⟦ B ⟧T) (K : Leaf j B)
        → Hyp j B Bᴿ K
        → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) → isContr L₀ → (ext₀ : L₀ → ΩC Γ γ₂)
          (c₁ : I₁.⟦ ΠW j B ⟧T γ₁) (c₂ : I₂.⟦ ΠW j B ⟧T γ₂) (č : (l₀ : L₀) → ΩT (ΠW j B) (ext₀ l₀) c₂)
        → SrcF j B Bᴿ γᵣ c₁ c₂ ≃ SrcL j B K γᵣ L₀ ext₀ c₁
  SrcLE zero    B Bᴿ K hyp γᵣ L₀ c₀ ext₀ c₁ c₂ č =
    Π-fib λ a → Π-fib λ b → Π-fib λ c → Π-fib λ g → Π-fib λ f →
      hyp _ _ _ (LZ L₀ (F b c g) (F a b f)) (extZ ext₀ (F b c g) (F a b f)) (rootZ L₀ c₀ (F b c g) (F a b f))
          (c₁ a b c g f) (c₂ a b c (F b c g) (F a b f))
          (λ l → č (fst l) a (fst (snd l)) b (fst (snd (snd l))) c (fst (snd (snd (snd l))))
                   (F b c g) (fst (snd (snd (snd (snd l))))) (F a b f) (snd (snd (snd (snd (snd l))))))
  SrcLE (suc j) B Bᴿ K hyp γᵣ L₀ c₀ ext₀ c₁ c₂ č =
    SrcLE j (Πo (Π (hom oz (oso (fstW j))) B)) (sucRel j B Bᴿ) (sucLeaf j B K) (sucHyp j B Bᴿ K hyp)
          γᵣ L₀ c₀ ext₀ c₁ c₂ č

  ----------------------------------------------------------------------
  -- The pointwise cells.

  PtLeaf : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} → Tw (fstW j) B → Leaf j B
  PtLeaf j t w₁ w₂ wᵣ L ext b₁ = (l : L) → PtTw t wᵣ (ext l) b₁

  PtHyp : (j : ℕᵉ) {Γ : Con} {B : Ty (Γ ▷W j)} (t : Tw (fstW j) B) → Hyp j B (λ w₁ w₂ wᵣ → ⟦ B ⟧Tᴿ wᵣ) (PtLeaf j t)
  PtHyp j t w₁ w₂ wᵣ L ext rE b₁ b₂ ǎ = ΦE t wᵣ L ext rE b₁ b₂ ǎ

  -- The pointwise cell at level k, over the lift ω₀ of the target point.
  CellP : (k : ℕᵉ) {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} → ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂ → ΩC (Γₖ k) γ₂
        → I₁.⟦ Aₖ k ⟧T γ₁ → Set
  CellP k γᵣ ω₀ c₁ =
    SrcL (Lvl.m (tower k)) (Lvl.B (tower k)) (PtLeaf (Lvl.m (tower k)) (NC.bodyTw k)) γᵣ ⊤ (λ _ → ω₀) c₁

  CellPE : (k : ℕᵉ) {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} (γᵣ : ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂) (ω₀ : ΩC (Γₖ k) γ₂)
           (c₁ : I₁.⟦ Aₖ k ⟧T γ₁) (c₂ : I₂.⟦ Aₖ k ⟧T γ₂) (č : ΩT (Aₖ k) ω₀ c₂)
         → CellR k γᵣ c₁ c₂ ≃ CellP k γᵣ ω₀ c₁
  CellPE k γᵣ ω₀ c₁ c₂ č =
    SrcLE (Lvl.m (tower k)) (Lvl.B (tower k)) (λ w₁ w₂ wᵣ → ⟦ Lvl.B (tower k) ⟧Tᴿ wᵣ)
          (PtLeaf (Lvl.m (tower k)) (NC.bodyTw k)) (PtHyp (Lvl.m (tower k)) (NC.bodyTw k))
          γᵣ ⊤ (tt , λ _ → refl) (λ _ → ω₀) c₁ c₂ (λ _ → č)

  -- The pointwise cells of the signature context.
  mutual
    Cellsᴾ : (k : ℕᵉ) → I₁.⟦ Γₖ k ⟧C → (γ₂ : I₂.⟦ Γₖ k ⟧C) → ΩC (Γₖ k) γ₂ → Set
    Cellsᴾ zero    γ₁ γ₂ ω₂ = ⊤
    Cellsᴾ (suc k) γ₁ γ₂ ω₂ =
      Σ (Cellsᴾ k (fst γ₁) (fst γ₂) (fst ω₂)) (λ π → CellP k (fst (CPE k) π) (fst ω₂) (snd γ₁))

    CPE : (k : ℕᵉ) {γ₁ : I₁.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} {ω₂ : ΩC (Γₖ k) γ₂}
        → Cellsᴾ k γ₁ γ₂ ω₂ ≃ ⟦ Γₖ k ⟧Cᴿ γ₁ γ₂
    CPE zero                   = ≃-refl
    CPE (suc k) {γ₁} {γ₂} {ω₂} =
        Σ-fib (λ π → ≃-sym ( CellE k (fst (CPE k) π) (snd γ₁) (snd γ₂)
                           ● CellPE k (fst (CPE k) π) (fst ω₂) (snd γ₁) (snd γ₂) (snd ω₂)))
      ● Σ-base (CPE k) (λ γᵣ → ⟦ Aₖ k ⟧Tᴿ γᵣ (snd γ₁) (snd γ₂))
