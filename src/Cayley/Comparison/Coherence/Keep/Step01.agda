{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The strict restriction of a table cone along a face ψ has at σ the label
-- that the table cone has at ψ ⊙ σ.
--
-- The labels of a table cone are also those of the cone it comes from.  This
-- reduces Keep, that the relation of (C) keeps labels, to the same statement
-- about the labels of the cones themselves, at the label faces and above
-- them separately.  It holds at a level k of any tower, for its StepP P and
-- StepS S, and any State st of Relations.Step06.
--
-- The next level's tables are OStep's, Σ x. Π θ. Σ t. (restr θ x ≡
-- cone t); their label at σ is the first component at σ (labT).
--
--   labT-toA'    the label of toA' cw at σ is the split's at ⌜ σ ⌝
--                (ix-ΠTh-fib, then ΠE-ix: wPE is Σ-fib, so it keeps the
--                label);
--   readT        so every table cone's label at σ is the split's label
--                of the tower cone it comes from (inv toA');
--   labT-restr'  OStep's restr' keeps the labels along ψ ⊙ − (ix-tab,
--                then the outer transport in Y, a Σ with a constant
--                first factor);
--   LFK.keepLF   Keep on the tables (KeepT) for the relation of level j+1
--                given separately at the label faces, by (C)'s family DG,
--                and above them, by InvH (Relations.Step03), from Keep of
--                the split's labels at DG (KeepDG) and at InvH (KeepH), read
--                back along inv toA'.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Keep.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ΠE ; ΠE-ix)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; StepSᵀ ; Tower ; Cᵀ ; CSᵀ ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; ≡ᶠ→≡ ; ix-ΠTh-fib ; _,ᵉ_)
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
import Cayley.Comparison.Coherence.Relations.Step03 as IdG

------------------------------------------------------------------------
-- Generic: an outer transport in a Σ-family with a constant first
-- factor keeps the first component.

coeΣ-fst : {A X : Set} (B : A → X → Set) {a b : A} (r : a ≡ᶠ b) (u : Σ X (B a))
         → fst (coeᶠ (apᶠ (λ z → Σ X (B z)) r) u) ≡ fst u
coeΣ-fst B reflᶠ u = refl

------------------------------------------------------------------------
-- At Ph2.

module At (k : ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) (S : StepSᵀ k (T ,ᵉ P)) (st : State k T) where

  open State st using (restrT)
  open StepP P using (pL ; pX) renaming (C' to Λ)

  -- The next level's tables and their comparison (Ph2's).
  CS₊ : (L' : Λ) (n : ℕᵉ) → suc k ≤ᵉ n → Set
  CS₊ L' = Ph2.O.CS' k T P S st L'

  toA' : (L' : Λ) (n : ℕᵉ) (h : suc k ≤ᵉ n) → StepS.CS' S L' n h ≃ CS₊ L' n h
  toA' = Ph2.toA' k T P S st

  -- The tables' label.
  labT : (L' : Λ) {n : ℕᵉ} {h : suc k ≤ᵉ n} → Ph2.O.CS' k T P S st L' n h → Thᵉ (suc k) (suc n) → pX L'
  labT L' {n} {h} y σ = fst (ix {suc k} {suc n} {λ θ → Ph2.Y k T P S st L' (restrT (pL L') θ ≤r (≤p h) (fst y))} (snd y) σ)

  -- The split's label of a tower cone.
  labS : (L' : Λ) (n : ℕᵉ) (h : suc k ≤ᵉ n) → StepS.CS' S L' n h → Thᵉ (suc k) (suc n) → pX L'
  labS L' n h cw σ = fst (snd (fst (StepS.split S L' n h) cw) ⌜ σ ⌝)

  labT-toA' : (L' : Λ) (n : ℕᵉ) (h : suc k ≤ᵉ n) (cw : StepS.CS' S L' n h) (σ : Thᵉ (suc k) (suc n))
            → labT L' (fst (Ph2.toA' k T P S st L' n h) cw) σ ≡ labS L' n h cw σ
  labT-toA' L' n h cw σ =
      ap fst (ix-ΠTh-fib (suc k) (suc n) {λ θ → Σ (pX L') (StepS.D S L' n h ⌜ θ ⌝ (fst (fst (StepS.split S L' n h) cw)))}
                          {λ θ → Ph2.Y k T P S st L' (Ph2.yT k T P S st L' n h θ (fst (fst (StepS.split S L' n h) cw)))}
                          (λ θ → Ph2.wPE k T P S st L' n h θ (fst (fst (StepS.split S L' n h) cw)))
                          (fst (ΠE (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ (fst (fst (StepS.split S L' n h) cw)))))
                               (snd (fst (StepS.split S L' n h) cw)))
                          σ)
    ∙ ap fst (ΠE-ix (suc k) (suc n) (λ θ → Σ (pX L') (StepS.D S L' n h θ (fst (fst (StepS.split S L' n h) cw))))
                    (snd (fst (StepS.split S L' n h) cw)) σ)

  readT : (L' : Λ) (n : ℕᵉ) (h : suc k ≤ᵉ n) (y : Ph2.O.CS' k T P S st L' n h) (σ : Thᵉ (suc k) (suc n))
        → labT L' y σ ≡ labS L' n h (inv (Ph2.toA' k T P S st L' n h) y) σ
  readT L' n h y σ =
      ap (λ y' → labT L' y' σ) (sym (inv-ε (Ph2.toA' k T P S st L' n h) y))
    ∙ labT-toA' L' n h (inv (Ph2.toA' k T P S st L' n h) y) σ

  labT-restr' : (L' : Λ) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
                (y : Ph2.O.CS' k T P S st L' n hn) (σ : Thᵉ (suc k) (suc m))
              → labT L' (Ph2.O.restr' k T P S st L' ψ hm hn y) σ ≡ labT L' y (ψ ⊙ᵉ σ)
  labT-restr' L' {m} {n} ψ hm hn y σ =
      ≡ᶠ→≡ (apᶠ fst (ix-tab {suc k} {suc m} {λ θ → Ph2.Y k T P S st L' (restrT (pL L') θ ≤r (≤p hm) (restrT (pL L') ψ (≤p hm) (≤p hn) (fst y)))}
                            (Ph2.O.Gs k T P S st L' ψ hm hn y) σ))
    ∙ coeΣ-fst (λ z t → z ≡ fst (State.toA st (pL L') k ≤r) (StepP.pC P L' t))
               (State.RTᶠ st (pL L') ψ σ ≤r (≤p hm) (≤p hn) (fst y))
               (ix {suc k} {suc n} {λ θ → Ph2.Y k T P S st L' (restrT (pL L') θ ≤r (≤p hn) (fst y))} (snd y) (ψ ⊙ᵉ σ))

  ----------------------------------------------------------------------
  -- The simplicial model at level j+1 in another presentation, at the
  -- next State Ph2.next: over the next level's data C'' with its map
  -- pL' to this level's (StepP.pL of the next StepP), (C)'s family DG
  -- on the tower's cones and InvH above the label faces.  Stated over
  -- C'' and pL' rather than the next StepP, so that an instance at the
  -- tower's own spelling of the next level (Coherence.Transfer.Step08's AS (1
  -- + j)) never compares that tower with T ,ᵉ P ,ᵉ S (20 s for DG's type
  -- alone, NextLevel.Step04).

  module LFK (C'' : Set₁) (pL' : C'' → Λ)
             (DG : (L'' : C'') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
                 → StepS.CS' S (pL' L'') n (≤p h) → StepS.CS' S (pL' L'') (suc k) ≤r → Set)
             (InvH : (L'' : C'') {m n : ℕᵉ} (θ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
                   → CS₊ (pL' L'') n hn → CS₊ (pL' L'') (suc m) (≤s hm) → Set) where

    -- PW2.LFfree's G and LabelFaces, at Ph2.next's tables, toA and
    -- restriction.
    G : (L'' : C'') {n : ℕᵉ} (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
      → CS₊ (pL' L'') n (≤p h) → CS₊ (pL' L'') (suc k) ≤r → Set
    G L'' {n} h θ c z = DG L'' n h θ (inv (toA' (pL' L'') n (≤p h)) c) (inv (toA' (pL' L'') (suc k) ≤r) z)

    module LF (L'' : C'') = IdG.LabelFaces (suc k) (CS₊ (pL' L'')) (Ph2.O.restr' k T P S st (pL' L'')) (G L'') (InvH L'')

    -- Keep of the split's labels, at the label faces (DG on the tower's
    -- cones) and above them (InvH, read back along inv toA').
    KeepDG : SSet₁
    KeepDG = (L'' : C'') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
             (c : StepS.CS' S (pL' L'') n (≤p h)) (z : StepS.CS' S (pL' L'') (suc k) ≤r)
           → DG L'' n h θ c z → (σ : Thᵉ (suc k) (suc (suc k)))
           → labS (pL' L'') (suc k) ≤r z σ ≡ labS (pL' L'') n (≤p h) c (θ ⊙ᵉ σ)

    KeepH : SSet₁
    KeepH = (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc (suc m)) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
            (y : CS₊ (pL' L'') n hn) (y' : CS₊ (pL' L'') (suc m) (≤s hm))
          → InvH L'' ψ hm hn y y' → (σ : Thᵉ (suc k) (suc (suc m)))
          → labS (pL' L'') (suc m) (≤s hm) (inv (toA' (pL' L'') (suc m) (≤s hm)) y') σ
          ≡ labS (pL' L'') n hn (inv (toA' (pL' L'') n hn) y) (ψ ⊙ᵉ σ)

    -- Keep on the tables.
    KeepT : SSet₁
    KeepT = (L'' : C'') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
            (y : CS₊ (pL' L'') n hn) (y' : CS₊ (pL' L'') m hm)
          → LF.Inv L'' ψ hm hn y y' → (σ : Thᵉ (suc k) (suc m))
          → labT (pL' L'') y' σ ≡ labT (pL' L'') y (ψ ⊙ᵉ σ)

    -- The label faces' reading in this spelling: the
    -- relation at a label face maps into DG.
    lfK : (L'' : C'') (n : ℕᵉ) (h : suc (suc k) ≤ᵉ n) (θ : Thᵉ (suc (suc k)) (suc n))
          (c : StepS.CS' S (pL' L'') n (≤p h)) (z : CS₊ (pL' L'') (suc k) ≤r)
        → LF.Inv L'' θ ≤r (≤p h) (fst (toA' (pL' L'') n (≤p h)) c) z → DG L'' n h θ c (inv (toA' (pL' L'') (suc k) ≤r) z)
    lfK L'' n h θ c z u =
      tr (λ c' → DG L'' n h θ c' (inv (toA' (pL' L'') (suc k) ≤r) z)) (inv-η (toA' (pL' L'') n (≤p h)) c)
         (fst (LF.Inv-β L'' h θ (fst (toA' (pL' L'') n (≤p h)) c) z) u)

    -- The label does not see an outer path of index proofs.
    labT-trˢ : (L' : Λ) {n : ℕᵉ} {a b : suc k ≤ᵉ n} (r : a IdG.≡ˢ b) (y : CS₊ L' n a) (σ : Thᵉ (suc k) (suc n))
             → labT L' (IdG.trˢ (CS₊ L' n) r y) σ ≡ labT L' y σ
    labT-trˢ L' IdG.reflˢ y σ = refl

    keepLF : KeepDG → KeepH → KeepT
    keepLF kD kH L'' ψ ≤r     ≤r       y y' e σ =
        ap (λ z → labT (pL' L'') z σ) (sym e)
      ∙ labT-restr' (pL' L'') ψ ≤r ≤r y σ
    keepLF kD kH L'' {n = suc n} ψ ≤r     (≤s hn) y y' u σ =
        readT (pL' L'') (suc k) ≤r y' σ
      ∙ kD L'' (suc n) (IdG.up hn) ψ
           (inv (toA' (pL' L'') (suc n) (≤p (IdG.up hn))) (IdG.trˢ (CS₊ (pL' L'') (suc n)) (IdG.pu hn) y))
           (inv (toA' (pL' L'') (suc k) ≤r) y') u σ
      ∙ sym (readT (pL' L'') (suc n) (≤p (IdG.up hn)) (IdG.trˢ (CS₊ (pL' L'') (suc n)) (IdG.pu hn) y) (ψ ⊙ᵉ σ))
      ∙ labT-trˢ (pL' L'') (IdG.pu hn) y (ψ ⊙ᵉ σ)
    keepLF kD kH L'' ψ (≤s hm) hn     y y' u σ =
        readT (pL' L'') _ (≤s hm) y' σ
      ∙ kH L'' ψ hm hn y y' u σ
      ∙ sym (readT (pL' L'') _ hn y (ψ ⊙ᵉ σ))
