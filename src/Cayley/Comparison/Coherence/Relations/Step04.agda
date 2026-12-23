{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of the next level splits into the relation of this level and
-- one triangle at each new face, once the two agree at a single point.
--
-- We call this statement RS(j, 1).  Both sides have contractible total
-- spaces, so it is enough to relate the restriction ρ₁ that one side gives
-- to the original cone on the other side.  Lower.Step02 supplies that point.
--
-- The data are those of Relations.Level at level j (module Lev), with labels
-- X and their cones (Next) and unique fillers of triangles (Contr.fill), so
-- with the split form Inv' of level j+1 and its contractible total spaces
-- ic':
--
--   Act       any relation Inv₁ at level j+1 with contractible total spaces
--             ic₁; ρ₁ is the restriction it gives;
--   rs1       RS(j, 1): Inv' ψ cw x ≃ Inv₁ ψ cw x for every x, from an
--             element of Inv' ψ cw (ρ₁ ψ cw).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r)
open import Cayley.Comparison.Coherence.Relations.Step01 using (fundE ; _≃∘_ ; ≃sym)
open import Cayley.Comparison.Coherence.Relations.Level using (module Lev)

module At (k : ℕᵉ) (D : Dep< k)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (n : ℕᵉ) (h : k ≤ᵉ n) → CS n h → Sk k D n)
  (eSq : (n : ℕᵉ) (h : k ≤ᵉ n) → isEquiv (eS n h))
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  (compatᶠ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
           → res k D θ (eS n hn c) ≡ᶠ eS m hm (restr θ hm hn c))
  (Rᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn) → restr (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr υ hl hm (restr θ hm hn c))
  -- the simplicial model, d = 1
  (Inv : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm → Set)
  (ic : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
      → isContr (Σ (CS m hm) (Inv θ hm hn c)))
  -- the simplicial model, d = 2: the top cells over the three edges
  (Tri : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS n hn} {c' : CS m hm} {c'' : CS l hl}
       → Inv θ hm hn c c' → Inv υ hl hm c' c'' → Inv (θ ⊙ᵉ υ) hl hn c c'' → Set)
  -- reflexivity sections, d = 1 and d = 2
  (R1 : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → Inv θ hm hn c (restr θ hm hn c))
  (R2 : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn)
      → Tri θ υ hl hm hn (R1 θ hm hn c) (R1 υ hl hm (restr θ hm hn c))
              (coeᶠ (apᶠ (Inv (θ ⊙ᵉ υ) hl hn c) (Rᶠ θ υ hl hm hn c)) (R1 (θ ⊙ᵉ υ) hl hn c)))
  where

  open Lev k D CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2

  module N (X : Set) (cone : X → CS k ≤r)
           (fill : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
                 {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') {z : CS k ≤r} (d : Inv (ψ ⊙ᵉ σ) ≤r hn c z)
               → isContr (Σ (Inv σ ≤r hm c' z) (λ j → Tri ψ σ ≤r hm hn i j d)))
    where
    open Next X cone
    open Contr fill

    module Act (Inv₁ : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) → C' n hn → C' m hm → Set)
               (ic₁ : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : C' n hn)
                    → isContr (Σ (C' m hm) (Inv₁ ψ hm hn cw))) where

      ρ₁ : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) → C' n hn → C' m hm
      ρ₁ ψ hm hn cw = fst (fst (ic₁ ψ hm hn cw))

      -- RS(j, 1) from the centre compatibility.
      rs1 : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : C' n hn)
          → Inv' ψ hm hn cw (ρ₁ ψ hm hn cw) → (x : C' m hm) → Inv' ψ hm hn cw x ≃ Inv₁ ψ hm hn cw x
      rs1 ψ hm hn cw link x =
        ≃sym (fundE (snd (fst (ic₁ ψ hm hn cw))) (ic₁ ψ hm hn cw) x) ≃∘ fundE link (ic' ψ hm hn cw) x
