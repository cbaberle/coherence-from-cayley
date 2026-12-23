{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of the next level splits at every cone, if it keeps labels:
-- the label of a related cone at σ is that of the given cone at ψ ⊙ σ.
--
-- We call this hypothesis Keep; the folder Keep proves it.  It gives the
-- condition eR of Step07 at the representable family.
--
-- At the inputs of Lower.Step06 (Lev's parameters at level j, unique fillers
-- of triangles, and a relation Inv₁ Q of level j+1 with contractible total
-- spaces for every family Q of labels):
--
--   labelOf      the label (in X = Σ Z Q) of a cone at a face;
--   KeepAlong lm
--                the relation keeps labels along a map lm of label faces:
--                the label of a related cone at σ is the given cone's at lm
--                σ;
--   ixCone       the representable cone's face index at θ is ⌜θ⌝;
--   ixAlong      so, along any lm, the restriction's face index at σ is
--                ⌜lm σ⌝;
--   eR-of        eR from KeepAlong (ψ ⊙ −).
--
-- Over all data (Poly, Lower.Step06.Poly's quantifier):
--
--   Keep         KeepAlong (ψ ⊙ −) at every datum L and family Q;
--   eRP          Lower.Step06.Poly.WithER's eR from Keep;
--   RSP          Lower.Step07.Pin at it, whose rs is RS(j, 1) at every
--                datum, family, and cone, from Keep.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step08 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam)
open import Cayley.Comparison.Coherence.Loops.Step03 using (fromΠ ; lw-⌜⌝ ; ixFrom)
import Cayley.Comparison.Coherence.Lower.Step02 as A5
import Cayley.Comparison.Coherence.Lower.Step06 as Lw2
import Cayley.Comparison.Coherence.Lower.Step07 as Lw3

------------------------------------------------------------------------
-- At one datum.

module At (k : ℕᵉ) (D : Dep< k)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (n : ℕᵉ) (h : k ≤ᵉ n) → CS n h → Sk k D n)
  (eSq : (n : ℕᵉ) (h : k ≤ᵉ n) → isEquiv (eS n h))
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  (compatᶠ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
           → res k D θ (eS n hn c) ≡ᶠ eS m hm (restr θ hm hn c))
  (Rᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn) → restr (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr υ hl hm (restr θ hm hn c))
  (Inv : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm → Set)
  (ic : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
      → isContr (Σ (CS m hm) (Inv θ hm hn c)))
  (Tri : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS n hn} {c' : CS m hm} {c'' : CS l hl}
       → Inv θ hm hn c c' → Inv υ hl hm c' c'' → Inv (θ ⊙ᵉ υ) hl hn c c'' → Set)
  (R1 : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → Inv θ hm hn c (restr θ hm hn c))
  (R2 : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn)
      → Tri θ υ hl hm hn (R1 θ hm hn c) (R1 υ hl hm (restr θ hm hn c))
              (coeᶠ (apᶠ (Inv (θ ⊙ᵉ υ) hl hn c) (Rᶠ θ υ hl hm hn c)) (R1 (θ ⊙ᵉ υ) hl hn c)))
  (fill : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
          {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') {z : CS k ≤r} (d : Inv (ψ ⊙ᵉ σ) ≤r hn c z)
        → isContr (Σ (Inv σ ≤r hm c' z) (λ j → Tri ψ σ ≤r hm hn i j d)))
  where

  module LA = Lw2.At k D CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 fill
  open LA.AA using (Z ; module Fam)

  -- the label of a cone at a face
  labelOf : (Q : Z → Set) {m : ℕᵉ} (hm : suc k ≤ᵉ m) → Fam.C' Q m hm → Thᵉ (suc k) (suc m) → Σ Z Q
  labelOf Q {m} hm x σ = fst (ix {suc k} {suc m} {λ σ' → Fam.W Q (≤p hm) σ' (fst x)} (snd x) σ)

  module Pol
    (Inv₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          → Fam.C' Q n hn → Fam.C' Q m hm → Set)
    (ic₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : Fam.C' Q n hn)
         → isContr (Σ (Fam.C' Q m hm) (Inv₁ Q ψ hm hn cw)))
    where

    module LP = LA.Pol Inv₁ ic₁

    -- (P3) along a letter map on the label faces.
    KeepAlong : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
                (lm : Thᵉ (suc k) (suc m) → Thᵉ (suc k) (suc n)) → SSet
    KeepAlong Q {m} {n} ψ hm hn lm =
      (cw : Fam.C' Q n hn) (x : Fam.C' Q m hm) → Inv₁ Q ψ hm hn cw x
      → (σ : Thᵉ (suc k) (suc m)) → labelOf Q hm x σ ≡ labelOf Q hn cw (lm σ)

    module AtCone {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (c : CS n (≤p hn)) where

      open LP.AtCone ψ hm hn c public using (wO ; w ; coneQ ; lab₁ ; ixR)
      open FreeFam w public using (Rep ; rep)

      -- the representable cone's face index at θ
      ixCone : (θ : Thᵉ (suc k) (suc n)) → fst (snd (labelOf Rep hn (coneQ Rep rep) θ)) ≡ ⌜ θ ⌝
      ixCone θ =
        ≡ᶠ→≡ (trᶠ (apᶠ (λ v → fst (snd (fst v)))
                       (ix-tab {suc k} {suc n} {λ θ' → Fam.W Rep (≤p hn) θ' c}
                               (λ θ' → (wO θ' , ix {suc k} {suc n} {λ θ'' → Rep (wO θ'')} (fromΠ (suc k) (suc n) Rep wO rep) θ') ,
                                       snd (fst (ic θ' ≤r (≤p hn) c)))
                               θ))
                  (trᶠ (apᶠ fst (ixFrom Rep wO rep θ))
                       (A5.RepFst.coeFst w (lw-⌜⌝ wO θ) (rep ⌜ θ ⌝))))

      -- along any letter map, the simplicial model's face index at σ is ⌜ λ σ
      -- ⌝
      ixAlong : (lm : Thᵉ (suc k) (suc m) → Thᵉ (suc k) (suc n)) → KeepAlong Rep ψ hm hn lm
              → (σ : Thᵉ (suc k) (suc m)) → ixR σ ≡ ⌜ lm σ ⌝
      ixAlong lm kp σ =
          ap (λ t → fst (snd t))
             (kp (coneQ Rep rep) (LP.PP.ρ₁ Rep ψ hm hn (coneQ Rep rep)) (snd (fst (ic₁ Rep ψ hm hn (coneQ Rep rep)))) σ)
        ∙ ixCone (lm σ)

      -- eR from (P3) along ψ ⊙ −
      eR-of : KeepAlong Rep ψ hm hn (λ σ → ψ ⊙ᵉ σ) → (σ : Thᵉ (suc k) (suc m)) → ixR σ ≡ ⌜ ψ ⊙ᵉ σ ⌝
      eR-of = ixAlong (λ σ → ψ ⊙ᵉ σ)

------------------------------------------------------------------------
-- Over all data: eR, and RS(j, 1), from (P3); (P3) from RS(j, 1).

module Poly (k : ℕᵉ) {C' : Set₁} (e' : C' ≃ Dep< (suc k))
  (CS : C' → (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (L : C') (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h → Sk k (fst (fst e' L)) n)
  (eSq : (L : C') (n : ℕᵉ) (h : k ≤ᵉ n) → isEquiv (eS L n h))
  (restr : (L : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
  (compatᶠ : (L : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
           → res k (fst (fst e' L)) θ (eS L n hn c) ≡ᶠ eS L m hm (restr L θ hm hn c))
  (Rᶠ : (L : C') {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS L n hn) → restr L (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr L υ hl hm (restr L θ hm hn c))
  (Inv : (L : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm → Set)
  (ic : (L : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
      → isContr (Σ (CS L m hm) (Inv L θ hm hn c)))
  (Tri : (L : C') {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS L n hn} {c' : CS L m hm} {c'' : CS L l hl}
       → Inv L θ hm hn c c' → Inv L υ hl hm c' c'' → Inv L (θ ⊙ᵉ υ) hl hn c c'' → Set)
  (R1 : (L : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
      → Inv L θ hm hn c (restr L θ hm hn c))
  (R2 : (L : C') {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS L n hn)
      → Tri L θ υ hl hm hn (R1 L θ hm hn c) (R1 L υ hl hm (restr L θ hm hn c))
              (coeᶠ (apᶠ (Inv L (θ ⊙ᵉ υ) hl hn c) (Rᶠ L θ υ hl hm hn c)) (R1 L (θ ⊙ᵉ υ) hl hn c)))
  (fill : (L : C') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
          {c : CS L n hn} {c' : CS L m hm} (i : Inv L ψ hm hn c c') {z : CS L k ≤r} (d : Inv L (ψ ⊙ᵉ σ) ≤r hn c z)
        → isContr (Σ (Inv L σ ≤r hm c' z) (λ j → Tri L ψ σ ≤r hm hn i j d)))
  (Inv₁ : (L : C') (Q : CS L k ≤r → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
        → A5.At.Fam.C' k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q n hn
        → A5.At.Fam.C' k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q m hm
        → Set)
  (ic₁ : (L : C') (Q : CS L k ≤r → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
         (cw : A5.At.Fam.C' k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q n hn)
       → isContr (Σ (A5.At.Fam.C' k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q m hm)
                    (Inv₁ L Q ψ hm hn cw)))
  {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
  where

  module EA (L : C') = At k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L)
  module EP (L : C') = EA.Pol L (Inv₁ L) (ic₁ L)
  module EC (L : C') (c : CS L n (≤p hn)) = EP.AtCone L ψ hm hn c

  -- (P3): the simplicial model's level-(j+1) relation keeps the labels along
  -- ψ ⊙ −, at every datum and family.
  Keep : SSet₁
  Keep = (L : C') (Q : CS L k ≤r → Set) → EP.KeepAlong L Q ψ hm hn (λ σ → ψ ⊙ᵉ σ)

  -- Lower.Step06.Poly.WithER's eR
  eRP : Keep → (L : C') (c : CS L n (≤p hn)) (σ : Thᵉ (suc k) (suc m))
      → Lw2.Poly.CL.ixR k e' CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 fill Inv₁ ic₁ ψ hm hn L c σ ≡ ⌜ ψ ⊙ᵉ σ ⌝
  eRP kp L c σ = EC.eR-of L c (kp L (EC.Rep L c)) σ

  -- RS(j, 1) from (P3)
  module RSP (kp : Keep) = Lw3.Pin k e' CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 fill Inv₁ ic₁ ψ hm hn (eRP kp)
