{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The lower part of the next level's restriction is the strict restriction,
-- if at the representable family its label at each face σ is the one at
-- ψ ⊙ σ.
--
-- This is the first condition of Step02 (lowRep).  The hypothesis on labels
-- is called eR.
--
-- At the inputs of Lower.Step02 (Lev's parameters at level j, unique fillers
-- of triangles, and a relation Inv₁ Q of level j+1 with ic₁ Q for every
-- family Q of labels), at a cone c of [n] and a face ψ : [m] → [n]:
--
--   lab₁ σ      the label, with its section, at the k-face σ of [m] in ρ₁
--               (coneQ Rep rep), at the representable family: a label (z, s,
--               q) with q : w s ≡ z, and an Inv-section from the lower part
--               low₁ Rep rep to z;
--   ixR σ       its face index s (a k-face of [n], an inner set);
--   Pσ          if ixR σ ≡ ⌜ψ ⊙ σ⌝ (eR, a statement in a set), the label's
--               two paths give ρ (ψ ⊙ σ) c ≡ ρ σ (low₁ Rep rep): the lower
--               part of the restriction agrees with ρ ψ c on every k-face;
--   eRpin       the same eR is Lower.Step02's (fst (tR σ Rep rep) is ixR σ,
--               through the transports in r and ptAt), so one statement per
--               face serves both conditions of Step02.
--
-- Poly: the same inputs over all data L' (with C' ≃ Dep< (suc k) and the
-- cones of the lower levels, as in Transfer.Step04.AtState), and eR at every
-- L', c, σ.  Then low₁ Rep rep is a polymorphic map of table cones agreeing
-- with restr ψ on every k-face (Pσ, Lev.nat, Rᶠ), so it is restr ψ
-- (Lower.Step05.EmbTab⁺); with Lev.nat, lowRep: Lower.Step02's WithLow
-- parameter, that is, the first condition at the representable family and,
-- through Lower.Step02's lowQ, at every family.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Coherence.Relations.Level using (module Lev)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam)
open import Cayley.Comparison.Coherence.Loops.Step03 using (lw-⌜⌝)
import Cayley.Comparison.Coherence.Lower.Step02 as A5
open import Cayley.Comparison.Coherence.Lower.Step05 using (module EmbTab⁺)

------------------------------------------------------------------------
-- The first component of a transported label is the label.

trW1 : {Y : Set} {X : Set} {F : Y → X → Set} {y y' : Y} (p : y ≡ y') (u : Σ X (F y))
     → fst (tr (λ v → Σ X (F v)) p u) ≡ fst u
trW1 refl u = refl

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

  open Lev k D CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 using (ρ)
  module AA = A5.At k D CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 fill
  open AA using (Z ; module Fam)

  module Pol
    (Inv₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          → Fam.C' Q n hn → Fam.C' Q m hm → Set)
    (ic₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : Fam.C' Q n hn)
         → isContr (Σ (Fam.C' Q m hm) (Inv₁ Q ψ hm hn cw)))
    where

    module PP = AA.Pol Inv₁ ic₁

    module AtCone {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (c : CS n (≤p hn)) where

      open PP.AtCone ψ hm hn c public using (wO ; S ; w ; coneQ ; c' ; low₁ ; module WithLow)
      open FreeFam w using (Rep ; rep)

      -- the simplicial model's datum at σ, at the representable family
      lab₁ : (σ : Thᵉ (suc k) (suc m)) → Fam.W Rep (≤p hm) σ (low₁ Rep rep)
      lab₁ σ = ix {suc k} {suc m} {λ σ' → Fam.W Rep (≤p hm) σ' (low₁ Rep rep)} (snd (PP.ρ₁ Rep ψ hm hn (coneQ Rep rep))) σ

      -- its face index
      ixR : Thᵉ (suc k) (suc m) → S
      ixR σ = fst (snd (fst (lab₁ σ)))

      -- from the face index, the boundary path at σ
      Pσ : (σ : Thᵉ (suc k) (suc m)) → ixR σ ≡ ⌜ ψ ⊙ᵉ σ ⌝
         → ρ (ψ ⊙ᵉ σ) ≤r (≤p hn) c ≡ ρ σ ≤r (≤p hm) (low₁ Rep rep)
      Pσ σ eR =
          ≡ᶠ→≡ (symᶠ (lw-⌜⌝ wO (ψ ⊙ᵉ σ)))
        ∙ ap w (sym eR)
        ∙ snd (snd (fst (lab₁ σ)))
        ∙ ap fst (sym (snd (ic σ ≤r (≤p hm) (low₁ Rep rep)) (fst (fst (lab₁ σ)) , snd (lab₁ σ))))

      -- the pin's face index is the same
      eRpin : (lowRep : c' ≡ low₁ Rep rep) (σ : Thᵉ (suc k) (suc m))
            → fst (WithLow.Face.tR lowRep σ Rep rep) ≡ ixR σ
      eRpin lowRep σ =
          A5.RepFst.trFst w (λ a → fst a)
            (sym (snd (ic σ ≤r (≤p hm) c')
                      (fst (fst (WithLow.Face.r lowRep σ Rep rep)) , snd (WithLow.Face.r lowRep σ Rep rep))))
            (snd (fst (WithLow.Face.r lowRep σ Rep rep)))
        ∙ ap (λ t → fst (snd t))
             (trW1 {F = λ v t → Inv σ ≤r (≤p hm) v (fst t)} (sym (WithLow.lowQ lowRep Rep rep)) (lab₁ σ))

------------------------------------------------------------------------
-- Over all data: Lower at the representable family.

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

  module AL (L : C') =
    At k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L)
  module PL (L : C') = AL.Pol L (Inv₁ L) (ic₁ L)
  module CL (L : C') (c : CS L n (≤p hn)) = PL.AtCone L ψ hm hn c
  module LvL (L : C') = Lev k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L)

  -- the lower part of the simplicial model's restriction at the representable
  -- family
  low : (x : Σ C' (λ L → CS L n (≤p hn))) → CS (fst x) m (≤p hm)
  low x = CL.low₁ (fst x) (snd x) (FreeFam.Rep (CL.w (fst x) (snd x))) (FreeFam.rep (CL.w (fst x) (snd x)))

  module WithER
    (eR : (L : C') (c : CS L n (≤p hn)) (σ : Thᵉ (suc k) (suc m)) → CL.ixR L c σ ≡ ⌜ ψ ⊙ᵉ σ ⌝)
    where

    -- agreement with restr ψ at every k-face
    P : (σ : Thᵉ (suc k) (suc m)) (x : Σ C' (λ L → CS L n (≤p hn)))
      → restr (fst x) σ ≤r (≤p hm) (low x) ≡ restr (fst x) σ ≤r (≤p hm) (restr (fst x) ψ (≤p hm) (≤p hn) (snd x))
    P σ (L , c) =
        sym (LvL.nat L σ ≤r (≤p hm) (low (L , c)))
      ∙ sym (CL.Pσ L c σ (eR L c σ))
      ∙ LvL.nat L (ψ ⊙ᵉ σ) ≤r (≤p hn) c
      ∙ ≡ᶠ→≡ (Rᶠ L ψ σ ≤r (≤p hm) (≤p hn) c)

    module ET = EmbTab⁺ k e' CS (λ L n' h → eS L n' h , eSq L n' h) restr
                        (λ L θ hm' hn' c → ≡ᶠ→≡ (compatᶠ L θ hm' hn' c)) ψ (≤p hm) (≤p hn)

    lowStrict : (x : Σ C' (λ L → CS L n (≤p hn))) → low x ≡ restr (fst x) ψ (≤p hm) (≤p hn) (snd x)
    lowStrict = ET.result low P

    -- Lower at the representable family: Lower.Step02's WithLow parameter
    lowRep : (L : C') (c : CS L n (≤p hn)) → CL.c' L c ≡ CL.low₁ L c (FreeFam.Rep (CL.w L c)) (FreeFam.rep (CL.w L c))
    lowRep L c = LvL.nat L ψ (≤p hm) (≤p hn) c ∙ sym (lowStrict (L , c))
