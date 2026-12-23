{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of the next level splits at every datum, family of labels,
-- and cone, if at the representable family restriction moves the label at
-- ψ ⊙ σ to σ.
--
-- So both conditions of Step02 follow from the single hypothesis eR.
--
-- Over the inputs of Lower.Step06.Poly and eR (the face index of the
-- restriction's label at σ, at the representable family, is ⌜ψ ⊙ σ⌝, at
-- every L', c, σ):
--
--   eR'        Lower.Step02's form of eR (through Lower.Step06.eRpin);
--   loopRefl   every loop at b₀ = ρ σ (ρ ψ c) polymorphic in (L', c), moved
--              along Lev.nat to restr σ (restr ψ c) by conjugation
--              (conjRefl), is refl by PL at the tables (Loops.Step05.PLTab⁺,
--              the form Transfer.Step04.AtState.plT is); the boundary-path
--              condition is such a loop (lowRep is Lower.Step06's,
--              polymorphic too);
--   pin        hence Lower.Step02's pin (loopPin), at every face;
--   rs         RS(j, 1) at every datum, family of labels and cone:
--              Lower.Step02.WithLow.rsAll with Lower.Step06's lowRep and
--              this pin.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step07 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam)
open import Cayley.Comparison.Coherence.Loops.Step05 using (PLTab⁺)
import Cayley.Comparison.Coherence.Lower.Step02 as A5
import Cayley.Comparison.Coherence.Lower.Step06 as Lw2

-- A loop conjugated to refl is refl.
conjRefl : {A : Set} {a b : A} (p : a ≡ b) (L : a ≡ a) → sym p ∙ (L ∙ p) ≡ refl → L ≡ refl
conjRefl refl L e = sym (∙-unitʳ L) ∙ e

module Pin (k : ℕᵉ) {C' : Set₁} (e' : C' ≃ Dep< (suc k))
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
  (eR : (L : C') (c : CS L n (≤p hn)) (σ : Thᵉ (suc k) (suc m))
      → Lw2.Poly.CL.ixR k e' CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 fill Inv₁ ic₁ ψ hm hn L c σ ≡ ⌜ ψ ⊙ᵉ σ ⌝)
  where

  open Lw2.Poly k e' CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 fill Inv₁ ic₁ ψ hm hn
  open WithER eR

  module WL (L : C') (c : CS L n (≤p hn)) = CL.WithLow L c (lowRep L c)

  module F (L : C') (c : CS L n (≤p hn)) (σ : Thᵉ (suc k) (suc m)) where

    Rp : CS L k ≤r → Set
    Rp = FreeFam.Rep (CL.w L c)

    rp : FreeFam.Pts (CL.w L c) Rp
    rp = FreeFam.rep (CL.w L c)

    eR' : fst (WL.Face.tR L c σ Rp rp) ≡ ⌜ ψ ⊙ᵉ σ ⌝
    eR' = CL.eRpin L c (lowRep L c) σ ∙ eR L c σ

    -- the pin's boundary-path condition
    loop : WL.Face.b₀ L c σ ≡ WL.Face.b₀ L c σ
    loop = sym (snd (WL.Face.tS L c σ Rp rp)) ∙ (sym (ap (CL.w L c) (eR' ∙ sym (WL.Face.pinS L c σ))) ∙ snd (WL.Face.tR L c σ Rp rp))

    -- b₀ moved to the strict point
    p : WL.Face.b₀ L c σ ≡ restr L σ ≤r (≤p hm) (restr L ψ (≤p hm) (≤p hn) c)
    p = ap (LvL.ρ L σ ≤r (≤p hm)) (LvL.nat L ψ (≤p hm) (≤p hn) c) ∙ LvL.nat L σ ≤r (≤p hm) (restr L ψ (≤p hm) (≤p hn) c)

  -- PL: every polymorphic loop at b₀ is refl
  loopRefl : (σ : Thᵉ (suc k) (suc m))
             (ℓ : (L : C') (c : CS L n (≤p hn))
                → LvL.ρ L σ ≤r (≤p hm) (LvL.ρ L ψ (≤p hm) (≤p hn) c) ≡ LvL.ρ L σ ≤r (≤p hm) (LvL.ρ L ψ (≤p hm) (≤p hn) c))
             (L : C') (c : CS L n (≤p hn)) → ℓ L c ≡ refl
  loopRefl σ ℓ L c =
    conjRefl (F.p L c σ) (ℓ L c)
      (PLTab⁺ k e' CS (λ L' n' h → eS L' n' h , eSq L' n' h) restr (λ L' θ hm' hn' c' → ≡ᶠ→≡ (compatᶠ L' θ hm' hn' c'))
              ψ σ ≤r (≤p hm) (≤p hn)
              (λ x → sym (F.p (fst x) (snd x) σ) ∙ (ℓ (fst x) (snd x) ∙ F.p (fst x) (snd x) σ)) (L , c))

  pin : (L : C') (c : CS L n (≤p hn)) (σ : Thᵉ (suc k) (suc m))
      → WL.Face.tR L c σ (F.Rp L c σ) (F.rp L c σ) ≡ WL.Face.tS L c σ (F.Rp L c σ) (F.rp L c σ)
  pin L c σ = WL.Face.loopPin L c σ (F.eR' L c σ) (loopRefl σ (λ L' c' → F.loop L' c' σ) L c)

  -- RS(j, 1) at every datum, family of labels and cone.
  rs : (L : C') (c : CS L n (≤p hn)) (Q : CS L k ≤r → Set)
       (wv : ΠTh (suc k) (suc n) (λ θ → A5.At.Fam.W k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q (≤p hn) θ c))
       (x : A5.At.Fam.C' k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q m hm)
     → A5.At.Fam.Inv' k (fst (fst e' L)) (CS L) (eS L) (eSq L) (restr L) (compatᶠ L) (Rᶠ L) (Inv L) (ic L) (Tri L) (R1 L) (R2 L) (fill L) Q ψ hm hn (c , wv) x
     ≃ Inv₁ L Q ψ hm hn (c , wv) x
  rs L c = WL.rsAll L c (pin L c)
