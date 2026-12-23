{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At an edge, the label of a J-term over the face is the label of the
-- original J-term.
--
-- At level 1 Jt's label is NatI's JR, compared by Conversions.Step11.JR-rel
-- as Conversions.Step15.JL1 does along a morphism:
--
--   lab0P        level 0 along a path of faces e : ρ ≡ τ ⊙ ρ′ (lab0 after
--                J on e): Jstd-rel with the motives by HC0P and the base
--                by SX0P;
--   dcoX-reflD₁  reflD at level 1 is a levelwise coercion across the
--                arities when dsk a is (Conversions.Step12.dco-reflD's
--                proof: wR, c-rfl);
--   lab1         JR-rel: the vertex points by dsk-RτS₁, the relation by
--                dcoX-same against ρD₁, a's label by RτS₂-lab, the vertex
--                motives by HC0P along ⊙ᵉ-assoc τ σ w, the edge motive by
--                HC1 at σ, the vertex bases (the lower J at the reflexive
--                closure) by lab0P along ⊙ᵉ-assoc with dsk-RτS₁ and
--                dcoX-reflD₁, the edge base by SX1, and the closure and
--                label components by the given DCoX and coercions.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step73 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix-tab)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; rx)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab ; reflD)
open import Cayley.Comparison.Model.IdentityLayers using (FA ; xs)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jlab)
open import Cayley.Comparison.Model.JTriangles using (w₀ ; w₁)
open import Cayley.Comparison.Model.Conversions.Step08 using (c-rfl)
open import Cayley.Comparison.Model.Conversions.Step12 using (wR)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.Conversions.Step10 using (two ; Jstd-rel)
open import Cayley.Comparison.Model.Conversions.Step11 using (JR-rel)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (DCoX ; dcoX-same ; dcoX-inv)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)

-- reflD at level 1 across arities.
dcoX-reflD₁ : {d₁ d₂ : ℕᵉ} {Γ : CTw N1 d₁} {Δ : CTw N1 d₂} (A : DTw N1 Γ) (a : DSec N1 Γ A) (B : DTw N1 Δ) (b : DSec N1 Δ B)
              {m : ℕᵉ} (σ₁ : Thᵉ (suc m) (suc d₁)) (σ₂ : Thᵉ (suc m) (suc d₂)) (s : CS N1 Γ σ₁) (s' : CS N1 Δ σ₂)
            → DCoX N1 {Γ = Γ} {Δ} {A} {B} {m} {σ₁} {σ₂} {s} {s'} (dsk N1 Γ A a σ₁ s) (dsk N1 Δ B b σ₂ s')
            → DCoX N1 {Γ = ext N1 Γ A} {ext N1 Δ B} {P N1 Γ A a} {P N1 Δ B b} {m} {σ₁} {σ₂}
                   {pairCS N1 Γ A σ₁ s (dsk N1 Γ A a σ₁ s)} {pairCS N1 Δ B σ₂ s' (dsk N1 Δ B b σ₂ s')}
                   (reflD N1 Γ A a σ₁ s) (reflD N1 Δ B b σ₂ s')
dcoX-reflD₁ {Γ = Γ} {Δ} A a B b {m} σ₁ σ₂ s s' (h ,ᵉ H) =
  ttᵉ ,ᵉ (λ τ → c-∘ (wR zero Γ A a σ₁ s τ) (c-∘ (c-rfl (hx τ)) (c-inv (wR zero Δ B b σ₂ s' τ))))
  where
    hx : (τ : Thᵉ N1 (suc m)) → CoeOf (xs zero Γ A a σ₁ s τ) (xs zero Δ B b σ₂ s' τ)
    hx τ = c-eq (symᶠ (ix-tab {N1} {suc m} {FA zero Γ A σ₁ s (dsk zero (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ₁ (LvlR.dec (sndᵉ Γ) σ₁ s))}
                              (xs zero Γ A a σ₁ s) τ))
                (c-∘ (H τ) (c-eq (ix-tab {N1} {suc m} {FA zero Δ B σ₂ s' (dsk zero (fstᵉ Δ) (fstᵉ B) (fstᵉ b) σ₂ (LvlR.dec (sndᵉ Δ) σ₂ s'))}
                                         (xs zero Δ B b σ₂ s') τ)
                                 (cmk reflᶠ reflᶠ)))

module RJ5 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ
  open RT τ using (RτS₂-lab)
  open RJ1 τ

  ----------------------------------------------------------------------
  -- Level 0 along a path of faces.

  lab0P : (Γ : CTw N1 d) (A : DTw N1 Γ) (a : DSec N1 Γ A) (C : DTw N1 (DppN N1 Γ A a))
          (d₁ : DSec N1 Γ (rx N1 (reflV N1 Γ A a) C))
          (C' : DTw N1 (DppN N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a)))
          (d₁' : DSec N1 (Rτ₁ Γ) (rx N1 (reflV N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a)) C'))
        → HC0P Γ A a C C'
        → SX0P Γ (rx N1 (reflV N1 Γ A a) C) (rx N1 (reflV N1 (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a)) C') d₁ d₁'
        → (ρ' : Thᵉ N1 (suc d')) {ρ : Thᵉ N1 (suc d)} (e : ρ ≡ᵉ τ ⊙ᵉ ρ') (γ : LvlR.CL (sndᵉ Γ) ρ tt)
          (y : sndᵉ A ρ tt γ tt) (p : sndᵉ a ρ tt γ ≡ y)
          (y' : sndᵉ A (τ ⊙ᵉ ρ') tt (L0.hLB (sndᵉ Γ) e γ) tt) (p' : sndᵉ a (τ ⊙ᵉ ρ') tt (L0.hLB (sndᵉ Γ) e γ) ≡ y')
        → CoeOf y y' → CoeOf p p'
        → CoeOf (Jlab zero (Rτ₁ Γ) (RτD₁ Γ A) (RτS₁ Γ A a) C' d₁' ρ' tt ((L0.hLB (sndᵉ Γ) e γ , y') , p'))
                (Jlab zero Γ A a C d₁ ρ tt ((γ , y) , p))
  lab0P Γ A a C d₁ C' d₁' hC hd ρ' reflᵉ γ y p y' p' hy hp =
    Jstd-rel (cmk reflᶠ reflᶠ)
             {P' = λ z r → sndᵉ C' ρ' tt ((γ , z) , r) tt} {P = λ z r → sndᵉ C (τ ⊙ᵉ ρ') tt ((γ , z) , r) tt}
             (λ z' q' z q h₁ h₂ → hC ρ' reflᵉ γ z' q' z q h₁ h₂)
             (c-inv (hd ρ' reflᵉ γ)) p' p hy hp

  ----------------------------------------------------------------------
  -- Level 1: NatI's JR on both sides.

  lab1 : (Γ : CTw N2 d) (A : DTw N2 Γ) (a : DSec N2 Γ A) (C : DTw N2 (DppN N2 Γ A a))
         (d₁ : DSec N2 Γ (rx N2 (reflV N2 Γ A a) C))
         (C' : DTw N2 (DppN N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a)))
         (d₁' : DSec N2 (Rτ₂ Γ) (rx N2 (reflV N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a)) C'))
         (hC₀ : HC0P (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ C'))
         (hC₁ : HC1 Γ A a C C')
         (hd₀ : SX0P (fstᵉ Γ) (fstᵉ (rx N2 (reflV N2 Γ A a) C)) (fstᵉ (rx N2 (reflV N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a)) C'))
                     (fstᵉ d₁) (fstᵉ d₁'))
         (hd₁ : SX1 Γ (rx N2 (reflV N2 Γ A a) C) (rx N2 (reflV N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a)) C') d₁ d₁')
         (σ : Thᵉ N2 (suc d'))
         (c : CS N1 (fstᵉ (DppN N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a))) σ)
         (x : LvlR.CL (sndᵉ (DppN N2 (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a))) σ c)
         (q* : DSk N1 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) (fst (fst c)))
         (r* : DSk N1 (ext N1 (fstᵉ Γ) (fstᵉ A)) (P N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) (τ ⊙ᵉ σ) (fst (fst c) , q*))
         (y* : sndᵉ A (τ ⊙ᵉ σ) (fst (fst c)) (fst (fst x)) q*)
         (p* : Plab N1 Γ A a (τ ⊙ᵉ σ) (fst (fst c) , q*) (fst (fst x) , y*) r*)
       → DCoX N1 {Γ = fstᵉ Γ} {Rτ₁ (fstᵉ Γ)} {fstᵉ A} {RτD₁ (fstᵉ Γ) (fstᵉ A)} {N1} {τ ⊙ᵉ σ} {σ}
              {fst (fst c)} {fst (fst c)} q* (snd (fst c))
       → DCoX N1 {Γ = ext N1 (fstᵉ Γ) (fstᵉ A)} {ext N1 (Rτ₁ (fstᵉ Γ)) (RτD₁ (fstᵉ Γ) (fstᵉ A))}
              {P N1 (fstᵉ Γ) (fstᵉ A) (fstᵉ a)} {P N1 (Rτ₁ (fstᵉ Γ)) (RτD₁ (fstᵉ Γ) (fstᵉ A)) (RτS₁ (fstᵉ Γ) (fstᵉ A) (fstᵉ a))}
              {N1} {τ ⊙ᵉ σ} {σ} {fst (fst c) , q*} {fst c} r* (snd c)
       → CoeOf y* (snd (fst x)) → CoeOf p* (snd x)
       → CoeOf (Jlab (suc zero) (Rτ₂ Γ) (RτD₂ Γ A) (RτS₂ Γ A a) C' d₁' σ c x)
               (Jlab (suc zero) Γ A a C d₁ (τ ⊙ᵉ σ) ((fst (fst c) , q*) , r*) ((fst (fst x) , y*) , p*))
  lab1 Γ A a C d₁ C' d₁' hC₀ hC₁ hd₀ hd₁ σ c x q* r* y* p* dq dr hy hp =
    JR-rel (c-inv (sndᵉ hdk w₀)) (c-inv (sndᵉ hdk w₁))
           (λ x₁' x₂' x₁ x₂ c₁ c₂ →
              apᶠ (sndᵉ A (τ ⊙ᵉ σ) s γ)
                  (dcoX-same N1 (D1.ρD₁ Γ₀ A₀ σ s (tt , (x₁' , (x₂' , tt)))) (tt , (x₁ , (x₂ , tt))) (tt , (x₁' , (x₂' , tt)))
                             (dcoX-ρD₁ Γ₀ A₀ σ s (tt , (x₁' , (x₂' , tt)))) (ttᵉ ,ᵉ two c₁ c₂)))
           (c-inv (RτS₂-lab Γ A a σ s γ))
           (λ z' p' z p h₁ h₂ → hC₀ (σ ⊙ᵉ w₀) (⊙ᵉ-assoc τ σ w₀) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s w₀) z' p' z p h₁ h₂)
           (λ z' p' z p h₁ h₂ → hC₀ (σ ⊙ᵉ w₁) (⊙ᵉ-assoc τ σ w₁) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s w₁) z' p' z p h₁ h₂)
           (λ y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ →
              hC₁ σ s (tt , (y₁ , (y₂ , tt))) (tt , (q₁ , (q₂ , tt))) (tt , (c₁ , (c₂ , tt))) γ yᵣ qᵣ
                  (tt , (y₁' , (y₂' , tt))) (tt , (q₁' , (q₂' , tt))) (tt , (c₁' , (c₂' , tt))) yᵣ' qᵣ'
                  (ttᵉ ,ᵉ two hy₁ hy₂) (ttᵉ ,ᵉ two hq₁ hq₂) (ttᵉ ,ᵉ two hc₁ hc₂) hyᵣ hqᵣ)
           (bv w₀) (bv w₁)
           (c-∘ (c-co _ _) (c-∘ (c-inv (hd₁ σ s γ)) (c-inv (c-co _ _))))
           (fst (snd r')) (fst (snd (snd r'))) p' (fst (snd r*)) (fst (snd (snd r*))) p*
           (sndᵉ dq w₀) (sndᵉ dq w₁) hy (sndᵉ dr w₀) (sndᵉ dr w₁) hp
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      a₀ = fstᵉ a
      s = fst (fst c)
      r' = snd c
      γ = fst (fst x)
      p' = snd x
      hdk = dsk-RτS₁ Γ₀ A₀ a₀ σ s
      hrD = dcoX-reflD₁ A₀ a₀ (RτD₁ Γ₀ A₀) (RτS₁ Γ₀ A₀ a₀) (τ ⊙ᵉ σ) σ s s (dcoX-inv N1 hdk)
      -- The lower J's labels at the reflexive closure.
      bv : (w : Thᵉ N1 N2) → _
      bv w = lab0P Γ₀ A₀ a₀ (fstᵉ C) (fstᵉ d₁) (fstᵉ C') (fstᵉ d₁') hC₀ hd₀ (σ ⊙ᵉ w) (⊙ᵉ-assoc τ σ w)
                   (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s w) _ _ _ _ (c-inv (sndᵉ hdk w)) (sndᵉ hrD w)
