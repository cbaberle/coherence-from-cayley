{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- For arbitrary data, κ′ and the condition N3 follow once the three pieces
-- of κ, one level up, project to those of the level below.
--
-- This is CoherenceState.Step01 with a cell horn taken to be a horn one
-- level up that projects to the given one.
--
--   H′ h        a cell horn over h: a horn one level up projecting to h;
--   L′          its reading: the cell part of the reading one level up,
--               moved along the reading's level compatibility Lπ;
--   Pieces      the pieces one level up (E⁺, κC⁺, Ξ⁺: between B⁺'s
--               elements and Hc⁺'s horns), the ends' splittings n0, n1,
--               the horns' projections qc, qg, and the three first-
--               projection steps pE, sC, pΞ:
--     Ê, κ̂, Ξ̂   the three inputs of CoherenceState.Step01.N3fromProj
--               (κ̂-fst: κ̂ lies over κC);
--     κ′        CoherenceState.Step01's κ′Of at their cell parts;
--     N3        CoherenceState.Step01's N3fromProj there;
--     κ⁺-split  the composite one level up, split, is the Σ-path of κ and
--               κ′: the content of the condition N3.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step14 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.Cube.CoherenceState.Step01 as DP

module Lift (B : Set) (BA : B → Set) (B⁺ : Set) (sp : B⁺ → Σ B BA)
            (Hc Hc⁺ : Set) (pH : Hc⁺ → Hc) (L : Hc → B) (L⁺ : Hc⁺ → B⁺)
            (Lπ : (h̃ : Hc⁺) → fst (sp (L⁺ h̃)) ≡ L (pH h̃)) where

  H′ : Hc → Set
  H′ h = Σ Hc⁺ (λ h̃ → pH h̃ ≡ h)

  L′ : (h : Hc) → H′ h → BA (L h)
  L′ h (h̃ , q) = tr BA (Lπ h̃ ∙ ap L q) (snd (sp (L⁺ h̃)))

  module N = DP.N3gen Hc H′ B BA L L′
  module Q = DP.N3proj Hc H′ B BA L L′

  -- the reading one level up, split, is CoherenceState.Step01's L₊
  mL : (h̃ : Hc⁺) {h : Hc} (q : pH h̃ ≡ h) → sp (L⁺ h̃) ≡ N.L₊ (h , (h̃ , q))
  mL h̃ q = Σ-path (Lπ h̃ ∙ ap L q) refl

  -- horns one level up over a path of horns
  hat : {a b : Hc⁺} (k : a ≡ b) {ha hb : Hc} (qa : pH a ≡ ha) (qb : pH b ≡ hb) (κC : ha ≡ hb)
      → ap pH k ∙ qb ≡ qa ∙ κC → _≡_ {A = Σ Hc H′} (ha , (a , qa)) (hb , (b , qb))
  hat {a} refl refl qb refl s = ap (λ q → _ , (a , q)) (sym s)

  hat-fst : {a b : Hc⁺} (k : a ≡ b) {ha hb : Hc} (qa : pH a ≡ ha) (qb : pH b ≡ hb) (κC : ha ≡ hb)
            (s : ap pH k ∙ qb ≡ qa ∙ κC) → ap fst (hat k qa qb κC s) ≡ κC
  hat-fst refl refl .refl refl refl = refl

  -- the reading of horns one level up along hat
  hat-L : {a b : Hc⁺} (k : a ≡ b) {ha hb : Hc} (qa : pH a ≡ ha) (qb : pH b ≡ hb) (κC : ha ≡ hb)
          (s : ap pH k ∙ qb ≡ qa ∙ κC)
        → mL a qa ∙ ap N.L₊ (hat k qa qb κC s) ≡ ap sp (ap L⁺ k) ∙ mL b qb
  hat-L {a} refl refl .refl refl refl = ∙-unitʳ (mL a refl)

  module Pieces {wc wg : B} {vc : BA wc} {vg : BA wg} {x₀ x₁ : B⁺}
                (n0 : sp x₀ ≡ (wc , vc)) (n1 : sp x₁ ≡ (wg , vg))
                {hc⁺ hg⁺ : Hc⁺} {hc hg : Hc} (qc : pH hc⁺ ≡ hc) (qg : pH hg⁺ ≡ hg)
                (E⁺ : x₀ ≡ L⁺ hc⁺) (κC⁺ : hc⁺ ≡ hg⁺) (Ξ⁺ : L⁺ hg⁺ ≡ x₁)
                (E : wc ≡ L hc) (κC : hc ≡ hg) (Ξ : L hg ≡ wg) where

    Ê : _≡_ {A = Σ B BA} (wc , vc) (N.L₊ (hc , (hc⁺ , qc)))
    Ê = sym n0 ∙ ap sp E⁺ ∙ mL hc⁺ qc

    Ξ̂ : _≡_ {A = Σ B BA} (N.L₊ (hg , (hg⁺ , qg))) (wg , vg)
    Ξ̂ = sym (mL hg⁺ qg) ∙ ap sp Ξ⁺ ∙ n1

    module Steps (pE : ap fst Ê ≡ E) (sC : ap pH κC⁺ ∙ qg ≡ qc ∙ κC) (pΞ : ap fst Ξ̂ ≡ Ξ) where

      κ̂ : _≡_ {A = Σ Hc H′} (hc , (hc⁺ , qc)) (hg , (hg⁺ , qg))
      κ̂ = hat κC⁺ qc qg κC sC

      κ̂-fst : ap fst κ̂ ≡ κC
      κ̂-fst = hat-fst κC⁺ qc qg κC sC

      κ′ : tr BA (N.κOf E κC Ξ) vc ≡ vg
      κ′ = N.κ′Of E (DP.cellOf {P = BA} Ê E pE) κC (DP.cellOf {P = H′} κ̂ κC κ̂-fst) Ξ (DP.cellOf {P = BA} Ξ̂ Ξ pΞ)

      N3 : {U₀ U₁ : Σ B BA} (N1 : U₀ ≡ (wc , vc)) (N2 : (wg , vg) ≡ U₁)
         → (N1 ∙ Ê) ∙ ap N.L₊ κ̂ ∙ (Ξ̂ ∙ N2)
         ≡ N1 ∙ (Σ-path {B = BA} {u = wc , vc} {v = wg , vg} (N.κOf E κC Ξ) κ′ ∙ N2)
      N3 N1 N2 = Q.N3fromProj N1 N2 E κC Ξ Ê pE κ̂ κ̂-fst Ξ̂ pΞ

      -- the pieces' composite one level up, split
      cmp : sym n0 ∙ ap sp (E⁺ ∙ ap L⁺ κC⁺ ∙ Ξ⁺) ∙ n1 ≡ Ê ∙ ap N.L₊ κ̂ ∙ Ξ̂
      cmp = go n0 n1 E⁺ (ap L⁺ κC⁺) Ξ⁺ (mL hc⁺ qc) (mL hg⁺ qg) (ap N.L₊ κ̂) (hat-L κC⁺ qc qg κC sC)
        where
          go : {u₀ u₁ v₀ v₁ : Σ B BA} {x₀ x₁ y₀ y₁ : B⁺} (n0 : sp x₀ ≡ u₀) (n1 : sp x₁ ≡ u₁)
               (e : x₀ ≡ y₀) (k : y₀ ≡ y₁) (x : y₁ ≡ x₁) (m₀ : sp y₀ ≡ v₀) (m₁ : sp y₁ ≡ v₁) (l : v₀ ≡ v₁)
             → m₀ ∙ l ≡ ap sp k ∙ m₁
             → sym n0 ∙ ap sp (e ∙ k ∙ x) ∙ n1 ≡ (sym n0 ∙ ap sp e ∙ m₀) ∙ l ∙ (sym m₁ ∙ ap sp x ∙ n1)
          go refl refl refl refl refl refl m₁ l s = sq l m₁ s
            where
              sq : {A : Set} {a b : A} (l m : a ≡ b) → l ≡ m → refl ≡ l ∙ (sym m ∙ refl)
              sq refl .refl refl = refl

      κ⁺-split : sym n0 ∙ ap sp (E⁺ ∙ ap L⁺ κC⁺ ∙ Ξ⁺) ∙ n1
               ≡ Σ-path {B = BA} {u = wc , vc} {v = wg , vg} (N.κOf E κC Ξ) κ′
      κ⁺-split = cmp ∙ ap (λ q → Ê ∙ ap N.L₊ κ̂ ∙ q) (sym (∙-unitʳ Ξ̂)) ∙ N3 refl refl ∙ ∙-unitʳ _
