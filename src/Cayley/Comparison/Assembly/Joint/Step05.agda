{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (C) at the joint, given two facts about restriction to a triangle: it
-- commutes with the comparison (ZC), and with forming the explicit cone
-- (SG).
--
-- Joint.Step10 proves (ZC), and Joint.Step09 proves (SG).
--
--   ZC   DependentSide.Tower's restriction of S₁'s cone c over [n] along θ,
--        read back through the comparison at [2], is S₁'s own restriction
--        restr c;
--   SG   restr of the cone cEm (t, p) of Cayley-side labels is the cone
--        cEm (t ∘ θ, pu*) over [2] of the restricted labels.
--
-- From these, the element of R at the restricted cone: (q, Θ) = (refl, ΘE⁻¹
-- refl) at (t ∘ θ, pu* t p (t ∘ θ) refl) (Joint.FreeFace), moved along
-- toA-β, the cone's round trip through cEm (toA is opaque: its section is
-- derived from toA-β, εA), and DependentSide.Tower's numeral (J on nJ).
------------------------------------------------------------------------

import Cayley.Correctness.Translation.Words as W
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP)

module Cayley.Comparison.Assembly.Joint.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊ ; Δ₊-comp)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; _⊙_ ; ⊙-assoc)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (ℕᵉ ; zero ; suc ; ⌈_⌉ ; Thᵉ ; res)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (StepP ; _≤ᵉ_ ; ≤r ; ≤p ; CSᵀ ; e< ; eSk)
open import Cayley.Comparison.Assembly.Degrees01 using (T₂ ; Data₁)
open import Cayley.Comparison.Assembly.TowerHypotheses using (dim)
import Cayley.Comparison.Assembly.Joint.Tower as Tw
import Cayley.Comparison.Assembly.PeelingHypotheses as H
import Cayley.Comparison.Assembly.Joint.Split as JS
open import Cayley.Comparison.Assembly.Joint.LayeredRelation using (C₂ ; ConeF ; R ; CJ ; nJ)
open import Cayley.Comparison.Assembly.ConeStepBase using (num ; ltA)
import Cayley.Comparison.Assembly.Joint.FreeFace as P1

------------------------------------------------------------------------
-- S₁'s restriction of a cone over [n] along a face θ of dimension 2.

restr : (L : Data₁) (n : ℕᵉ) (h' : dim W.zero ≤ᵉ n) (θ : Thᵉ (suc (dim W.zero)) (suc n))
      → CSᵀ (dim W.zero) T₂ L n h' → CSᵀ (dim W.zero) T₂ L (dim W.zero) ≤r
restr L n h' θ c =
    (λ σ → fst c (⌜ θ ⌝ ⊙ σ))
  , (λ τ → fst (snd c (⌜ θ ⌝ ⊙ τ)) , (λ σ → snd (snd c (⌜ θ ⌝ ⊙ τ)) σ ∙ ap (fst c) (⊙-assoc ⌜ θ ⌝ τ σ)))

-- (ZC) DependentSide.Tower's restriction is S₁'s.
ZC : SSet₁
ZC = (L : Data₁) (n : ℕᵉ) (h' : dim W.zero ≤ᵉ n) (θ : Thᵉ (suc (dim W.zero)) (suc n)) (c : CSᵀ (dim W.zero) T₂ L n h')
   → inv (eSk (dim W.zero) T₂ L (dim W.zero) ≤r)
         (res (dim W.zero) (fst (e< (dim W.zero) T₂) L) θ (fst (eSk (dim W.zero) T₂ L n h') c))
   ≡ restr L n h' θ c

------------------------------------------------------------------------
-- The section of an opaque inverse, from its retraction.

module Sec {A B : Set} (e : A ≃ B) where
  open JS.RT e
  εA : (b : B) → fst e (fst toA b) ≡ b
  εA b = sym (inv-η toA (fst e (fst toA b))) ∙ ap (inv toA) (toA-β (fst toA b)) ∙ inv-η toA b

------------------------------------------------------------------------
-- At big data and a top degree m.

module AtM (m : ℕ) (hm : H.M W.zero < m) (Xs : H.Sp.ObS W.zero → Set) (Fs : H.Sp.SmallF W.zero Xs)
           (φs : H.Sp.Smallφ W.zero Xs Fs) where

  open JS.AtData m hm Xs Fs φs

  -- The face θ of [m] as a map, and the restricted labels.
  module At (θ : Th (suc (suc (suc zero))) (suc m)) (t : LB.TS.Ftop) (p : LB.TS.φtop t) where
    θΔ : Δ₊ (suc (suc zero)) m
    θΔ = fst LB.ThΔ θ

    module A = P1.AtΘ m θΔ LB.X LB.F LB.φ

    u₁ : TT.LabT θΔ
    u₁ b f = t b (Δ₊-comp θΔ f)

    pu₁ : TT.LabTP θΔ u₁
    pu₁ = A.pu* t p u₁ (λ _ _ → refl)

    -- The data through θ at (u₁, pu₁): reflexivity.
    bj : TT.BJ θΔ t p (u₁ , pu₁)
    bj = (λ _ _ → refl) , inv (A.AtV.ΘE t p u₁ pu₁ (λ _ _ → refl)) refl

------------------------------------------------------------------------
-- (SG): S₁'s restriction of the cone of stage-A labels is the cone of
-- the restricted labels (at m = ⌈ n ⌉).

module AtL (hP : (j : W.ℕᵉ) → HypP j) (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n)
           (hm : H.M W.zero < ⌈ n ⌉) where

  L : Data₁
  L = StepP.pL (Tw.P₂J hP) L'

  open JS.AtData ⌈ n ⌉ hm (fst L') (fst (snd L')) (fst (snd (snd L')))
  module M = AtM ⌈ n ⌉ hm (fst L') (fst (snd L')) (fst (snd (snd L')))

  SGt : SSet
  SGt = (θ : Thᵉ (suc (dim W.zero)) (suc n)) (t : LB.TS.Ftop) (p : LB.TS.φtop t)
      → restr L n (≤p h) θ (fst TC.cEm (t , p)) ≡ fst T2.cEm (M.At.u₁ ⌜ θ ⌝ t p , M.At.pu₁ ⌜ θ ⌝ t p)

  module Main (sg : SGt) (θ : Thᵉ (suc (dim W.zero)) (suc n)) where

    P : TC.ConeS₁ → Set
    P c = BS c ⌜ θ ⌝ (fst RT2.toA (restr L n (≤p h) θ c))

    atCone : (t : LB.TS.Ftop) (p : LB.TS.φtop t) → P (fst TC.cEm (t , p))
    atCone t p =
      tr (λ tp → TT.BJ (fst LB.ThΔ ⌜ θ ⌝) (fst tp) (snd tp) (fst RT2.toA (restr L n (≤p h) θ (fst TC.cEm (t , p)))))
         (sym (RTm.toA-β (t , p)))
         (tr (TT.BJ (fst LB.ThΔ ⌜ θ ⌝) t p)
             (sym (RT2.toA-β (M.At.u₁ ⌜ θ ⌝ t p , M.At.pu₁ ⌜ θ ⌝ t p)) ∙ ap (fst RT2.toA) (sym (sg θ t p)))
             (M.At.bj ⌜ θ ⌝ t p))

    main : (c : TC.ConeS₁) → P c
    main c = tr P (Sec.εA TC.cEm c) (atCone (fst (fst RTm.toA c)) (snd (fst RTm.toA c)))

------------------------------------------------------------------------
-- (C), from (ZC) and (SG).

SG : SSet₁
SG = (hP : (j : W.ℕᵉ) → HypP j) (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (hm : H.M W.zero < ⌈ n ⌉)
   → AtL.SGt hP L' n h hm

module Assemble (zc : ZC) (sg : SG) where

  -- DependentSide.Tower's numeral, generalised (J).
  mainG : (hP : (j : W.ℕᵉ) → HypP j) (L' : C₂) (n : ℕᵉ) (h : suc (dim W.zero) ≤ᵉ n) (θ : Thᵉ (suc (dim W.zero)) (suc n))
          (c : CSᵀ (dim W.zero) T₂ (StepP.pL (Tw.P₂J hP) L') n (≤p h)) (m : ℕ) (hm : H.M W.zero < m) (e : ⌈ n ⌉ ≡ m)
        → JS.AtData.BS m hm (fst L') (fst (snd L')) (fst (snd (snd L')))
            (fst (trE (ConeF L') e) c) (fst (trE (λ j → Th (suc (suc (suc zero))) (suc j)) e) ⌜ θ ⌝)
            (fst (JS.AtData.RT2.toA m hm (fst L') (fst (snd L')) (fst (snd (snd L'))))
                 (restr (StepP.pL (Tw.P₂J hP) L') n (≤p h) θ c))
  mainG hP L' n h θ c .(⌈ n ⌉) hm refl = AtL.Main.main hP L' n h hm (sg hP L' n h hm) θ c

  cJ-pf : (hP : (j : W.ℕᵉ) → HypP j) → CJ hP
  cJ-pf hP L' n h θ c =
    tr (R L' n h ⌜ θ ⌝ c) (sym (zc (StepP.pL (Tw.P₂J hP) L') n (≤p h) θ c))
       (mainG hP L' n h θ c (num (suc (H.M W.zero)) h) (ltA W.zero h) (nJ h))
