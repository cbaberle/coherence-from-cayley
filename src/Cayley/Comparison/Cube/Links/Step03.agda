{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Reading a closure back commutes with restriction to an edge: its lower
-- data are the readings of its three edges, glued at the vertices.
--
-- The gluing allows inner paths at the vertices.  So a path between
-- canonical lower data can be made from paths at the three edges.
-- Everything is stated over the data of a triangle of graphs.
--
-- The self-reading (Readings.Step02) commutes with restriction to an edge:
--
--   D01, D02, D12   an edge's datum (its lower closure and edge label at
--                   e01, e02, e12);
--   dat01 …         a triangle closure's datum at the edge (rs, el);
--   ψ01 …           an edge closure's datum at its own identity face;
--   rd01 …          dat at an edge is ψ of the restriction (Pth and
--                   lab-res at the identity face, the closed
--                   associativity paths being reflᵉ);
--   SR.trS₂-res     Readings.Step17.SecD.trS₂ (the bridge's transport along
--                   a path of sections) commutes with restriction (J);
--   BsTy, resB      the source spelling of the bridge (Readings.Step17's
--                   BGD.toFL₂g) and its restriction, named, so that a chain
--                   never re-elaborates the spelling;
--   ψB01 …, RDg01 … an edge closure of the bridge's source read as an edge
--                   datum, and the first statement through the bridge.  The
--                   two spellings of the bridge's target meet here, at
--                   abstract data, never at a chain.
--
-- The L-horn, and the assembly over inner vertex agreements:
--
--   a0 a1 b0 b1 c0 c1   the vertex values of an edge datum (Self's
--                   coercions: γ₁, γ₂ from e01; γ₁, γ₃ from e02; γ₂, γ₃
--                   from e12);
--   eA eB eC        the edge values over them;
--   H Γ             three edge data with inner agreements at the three
--                   vertices 0 (e01, e02), 2 (e01, e12), 3 (e02, e12);
--   F C h           its reading: base from e12, γ₁ from e01, γ₁₂ moved
--                   along the vertex-2 agreement, γ₁₃ along the vertex-0
--                   and vertex-3 ones (inner transport);
--   w0c w2c w3c     the canonical outer vertex agreements (rv…);
--   Fcan            ΦL C s is F at s's three edge data with any outer
--                   vertex agreements, inn'd (outer: the vertices by rv…,
--                   the edges heterogeneously, Links.Step01.Σ6).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Links.Step03 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _⊙ᵉ_ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; keep ; done ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_ ; trF)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; res ; Pth ; module LvlR)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Base using (ₑ1 ; ₑ2 ; ₑ3)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic using (≅tr ; ≅sym ; coe≅ ; ≡≅)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Nerve.Chains using (g ; gc)
open import Cayley.Comparison.Model.Letters.Composition.Main using (module C3S)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step05 using (module C5D)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Cube.Readings.Step03 using (module R1)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
import Cayley.Comparison.Cube.Readings.Step17 as TS1
open Syntax using (Con)
import Cayley.Comparison.Cube.Links.Step01 as LK0
open LK0 using (Σ6)
import Cayley.Comparison.Cube.CoherenceState.Step03 as TT0

-- the identity face of an edge
id₂ : Thᵉ ₑ2 ₑ2
id₂ = keep (keep done)

-- a pair along a path of its first component, the second by trF at an
-- identity index
pairTrF : {I : SSet} {S : I → Set} (F : (i : I) → S i → Set) {i : I} {a b : S i} (p : a ≡ᶠ b)
          {x : F i a} {y : F i b} → trF F reflᵉ p x ≡ᶠ y → _≡ᶠ_ {A = Σ (S i) (F i)} (a , x) (b , y)
pairTrF F reflᶠ reflᶠ = reflᶠ

-- inner transport along inn of an outer path is the coercion
trInn : {A : Set} (B : A → Set) {a b : A} (w : a ≡ᶠ b) (u : B a) → tr B (inn w) u ≡ᶠ coeᶠ (apᶠ B w) u
trInn B reflᶠ u = reflᶠ

tr₂Inn : {A A' : Set} (B : A → A' → Set) {a b : A} {a' b' : A'} (w : a ≡ᶠ b) (w' : a' ≡ᶠ b') (u : B a a')
       → tr (λ x → B x b') (inn w) (tr (B a) (inn w') u) ≡ᶠ coeᶠ (apᶠ (λ x → B x b') w) (coeᶠ (apᶠ (B a) w') u)
tr₂Inn B reflᶠ reflᶠ u = reflᶠ

-- the bridge's transport along a path of sections commutes with
-- restriction
module SR {k d : ℕᵉ} (O : DTw (suc k) (εₜ (suc k) {d}))
          (H : DTw (suc k) (prod (suc k) (ext (suc k) (εₜ (suc k)) O) (ext (suc k) (εₜ (suc k)) O))) where

  trS₂-res : {m m' : DSec (suc k) (CompM.G O H) (CompM.Hac O H)} (e : m ≡ᵉ m') (Γ : Con) {n l : ℕᵉ}
             (σ : Thᵉ (suc n) (suc d)) (τ : Thᵉ (suc l) (suc n))
             (v : CS k (fstᵉ (IntM.Interp.⟦_⟧C {suc k} {d} O H (CompM.FromSection.comp O H m) (CompM.FromSection.compC O H m) (CompM.FromSection.compN O H m) (JNok O H) Γ)) σ)
           → res k (fstᵉ (IntM.Interp.⟦_⟧C {suc k} {d} O H (CompM.FromSection.comp O H m') (CompM.FromSection.compC O H m') (CompM.FromSection.compN O H m') (JNok O H) Γ)) σ τ (TS1.SecD.trS₂ O H e Γ σ v)
             ≡ᶠ TS1.SecD.trS₂ O H e Γ (σ ⊙ᵉ τ) (res k (fstᵉ (IntM.Interp.⟦_⟧C {suc k} {d} O H (CompM.FromSection.comp O H m) (CompM.FromSection.compC O H m) (CompM.FromSection.compN O H m) (JNok O H) Γ)) σ τ v)
  trS₂-res reflᵉ Γ σ τ v = reflᶠ

-- outer paths are unique (outer K)
uipᶠ : {A : Set} {x y : A} (p q : x ≡ᶠ y) → p ≡ᵉ q
uipᶠ reflᶠ reflᶠ = reflᵉ

module L {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where
  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  open LK0.L ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm public using (module SelfS ; ΦL)
  module G = TT0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm

  ----------------------------------------------------------------------
  -- (R1)

  D01 D02 D12 : Cx → Set
  D01 Γ = Σ (E01.C1s (π01 Γ)) (E01.C1x (π01 Γ))
  D02 Γ = Σ (E02.C1s (π02 Γ)) (E02.C1x (π02 Γ))
  D12 Γ = Σ (E12.C1s (π12 Γ)) (E12.C1x (π12 Γ))

  dat01 : {Γ : Cx} → C2s Γ → D01 Γ
  dat01 {Γ} s = rs Γ s e01 , el Γ s e01
  dat02 : {Γ : Cx} → C2s Γ → D02 Γ
  dat02 {Γ} s = rs Γ s e02 , el Γ s e02
  dat12 : {Γ : Cx} → C2s Γ → D12 Γ
  dat12 {Γ} s = rs Γ s e12 , el Γ s e12

  ψ01 : {Γ : Cx} → CS ₑ2 (fstᵉ (cM Γ)) e01 → D01 Γ
  ψ01 {Γ} w = res ₑ1 (fstᵉ (fstᵉ (cM Γ))) e01 id₂ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e01 w) , LvlR.lab (sndᵉ (fstᵉ (cM Γ))) e01 w id₂
  ψ02 : {Γ : Cx} → CS ₑ2 (fstᵉ (cM Γ)) e02 → D02 Γ
  ψ02 {Γ} w = res ₑ1 (fstᵉ (fstᵉ (cM Γ))) e02 id₂ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e02 w) , LvlR.lab (sndᵉ (fstᵉ (cM Γ))) e02 w id₂
  ψ12 : {Γ : Cx} → CS ₑ2 (fstᵉ (cM Γ)) e12 → D12 Γ
  ψ12 {Γ} w = res ₑ1 (fstᵉ (fstᵉ (cM Γ))) e12 id₂ (LvlR.dec (sndᵉ (fstᵉ (cM Γ))) e12 w) , LvlR.lab (sndᵉ (fstᵉ (cM Γ))) e12 w id₂

  rd01 : {Γ : Cx} (s : C2s Γ) → dat01 {Γ} s ≡ᶠ ψ01 {Γ} (res ₑ2 (fstᵉ (cM Γ)) σ₂ e01 s)
  rd01 {Γ} s = pairTrF (λ i c → LvlR.CL (sndᵉ (fstᵉ (cM Γ))) i c) (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ e01 id₂ s)
                       (LvlR.lab-res (sndᵉ (fstᵉ (cM Γ))) σ₂ e01 id₂ s (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ e01 id₂ s))
  rd02 : {Γ : Cx} (s : C2s Γ) → dat02 {Γ} s ≡ᶠ ψ02 {Γ} (res ₑ2 (fstᵉ (cM Γ)) σ₂ e02 s)
  rd02 {Γ} s = pairTrF (λ i c → LvlR.CL (sndᵉ (fstᵉ (cM Γ))) i c) (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ e02 id₂ s)
                       (LvlR.lab-res (sndᵉ (fstᵉ (cM Γ))) σ₂ e02 id₂ s (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ e02 id₂ s))
  rd12 : {Γ : Cx} (s : C2s Γ) → dat12 {Γ} s ≡ᶠ ψ12 {Γ} (res ₑ2 (fstᵉ (cM Γ)) σ₂ e12 s)
  rd12 {Γ} s = pairTrF (λ i c → LvlR.CL (sndᵉ (fstᵉ (cM Γ))) i c) (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ e12 id₂ s)
                       (LvlR.lab-res (sndᵉ (fstᵉ (cM Γ))) σ₂ e12 id₂ s (Pth ₑ1 (fstᵉ (cM Γ)) σ₂ e12 id₂ s))

  ----------------------------------------------------------------------
  -- (R2): three edge data glued at the vertices by inner paths, and
  -- their reading.

  module HG {Γ : Cx} (C : FLC Γ) where

    -- vertex values (Self's coercions)
    a0 : D01 Γ → c₁ Γ
    a0 d = coeᶠ (E01.c0₁ (c01 C)) (E01.lb₁ (π01 Γ) (fst d))
    a1 : D01 Γ → c₂ Γ
    a1 d = coeᶠ (E01.c0₂ (c01 C)) (E01.lb₂ (π01 Γ) (fst d))
    b0 : D02 Γ → c₁ Γ
    b0 d = coeᶠ (E01.c0₁ (c01 C)) (E02.lb₁ (π02 Γ) (fst d))
    b1 : D02 Γ → c₃ Γ
    b1 d = coeᶠ (E12.c0₂ (c12 C)) (E02.lb₂ (π02 Γ) (fst d))
    c0 : D12 Γ → c₂ Γ
    c0 d = coeᶠ (E01.c0₂ (c01 C)) (E12.lb₁ (π12 Γ) (fst d))
    c1 : D12 Γ → c₃ Γ
    c1 d = coeᶠ (E12.c0₂ (c12 C)) (E12.lb₂ (π12 Γ) (fst d))

    -- edge values over them
    PA : (d : D01 Γ) → E01.C1x (π01 Γ) (fst d) ≡ᶠ c₁₂ Γ (a0 d) (a1 d)
    PA d = E01.c1 (c01 C) (fst d) (a0 d) (a1 d) (coe≅ (E01.c0₁ (c01 C)) (E01.lb₁ (π01 Γ) (fst d))) (coe≅ (E01.c0₂ (c01 C)) (E01.lb₂ (π01 Γ) (fst d)))
    PB : (d : D02 Γ) → E02.C1x (π02 Γ) (fst d) ≡ᶠ c₁₃ Γ (b0 d) (b1 d)
    PB d = E02.c1 (c02 C) (fst d) (b0 d) (b1 d) (coe≅ (E01.c0₁ (c01 C)) (E02.lb₁ (π02 Γ) (fst d))) (coe≅ (E12.c0₂ (c12 C)) (E02.lb₂ (π02 Γ) (fst d)))
    PC : (d : D12 Γ) → E12.C1x (π12 Γ) (fst d) ≡ᶠ c₂₃ Γ (c0 d) (c1 d)
    PC d = E12.c1 (c12 C) (fst d) (c0 d) (c1 d) (coe≅ (E01.c0₂ (c01 C)) (E12.lb₁ (π12 Γ) (fst d))) (coe≅ (E12.c0₂ (c12 C)) (E12.lb₂ (π12 Γ) (fst d)))

    eA : (d : D01 Γ) → c₁₂ Γ (a0 d) (a1 d)
    eA d = coeᶠ (PA d) (snd d)
    eB : (d : D02 Γ) → c₁₃ Γ (b0 d) (b1 d)
    eB d = coeᶠ (PB d) (snd d)
    eC : (d : D12 Γ) → c₂₃ Γ (c0 d) (c1 d)
    eC d = coeᶠ (PC d) (snd d)

    -- three edge data, glued at the vertices 0, 2, 3 by inner paths
    H : Set
    H = Σ (D01 Γ) λ d01 → Σ (D02 Γ) λ d02 → Σ (D12 Γ) λ d12 →
        Σ (b0 d02 ≡ a0 d01) λ _ → Σ (a1 d01 ≡ c0 d12) λ _ → b1 d02 ≡ c1 d12

    -- their reading: the base from e12, γ₁ from e01, the edges moved
    F : H → G.BC Γ
    F (d01 , d02 , d12 , h0 , h2 , h3) =
      (c0 d12 , c1 d12 , eC d12 , a0 d01 , tr (c₁₂ Γ (a0 d01)) h2 (eA d01) ,
       tr (λ x → c₁₃ Γ x (c1 d12)) h0 (tr (c₁₃ Γ (b0 d02)) h3 (eB d02)))

    -- the canonical outer vertex agreements of a closure's edge data
    w0c : (s : C2s Γ) → b0 (dat02 {Γ} s) ≡ᶠ a0 (dat01 {Γ} s)
    w0c s = apᶠ (coeᶠ (E01.c0₁ (c01 C))) (rv02₁ Γ s ∙ᶠ symᶠ (rv01₁ Γ s))
    w2c : (s : C2s Γ) → a1 (dat01 {Γ} s) ≡ᶠ c0 (dat12 {Γ} s)
    w2c s = apᶠ (coeᶠ (E01.c0₂ (c01 C))) (rv01₂ Γ s ∙ᶠ symᶠ (rv12₁ Γ s))
    w3c : (s : C2s Γ) → b1 (dat02 {Γ} s) ≡ᶠ c1 (dat12 {Γ} s)
    w3c s = apᶠ (coeᶠ (E12.c0₂ (c12 C))) (rv02₂ Γ s ∙ᶠ symᶠ (rv12₂ Γ s))

    -- the self-reading is F at a closure's edge data, with any outer
    -- vertex agreements
    Fcan : (s : C2s Γ) (w0 : b0 (dat02 {Γ} s) ≡ᶠ a0 (dat01 {Γ} s)) (w2 : a1 (dat01 {Γ} s) ≡ᶠ c0 (dat12 {Γ} s))
           (w3 : b1 (dat02 {Γ} s) ≡ᶠ c1 (dat12 {Γ} s))
         → ΦL C s ≡ᶠ F (dat01 {Γ} s , dat02 {Γ} s , dat12 {Γ} s , inn w0 , inn w2 , inn w3)
    Fcan s w0 w2 w3 =
      Σ6 (apᶠ (coeᶠ (E01.c0₂ (c01 C))) (symᶠ (rv12₁ Γ s))) (apᶠ (coeᶠ (E12.c0₂ (c12 C))) (symᶠ (rv12₂ Γ s)))
         (≅tr (≅sym (coe≅ (SelfS.P23 {Γ} C s) (el Γ s e12))) (coe≅ (PC (dat12 {Γ} s)) (el Γ s e12)))
         (apᶠ (coeᶠ (E01.c0₁ (c01 C))) (symᶠ (rv01₁ Γ s)))
         (≅tr (≅sym (coe≅ (SelfS.P12 {Γ} C s) (el Γ s e01)))
              (≅tr (coe≅ (PA (dat01 {Γ} s)) (el Γ s e01))
                   (≅tr (coe≅ (apᶠ (c₁₂ Γ (a0 (dat01 {Γ} s))) w2) (eA (dat01 {Γ} s)))
                        (≡≅ (symᶠ (trInn (c₁₂ Γ (a0 (dat01 {Γ} s))) w2 (eA (dat01 {Γ} s))))))))
         (≅tr (≅sym (coe≅ (SelfS.P13 {Γ} C s) (el Γ s e02)))
              (≅tr (coe≅ (PB (dat02 {Γ} s)) (el Γ s e02))
                   (≅tr (coe≅ (apᶠ (c₁₃ Γ (b0 (dat02 {Γ} s))) w3) (eB (dat02 {Γ} s)))
                        (≅tr (coe≅ (apᶠ (λ x → c₁₃ Γ x (c1 (dat12 {Γ} s))) w0) (coeᶠ (apᶠ (c₁₃ Γ (b0 (dat02 {Γ} s))) w3) (eB (dat02 {Γ} s))))
                             (≡≅ (symᶠ (tr₂Inn (c₁₃ Γ) w0 w3 (eB (dat02 {Γ} s)))))))))

    -- F at outer-equal edge data, any outer vertex agreements at both ends
    Fmv : {d01 d01' : D01 Γ} {d02 d02' : D02 Γ} {d12 d12' : D12 Γ}
          (p01 : d01 ≡ᶠ d01') (p02 : d02 ≡ᶠ d02') (p12 : d12 ≡ᶠ d12')
          (w0 : b0 d02 ≡ᶠ a0 d01) (w2 : a1 d01 ≡ᶠ c0 d12) (w3 : b1 d02 ≡ᶠ c1 d12)
          (w0' : b0 d02' ≡ᶠ a0 d01') (w2' : a1 d01' ≡ᶠ c0 d12') (w3' : b1 d02' ≡ᶠ c1 d12')
        → F (d01 , d02 , d12 , inn w0 , inn w2 , inn w3) ≡ᶠ F (d01' , d02' , d12' , inn w0' , inn w2' , inn w3')
    Fmv reflᶠ reflᶠ reflᶠ w0 w2 w3 w0' w2' w3' with uipᶠ w0 w0' | uipᶠ w2 w2' | uipᶠ w3 w3'
    ... | reflᵉ | reflᵉ | reflᵉ = reflᶠ

  ----------------------------------------------------------------------
  -- (R1) at the bridge (Readings.Step17.BGD.toFL₂g), at an edge: here,
  -- at FL₂'s abstract data, the bridge's target spelling meets FL₂'s
  -- once (the conversion a chain would pay at every junction).

  -- the bridge's source spelling, at any face
  BsTy : Con → {n : ℕᵉ} → Thᵉ (suc n) ₑ3 → Set
  BsTy Γ σ = CS ₑ2 (fstᵉ (IntM.Interp.⟦_⟧C {N3} {ₑ2} (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compC (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compN (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (JNok (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) Γ)) σ

  -- its restriction, named (a chain never re-elaborates the spelling)
  resB : (Γ : Con) {n l : ℕᵉ} (σ : Thᵉ (suc n) ₑ3) (τ : Thᵉ (suc l) (suc n)) → BsTy Γ σ → BsTy Γ (σ ⊙ᵉ τ)
  resB Γ σ τ v = res ₑ2 (fstᵉ (IntM.Interp.⟦_⟧C {N3} {ₑ2} (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (CompM.FromSection.comp (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compC (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (CompM.FromSection.compN (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C3S.mc₂ (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (g ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (gc ₑ2 (Md.X ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.ch ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) (Md.Hv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.mv ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Se ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Sme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.cmp ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tle ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.Tlme ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (λ _ _ _ _ _ _ → ⊤))) (JNok (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm)) Γ)) σ τ v

  -- an edge closure of the bridge's source, read as FL₂'s edge datum
  ψB01 : (Γ : Con) → BsTy Γ e01 → D01 (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))
  ψB01 Γ u = ψ01 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e01 u)

  RDg01 : (Γ : Con) (v : BsTy Γ σ₂) → dat01 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.BGD.toFL₂g ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ v) ≡ᶠ ψB01 Γ (resB Γ σ₂ e01 v)
  RDg01 Γ v = rd01 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.BGD.toFL₂g ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ v)
             ∙ᶠ apᶠ (ψ01 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))}) (SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ σ₂ e01 v)

  -- an edge closure of the bridge's source, read as FL₂'s edge datum
  ψB02 : (Γ : Con) → BsTy Γ e02 → D02 (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))
  ψB02 Γ u = ψ02 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e02 u)

  RDg02 : (Γ : Con) (v : BsTy Γ σ₂) → dat02 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.BGD.toFL₂g ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ v) ≡ᶠ ψB02 Γ (resB Γ σ₂ e02 v)
  RDg02 Γ v = rd02 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.BGD.toFL₂g ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ v)
             ∙ᶠ apᶠ (ψ02 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))}) (SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ σ₂ e02 v)

  -- an edge closure of the bridge's source, read as FL₂'s edge datum
  ψB12 : (Γ : Con) → BsTy Γ e12 → D12 (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))
  ψB12 Γ u = ψ12 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ e12 u)

  RDg12 : (Γ : Con) (v : BsTy Γ σ₂) → dat12 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.BGD.toFL₂g ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ v) ≡ᶠ ψB12 Γ (resB Γ σ₂ e12 v)
  RDg12 Γ v = rd12 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))} (TS1.BGD.toFL₂g ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ v)
             ∙ᶠ apᶠ (ψ12 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))}) (SR.trS₂-res (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ σ₂ e12 v)
