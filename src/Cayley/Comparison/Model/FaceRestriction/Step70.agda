{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For a J-term at a triangle, its vertex and edge data over the face are
-- related to the restricted ones.
--
-- At level 2 Jt's label is the opaque Model.JTriangles.T2.L1.At.B.Jlab2.
-- L2A instantiates At on both sides: over the restricted data at σ (TΔ) and
-- over the original data at τ ⊙ σ (TΓ), at a closure (s , q* , r*) and a
-- label (γ , y* , p*) given as variables (no comparison map is unfolded
-- here).  The restricted towers' faces of σ ⊙ υ are the original's at
-- τ ⊙ (σ ⊙ υ), with closures moved by trᵉ and labels by hLB along ⊙ᵉ-assoc τ
-- σ υ; At over the original reads the faces (τ ⊙ σ) ⊙ υ.  So every piece is
-- a relation along that path:
--   ha               a's vertex labels: dsk-RτS₂'s vertex components;
--   hA01 hA12 hA02   A's edge relations: FaceRestriction.Step43.trLab, at
--                    DCoX skeleta (rV-c, dcoX-ρD₁);
--   ca01 ca12 ca02   a's edge points: RτS₂-lab, then c-sec along the path;
--   hCv              the vertex motives: HC0P along the path;
--   dmv              the vertex bases: SX0P along the path;
--   hCυ…, hE…        the edge motives: HC1P along the path, under the
--                    restriction data (rV-c, rP-c, rC-c);
--   d01 d12 d02      the edge bases: SX1P along the path.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step70 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk)
open import Cayley.Comparison.Model.Terms using (ext ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; c-co ; c-∘ ; c-inv ; rx)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab ; c-sec)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.JPieces using (rV)
open import Cayley.Comparison.Model.J using (b₀)
open import Cayley.Comparison.Model.JTriangles using (module T2 ; e01 ; e12 ; e02 ; v₀ ; v₁ ; v₂ ; w₀ ; w₁)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN)
open import Cayley.Comparison.Model.Conversions.Step10 using (two ; three)
open import Cayley.Comparison.Model.Conversions.Step11 using (VRel ; ERel)
open import Cayley.Comparison.Model.Conversions.Step16 using (rV-c ; rP-c ; rC-c)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step05 using (dcoX-∘)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step43 using (module RV)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (module RT)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)

module RJ2 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open RS τ
  open RT τ using (RτS₂-lab)
  open RV τ using (trLab)
  open RJ1 τ

  module L2A (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (C : DTw N3 (DppN N3 Γ A a))
             (d₁ : DSec N3 Γ (rx N3 (reflV N3 Γ A a) C))
             (C' : DTw N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)))
             (d₁' : DSec N3 (Rτ₃ Γ) (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
             (hC₀ : HC0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ C')))
             (hC₁ : HC1P (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ C'))
             (hd₀ : SX0P (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 (reflV N3 Γ A a) C)))
                         (fstᵉ (fstᵉ (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C')))
                         (fstᵉ (fstᵉ d₁)) (fstᵉ (fstᵉ d₁')))
             (hd₁ : SX1P (fstᵉ Γ) (fstᵉ (rx N3 (reflV N3 Γ A a) C))
                         (fstᵉ (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) C'))
                         (fstᵉ d₁) (fstᵉ d₁'))
             (σ : Thᵉ N3 (suc d'))
             (c : CS N2 (fstᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) σ)
             (x : LvlR.CL (sndᵉ (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) σ c)
             (q* : DSk N2 (fstᵉ Γ) (fstᵉ A) (τ ⊙ᵉ σ) (fst (fst c)))
             (r* : DSk N2 (ext N2 (fstᵉ Γ) (fstᵉ A)) (P N2 (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) (τ ⊙ᵉ σ) (fst (fst c) , q*))
             (y* : sndᵉ A (τ ⊙ᵉ σ) (fst (fst c)) (fst (fst x)) q*)
             (p* : Plab N2 Γ A a (τ ⊙ᵉ σ) (fst (fst c) , q*) (fst (fst x) , y*) r*) where
    A' = RτD₃ Γ A
    Γ₀ = fstᵉ Γ
    A₀ = fstᵉ A
    a₀ = fstᵉ a
    Γ₁ = fstᵉ Γ₀
    A₁ = fstᵉ A₀
    a₁ = fstᵉ a₀
    C₀ = fstᵉ C
    C₁ = fstᵉ C₀
    C'₀ = fstᵉ C'
    C'₁ = fstᵉ C'₀
    s = fst (fst c)
    s₁ = LvlR.dec (sndᵉ Γ₀) (τ ⊙ᵉ σ) s

    -- At at exactly the arguments FaceRestriction.Step71.JTG gives it (literal, no
    -- abbreviations), so that the two instances agree syntactically.
    module TΔ = T2.L1.At (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) C'
                         (b₀ zero (fstᵉ (fstᵉ (Rτ₃ Γ))) (fstᵉ (fstᵉ (RτD₃ Γ A))) (fstᵉ (fstᵉ (RτS₃ Γ A a))) (fstᵉ (fstᵉ C')) (fstᵉ (fstᵉ d₁')))
                         (b₀ (suc zero) (fstᵉ (Rτ₃ Γ)) (fstᵉ (RτD₃ Γ A)) (fstᵉ (RτS₃ Γ A a)) (fstᵉ C') (fstᵉ d₁')) σ c x
    module TΓ = T2.L1.At Γ A a C (b₀ zero (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (fstᵉ (fstᵉ d₁)))
                         (b₀ (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) (fstᵉ C) (fstᵉ d₁)) (τ ⊙ᵉ σ)
                         ((fst (fst c) , q*) , r*) ((fst (fst x) , y*) , p*)

    ------------------------------------------------------------------
    -- Vertices.

    hdk = dsk-RτS₂ Γ₀ A₀ a₀ σ s

    ha : (v : Thᵉ N1 N3) → CoeOf (TΓ.aff ((τ ⊙ᵉ σ) ⊙ᵉ v) (TΓ.γv v)) (TΔ.aff (σ ⊙ᵉ v) (TΔ.γv v))
    ha = three {Z = λ v → CoeOf (TΓ.aff ((τ ⊙ᵉ σ) ⊙ᵉ v) (TΓ.γv v)) (TΔ.aff (σ ⊙ᵉ v) (TΔ.γv v))}
               (c-inv (sndᵉ (fstᵉ hdk) v₀)) (c-inv (sndᵉ (fstᵉ hdk) v₁)) (c-inv (sndᵉ (fstᵉ hdk) v₂))

    hCv : (v : Thᵉ N1 N3) → VRel (TΔ.Cv v) (TΓ.Cv v)
    hCv v z' p' z p hz hp = hC₀ (σ ⊙ᵉ v) (⊙ᵉ-assoc τ σ v) (LvlR.lab (sndᵉ Γ₁) (τ ⊙ᵉ σ) s₁ v) z' p' z p hz hp

    dmv : (v : Thᵉ N1 N3) → CoeOf (TΔ.Dm (σ ⊙ᵉ v) (TΔ.γv v)) (TΓ.Dm ((τ ⊙ᵉ σ) ⊙ᵉ v) (TΓ.γv v))
    dmv v = c-inv (hd₀ (σ ⊙ᵉ v) (⊙ᵉ-assoc τ σ v) (LvlR.lab (sndᵉ Γ₁) (τ ⊙ᵉ σ) s₁ v))

    -- a's edge labels at a face of σ, along the path of faces.
    haυ : (υ : Thᵉ N2 N3)
        → CoeOf (sndᵉ a₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N1 Γ₁ (τ ⊙ᵉ σ) υ s₁) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s υ))
                (sndᵉ (RτS₂ Γ₀ A₀ a₀) (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₁) σ υ s₁) (LvlR.lab (Ls.RL (sndᵉ Γ₀)) σ s υ))
    haυ υ =
      c-∘ (c-inv (c-sec {S = λ i → CS N1 Γ₁ i} {T = λ i c' → LvlR.CL (sndᵉ Γ₀) i c'}
                        (λ i c' y → sndᵉ A₀ i c' y (dsk N1 Γ₁ A₁ a₁ i c')) (sndᵉ a₀)
                        (⊙ᵉ-assoc τ σ υ) reflᶠ (trF-hLB (sndᵉ Γ₀) (⊙ᵉ-assoc τ σ υ) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s υ))))
          (c-inv (RτS₂-lab Γ₀ A₀ a₀ (σ ⊙ᵉ υ) (res N1 (Rτ₁ Γ₁) σ υ s₁) (LvlR.lab (Ls.RL (sndᵉ Γ₀)) σ s υ)))

    ------------------------------------------------------------------
    -- Edge e01.

    rVΔ01₀ = rV TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₀)
    rVΔ01₁ = rV TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₁)
    rVΓ01₀ = rV TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₀)
    rVΓ01₁ = rV TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₁)
    cV01₀ : {z' : TΔ.Vv v₀} {z : TΓ.Vv v₀} → CoeOf z z' → CoeOf (rVΔ01₀ z') (rVΓ01₀ z)
    cV01₀ {z'} {z} h = c-∘ (rV-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₀) z')
                           (c-∘ (c-inv h) (c-inv (rV-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₀) z)))
    cV01₁ : {z' : TΔ.Vv v₁} {z : TΓ.Vv v₁} → CoeOf z z' → CoeOf (rVΔ01₁ z') (rVΓ01₁ z)
    cV01₁ {z'} {z} h = c-∘ (rV-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₁) z')
                           (c-∘ (c-inv h) (c-inv (rV-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₁) z)))

    hA01 : (x₁' : TΔ.Vv v₀) (x₂' : TΔ.Vv v₁) (x₁ : TΓ.Vv v₀) (x₂ : TΓ.Vv v₁) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
         → TΔ.E01.Rt x₁' x₂' ≡ᶠ TΓ.E01.Rt x₁ x₂
    hA01 x₁' x₂' x₁ x₂ c₁ c₂ =
      symᶠ (trLab Γ₀ A₀ (⊙ᵉ-assoc τ σ e01) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e01) (tt , (rVΓ01₀ x₁ , (rVΓ01₁ x₂ , tt)))
                  (D1.ρD₁ Γ₁ A₁ (σ ⊙ᵉ e01) (res N1 (Rτ₁ Γ₁) σ e01 s₁) v)
                  (dcoX-∘ N1 (dcoX-ρD₁ Γ₁ A₁ (σ ⊙ᵉ e01) (res N1 (Rτ₁ Γ₁) σ e01 s₁) v) (ttᵉ ,ᵉ two (cV01₀ c₁) (cV01₁ c₂))))
      where v = tt , (rVΔ01₀ x₁' , (rVΔ01₁ x₂' , tt))

    ca01 : CoeOf TΓ.E01.at TΔ.E01.at
    ca01 = c-∘ (c-co _ TΓ.E01.aυ) (c-∘ (haυ e01) (c-inv (c-co _ TΔ.E01.aυ)))

    hCυ01 : ERel TΔ.E01.Cυ TΓ.E01.Cυ
    hCυ01 z₀' z₁' zᵣ' r₀' r₁' rᵣ' c₀' c₁' z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ hz₀ hz₁ hzᵣ hr₀ hr₁ hrᵣ hc₀ hc₁ =
      hC₁ (σ ⊙ᵉ e01) (⊙ᵉ-assoc τ σ e01) (res N1 Γ₁ (τ ⊙ᵉ σ) e01 s₁)
          (tt , (z₀ , (z₁ , tt))) (tt , (r₀ , (r₁ , tt))) (tt , (c₀ , (c₁ , tt)))
          (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e01) zᵣ rᵣ
          (tt , (z₀' , (z₁' , tt))) (tt , (r₀' , (r₁' , tt))) (tt , (c₀' , (c₁' , tt))) zᵣ' rᵣ'
          (ttᵉ ,ᵉ two hz₀ hz₁) (ttᵉ ,ᵉ two hr₀ hr₁) (ttᵉ ,ᵉ two hc₀ hc₁) hzᵣ hrᵣ

    hE01 : ERel TΔ.E01.Ct TΓ.E01.Ct
    hE01 y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ =
      hCυ01 _ _ yᵣ' _ _ _ _ _ _ _ yᵣ _ _ _ _ _ (c-inv (cV01₀ hy₁)) (c-inv (cV01₁ hy₂)) hyᵣ
            (c-∘ (rP-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₀) y₁ q₁)
                 (c-∘ hq₁ (c-inv (rP-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₀) y₁' q₁'))))
            (c-∘ (rP-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₁) y₂ q₂)
                 (c-∘ hq₂ (c-inv (rP-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₁) y₂' q₂'))))
            (c-∘ (c-co _ _) (c-∘ hqᵣ (c-inv (c-co _ _))))
            (c-∘ (rC-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₀) y₁ q₁ c₁)
                 (c-∘ hc₁ (c-inv (rC-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₀) y₁' q₁' c₁'))))
            (c-∘ (rC-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E01.RDat w₁) y₂ q₂ c₂)
                 (c-∘ hc₂ (c-inv (rC-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E01.RDat w₁) y₂' q₂' c₂'))))

    d01 : CoeOf TΔ.d01 TΓ.d01
    d01 = c-∘ TΔ.h01
              (c-∘ (c-co _ _)
                   (c-∘ (c-inv (hd₁ (σ ⊙ᵉ e01) (⊙ᵉ-assoc τ σ e01) (res N1 Γ₁ (τ ⊙ᵉ σ) e01 s₁) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e01)))
                        (c-∘ (c-inv (c-co _ _)) (c-inv TΓ.h01))))

    ------------------------------------------------------------------
    -- Edge e12.

    rVΔ12₀ = rV TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₀)
    rVΔ12₁ = rV TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₁)
    rVΓ12₀ = rV TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₀)
    rVΓ12₁ = rV TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₁)
    cV12₀ : {z' : TΔ.Vv v₁} {z : TΓ.Vv v₁} → CoeOf z z' → CoeOf (rVΔ12₀ z') (rVΓ12₀ z)
    cV12₀ {z'} {z} h = c-∘ (rV-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₀) z')
                           (c-∘ (c-inv h) (c-inv (rV-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₀) z)))
    cV12₁ : {z' : TΔ.Vv v₂} {z : TΓ.Vv v₂} → CoeOf z z' → CoeOf (rVΔ12₁ z') (rVΓ12₁ z)
    cV12₁ {z'} {z} h = c-∘ (rV-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₁) z')
                           (c-∘ (c-inv h) (c-inv (rV-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₁) z)))

    hA12 : (x₁' : TΔ.Vv v₁) (x₂' : TΔ.Vv v₂) (x₁ : TΓ.Vv v₁) (x₂ : TΓ.Vv v₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
         → TΔ.E12.Rt x₁' x₂' ≡ᶠ TΓ.E12.Rt x₁ x₂
    hA12 x₁' x₂' x₁ x₂ c₁ c₂ =
      symᶠ (trLab Γ₀ A₀ (⊙ᵉ-assoc τ σ e12) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e12) (tt , (rVΓ12₀ x₁ , (rVΓ12₁ x₂ , tt)))
                  (D1.ρD₁ Γ₁ A₁ (σ ⊙ᵉ e12) (res N1 (Rτ₁ Γ₁) σ e12 s₁) v)
                  (dcoX-∘ N1 (dcoX-ρD₁ Γ₁ A₁ (σ ⊙ᵉ e12) (res N1 (Rτ₁ Γ₁) σ e12 s₁) v) (ttᵉ ,ᵉ two (cV12₀ c₁) (cV12₁ c₂))))
      where v = tt , (rVΔ12₀ x₁' , (rVΔ12₁ x₂' , tt))

    ca12 : CoeOf TΓ.E12.at TΔ.E12.at
    ca12 = c-∘ (c-co _ TΓ.E12.aυ) (c-∘ (haυ e12) (c-inv (c-co _ TΔ.E12.aυ)))

    hCυ12 : ERel TΔ.E12.Cυ TΓ.E12.Cυ
    hCυ12 z₀' z₁' zᵣ' r₀' r₁' rᵣ' c₀' c₁' z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ hz₀ hz₁ hzᵣ hr₀ hr₁ hrᵣ hc₀ hc₁ =
      hC₁ (σ ⊙ᵉ e12) (⊙ᵉ-assoc τ σ e12) (res N1 Γ₁ (τ ⊙ᵉ σ) e12 s₁)
          (tt , (z₀ , (z₁ , tt))) (tt , (r₀ , (r₁ , tt))) (tt , (c₀ , (c₁ , tt)))
          (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e12) zᵣ rᵣ
          (tt , (z₀' , (z₁' , tt))) (tt , (r₀' , (r₁' , tt))) (tt , (c₀' , (c₁' , tt))) zᵣ' rᵣ'
          (ttᵉ ,ᵉ two hz₀ hz₁) (ttᵉ ,ᵉ two hr₀ hr₁) (ttᵉ ,ᵉ two hc₀ hc₁) hzᵣ hrᵣ

    hE12 : ERel TΔ.E12.Ct TΓ.E12.Ct
    hE12 y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ =
      hCυ12 _ _ yᵣ' _ _ _ _ _ _ _ yᵣ _ _ _ _ _ (c-inv (cV12₀ hy₁)) (c-inv (cV12₁ hy₂)) hyᵣ
            (c-∘ (rP-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₀) y₁ q₁)
                 (c-∘ hq₁ (c-inv (rP-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₀) y₁' q₁'))))
            (c-∘ (rP-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₁) y₂ q₂)
                 (c-∘ hq₂ (c-inv (rP-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₁) y₂' q₂'))))
            (c-∘ (c-co _ _) (c-∘ hqᵣ (c-inv (c-co _ _))))
            (c-∘ (rC-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₀) y₁ q₁ c₁)
                 (c-∘ hc₁ (c-inv (rC-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₀) y₁' q₁' c₁'))))
            (c-∘ (rC-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E12.RDat w₁) y₂ q₂ c₂)
                 (c-∘ hc₂ (c-inv (rC-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E12.RDat w₁) y₂' q₂' c₂'))))

    d12 : CoeOf TΔ.d12 TΓ.d12
    d12 = c-∘ TΔ.h12
              (c-∘ (c-co _ _)
                   (c-∘ (c-inv (hd₁ (σ ⊙ᵉ e12) (⊙ᵉ-assoc τ σ e12) (res N1 Γ₁ (τ ⊙ᵉ σ) e12 s₁) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e12)))
                        (c-∘ (c-inv (c-co _ _)) (c-inv TΓ.h12))))

    ------------------------------------------------------------------
    -- Edge e02.

    rVΔ02₀ = rV TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₀)
    rVΔ02₁ = rV TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₁)
    rVΓ02₀ = rV TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₀)
    rVΓ02₁ = rV TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₁)
    cV02₀ : {z' : TΔ.Vv v₀} {z : TΓ.Vv v₀} → CoeOf z z' → CoeOf (rVΔ02₀ z') (rVΓ02₀ z)
    cV02₀ {z'} {z} h = c-∘ (rV-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₀) z')
                           (c-∘ (c-inv h) (c-inv (rV-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₀) z)))
    cV02₁ : {z' : TΔ.Vv v₂} {z : TΓ.Vv v₂} → CoeOf z z' → CoeOf (rVΔ02₁ z') (rVΓ02₁ z)
    cV02₁ {z'} {z} h = c-∘ (rV-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₁) z')
                           (c-∘ (c-inv h) (c-inv (rV-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₁) z)))

    hA02 : (x₁' : TΔ.Vv v₀) (x₂' : TΔ.Vv v₂) (x₁ : TΓ.Vv v₀) (x₂ : TΓ.Vv v₂) → CoeOf x₁ x₁' → CoeOf x₂ x₂'
         → TΔ.E02.Rt x₁' x₂' ≡ᶠ TΓ.E02.Rt x₁ x₂
    hA02 x₁' x₂' x₁ x₂ c₁ c₂ =
      symᶠ (trLab Γ₀ A₀ (⊙ᵉ-assoc τ σ e02) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e02) (tt , (rVΓ02₀ x₁ , (rVΓ02₁ x₂ , tt)))
                  (D1.ρD₁ Γ₁ A₁ (σ ⊙ᵉ e02) (res N1 (Rτ₁ Γ₁) σ e02 s₁) v)
                  (dcoX-∘ N1 (dcoX-ρD₁ Γ₁ A₁ (σ ⊙ᵉ e02) (res N1 (Rτ₁ Γ₁) σ e02 s₁) v) (ttᵉ ,ᵉ two (cV02₀ c₁) (cV02₁ c₂))))
      where v = tt , (rVΔ02₀ x₁' , (rVΔ02₁ x₂' , tt))

    ca02 : CoeOf TΓ.E02.at TΔ.E02.at
    ca02 = c-∘ (c-co _ TΓ.E02.aυ) (c-∘ (haυ e02) (c-inv (c-co _ TΔ.E02.aυ)))

    hCυ02 : ERel TΔ.E02.Cυ TΓ.E02.Cυ
    hCυ02 z₀' z₁' zᵣ' r₀' r₁' rᵣ' c₀' c₁' z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ hz₀ hz₁ hzᵣ hr₀ hr₁ hrᵣ hc₀ hc₁ =
      hC₁ (σ ⊙ᵉ e02) (⊙ᵉ-assoc τ σ e02) (res N1 Γ₁ (τ ⊙ᵉ σ) e02 s₁)
          (tt , (z₀ , (z₁ , tt))) (tt , (r₀ , (r₁ , tt))) (tt , (c₀ , (c₁ , tt)))
          (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e02) zᵣ rᵣ
          (tt , (z₀' , (z₁' , tt))) (tt , (r₀' , (r₁' , tt))) (tt , (c₀' , (c₁' , tt))) zᵣ' rᵣ'
          (ttᵉ ,ᵉ two hz₀ hz₁) (ttᵉ ,ᵉ two hr₀ hr₁) (ttᵉ ,ᵉ two hc₀ hc₁) hzᵣ hrᵣ

    hE02 : ERel TΔ.E02.Ct TΓ.E02.Ct
    hE02 y₁' y₂' yᵣ' q₁' q₂' qᵣ' c₁' c₂' y₁ y₂ yᵣ q₁ q₂ qᵣ c₁ c₂ hy₁ hy₂ hyᵣ hq₁ hq₂ hqᵣ hc₁ hc₂ =
      hCυ02 _ _ yᵣ' _ _ _ _ _ _ _ yᵣ _ _ _ _ _ (c-inv (cV02₀ hy₁)) (c-inv (cV02₁ hy₂)) hyᵣ
            (c-∘ (rP-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₀) y₁ q₁)
                 (c-∘ hq₁ (c-inv (rP-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₀) y₁' q₁'))))
            (c-∘ (rP-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₁) y₂ q₂)
                 (c-∘ hq₂ (c-inv (rP-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₁) y₂' q₂'))))
            (c-∘ (c-co _ _) (c-∘ hqᵣ (c-inv (c-co _ _))))
            (c-∘ (rC-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₀) y₁ q₁ c₁)
                 (c-∘ hc₁ (c-inv (rC-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₀) y₁' q₁' c₁'))))
            (c-∘ (rC-c TΓ.CLf (sndᵉ A₁) TΓ.aff (sndᵉ C₁) TΓ.Dm (TΓ.E02.RDat w₁) y₂ q₂ c₂)
                 (c-∘ hc₂ (c-inv (rC-c TΔ.CLf (sndᵉ (fstᵉ (fstᵉ A'))) TΔ.aff (sndᵉ C'₁) TΔ.Dm (TΔ.E02.RDat w₁) y₂' q₂' c₂'))))

    d02 : CoeOf TΔ.d02 TΓ.d02
    d02 = c-∘ TΔ.h02
              (c-∘ (c-co _ _)
                   (c-∘ (c-inv (hd₁ (σ ⊙ᵉ e02) (⊙ᵉ-assoc τ σ e02) (res N1 Γ₁ (τ ⊙ᵉ σ) e02 s₁) (LvlR.lab (sndᵉ Γ₀) (τ ⊙ᵉ σ) s e02)))
                        (c-∘ (c-inv (c-co _ _)) (c-inv TΓ.h02))))
