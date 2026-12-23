{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- At the edge {0,2}, the values read back over an extended context lie over
-- those below, and their new components are coercions of the closure's
-- labels.
--
-- The reading of an extended context uses function extensionality, so it
-- does not compute to pairs.  But each value is determined, uniquely up to
-- outer equality, by its relation to the closure's own label, and the two
-- components can be compared separately.  All is at arbitrary data.
--
-- The coercions of the self-reading (Readings.Step02) at Γ ▷ A are coercions
-- along ΣC, the equality of the two Σ-types:
--
--   fstΣC, fstΣC≅   the first component of a coercion along ΣC is the
--                 coercion of the first component (≅uniq), on the nose
--                 or against a coercion along any path;
--   sndΣC         its second component is a coercion of the second;
--   ≅→co, coeAp, Co3, tr1, mvR   small outer kit (a dependent function
--                 moves along an outer path by a coercion; three
--                 coercions at once; an SSet₁ relation moved along
--                 outer paths of its arguments);
--   SRl.trV0, trV1, trE   the bridge's transport along a path of
--                 sections (Readings.Step17.SecD.trS₂) moves the labels
--                 of an edge closure's new component by coercions (J);
--   FLR.ψv0, ψv1, ψe   the new components of an edge closure's datum at
--                 Γ ▷ˢ A (Links.Step03.L.ψ01) are coercions of the closure's
--                 own labels (dlab; the edge label on the nose);
--   FLR.ψBv0 …, ψAv0, ψAv1, ψAe   the same through the bridge
--                 (Links.Step03.L.ψB01), and then after HG's vertex and
--                 edge values, with the paths and families written out:
--                 leaving them to unification at a chain is too expensive.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Horns.Step01 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; coeᶠ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx using (e01)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Base using (ₑ2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic using (_≅ᶠ_ ; hᶠ ; Fam≅ ; ΣC ; ≅fst ; ≅snd ; coe≅ ; ≅tr ; ≅sym ; ≅≡)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-∘ ; c-inv ; dlab-c)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Contexts using (DTw)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step01 using (JNok)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Step05 using (module C5D)
open import Cayley.Comparison.Model.Letters.TriangleComposition.Main using (module C6T)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N2 ; N3)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Cube.Readings.Step03 using (module R1)
import Cayley.Comparison.Cube.Readings.Step17 as TS1
open Syntax using (Con ; Ty ; _▷_)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
open import Cayley.Comparison.Cube.CoherenceState.Step10 using (≅uniq)
import Cayley.Comparison.Cube.Links.Step03 as LR0

-- the first component of a coercion along ΣC
fstΣC : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y') (u : Σ X Y)
      → fst (coeᶠ (ΣC P Q) u) ≡ᶠ coeᶠ P (fst u)
fstΣC P Q u = ≅uniq (≅fst P Q (coe≅ (ΣC P Q) u)) (coe≅ P (fst u))

-- the same, heterogeneously, against a coercion along any path
fstΣC≅ : {X X' Z : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y') (u : Σ X Y) (R : X ≡ᶠ Z)
       → fst (coeᶠ (ΣC P Q) u) ≅ᶠ coeᶠ R (fst u)
fstΣC≅ P Q u R = ≅tr (≅sym (≅fst P Q (coe≅ (ΣC P Q) u))) (coe≅ R (fst u))

≅→co : {A B : Set} {x : A} {y : B} → x ≅ᶠ y → CoeOf y x
≅→co (hᶠ p e) = cmk p (symᶠ e)

-- the second component of a coercion along ΣC is a coercion of the
-- second component
sndΣC : {X X' : Set} {Y : X → Set} {Y' : X' → Set} (P : X ≡ᶠ X') (Q : Fam≅ Y Y') (u : Σ X Y)
      → CoeOf (snd u) (snd (coeᶠ (ΣC P Q) u))
sndΣC P Q u = ≅→co (≅sym (≅snd P Q (coe≅ (ΣC P Q) u)))

-- transport of an outer family of relations (SSet₁)
tr1 : {A : Set} (Q : A → SSet₁) {a b : A} → a ≡ᶠ b → Q b → Q a
tr1 Q reflᶠ q = q

-- a relation on (two values and a value over them) moved along outer
-- paths of the values
mvR : {C1 C2 : Set} {C12 : C1 → C2 → Set} (R : (z₁ : C1) (z₂ : C2) → C12 z₁ z₂ → SSet₁)
      {z₁ z₁' : C1} {z₂ z₂' : C2} {z₁₂ : C12 z₁ z₂} {z₁₂' : C12 z₁' z₂'}
    → z₁' ≡ᶠ z₁ → z₂' ≡ᶠ z₂ → z₁₂' ≅ᶠ z₁₂ → R z₁ z₂ z₁₂ → R z₁' z₂' z₁₂'
mvR R reflᶠ reflᶠ h r = tr1 (R _ _) (≅≡ h) r

coeAp : {A : Set} {B : A → Set} (f : (a : A) → B a) {u v : A} → u ≡ᶠ v → CoeOf (f v) (f u)
coeAp f reflᶠ = cmk reflᶠ reflᶠ

-- three coercions at once (an instance pays for its type once)
record Co3 {A0 B0 A1 B1 AE BE : Set} (y0 : A0) (x0 : B0) (y1 : A1) (x1 : B1) (ye : AE) (xe : BE) : SSet₁ where
  constructor co3
  field
    k0 : CoeOf y0 x0
    k1 : CoeOf y1 x1
    ke : CoeOf ye xe
open Co3 public

-- the bridge's transport along a path of sections moves the labels of
-- an edge closure's new component by coercions (J)
module SRl {d : ℕᵉ} (O : DTw N3 (εₜ N3 {d})) (H : DTw N3 (prod N3 (ext N3 (εₜ N3) O) (ext N3 (εₜ N3) O))) where

  MM : DSec N3 (CompM.G O H) (CompM.Hac O H) → Con → _
  MM m Γ = IntM.Interp.⟦_⟧C {N3} {d} O H (CompM.FromSection.comp O H m) (CompM.FromSection.compC O H m) (CompM.FromSection.compN O H m) (JNok O H) Γ

  trV0 : {m m' : DSec N3 (CompM.G O H) (CompM.Hac O H)} (e : m ≡ᵉ m') (Γ : Con) (A : Ty Γ) (σ : Thᵉ N2 (suc d))
         (V : CS ₑ2 (fstᵉ (MM m (Γ ▷ A))) σ)
       → CoeOf (fst (snd (fst (snd (TS1.SecD.trS₂ O H e (Γ ▷ A) σ V))))) (fst (snd (fst (snd V))))
  trV0 reflᵉ Γ A σ V = cmk reflᶠ reflᶠ

  trV1 : {m m' : DSec N3 (CompM.G O H) (CompM.Hac O H)} (e : m ≡ᵉ m') (Γ : Con) (A : Ty Γ) (σ : Thᵉ N2 (suc d))
         (V : CS ₑ2 (fstᵉ (MM m (Γ ▷ A))) σ)
       → CoeOf (fst (snd (snd (fst (snd (TS1.SecD.trS₂ O H e (Γ ▷ A) σ V)))))) (fst (snd (snd (fst (snd V)))))
  trV1 reflᵉ Γ A σ V = cmk reflᶠ reflᶠ

  trE : {m m' : DSec N3 (CompM.G O H) (CompM.Hac O H)} (e : m ≡ᵉ m') (Γ : Con) (A : Ty Γ) (σ : Thᵉ N2 (suc d))
        (V : CS ₑ2 (fstᵉ (MM m (Γ ▷ A))) σ)
      → CoeOf (fst (fst (snd (snd (TS1.SecD.trS₂ O H e (Γ ▷ A) σ V))))) (fst (fst (snd (snd V))))
  trE reflᵉ Γ A σ V = cmk reflᶠ reflᶠ

module FLR {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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
  open LR0.L ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (ψ01 ; ψB01 ; BsTy ; module HG)

  tyOf : {Γ : Cx} {A : TyS Γ} → FLT A → TyS Γ
  tyOf {A = A} _ = A

  module _ {Γ : Cx} (A : TyS Γ) (w : CS ₑ2 (fstᵉ (cM (Γ ▷ˢ A))) e01) where

    ψv0 : CoeOf (snd (E01.lb₁ (π01 (Γ ▷ˢ A)) (fst (ψ01 {Γ ▷ˢ A} w)))) (fst (snd (fst (snd w))))
    ψv0 = dlab-c _ _ _ _ _ _ _ _ _ _

    ψv1 : CoeOf (snd (E01.lb₂ (π01 (Γ ▷ˢ A)) (fst (ψ01 {Γ ▷ˢ A} w)))) (fst (snd (snd (fst (snd w)))))
    ψv1 = dlab-c _ _ _ _ _ _ _ _ _ _

    ψe : CoeOf (snd (snd (ψ01 {Γ ▷ˢ A} w))) (fst (fst (snd (snd w))))
    ψe = cmk reflᶠ reflᶠ
  -- through the bridge (Links.Step03.L.ψB01), one level up
  module _ (Γ : Con) (A : Ty Γ) (u : BsTy (Γ ▷ A) e01) where

    ψBv0 : CoeOf (snd (E01.lb₁ (π01 (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ) ▷ˢ tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (fst (ψB01 (Γ ▷ A) u)))) (fst (snd (fst (snd u))))
    ψBv0 = c-∘ (ψv0 {R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e01 u))
               (SRl.trV0 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e01 u)

    ψBv1 : CoeOf (snd (E01.lb₂ (π01 (R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ) ▷ˢ tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (fst (ψB01 (Γ ▷ A) u)))) (fst (snd (snd (fst (snd u)))))
    ψBv1 = c-∘ (ψv1 {R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e01 u))
               (SRl.trV1 (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e01 u)

    ψBe : CoeOf (snd (snd (ψB01 (Γ ▷ A) u))) (fst (fst (snd (snd u))))
    ψBe = c-∘ (ψe {R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)} (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (TS1.SecD.trS₂ (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Γ ▷ A) e01 u))
              (SRl.trE (Md.O₃ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (Md.H₃w ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) (C5D.realSec ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm) Γ A e01 u)

    -- and after HG's vertex and edge values (FL₂'s Self coercions at
    -- Γ ▷ A, along ΣC): the read values' new components
    ψAv0 : CoeOf (fst (snd (fst (snd u)))) (snd (HG.a0 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB01 (Γ ▷ A) u)))
    ψAv0 = c-∘ (c-inv ψBv0) (sndΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (E01.lb₁ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))

    ψAv1 : CoeOf (fst (snd (snd (fst (snd u))))) (snd (HG.a1 {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB01 (Γ ▷ A) u)))
    ψAv1 = c-∘ (c-inv ψBv1) (sndΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (E01.lb₂ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))

    ψAe : CoeOf (fst (fst (snd (snd u)))) (snd (HG.eA {(R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)))} (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (Γ ▷ A)) (ψB01 (Γ ▷ A) u)))
    ψAe = c-∘ (c-inv ψBe) (sndΣC (E01.c1 (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) (fst (fst (ψB01 (Γ ▷ A) u))) (fst (coeᶠ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₁ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (fst (coeᶠ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₂ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (≅fst (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₁ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (≅fst (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₂ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u)))))) (λ x γᵣ rx → E01.t1 (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)) (fst (fst (ψB01 (Γ ▷ A) u))) x (fst (snd (snd (fst (ψB01 (Γ ▷ A) u))))) (fst (snd (snd (snd (fst (ψB01 (Γ ▷ A) u)))))) γᵣ (snd (coeᶠ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₁ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (snd (coeᶠ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₂ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (≅fst (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₁ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (≅fst (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₂ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) rx (≅snd (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₁ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₁ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₁ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u))))) (≅snd (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A))) (coe≅ (ΣC (E01.c0₂ (c01 (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ))) (E01.t0₂ (t01 (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (E01.lb₂ (π01 ((R1.CxOf ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm (C6T.flC₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm Γ)) ▷ˢ (tyOf (C6T.flT₂ ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm A)))) (fst (ψB01 (Γ ▷ A) u)))))) (snd (ψB01 (Γ ▷ A) u)))
