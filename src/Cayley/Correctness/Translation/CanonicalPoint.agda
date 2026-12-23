{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At its canonical point, where all lifts are reflexivities, the J-extension
-- of a cell is the cell itself, for words of every length.
--
-- This is the β-law that the evaluation lemma needs
-- (Evaluation.JBetaRestricted).  It is proved here as a conversion of the
-- outer language.
--
--   * LayO, LayL: one object layer and one letter layer of a point of the
--     telescope Y (PBW m b) (Translation.PulledBackTelescope), from a point
--     of the translated layer lying over the datum's image (ρpt: its image
--     is that point).
--   * Lift b χ₀ m ε c: a point of Y (PBW m b) from a point ε of the
--     translated word 𝒞C (Γ ▷W m) whose base is ρ b ∘ χ₀ (c); ρL: its image
--     under ρ (PBW m b) is ε.  By recursion on m (thin block), the layers
--     read off ε by projections.  ωL: its originals
--     (Translation.TelescopeToChain.ω) are any source word W agreeing with
--     ε's projection, componentwise (ExL, ExO).
--   * monoC: maps into the chain of singletons (Translation.JExtension) are
--     determined by their projection to the chain's base and their image
--     under the chain map (Translation.SingletonChain), by recursion on m
--     (MonoBase, MonoStep).
--   * BaseK.baseκ: the base of the canonical substitution κ is θ.
--   * AtLevel L, at a level of the tower (Translation.Tower.Next L):
--       - ψ := Lift b χ₀ m (κ ∘ ν₀) cψ : Sub Ψ₀ (Y (PBW m b)), the
--         canonical telescope point over the chain's base Ψ₀ (JCell.Ψ₀):
--         objects and letters as in the word, the first world the base's
--         world, the other worlds the composites, the lifts refl;
--       - F1 : ρ (PBW m b) ∘ ψ ≈s κ ∘ ν₀           (ρL, by construction);
--       - F3 : J.ζ ∘ ψ ≈s sec m Ψ₀ τ₀ w₀           (monoC: L1, ωL, wκ, c3;
--                                                    L2, F1, CCν);
--       - F2 : appPB m b B f [ ψ ]t ≅ u [ ν₀ ]t      (JCell.appζ, F3, B2);
--       - unlamPB, unlamPBβ: application along the telescope, the inverse
--         of lamPB;
--       - JCβ d' : unlamPB m b (coe (TPB m b B f) (J.ĉ d')) [ ψ ]t ≅ d'
--         for every base case d' (F3 and JEβ), and
--         Jβsyn : unlamPB m b (coe (TPB m b B f) ĉ) [ ψ ]t
--                 ≅ appL (suc m) Pk tk [ ι' ]t,
--         the next cell applied to its word.
------------------------------------------------------------------------

module Cayley.Correctness.Translation.CanonicalPoint where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.ConversionLemmas
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open SC using (wkW ; ≈soV ; lwk ; lvz)
open import Cayley.Correctness.Translation.PulledBackTelescope
open import Cayley.Correctness.Translation.TelescopeToChain using (ω ; fω ; ωo ; ωl ; wkω ; lvω ; module Orig ; module OrigStep)
open import Cayley.Correctness.Translation.JExtensionBase using (wkoL ; wkWL ; module SecL)
open import Cayley.Correctness.Translation.ApplicationNaturality using (liftWF)
open import Cayley.Correctness.Translation.TelescopeToChain using (module Zeta)
open import Cayley.Correctness.Translation.CellExtension
open import Cayley.Correctness.Translation.Tower
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Translation.JExtension
open import Cayley.Correctness.Translation.SingletonChain

------------------------------------------------------------------------
-- One object layer of a pulled-back telescope: a point of Y (PBo b'),
-- from a point χ of Y b' and a point e of the translated layer lying
-- over ρ b' ∘ χ.

module LayO {Γ' Z : Con} (b' : PB Γ') (χ : Sub Z (Y b')) (e : Sub Z (𝒞C (Γ' ▷o)))
            (eχ : ρ b' ∘ χ ≈s (wko ∘ wk) ∘ e) where

  o : Obj Z
  o = oz [ wk ∘ e ]o

  eWo : hom (oso (𝒞y Γ')) oz [ wk ∘ e ]T ≈ hom (oso (y' b')) oz [ χ ,o o ]T
  eWo = tr≈ hom[] (tr≈ (homˢ (symˢ (oConv eχ (𝒞y Γ'))) reflˢ) (sym≈ hom[]))

  w : Tm Z (hom (oso (y' b')) oz [ χ ,o o ]T)
  w = coe (tr≈ [∘] eWo) (vz [ e ]t)

  pt : Sub Z (Y (PBo b'))
  pt = (χ ,o o) , w

  ρpt : ρ (PBo b') ∘ pt ≈s e
  ρpt = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ,o∘
             ∙s ≈soV (wko∘,o ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wko∘,o ∙s eχ ∙s ∘∘) reflˢ)
            (≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅vh ≅∙ ≅coe)

------------------------------------------------------------------------
-- One letter layer.

module LayL {Γ' Z : Con} (b' : PB Γ') (A : Ty Γ') (χ : Sub Z (Y b')) (e : Sub Z (𝒞C (Γ' ▷ A)))
            (eχ : ρ b' ∘ χ ≈s (wk ∘ wk) ∘ e) where

  eA : A [ 𝒞p Γ' ]T [ wk ]T [ wk ∘ e ]T ≈ A [ σ b' ]T [ p' b' ]T [ χ ]T
  eA = tr≈ [∘] (tr≈ ([≈s] (sym≈s ∘∘ ∙s sym≈s eχ)) (tr≈ (sym≈ [∘]) ([]≈ (sym≈ (Nb b' A)))))

  a : Tm Z (A [ σ b' ]T [ p' b' ]T [ χ ]T)
  a = coe eA (vz [ wk ∘ e ]t)

  e1 : (ρ b' ↑ ∘ cc (Nb b' A)) ∘ (χ , a) ≈s wk ∘ e
  e1 = ≈sV (lwk ∙s ∘C refl≈s wk∘, ∙s eχ ∙s ∘∘) (lvz ≅∙ ≅vz ≅∙ ≅coe)

  eL : 𝒞T A [ wk ]T [ e ]T ≈ 𝒞T A [ ρ b' ↑ ∘ cc (Nb b' A) ]T [ χ , a ]T
  eL = tr≈ [∘] (tr≈ ([≈s] (sym≈s e1)) (sym≈ [∘]))

  â : Tm Z (𝒞T A [ ρ b' ↑ ∘ cc (Nb b' A) ]T [ χ , a ]T)
  â = coe eL (vz [ e ]t)

  pt : Sub Z (Y (PBl A b'))
  pt = (χ , a) , â

  ρpt : ρ (PBl A b') ∘ pt ≈s e
  ρpt = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘, ∙s e1)
            (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz ≅∙ ≅coe)

------------------------------------------------------------------------
-- A point of a translated word, as a point of the pulled-back telescope.

module _ {Γ Z : Con} where

  -- The prefix of a translated word one letter shorter, and its base.
  prefS : (m : ℕᵉ) → Sub Z (𝒞C (Γ ▷W suc m)) → Sub Z (𝒞C (Γ ▷W m))
  prefS m tw = (wko ∘ wk) ∘ ((wk ∘ wk) ∘ tw)

  baseE : (m : ℕᵉ) → Sub Z (𝒞C (Γ ▷W m)) → Sub Z (𝒞C Γ)
  baseE zero tw    = (wko ∘ wk) ∘ ((wko ∘ wk) ∘ ((wko ∘ wk) ∘ ((wk ∘ wk) ∘ ((wk ∘ wk) ∘ tw))))
  baseE (suc m) tw = baseE m (prefS m tw)

module LiftB {Γ Z : Con} (b : PB Γ) (χ₀ : Sub Z (Y b)) (tw : Sub Z (𝒞C (Γ ▷W zero)))
             (c : ρ b ∘ χ₀ ≈s baseE zero tw) where

  e₄ : Sub Z (𝒞C (Γ ▷o ▷o ▷o ▷ hom (oso oz) oz))
  e₄ = (wk ∘ wk) ∘ tw
  e₃ : Sub Z (𝒞C (Γ ▷o ▷o ▷o))
  e₃ = (wk ∘ wk) ∘ e₄
  e₂ : Sub Z (𝒞C (Γ ▷o ▷o))
  e₂ = (wko ∘ wk) ∘ e₃
  e₁ : Sub Z (𝒞C (Γ ▷o))
  e₁ = (wko ∘ wk) ∘ e₂

  pt₁ : Sub Z (Y (PBo b))
  pt₁ = LayO.pt b χ₀ e₁ c
  pt₂ : Sub Z (Y (PBo (PBo b)))
  pt₂ = LayO.pt (PBo b) pt₁ e₂ (LayO.ρpt b χ₀ e₁ c)
  pt₃ : Sub Z (Y (PBo (PBo (PBo b))))
  pt₃ = LayO.pt (PBo (PBo b)) pt₂ e₃ (LayO.ρpt (PBo b) pt₁ e₂ (LayO.ρpt b χ₀ e₁ c))
  ρ₃ : ρ (PBo (PBo (PBo b))) ∘ pt₃ ≈s e₃
  ρ₃ = LayO.ρpt (PBo (PBo b)) pt₂ e₃ (LayO.ρpt (PBo b) pt₁ e₂ (LayO.ρpt b χ₀ e₁ c))
  pt₄ : Sub Z (Y (PBl (hom (oso oz) oz) (PBo (PBo (PBo b)))))
  pt₄ = LayL.pt (PBo (PBo (PBo b))) (hom (oso oz) oz) pt₃ e₄ ρ₃
  ρ₄ : ρ (PBl (hom (oso oz) oz) (PBo (PBo (PBo b)))) ∘ pt₄ ≈s e₄
  ρ₄ = LayL.ρpt (PBo (PBo (PBo b))) (hom (oso oz) oz) pt₃ e₄ ρ₃

  pt : Sub Z (Y (PBW zero b))
  pt = LayL.pt (PBl (hom (oso oz) oz) (PBo (PBo (PBo b)))) (hom (os (oso (oso oz))) (os (oso oz))) pt₄ tw ρ₄
  ρpt : ρ (PBW zero b) ∘ pt ≈s tw
  ρpt = LayL.ρpt (PBl (hom (oso oz) oz) (PBo (PBo (PBo b)))) (hom (os (oso (oso oz))) (os (oso oz))) pt₄ tw ρ₄

module LiftS {Γ Z : Con} (b : PB Γ) (m : ℕᵉ) (χm : Sub Z (Y (PBW m b))) (tw : Sub Z (𝒞C (Γ ▷W suc m)))
             (eχ : ρ (PBW m b) ∘ χm ≈s prefS m tw) where

  ptO : Sub Z (Y (PBo (PBW m b)))
  ptO = LayO.pt (PBW m b) χm ((wk ∘ wk) ∘ tw) eχ
  ρO : ρ (PBo (PBW m b)) ∘ ptO ≈s (wk ∘ wk) ∘ tw
  ρO = LayO.ρpt (PBW m b) χm ((wk ∘ wk) ∘ tw) eχ

  pt : Sub Z (Y (PBW (suc m) b))
  pt = LayL.pt (PBo (PBW m b)) (hom oz (oso (fstW m))) ptO tw ρO
  ρpt : ρ (PBW (suc m) b) ∘ pt ≈s tw
  ρpt = LayL.ρpt (PBo (PBW m b)) (hom oz (oso (fstW m))) ptO tw ρO

-- The thin block.
module _ {Γ Z : Con} (b : PB Γ) (χ₀ : Sub Z (Y b)) where

  Lift : (m : ℕᵉ) (tw : Sub Z (𝒞C (Γ ▷W m))) → ρ b ∘ χ₀ ≈s baseE m tw → Sub Z (Y (PBW m b))
  ρL : (m : ℕᵉ) (tw : Sub Z (𝒞C (Γ ▷W m))) (c : ρ b ∘ χ₀ ≈s baseE m tw) → ρ (PBW m b) ∘ Lift m tw c ≈s tw

  Lift zero tw c    = LiftB.pt b χ₀ tw c
  Lift (suc m) tw c = LiftS.pt b m (Lift m (prefS m tw) c) tw (ρL m (prefS m tw) c)

  ρL zero tw c    = LiftB.ρpt b χ₀ tw c
  ρL (suc m) tw c = LiftS.ρpt b m (Lift m (prefS m tw) c) tw (ρL m (prefS m tw) c)

------------------------------------------------------------------------
-- The originals of a lifted point: componentwise, from the agreement of
-- the translated word's projection with a lifted source word.

-- The translated projection, one layer down.
pPl : {Γ' Z : Con} {A : Ty Γ'} (e : Sub Z (𝒞C (Γ' ▷ A))) → wk ∘ (𝒞p (Γ' ▷ A) ∘ e) ≈s 𝒞p Γ' ∘ ((wk ∘ wk) ∘ e)
pPl e = sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘) refl≈s ∙s ∘∘

pPo : {Γ' Z : Con} (e : Sub Z (𝒞C (Γ' ▷o))) → wko ∘ (𝒞p (Γ' ▷o) ∘ e) ≈s 𝒞p Γ' ∘ ((wko ∘ wk) ∘ e)
pPo e = sym≈s ∘∘ ∙s ∘C (sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘) refl≈s ∙s ∘∘

vzPl : {Γ' Z : Con} {A : Ty Γ'} {e : Sub Z (𝒞C (Γ' ▷ A))} → vz [ 𝒞p (Γ' ▷ A) ∘ e ]t ≅ vz [ wk ∘ e ]t
vzPl = ≅[≈s] ∘∘ ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑

-- The components of an agreement at a letter layer and at an object layer.
module ExL {Γ' Y₁ Z : Con} {A : Ty Γ'} (L : Sub Y₁ Γ') {A₁ : Ty Y₁} (d : A₁ ≈ A [ L ]T)
           (e : Sub Z (𝒞C (Γ' ▷ A))) (V : Sub Z (Y₁ ▷ A₁)) (cp : 𝒞p (Γ' ▷ A) ∘ e ≈s (L ↑ ∘ cc d) ∘ V) where

  pre : 𝒞p Γ' ∘ ((wk ∘ wk) ∘ e) ≈s L ∘ (wk ∘ V)
  pre = sym≈s (pPl e) ∙s ∘C refl≈s cp ∙s lwk

  lett : vz [ wk ∘ e ]t ≅ vz [ V ]t
  lett = ≅sym vzPl ≅∙ ≅[≈s] cp ≅∙ lvz

module ExO {Γ' Y₁ Z : Con} (L : Sub Y₁ Γ') (e : Sub Z (𝒞C (Γ' ▷o))) (V : Sub Z (Y₁ ▷o))
           (cp : 𝒞p (Γ' ▷o) ∘ e ≈s (L ↑o) ∘ V) where

  pre : 𝒞p Γ' ∘ ((wko ∘ wk) ∘ e) ≈s L ∘ (wko ∘ V)
  pre = sym≈s (pPo e) ∙s ∘C refl≈s cp ∙s wkoL

  obj : oz [ wk ∘ e ]o ≡ˢ oz [ V ]o
  obj = oConv cp oz

-- The originals of one object layer and one letter layer.
module ωLO {Γ' Z Y₀ : Con} (b' : PB Γ') (χ : Sub Z (Y b')) (e : Sub Z (𝒞C (Γ' ▷o)))
           (eχ : ρ b' ∘ χ ≈s (wko ∘ wk) ∘ e) (ω' : Sub (Y b') Y₀) (W' : Sub Z (Y₀ ▷o))
           (cw : ω' ∘ χ ≈s wko ∘ W') (co : oz [ wk ∘ e ]o ≡ˢ oz [ W' ]o) where

  res : ωo b' ω' ∘ LayO.pt b' χ e eχ ≈s W'
  res = ∘∘ ∙s ∘C refl≈s wk∘, ∙s ↑o∘,o ∙s ,oC cw ∙s ,oˢ co ∙s sym≈s (sym≈s id∘ ∙s ∘C ηo refl≈s ∙s ,o∘)

module ωLL {Γ' Z Y₀ : Con} (b' : PB Γ') (A : Ty Γ') (χ : Sub Z (Y b')) (e : Sub Z (𝒞C (Γ' ▷ A)))
           (eχ : ρ b' ∘ χ ≈s (wk ∘ wk) ∘ e) (ω' : Sub (Y b') Y₀) {A₀ : Ty Y₀}
           (eA : A [ σ b' ]T [ p' b' ]T ≈ A₀ [ ω' ]T) (W' : Sub Z (Y₀ ▷ A₀))
           (cw : ω' ∘ χ ≈s wk ∘ W') (cl : vz [ wk ∘ e ]t ≅ vz [ W' ]t) where

  res : ωl A b' ω' eA ∘ LayL.pt b' A χ e eχ ≈s W'
  res = ≈sV (wkω b' ω' eA (LayL.pt b' A χ e eχ) ∙s ∘C refl≈s (∘C refl≈s wk∘, ∙s wk∘,) ∙s cw)
            (lvω b' ω' eA (LayL.pt b' A χ e eχ) ≅∙ ≅[≈s] wk∘, ≅∙ ≅vz ≅∙ ≅coe ≅∙ cl)

module ωLB {Γ Z : Con} (b : PB Γ) (χ₀ : Sub Z (Y b)) (tw : Sub Z (𝒞C (Γ ▷W zero)))
           (c : ρ b ∘ χ₀ ≈s baseE zero tw) (Q : Sub (Y b) Γ) (W : Sub Z (Y b ▷W zero))
           (cw : wkW zero ∘ W ≈s χ₀) (cp : 𝒞p (Γ ▷W zero) ∘ tw ≈s liftW zero Q ∘ W) where

  open LiftB b χ₀ tw c

  W₃ : Sub Z (Y b ▷o ▷o ▷o)
  W₃ = wk ∘ (wk ∘ W)

  module X5 = ExL ((Q ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) tw W cp
  module X4 = ExL (Q ↑o ↑o ↑o) (sym≈ hom[]) e₄ (wk ∘ W) X5.pre
  module X3 = ExO (Q ↑o ↑o) e₃ W₃ X4.pre
  module X2 = ExO (Q ↑o) e₂ (wko ∘ W₃) X3.pre
  module X1 = ExO Q e₁ (wko ∘ (wko ∘ W₃)) X2.pre

  cw1 : id ∘ χ₀ ≈s wko ∘ (wko ∘ (wko ∘ W₃))
  cw1 = id∘ ∙s sym≈s cw ∙s ∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s ∘∘))

  r1 = ωLO.res b χ₀ e₁ c id (wko ∘ (wko ∘ W₃)) cw1 X1.obj
  r2 = ωLO.res (PBo b) pt₁ e₂ (LayO.ρpt b χ₀ e₁ c) (ωo b id) (wko ∘ W₃) r1 X2.obj
  r3 = ωLO.res (PBo (PBo b)) pt₂ e₃ (LayO.ρpt (PBo b) pt₁ e₂ (LayO.ρpt b χ₀ e₁ c)) (ωo (PBo b) (ωo b id)) W₃ r2 X3.obj
  r4 = ωLL.res (Orig.b₃ b) (hom (oso oz) oz) pt₃ e₄ ρ₃ (Orig.ω₃ b) (Orig.eg b) (wk ∘ W) r3 X4.lett

  res : ω zero b ∘ pt ≈s W
  res = ωLL.res (PBl (hom (oso oz) oz) (Orig.b₃ b)) (hom (os (oso (oso oz))) (os (oso oz))) pt₄ tw ρ₄
                (Orig.ω₄ b) (Orig.ef b) W r4 X5.lett

module ωLS {Γ Z : Con} (b : PB Γ) (m : ℕᵉ) (χm : Sub Z (Y (PBW m b))) (tw : Sub Z (𝒞C (Γ ▷W suc m)))
           (eχ : ρ (PBW m b) ∘ χm ≈s prefS m tw) (Q : Sub (Y b) Γ) (W : Sub Z (Y b ▷W suc m))
           (cp : 𝒞p (Γ ▷W suc m) ∘ tw ≈s liftW (suc m) Q ∘ W) where

  module X = ExL (liftW m Q ↑o) (eW m Q) tw W cp
  module Y' = ExO (liftW m Q) ((wk ∘ wk) ∘ tw) (wk ∘ W) X.pre

  -- The shorter word's agreement, for the induction.
  cpm : 𝒞p (Γ ▷W m) ∘ prefS m tw ≈s liftW m Q ∘ (wko ∘ (wk ∘ W))
  cpm = Y'.pre

  module _ (IH : ω m b ∘ χm ≈s wko ∘ (wk ∘ W)) where

    res : ω (suc m) b ∘ LiftS.pt b m χm tw eχ ≈s W
    res = ωLL.res (PBo (PBW m b)) (hom oz (oso (fstW m))) (LiftS.ptO b m χm tw eχ) tw (LiftS.ρO b m χm tw eχ)
                  (ωo (PBW m b) (ω m b)) (OrigStep.eh b m (ω m b) (fω m b)) W
                  (ωLO.res (PBW m b) χm ((wk ∘ wk) ∘ tw) eχ (ω m b) (wk ∘ W) IH Y'.obj)
                  X.lett

module _ {Γ Z : Con} (b : PB Γ) (χ₀ : Sub Z (Y b)) where

  ωL : (m : ℕᵉ) (tw : Sub Z (𝒞C (Γ ▷W m))) (c : ρ b ∘ χ₀ ≈s baseE m tw) (Q : Sub (Y b) Γ) (W : Sub Z (Y b ▷W m))
     → wkW m ∘ W ≈s χ₀ → 𝒞p (Γ ▷W m) ∘ tw ≈s liftW m Q ∘ W → ω m b ∘ Lift b χ₀ m tw c ≈s W
  ωL zero tw c Q W cw cp    = ωLB.res b χ₀ tw c Q W cw cp
  ωL (suc m) tw c Q W cw cp =
    ωLS.res b m (Lift b χ₀ m (prefS m tw) c) tw (ρL b χ₀ m (prefS m tw) c) Q W cp
      (ωL m (prefS m tw) c Q (wko ∘ (wk ∘ W)) (∘C refl≈s (sym≈s ∘∘) ∙s sym≈s ∘∘ ∙s cw)
          (ωLS.cpm b m (Lift b χ₀ m (prefS m tw) c) tw (ρL b χ₀ m (prefS m tw) c) Q W cp))

------------------------------------------------------------------------
-- Maps into the chain of singletons are determined by their projection
-- to the chain's base and their image under the chain map.

-- Splitting an agreement of pairs after a map.
splW : {Z Θ X : Con} {A : Ty X} {S : Sub Θ X} {u : Tm Θ (A [ S ]T)} {C₁ C₂ : Sub Z Θ}
     → (S , u) ∘ C₁ ≈s (S , u) ∘ C₂ → S ∘ C₁ ≈s S ∘ C₂
splW E = sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s) ∙s ∘C refl≈s E ∙s sym≈s ∘∘ ∙s ∘C wk∘, refl≈s

splV : {Z Θ X : Con} {A : Ty X} {S : Sub Θ X} {u : Tm Θ (A [ S ]T)} {C₁ C₂ : Sub Z Θ}
     → (S , u) ∘ C₁ ≈s (S , u) ∘ C₂ → u [ C₁ ]t ≅ u [ C₂ ]t
splV E = ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz) ≅∙ ≅[≈s] E ≅∙ ≅sym ≅[∘] ≅∙ ≅[] ≅vz

splWo : {Z Θ X : Con} {S : Sub Θ X} {o : Obj Θ} {C₁ C₂ : Sub Z Θ}
      → (S ,o o) ∘ C₁ ≈s (S ,o o) ∘ C₂ → S ∘ C₁ ≈s S ∘ C₂
splWo E = sym≈s (sym≈s ∘∘ ∙s ∘C wko∘,o refl≈s) ∙s ∘C refl≈s E ∙s sym≈s ∘∘ ∙s ∘C wko∘,o refl≈s

module MonoBase {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W zero))
                (w : Tm Ψ (JExt.World (𝒞y Γ [ π₀ ]o) zero τ)) {Z : Con} (C₁ C₂ : Sub Z (JExt.ext (𝒞y Γ [ π₀ ]o) zero Ψ τ w))
                (W : JExt.wkE (𝒞y Γ [ π₀ ]o) zero Ψ τ w ∘ C₁ ≈s JExt.wkE (𝒞y Γ [ π₀ ]o) zero Ψ τ w ∘ C₂)
                (E : ChainBase.ρ₀ π₀ Ψ τ w ∘ C₁ ≈s ChainBase.ρ₀ π₀ Ψ τ w ∘ C₂) where

  E1 = splW E
  E2 = splW E1
  E3 = splW E2
  E4 = splW E3
  E5 = splW E4
  E6 = splWo E5

  pg : vz [ C₁ ]t ≅ vz [ C₂ ]t
  pg = ≅sym (≅[] (≅coe ≅∙ ≅coe)) ≅∙ splV E2 ≅∙ ≅[] (≅coe ≅∙ ≅coe)

  wc : vz [ wk ∘ C₁ ]t ≅ vz [ wk ∘ C₂ ]t
  wc = ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘]) ≅∙ splV E4 ≅∙ ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘]

  pf : vz [ wk ∘ (wk ∘ C₁) ]t ≅ vz [ wk ∘ (wk ∘ C₂) ]t
  pf = ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] ∘∘) ≅∙ splV E ≅∙ ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] ∘∘

  wb : vz [ wk ∘ (wk ∘ (wk ∘ C₁)) ]t ≅ vz [ wk ∘ (wk ∘ (wk ∘ C₂)) ]t
  wb = ≅sym (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s ∘∘)) ≅∙ splV E6
       ≅∙ ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s ∘∘)

  W4 : wk ∘ (wk ∘ (wk ∘ (wk ∘ C₁))) ≈s wk ∘ (wk ∘ (wk ∘ (wk ∘ C₂)))
  W4 = sym≈s (∘∘ ∙s ∘∘ ∙s ∘C refl≈s (∘C refl≈s ∘∘)) ∙s W ∙s ∘∘ ∙s ∘∘ ∙s ∘C refl≈s (∘C refl≈s ∘∘)

  res : C₁ ≈s C₂
  res = ≈sV (≈sV (≈sV (≈sV W4 wb) pf) wc) pg

module MonoStep {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W suc m))
                (w : Tm Ψ (JExt.World (𝒞y Γ [ π₀ ]o) (suc m) τ)) where

  open JExt (𝒞y Γ [ π₀ ]o)
  open Step m Ψ τ w

  module _ {Z : Con} (C₁ C₂ : Sub Z (ext m Ψ' τ' w'))
           (W : wkE (suc m) Ψ τ w ∘ C₁ ≈s wkE (suc m) Ψ τ w ∘ C₂)
           (E : ChainMap.ρG π₀ (suc m) Ψ τ w ∘ C₁ ≈s ChainMap.ρG π₀ (suc m) Ψ τ w ∘ C₂) where

    E' : ChainMap.ρG π₀ m Ψ' τ' w' ∘ C₁ ≈s ChainMap.ρG π₀ m Ψ' τ' w' ∘ C₂
    E' = splWo (splW (splW (splW E)))

    -- The world of the shorter word's first object.
    wA : vz [ wk ∘ (wkE m Ψ' τ' w' ∘ C₁) ]t ≅ vz [ wk ∘ (wkE m Ψ' τ' w' ∘ C₂) ]t
    wA = ≅sym P ≅∙ ≅[] (≅sym (ChainMap.wG π₀ m Ψ' τ' w')) ≅∙ ≅[∘] ≅∙ ≅[≈s] E'
         ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (ChainMap.wG π₀ m Ψ' τ' w') ≅∙ P
      where
        P : {C : Sub Z (ext m Ψ' τ' w')} → w' [ wkE m Ψ' τ' w' ]t [ C ]t ≅ vz [ wk ∘ (wkE m Ψ' τ' w' ∘ C) ]t
        P = ≅[] (≅[] ≅coe ≅∙ ≅[∘]) ≅∙ ≅[∘] ≅∙ ≅[≈s] ∘∘

    -- The singleton's path.
    pA : vz [ wkE m Ψ' τ' w' ∘ C₁ ]t ≅ vz [ wkE m Ψ' τ' w' ∘ C₂ ]t
    pA = ≅sym P ≅∙ splV E ≅∙ P
      where
        P : {C : Sub Z (ext m Ψ' τ' w')} → _ ≅ vz [ wkE m Ψ' τ' w' ∘ C ]t
        P = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘]

    W' : wkE m Ψ' τ' w' ∘ C₁ ≈s wkE m Ψ' τ' w' ∘ C₂
    W' = ≈sV (≈sV (sym≈s (∘∘ ∙s ∘∘) ∙s W ∙s ∘∘ ∙s ∘∘) wA) pA

module _ {Γ Y₀ : Con} (π₀ : Sub Y₀ (𝒞C Γ)) where

  open JExt (𝒞y Γ [ π₀ ]o)

  monoC : (m : ℕᵉ) (Ψ : Con) (τ : Sub Ψ (Y₀ ▷W m)) (w : Tm Ψ (World m τ)) {Z : Con} (C₁ C₂ : Sub Z (ext m Ψ τ w))
        → wkE m Ψ τ w ∘ C₁ ≈s wkE m Ψ τ w ∘ C₂ → ChainMap.ρG π₀ m Ψ τ w ∘ C₁ ≈s ChainMap.ρG π₀ m Ψ τ w ∘ C₂
        → C₁ ≈s C₂
  monoC zero Ψ τ w C₁ C₂ W E    = MonoBase.res π₀ Ψ τ w C₁ C₂ W E
  monoC (suc m) Ψ τ w C₁ C₂ W E =
    monoC m (Step.Ψ' m Ψ τ w) (Step.τ' m Ψ τ w) (Step.w' m Ψ τ w) C₁ C₂
          (MonoStep.W' π₀ m Ψ τ w C₁ C₂ W E) (MonoStep.E' π₀ m Ψ τ w C₁ C₂ W E)

------------------------------------------------------------------------
-- The base of the canonical substitution.

peelL : {Z Θ X : Con} {A : Ty X} {B : Ty (X ▷ A)} {S : Sub Θ X} {u : Tm Θ (A [ S ]T)} {v : Tm Θ (B [ S , u ]T)}
        (ν : Sub Z Θ) → (wk ∘ wk) ∘ (((S , u) , v) ∘ ν) ≈s S ∘ ν
peelL ν = sym≈s ∘∘ ∙s ∘C (∘∘ ∙s ∘C refl≈s wk∘, ∙s wk∘,) refl≈s

peelO : {Z Θ X : Con} {B : Ty (X ▷o)} {S : Sub Θ X} {o : Obj Θ} {v : Tm Θ (B [ S ,o o ]T)}
        (ν : Sub Z Θ) → (wko ∘ wk) ∘ (((S ,o o) , v) ∘ ν) ≈s S ∘ ν
peelO ν = sym≈s ∘∘ ∙s ∘C (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o) refl≈s

module _ {Γ Z : Con} where

  baseEC : (m : ℕᵉ) {tw₁ tw₂ : Sub Z (𝒞C (Γ ▷W m))} → tw₁ ≈s tw₂ → baseE m tw₁ ≈s baseE m tw₂
  baseEC zero e    = ∘C refl≈s (∘C refl≈s (∘C refl≈s (∘C refl≈s (∘C refl≈s e))))
  baseEC (suc m) e = baseEC m (∘C refl≈s (∘C refl≈s e))

module BaseK {Γ Ξ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) where

  open SC.Canon θ₀ yl

  -- The shorter word's prefix, after τ.
  Tτ : (m : ℕᵉ) → (wkW (suc m) ,o fstW (suc m)) ∘ SC.τ {Ξ} m ≈s wkW (suc (suc m)) ,o fstW (suc (suc m))
  Tτ m = ,o∘ ∙s ,oC (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o) ∙s ∘C refl≈s (sym≈s ∘∘) ∙s sym≈s ∘∘)

  baseκ : (m : ℕᵉ) {Z : Con} (ν : Sub Z (Ξ ▷W suc m)) → baseE m (κ m ∘ ν) ≈s θ₀ ∘ ((wkW (suc m) ,o fstW (suc m)) ∘ ν)
  baseκ zero ν =
    ∘C refl≈s (∘C refl≈s (∘C refl≈s (∘C refl≈s (peelL ν) ∙s peelL ν) ∙s peelO ν) ∙s peelO ν) ∙s peelO ν ∙s ∘∘
  baseκ (suc m) ν =
    baseEC m (∘C refl≈s (peelL ν) ∙s peelO ν ∙s ∘∘) ∙s baseκ m (SC.τ m ∘ ν)
    ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C (Tτ m) refl≈s)

------------------------------------------------------------------------
-- Application along the pulled-back telescope, the inverse of lamPB.

module _ {Γ : Con} where

  unlamPB : (m : ℕᵉ) (b : PB Γ) {X : Ty (Y (PBW m b))} → Tm (Y b) (ΠPBW m b X) → Tm (Y (PBW m b)) X
  unlamPB zero b t    = unlam (unlam (unlam (unlam (unlam (unlamo (unlam (unlamo (unlam (unlamo t)))))))))
  unlamPB (suc m) b t = unlam (unlam (unlam (unlamo (unlamPB m b t))))

  unlamPBC : (m : ℕᵉ) (b : PB Γ) {X : Ty (Y (PBW m b))} {t t' : Tm (Y b) (ΠPBW m b X)}
           → t ≈t t' → unlamPB m b t ≈t unlamPB m b t'
  unlamPBC zero b e    = unlamC (unlamC (unlamC (unlamC (unlamC (unlamoC (unlamC (unlamoC (unlamC (unlamoC e)))))))))
  unlamPBC (suc m) b e = unlamC (unlamC (unlamC (unlamoC (unlamPBC m b e))))

  unlamPBβ : (m : ℕᵉ) (b : PB Γ) {X : Ty (Y (PBW m b))} (t : Tm (Y (PBW m b)) X)
           → unlamPB m b (lamPB m b t) ≈t t
  unlamPBβ zero b t =
    tr≈t (unlamC (unlamC (unlamC (unlamC (unlamC (unlamoC (unlamC (unlamoC (unlamC unlamo-lamo)))))))))
    (tr≈t (unlamC (unlamC (unlamC (unlamC (unlamC (unlamoC (unlamC (unlamoC unlam-lam))))))))
    (tr≈t (unlamC (unlamC (unlamC (unlamC (unlamC (unlamoC (unlamC unlamo-lamo)))))))
    (tr≈t (unlamC (unlamC (unlamC (unlamC (unlamC (unlamoC unlam-lam))))))
    (tr≈t (unlamC (unlamC (unlamC (unlamC (unlamC unlamo-lamo)))))
    (tr≈t (unlamC (unlamC (unlamC (unlamC unlam-lam))))
    (tr≈t (unlamC (unlamC (unlamC unlam-lam)))
    (tr≈t (unlamC (unlamC unlam-lam))
    (tr≈t (unlamC unlam-lam) unlam-lam))))))))
  unlamPBβ (suc m) b t =
    tr≈t (unlamC (unlamC (unlamC (unlamoC (unlamPBβ m b (lamo (lam (lam (lam t)))))))))
    (tr≈t (unlamC (unlamC (unlamC unlamo-lamo)))
    (tr≈t (unlamC (unlamC unlam-lam))
    (tr≈t (unlamC unlam-lam) unlam-lam)))

------------------------------------------------------------------------
-- The canonical telescope point of a level, and F1-F3.

module AtLevel (L : Lvl) where

  open Lvl L
  open Next L

  module J = JCell m B b f

  -- The base of the telescope point: the chain's base point.
  χ₀ : Sub J.Ψ₀ (Y b)
  χ₀ = wkW m ∘ wk

  P0 : (wkW (suc m) ,o fstW (suc m)) ∘ ν₀ ≈s s ∘ χ₀
  P0 = ≈soV (sym≈s ∘∘ ∙s ∘C wko∘,o refl≈s ∙s ∘∘ ∙s ∘C refl≈s c1 ∙s sym≈s ∘∘ ∙s ∘C (wkWL m (wko ∘ s)) refl≈s
             ∙s ∘∘ ∙s ∘∘)
            (apˢ (λ z → z [ s ]o [ wkW m ]o [ wk ]o) yl)

  cψ : ρ b ∘ χ₀ ≈s baseE m (κ ∘ ν₀)
  cψ = sym≈s (BaseK.baseκ θ yl m ν₀ ∙s ∘C refl≈s P0 ∙s sym≈s ∘∘)

  -- The canonical telescope point.
  ψ : Sub J.Ψ₀ (Y (PBW m b))
  ψ = Lift b χ₀ m (κ ∘ ν₀) cψ

  -- F1: its image in the translated word is the canonical substitution.
  F1 : ρ (PBW m b) ∘ ψ ≈s κ ∘ ν₀
  F1 = ρL b χ₀ m (κ ∘ ν₀) cψ

  -- Its originals are the word.
  Qω : Sub (Y b) Γ
  Qω = wk ∘ (wko ∘ s)

  cp : 𝒞p (Γ ▷W m) ∘ (κ ∘ ν₀) ≈s liftW m Qω ∘ wk
  cp = sym≈s ∘∘ ∙s ∘C (SC.NatK.natκ θ yl wk nθ m) refl≈s ∙s ∘∘ ∙s ∘C refl≈s c1 ∙s sym≈s ∘∘
       ∙s ∘C (liftWF m wk (wko ∘ s) Qω refl≈s) refl≈s

  ωψ : ω m b ∘ ψ ≈s wk
  ωψ = ωL b χ₀ m (κ ∘ ν₀) cψ Qω wk refl≈s cp

  -- The telescope's own base point at ψ is the chain's base.
  ψ₀ψ : J.ψ₀ ∘ ψ ≈s id
  ψ₀ψ = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s ωψ ∙s sym≈s ∘id)
            (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] F1 ≅∙ ≅sym ≅[∘]
             ≅∙ ≅[] (SC.Canon.wκ θ yl m) ≅∙ ≅sym (≅[] ≅coe) ≅∙ c3 ≅∙ ≅coe ≅∙ ≅sym ≅[id])

  -- F3: ζ at the canonical point is the chain's section.
  F3 : J.ζ ∘ ψ ≈s JExt.sec (y' b) m J.Ψ₀ J.τ₀ J.w₀
  F3 = monoC (ρ b) m J.Ψ₀ J.τ₀ J.w₀ (J.ζ ∘ ψ) (JExt.sec (y' b) m J.Ψ₀ J.τ₀ J.w₀)
         (sym≈s ∘∘ ∙s ∘C (Zeta.L1 b m J.Ψ₀ J.τ₀ J.w₀ J.ψ₀ id J.C1 J.C2) refl≈s ∙s ψ₀ψ
          ∙s sym≈s (SecL.secL (y' b) m J.Ψ₀ J.τ₀ J.w₀))
         (sym≈s ∘∘ ∙s ∘C (Zeta.L2 b m J.Ψ₀ J.τ₀ J.w₀ J.ψ₀ id J.C1 J.C2) refl≈s ∙s ∘∘ ∙s ∘C refl≈s id∘
          ∙s F1 ∙s CCν)

  ----------------------------------------------------------------------
  -- (Jβ), syntactically: the J-extension of a base case, read back along
  -- the telescope at the canonical point, is the base case.

  JCβ : (d' : Tm J.Ψ₀ (J.D [ JExt.sec (y' b) m J.Ψ₀ J.τ₀ J.w₀ ]T))
      → unlamPB m b (coe (TPB m b B f) (J.ĉ d')) [ ψ ]t ≅ d'
  JCβ d' = ≅[] (≈t→≅ (tr≈t (unlamPBC m b coe-cancel) (unlamPBβ m b (J.body d'))))
           ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] F3 ≅∙ JExt.JEβ (y' b) m J.Ψ₀ J.τ₀ J.w₀ J.D d'

  -- At the level's own base case: the next cell applied to its word.
  Jβsyn : unlamPB m b (coe (TPB m b B f) ĉ) [ ψ ]t ≅ appL (suc m) Pk tk [ ι' ]t
  Jβsyn = JCβ d ≅∙ ≅coe
