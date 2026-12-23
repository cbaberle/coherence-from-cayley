{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restricting the interpretation of the language to a face gives the
-- interpretation over that face, given this for the object type, the arrow
-- type, and composition.
--
-- All clauses of Recursion are proved here, over arbitrary model data; what
-- remains are hypotheses on the data, which FaceRestriction.Faces proves for
-- chains of graphs.
--
-- FaceRestriction.Step83's F5 (FaceRestriction.Recursion.Rec with the
-- clauses discharged there) applied, once, to its 19 remaining clauses, in
-- Rec's order:
--
--   thom               the type of arrows (FaceRestriction.Step63);
--   tIdV               the type of based paths (FaceRestriction.Step78);
--   tΠo, ooz           the product over objects (FaceRestriction.Step46) and
--                      the object variable (FaceRestriction.Step66);
--   spmo, supo         extension by an object and lifting along one
--                      (FaceRestriction.Step49);
--   spm, sup, sreflV   extension by a term, lifting along a type, and the
--                      reflexivity map (FaceRestriction.Step50);
--   mvz, m[], mrfl     variables, substitution into terms, and reflexivity
--                      (FaceRestriction.Step52);
--   mlam, munlam, mlamo, munlamo
--                      λ-abstraction and its inverse
--                      (FaceRestriction.Step79);
--   mJc                J (FaceRestriction.Step82);
--   mcoe               coercions (FaceRestriction.Step53);
--   mcomp              composition (FaceRestriction.Step55).
--
-- thom and tIdV stay module parameters of R (sreflV and mJc take tIdV, mcomp
-- takes thom, each as any conversion), and are substituted once, in RR: with
-- their bodies in place, mJc's check went past 180 s.  mJc passes the
-- original's interpretation through the opened copy (⟦_⟧C₄ …): spelled
-- IntM.Interp.⟦_⟧ {N4} … there, its check went past 120 s (30 s with the
-- copy).  The face's composition is CompM.FromSection's at a section mc′;
-- the original's is any K = 4 family.
--
-- Hypotheses on the model data, all of the form the clause modules take:
--
--   eO, eH   the face's object and hom towers against the restricted
--            ones (FaceRestriction.Step83; at a chain's closed face
--            FaceRestriction.Step13.rOc and FaceRestriction.Step14.rH-Md);
--   H↓       the K = 4 composition read at level 3 against the
--            composition from a K = 3 section mc₃ (FaceRestriction.Step55);
--            at a K = 4 section it is FaceRestriction.Step62's H↓4
--            (FaceRestriction.Chains.FaceS);
--   eBC₀, eAB₀, eHac₀, emc
--            the face's section against mc₃ along the generic pair's
--            comparison map (FaceRestriction.Step54's HBC, HAB, HHac, HMc).
--
-- Their types are named here (EOTy, EHTy, HDnTy), so that an instance
-- states each once and passes it with a syntactically equal type.  Gen.Q.RR
-- exports the theorem: ιC, ιT, ιO, ιS, ιt and ιC⁻, secC, retC
-- (FaceRestriction.Recursion's header), for every context, type, object,
-- substitution and term of Syntax.Base.  FaceRestriction.Step85 adds
-- locality of closures with the level drop; FaceRestriction.Chains and
-- FaceRestriction.Faces instantiate both at the closed 2-faces of a length-3
-- chain.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.OverModelData where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec) renaming (ε to εₜ)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.ClausesObjects using (module ModelX)
open import Cayley.Comparison.Model.Interpretation.Composition using (module CompM)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step12 using (module CX)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4 ; module Setup)
open import Cayley.Comparison.Model.FaceRestriction.Step83 using (module Asm)
open import Cayley.Comparison.Model.FaceRestriction.Step45 using (module CtxStep)
open import Cayley.Comparison.Model.FaceRestriction.Step46 using (module TyG)
open import Cayley.Comparison.Model.FaceRestriction.Step63 using (module HomG)
open import Cayley.Comparison.Model.FaceRestriction.Step78 using (module IdVG)
open import Cayley.Comparison.Model.FaceRestriction.Step66 using (module OozG)
open import Cayley.Comparison.Model.FaceRestriction.Step48 using (upoB)
open import Cayley.Comparison.Model.FaceRestriction.Step49 using (module SubO)
open import Cayley.Comparison.Model.FaceRestriction.Step50 using (module SubP)
open import Cayley.Comparison.Model.FaceRestriction.Step52 using (module VG)
open import Cayley.Comparison.Model.FaceRestriction.Step79 using (module UG)
open import Cayley.Comparison.Model.FaceRestriction.Step53 using (module CoeG)
open import Cayley.Comparison.Model.FaceRestriction.Step82 using (module JcG)
open import Cayley.Comparison.Model.FaceRestriction.Step55 using (module CompR)

------------------------------------------------------------------------
-- The model hypotheses' types.

-- The objects (FaceRestriction.Step83's eO).
EOTy : {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O : DTw N4 (εₜ N4 {d})) (O' : DTw N3 (εₜ N3 {d'})) → SSet₁
EOTy τ O O' = Cv N3 (εₜ N3) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (εₜ N3) (fstᵉ O)))

-- The homs along CX.χ.
EHTy : {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
       (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
       (O' : DTw N3 (εₜ N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
       (eO : EOTy τ O O') → SSet₁
EHTy τ O H O' H' eO =
  Cv N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O'))
     (rx N3 (CX.χ τ (fstᵉ O) O' eO)
         (Restr.RτD₃ τ (prod N3 (ext N3 (εₜ N3) (fstᵉ O)) (ext N3 (εₜ N3) (fstᵉ O))) (fstᵉ H)))
     H'

-- The K = 4 composition read at level 3 (FaceRestriction.Step55's H↓).
HDnTy : {d : ℕᵉ} (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
        (comp : IntM.CompTy O H) (mc₃ : DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H))) → SSet₁
HDnTy {d} O H comp mc₃ =
  {Γ : CTw N4 d} (a b c : CMap N4 Γ (ext N4 (εₜ N4) O)) (s : DSec N4 Γ (ModelX.homM O H {Γ} b c))
  (t : DSec N4 Γ (ModelX.homM O H {Γ} a b))
  → Teq N3 {Γ = fstᵉ Γ} {fstᵉ (ModelX.homM O H {Γ} a c)} (fstᵉ (comp {Γ} a b c s t))
        (CompM.FromSection.comp (fstᵉ O) (fstᵉ H) mc₃ {fstᵉ Γ} (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ s) (fstᵉ t))

------------------------------------------------------------------------
-- The assembly.

module Gen {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d))
  (O : DTw N4 (εₜ N4 {d})) (H : DTw N4 (prod N4 (ext N4 (εₜ N4) O) (ext N4 (εₜ N4) O)))
  (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp) (JNᴹ : IntM.JNTy O H)
  (O' : DTw N3 (εₜ N3 {d'})) (H' : DTw N3 (prod N3 (ext N3 (εₜ N3) O') (ext N3 (εₜ N3) O')))
  (mc' : DSec N3 (CompM.G O' H') (CompM.Hac O' H')) (JNᴹ' : IntM.JNTy O' H')
  -- MODEL HYPOTHESES: the object and hom towers.
  (eO : EOTy τ O O') (eH : EHTy τ O H O' H' eO)
  -- A K = 3 section over the original's level-3 data, and the MODEL
  -- HYPOTHESIS H↓ relating the K = 4 composition to it.
  (mc₃ : DSec N3 (CompM.G (fstᵉ O) (fstᵉ H)) (CompM.Hac (fstᵉ O) (fstᵉ H)))
  (H↓ : HDnTy O H comp mc₃) where

  module CR = CompR τ O H comp O' H' mc' eO mc₃ H↓

  -- MODEL HYPOTHESIS emc (with its conversions), at FaceRestriction.Step54's types.
  module Q (eBC₀ : CR.CG.HBC) (eAB₀ : CR.CG.HAB eBC₀) (eHac₀ : CR.CG.HHac eBC₀ eAB₀) (emc : CR.CG.HMc eBC₀ eAB₀ eHac₀) where

    open Setup τ O H comp compC compN JNᴹ O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc') (CompM.FromSection.compN O' H' mc') JNᴹ'
    open Asm τ O H comp compC compN JNᴹ O' H' (CompM.FromSection.comp O' H' mc') (CompM.FromSection.compC O' H' mc') (CompM.FromSection.compN O' H' mc') JNᴹ' eO using (O₃ ; module F5)
    open CtxStep τ using (module Obj)
    open TyG τ using (tΠG ; t[]G)
    open IdVG τ using (tIdVG)
    open SubO τ O₃ O' eO using (spmoG ; supoG)
    open SubP τ using (spmG ; supG ; sreflVG)
    open VG τ using (mvzT ; mrflT ; m[]T)
    open UG τ using (munlamT ; mlamT)
    open CoeG τ using (mcoeT)
    open JcG τ using (mJc4T)
    open Syntax using (_↑o)
    -- The original interpretation through the opened copy:
    -- spelled IntM.Interp.⟦_⟧ {N4} … in mJc's implicits, the check took over
    -- 120 s against 30 s.
    open IntM.Interp {N4} {d} O H comp compC compN JNᴹ using ()
      renaming (⟦_⟧C to ⟦_⟧C₄ ; ⟦_⟧T to ⟦_⟧T₄ ; ⟦_⟧t to ⟦_⟧t₄ ; ⟦_⟧≈ to ⟦_⟧≈₄)

    -- thom and tIdV stay variables here: sreflV, mJc and mcomp take them
    -- as any conversion, and with their bodies substituted the types of
    -- those clauses reduce through the conversions (mJc alone over 100 s).
    module R (thom : _) (tIdV : _) = F5
      thom
      tIdV
      -- tΠo, ooz
      (λ Γ B ι eB → tΠG ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι) {⟦ B ⟧T'} {𝒯 B} eB)
      (λ Γ ι → OozG.oozG τ O₃ O' eO {⟦ Γ ⟧C'} {𝒞 Γ} ι)
      -- spm, spmo, sup, supo, sreflV
      (λ Γ Δ A σ t ιΓ ιΔ eA hσ ht →
         spmG {⟦ Γ ⟧C'} {⟦ Δ ⟧C'} {𝒞 Γ} {𝒞 Δ} ιΓ ιΔ {⟦ A ⟧T'} {𝒯 A} eA {⟦ σ ⟧S'} {𝒮 σ} hσ {⟦ t ⟧t'} {𝓉 t}
              (t[]G ιΓ ιΔ {⟦ A ⟧T'} {𝒯 A} eA {⟦ σ ⟧S'} {𝒮 σ} hσ) ht)
      (λ Γ Δ σ a ιΓ ιΔ hσ ha →
         spmoG {⟦ Γ ⟧C'} {⟦ Δ ⟧C'} {𝒞 Γ} {𝒞 Δ} ιΓ ιΔ {⟦ σ ⟧S'} {𝒮 σ} hσ {⟦ a ⟧o'} {𝒪 a} ha (Obj.eAo O₃ O' eO ιΓ))
      (λ Γ Δ A σ ιΓ ιΔ eA hσ →
         supG {⟦ Γ ⟧C'} {⟦ Δ ⟧C'} {𝒞 Γ} {𝒞 Δ} ιΓ ιΔ {⟦ A ⟧T'} {𝒯 A} eA {⟦ σ ⟧S'} {𝒮 σ} hσ
              (t[]G ιΓ ιΔ {⟦ A ⟧T'} {𝒯 A} eA {⟦ σ ⟧S'} {𝒮 σ} hσ))
      (λ Γ Δ σ ιΓ ιΔ hσ →
         supoG {⟦ Γ ⟧C'} {⟦ Δ ⟧C'} {𝒞 Γ} {𝒞 Δ} ιΓ ιΔ {⟦ σ ⟧S'} {𝒮 σ} hσ (Obj.eAo O₃ O' eO ιΓ) (Obj.eAo O₃ O' eO ιΔ)
               (𝒮 (σ ↑o)) (upoB N3 O (IntM.Interp.⟦_⟧S {N4} {d} O H comp compC compN JNᴹ σ)))
      (λ Γ A a ι eA ha →
         sreflVG {⟦ Γ ⟧C'} {𝒞 Γ} ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ a ⟧t'} {𝓉 a} ha (tIdV Γ A a ι eA ha))
      -- mvz, m[], mlam, munlam, mlamo, munlamo, mrfl
      (λ Γ A ι eA → mvzT ι {⟦ A ⟧T'} {𝒯 A} eA _)
      (λ Γ Δ A t σ ιΓ ιΔ eA hσ ht → m[]T ιΓ ιΔ {⟦ A ⟧T'} {𝒯 A} eA {⟦ σ ⟧S'} {𝒮 σ} hσ _ {⟦ t ⟧t'} {𝓉 t} ht)
      (λ Γ A B t ι eA eB ht → mlamT ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ B ⟧T'} {𝒯 B} eB _ {⟦ t ⟧t'} {𝓉 t} ht)
      (λ Γ A B t ι eA eB ht → munlamT ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ B ⟧T'} {𝒯 B} eB _ {⟦ t ⟧t'} {𝓉 t} ht)
      (λ Γ B t ι eB ht → mlamT ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι)
                               {⟦ B ⟧T'} {𝒯 B} eB _ {⟦ t ⟧t'} {𝓉 t} ht)
      (λ Γ B t ι eB ht → munlamT ι {rx N3 (!m N3 ⟦ Γ ⟧C') O'} {rx N3 (!m N3 (𝒞 Γ)) O₃} (Obj.eAo O₃ O' eO ι)
                                 {⟦ B ⟧T'} {𝒯 B} eB _ {⟦ t ⟧t'} {𝓉 t} ht)
      (λ Γ A a ι eA ha → mrflT ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ a ⟧t'} {𝓉 a} ha _)
      -- mJc
      (λ Γ A a C D e₀ b ι eA ha eC eD hb →
         mJc4T {⟦ Γ ⟧C'} {⟦ Γ ⟧C₄} ι
               {⟦ A ⟧T'} {⟦ A ⟧T₄} eA
               {⟦ a ⟧t'} {⟦ a ⟧t₄} ha
               (tIdV Γ A a ι eA ha)
               {⟦ C ⟧T'} {⟦ C ⟧T₄} eC
               {⟦ D ⟧T'} {⟦ D ⟧T₄}
               ⟦ e₀ ⟧≈' ⟦ e₀ ⟧≈₄ eD
               {⟦ b ⟧t'} {⟦ b ⟧t₄} hb)
      -- mcoe
      (λ Γ A B e t ι eA eB ht → mcoeT ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ B ⟧T'} {𝒯 B} eB ⟦ e ⟧≈' (𝓔 e) {⟦ t ⟧t'} {𝓉 t} ht)
      -- mcomp
      (λ Γ a b c s t ι ha hb hc hs ht →
         CR.Hyp.mcompR eBC₀ eAB₀ eHac₀ emc {⟦ Γ ⟧C'} {IntM.Interp.⟦_⟧C {N4} {d} O H comp compC compN JNᴹ Γ} ι
           {⟦ a ⟧o'} {⟦ b ⟧o'} {⟦ c ⟧o'}
           {IntM.Interp.⟦_⟧o {N4} {d} O H comp compC compN JNᴹ a} {IntM.Interp.⟦_⟧o {N4} {d} O H comp compC compN JNᴹ b}
           {IntM.Interp.⟦_⟧o {N4} {d} O H comp compC compN JNᴹ c} ha hb hc
           {⟦ s ⟧t'} {IntM.Interp.⟦_⟧t {N4} {d} O H comp compC compN JNᴹ s}
           (thom Γ b c ι hb hc) hs
           {⟦ t ⟧t'} {IntM.Interp.⟦_⟧t {N4} {d} O H comp compC compN JNᴹ t}
           (thom Γ a b ι ha hb) ht
           (thom Γ a c ι ha hc))

    -- thom and tIdV, substituted once.
    module RR = R
      (λ Γ a b ι ha hb → HomG.thomG τ O₃ O' eO (fstᵉ H) H' eH ι {⟦ a ⟧o'} {𝒪 a} ha {⟦ b ⟧o'} {𝒪 b} hb)
      (λ Γ A a ι eA ha → tIdVG ι {⟦ A ⟧T'} {𝒯 A} eA {⟦ a ⟧t'} {𝓉 a} ha)
