{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- From comparisons over a face for a context and for a type over it, the
-- comparison for the extended context, with its inverse.
--
-- For a face τ, abstract Γ' (on the face), Γ (at d), ι : Γ' → Rτ Γ and
-- a type conversion eA : A' ≈ (RτD A)[ι]:
--
--   x▷ = ι▷ Γ A ∘ (ι↑ ∘ χm eA) : Γ' ▷ A' → Rτ (Γ ▷ A),
--
-- the identity on contexts' first components up to ι, the restriction
-- map on the new component (FaceRestriction.Step11), as
-- FaceRestriction.Step25's ι𝕆 with ι in place of ιε.  Given ι⁻ with ι ∘ ι⁻
-- ≈s id:
--
--   y▷ = (χm eA⁻¹ ∘ (ι⁻↑ ∘ χc dcι)) ∘ ι◁ Γ A,
--   sec▷ : x▷ ∘ y▷ ≈s id,
--
-- and with ι⁻ ∘ ι ≈s id also ret▷ : y▷ ∘ x▷ ≈s id.  Each is a
-- composite of three isomorphisms (ι▷/ι◁ by FaceRestriction.Step19, ι↑/ι⁻↑
-- by FaceRestriction.Step24's upSec/upRet, χm/χm by Conversions.Step31.χχ),
-- by one generic lemma (isoComp) at a variable level.
--
-- The object extension is the same step at A := O [!], A' := O′ [!] and
-- eAo, the conversion O′[!] ≈ (RτD (O[!]))[ι] through
-- FaceRestriction.Step31's dcO (εη, compT, rxCv): so ▷o needs no separate
-- inverse.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step45 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C ; εη)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step31 using (χχ)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step18 using (module RY)
open import Cayley.Comparison.Model.FaceRestriction.Step19 using (module RZ)
open import Cayley.Comparison.Model.FaceRestriction.Step24 using (cvBack ; upSec ; upRet)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step31 using (module VO)

------------------------------------------------------------------------
-- Isomorphisms compose.

isoComp : (k : ℕᵉ) {d : ℕᵉ} {O P Q : CTw k d} (f : CMap k P Q) (g : CMap k Q P) (f' : CMap k O P) (g' : CMap k P O)
        → Seq k (cm∘ k f g) (idm k Q) → Seq k (cm∘ k f' g') (idm k P)
        → Seq k (cm∘ k (cm∘ k f f') (cm∘ k g' g)) (idm k Q)
isoComp k {O = O} {P} {Q} f g f' g' fg f'g' =
  seq-trans k {Δ = Q} {Γ = Q} {ff'g'g} {f[f'[g'g]]} {idm k Q} (∘assoc k f f' (cm∘ k g' g))
  (seq-trans k {Δ = Q} {Γ = Q} {f[f'[g'g]]} {f[[f'g']g]} {idm k Q}
     (∘C k {Θ = Q} {Δ = P} {Γ = Q} {f} {f} {cm∘ k f' (cm∘ k g' g)} {cm∘ k (cm∘ k f' g') g} (seq-refl k f)
         (seq-sym k {Δ = Q} {Γ = P} {cm∘ k (cm∘ k f' g') g} {cm∘ k f' (cm∘ k g' g)} (∘assoc k f' g' g)))
  (seq-trans k {Δ = Q} {Γ = Q} {f[[f'g']g]} {fidg} {idm k Q}
     (∘C k {Θ = Q} {Δ = P} {Γ = Q} {f} {f} {cm∘ k (cm∘ k f' g') g} {cm∘ k (idm k P) g} (seq-refl k f)
         (∘C k {Θ = Q} {Δ = P} {Γ = P} {cm∘ k f' g'} {idm k P} {g} {g} f'g' (seq-refl k g)))
  (seq-trans k {Δ = Q} {Γ = Q} {fidg} {cm∘ k f g} {idm k Q}
     (∘C k {Θ = Q} {Δ = P} {Γ = Q} {f} {f} {cm∘ k (idm k P) g} {g} (seq-refl k f) (id∘ k g))
     fg)))
  where
    ff'g'g = cm∘ k (cm∘ k f f') (cm∘ k g' g)
    f[f'[g'g]] = cm∘ k f (cm∘ k f' (cm∘ k g' g))
    f[[f'g']g] = cm∘ k f (cm∘ k (cm∘ k f' g') g)
    fidg = cm∘ k f (cm∘ k (idm k P) g)

------------------------------------------------------------------------
-- The step.

module CtxStep {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; RτD₃)
  open IX τ using (ι▷)
  open RY τ using (ι◁)
  open RZ τ using (ι◁ι▷ ; ι▷ι◁)
  open RP τ using (ιε₃)

  module St {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ)) {A' : DTw N3 Γ'} {A : DTw N3 Γ}
            (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A))) where
    RΓ : CTw N3 d'
    RΓ = Rτ₃ Γ
    RA : DTw N3 RΓ
    RA = RτD₃ Γ A
    B : DTw N3 Γ'
    B = rx N3 ι RA
    X : CMap N3 (ext N3 RΓ RA) (Rτ₃ (ext N3 Γ A))
    X = ι▷ Γ A
    U : CMap N3 (ext N3 Γ' B) (ext N3 RΓ RA)
    U = upm N3 ι RA
    Ch : CMap N3 (ext N3 Γ' A') (ext N3 Γ' B)
    Ch = χm N3 {Γ = Γ'} {A'} {B} eA

    -- Composites are spelled out in every stated type: only the atomic pieces
    -- are abbreviated.
    module Inv (ι⁻ : CMap N3 RΓ Γ') (sec : Seq N3 (cm∘ N3 ι ι⁻) (idm N3 RΓ)) where
      dcι : Cv N3 RΓ RA (rx N3 ι⁻ B)
      dcι = cvBack N3 ι ι⁻ RA sec
      Ui : CMap N3 (ext N3 RΓ (rx N3 ι⁻ B)) (ext N3 Γ' B)
      Ui = upm N3 ι⁻ B
      C : CMap N3 (ext N3 RΓ RA) (ext N3 RΓ (rx N3 ι⁻ B))
      C = χc N3 {Γ = RΓ} {RA} {rx N3 ι⁻ B} dcι
      Chi : CMap N3 (ext N3 Γ' B) (ext N3 Γ' A')
      Chi = χm N3 {Γ = Γ'} {B} {A'} (cv-sym N3 {Γ = Γ'} {A'} {B} eA)
      Y : CMap N3 (Rτ₃ (ext N3 Γ A)) (ext N3 RΓ RA)
      Y = ι◁ Γ A

      s1 : Seq N3 (cm∘ N3 U (cm∘ N3 Ui C)) (idm N3 (ext N3 RΓ RA))
      s1 = upSec N3 ι ι⁻ RA dcι sec
      s2 : Seq N3 (cm∘ N3 Ch Chi) (idm N3 (ext N3 Γ' B))
      s2 = χχ N3 {Γ = Γ'} {A'} {B} eA (cv-sym N3 {Γ = Γ'} {A'} {B} eA)
      sUC : Seq N3 (cm∘ N3 (cm∘ N3 U Ch) (cm∘ N3 Chi (cm∘ N3 Ui C))) (idm N3 (ext N3 RΓ RA))
      sUC = isoComp N3 {O = ext N3 Γ' A'} {P = ext N3 Γ' B} {Q = ext N3 RΓ RA} U (cm∘ N3 Ui C) Ch Chi s1 s2

      sec▷ : Seq N3 (cm∘ N3 (cm∘ N3 X (cm∘ N3 U Ch)) (cm∘ N3 (cm∘ N3 Chi (cm∘ N3 Ui C)) Y)) (idm N3 (Rτ₃ (ext N3 Γ A)))
      sec▷ = isoComp N3 {O = ext N3 Γ' A'} {P = ext N3 RΓ RA} {Q = Rτ₃ (ext N3 Γ A)} X Y (cm∘ N3 U Ch)
                     (cm∘ N3 Chi (cm∘ N3 Ui C)) (ι▷ι◁ Γ A) sUC

      module Ret (ret : Seq N3 (cm∘ N3 ι⁻ ι) (idm N3 Γ')) where
        r1 : Seq N3 (cm∘ N3 (cm∘ N3 Ui C) U) (idm N3 (ext N3 Γ' B))
        r1 = seq-trans N3 {Δ = ext N3 Γ' B} {Γ = ext N3 Γ' B} {cm∘ N3 (cm∘ N3 Ui C) U} {cm∘ N3 Ui (cm∘ N3 C U)}
               {idm N3 (ext N3 Γ' B)}
               (∘assoc N3 {Ξ = ext N3 Γ' B} {Θ = ext N3 RΓ RA} {Δ = ext N3 RΓ (rx N3 ι⁻ B)} {Γ = ext N3 Γ' B} Ui C U)
               (upRet N3 ι ι⁻ RA dcι ret)
        r2 : Seq N3 (cm∘ N3 Chi Ch) (idm N3 (ext N3 Γ' A'))
        r2 = χχ N3 {Γ = Γ'} {B} {A'} (cv-sym N3 {Γ = Γ'} {A'} {B} eA) eA
        rUC : Seq N3 (cm∘ N3 (cm∘ N3 Chi (cm∘ N3 Ui C)) (cm∘ N3 U Ch)) (idm N3 (ext N3 Γ' A'))
        rUC = isoComp N3 {O = ext N3 RΓ RA} {P = ext N3 Γ' B} {Q = ext N3 Γ' A'} Chi Ch (cm∘ N3 Ui C) U r2 r1

        ret▷ : Seq N3 (cm∘ N3 (cm∘ N3 (cm∘ N3 Chi (cm∘ N3 Ui C)) Y) (cm∘ N3 X (cm∘ N3 U Ch))) (idm N3 (ext N3 Γ' A'))
        ret▷ = isoComp N3 {O = Rτ₃ (ext N3 Γ A)} {P = ext N3 RΓ RA} {Q = ext N3 Γ' A'} (cm∘ N3 Chi (cm∘ N3 Ui C))
                       (cm∘ N3 U Ch) Y X rUC (ι◁ι▷ Γ A)

  --------------------------------------------------------------------
  -- Object extension: the step at O [!].

  module Obj (O : DTw N3 (ε N3 {d})) (O' : DTw N3 (ε N3 {d'}))
             (eO : Cv N3 (ε N3 {d'}) O' (rx N3 ιε₃ (RτD₃ (ε N3) O))) where

    AO : (Γ : CTw N3 d) → DTw N3 Γ
    AO Γ = rx N3 (!m N3 Γ) O

    AO' : (Γ' : CTw N3 d') → DTw N3 Γ'
    AO' Γ' = rx N3 (!m N3 Γ') O'

    module _ {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ)) where
      private
        RΓ = Rτ₃ Γ
        m = cm∘ N3 {Θ = Γ'} {Δ = RΓ} {Γ = ε N3} (!m N3 RΓ) ι

      eo1 : Cv N3 Γ' (AO' Γ') (rx N3 m O')
      eo1 = rxEq N3 {Δ = Γ'} {Γ = ε N3} {f = (!m N3 Γ')} {g = m}
                 (seq-sym N3 {Δ = Γ'} {Γ = ε N3} {m} {(!m N3 Γ')} (εη N3 {Δ = Γ'} m)) O'
      eo2 : Cv N3 Γ' (rx N3 m O') (rx N3 ι (rx N3 (!m N3 RΓ) O'))
      eo2 = compT N3 (!m N3 RΓ) ι O'
      eo3 : Cv N3 Γ' (rx N3 ι (rx N3 (!m N3 RΓ) O')) (rx N3 ι (RτD₃ Γ (AO Γ)))
      eo3 = rxCv N3 ι {rx N3 (!m N3 RΓ) O'} {RτD₃ Γ (AO Γ)} (VO.dcO τ O O' eO Γ)

      eAo : Cv N3 Γ' (AO' Γ') (rx N3 ι (RτD₃ Γ (AO Γ)))
      eAo = cv-trans N3 {Γ = Γ'} {AO' Γ'} {rx N3 m O'} {rx N3 ι (RτD₃ Γ (AO Γ))} eo1
              (cv-trans N3 {Γ = Γ'} {rx N3 m O'} {rx N3 ι (rx N3 (!m N3 RΓ) O')} {rx N3 ι (RτD₃ Γ (AO Γ))} eo2 eo3)
