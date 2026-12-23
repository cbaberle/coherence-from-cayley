{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restriction to a face commutes with the context of one object: the
-- comparison map and its inverse.
--
-- For a face τ and an object type O over the empty context ε, let
-- O′ := (RτD O) [ιε], with ιε : ε → Rτ ε from Step04, and 𝕆′ := ε ▷ O′.
--
--   ι𝕆 O    : CMap 3 𝕆′ (Rτ (ε ▷ O)),   ι▷ ε O ∘ ιε ↑
--   ι𝕆⁻¹ O  : CMap 3 (Rτ (ε ▷ O)) 𝕆′,   ιε⁻¹ ↑ ∘ (χc dcι ∘ ι◁ ε O)
--   ι𝕆ι𝕆⁻¹ O : ι𝕆 ∘ ι𝕆⁻¹ ≈s id,   ι𝕆⁻¹ι𝕆 O : ι𝕆⁻¹ ∘ ι𝕆 ≈s id
--
-- where dcι : RτD O ≈ O′ [ιε⁻¹] is FaceRestriction.Step24.cvBack along
-- ιε ∘ ιε⁻¹ ≈s id.  The round trips are ∘assoc/∘C/id∘ around
-- FaceRestriction.Step19's ι▷ι◁, ι◁ι▷ and FaceRestriction.Step24's upSec,
-- upRet (the lifting of the isomorphism ιε).  O′ [ιε⁻¹] is not RτD O on the
-- nose (the level-2 labels transport), so the conversion dcι is needed.
-- Each link of the Seq chains is its own definition with a stated type,
-- spelled with cm∘ throughout: a stated type that abbreviates a composite
-- (XU := cm∘ X U) does not check in 40 s against ∘assoc's spelled one;
-- spelled out, instantly.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step25 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.Conversions.Base using (Cv)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step18 using (module RY)
open import Cayley.Comparison.Model.FaceRestriction.Step19 using (module RZ)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step24 using (cvBack ; upSec ; upRet)

module IO {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ
  open IX τ using (ι▷)
  open RY τ using (ι◁)
  open RP τ using (ιε₃ ; ιε⁻¹₃ ; ιε∘₃ ; ιε∘'₃)

  module _ (O : DTw N3 (ε N3 {d})) where
    private
      εd = ε N3 {d}
      εd' = ε N3 {d'}
      εR = Rτ₃ εd
      OR = RτD₃ εd O
      𝕆 = ext N3 εd O

    O' : DTw N3 εd'
    O' = rx N3 ιε₃ OR

    𝕆' : CTw N3 d'
    𝕆' = ext N3 εd' O'

    dcι : Cv N3 εR OR (rx N3 ιε⁻¹₃ O')
    dcι = cvBack N3 ιε₃ ιε⁻¹₃ OR ιε∘'₃

    private
      X = ι▷ εd O
      U = upm N3 ιε₃ OR
      Ui = upm N3 ιε⁻¹₃ O'
      C = χc N3 {d'} {εR} {OR} {rx N3 ιε⁻¹₃ O'} dcι
      Y = ι◁ εd O

    ι𝕆 : CMap N3 𝕆' (Rτ₃ 𝕆)
    ι𝕆 = cm∘ N3 X U

    ι𝕆⁻¹ : CMap N3 (Rτ₃ 𝕆) 𝕆'
    ι𝕆⁻¹ = cm∘ N3 Ui (cm∘ N3 C Y)

    -- ι𝕆 ∘ ι𝕆⁻¹ ≈s id.  Contexts: E1 = Rτ ε ▷ RτD O, E2 = Rτ ε ▷ O′ [ιε⁻¹].
    a1 : Seq N3 (cm∘ N3 (cm∘ N3 X U) (cm∘ N3 Ui (cm∘ N3 C Y))) (cm∘ N3 X (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y))))
    a1 = ∘assoc N3 X U (cm∘ N3 Ui (cm∘ N3 C Y))
    a2s : Seq N3 (cm∘ N3 Ui (cm∘ N3 C Y)) (cm∘ N3 (cm∘ N3 Ui C) Y)
    a2s = seq-sym N3 {d'} {Rτ₃ 𝕆} {𝕆'} {cm∘ N3 (cm∘ N3 Ui C) Y} {cm∘ N3 Ui (cm∘ N3 C Y)}
                  (∘assoc N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {ext N3 εR (rx N3 ιε⁻¹₃ O')} {𝕆'} Ui C Y)
    a2 : Seq N3 (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y))) (cm∘ N3 U (cm∘ N3 (cm∘ N3 Ui C) Y))
    a2 = ∘C N3 {d'} {Rτ₃ 𝕆} {𝕆'} {ext N3 εR OR} {U} {U} {cm∘ N3 Ui (cm∘ N3 C Y)} {cm∘ N3 (cm∘ N3 Ui C) Y}
            (seq-refl N3 {d'} {𝕆'} {ext N3 εR OR} U) a2s
    a3 : Seq N3 (cm∘ N3 U (cm∘ N3 (cm∘ N3 Ui C) Y)) (cm∘ N3 (cm∘ N3 U (cm∘ N3 Ui C)) Y)
    a3 = seq-sym N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {cm∘ N3 (cm∘ N3 U (cm∘ N3 Ui C)) Y} {cm∘ N3 U (cm∘ N3 (cm∘ N3 Ui C) Y)}
                 (∘assoc N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {𝕆'} {ext N3 εR OR} U (cm∘ N3 Ui C) Y)
    a4' : Seq N3 (cm∘ N3 U (cm∘ N3 Ui C)) (idm N3 (ext N3 εR OR))
    a4' = upSec N3 ιε₃ ιε⁻¹₃ OR dcι ιε∘'₃
    a4 : Seq N3 (cm∘ N3 (cm∘ N3 U (cm∘ N3 Ui C)) Y) (cm∘ N3 (idm N3 (ext N3 εR OR)) Y)
    a4 = ∘C N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {ext N3 εR OR} {cm∘ N3 U (cm∘ N3 Ui C)} {idm N3 (ext N3 εR OR)} {Y} {Y}
            a4' (seq-refl N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} Y)
    a5 : Seq N3 (cm∘ N3 (idm N3 (ext N3 εR OR)) Y) Y
    a5 = id∘ N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} Y
    a45 : Seq N3 (cm∘ N3 (cm∘ N3 U (cm∘ N3 Ui C)) Y) Y
    a45 = seq-trans N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {cm∘ N3 (cm∘ N3 U (cm∘ N3 Ui C)) Y} {cm∘ N3 (idm N3 (ext N3 εR OR)) Y} {Y}
                    a4 a5
    a345 : Seq N3 (cm∘ N3 U (cm∘ N3 (cm∘ N3 Ui C) Y)) Y
    a345 = seq-trans N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {cm∘ N3 U (cm∘ N3 (cm∘ N3 Ui C) Y)} {cm∘ N3 (cm∘ N3 U (cm∘ N3 Ui C)) Y} {Y}
                     a3 a45
    a6 : Seq N3 (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y))) Y
    a6 = seq-trans N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y))} {cm∘ N3 U (cm∘ N3 (cm∘ N3 Ui C) Y)} {Y}
                   a2 a345
    a7 : Seq N3 (cm∘ N3 X (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y)))) (cm∘ N3 X Y)
    a7 = ∘C N3 {d'} {Rτ₃ 𝕆} {ext N3 εR OR} {Rτ₃ 𝕆} {X} {X} {cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y))} {Y}
            (seq-refl N3 {d'} {ext N3 εR OR} {Rτ₃ 𝕆} X) a6
    a8 : Seq N3 (cm∘ N3 X Y) (idm N3 (Rτ₃ 𝕆))
    a8 = RZ.ι▷ι◁ τ εd O
    a78 : Seq N3 (cm∘ N3 X (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y)))) (idm N3 (Rτ₃ 𝕆))
    a78 = seq-trans N3 {d'} {Rτ₃ 𝕆} {Rτ₃ 𝕆} {cm∘ N3 X (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y)))} {cm∘ N3 X Y} {idm N3 (Rτ₃ 𝕆)} a7 a8

    ι𝕆ι𝕆⁻¹ : Seq N3 (cm∘ N3 ι𝕆 ι𝕆⁻¹) (idm N3 (Rτ₃ 𝕆))
    ι𝕆ι𝕆⁻¹ = seq-trans N3 {d'} {Rτ₃ 𝕆} {Rτ₃ 𝕆} {cm∘ N3 (cm∘ N3 X U) (cm∘ N3 Ui (cm∘ N3 C Y))}
                         {cm∘ N3 X (cm∘ N3 U (cm∘ N3 Ui (cm∘ N3 C Y)))} {idm N3 (Rτ₃ 𝕆)} a1 a78

    -- ι𝕆⁻¹ ∘ ι𝕆 ≈s id.
    b1 : Seq N3 (cm∘ N3 (cm∘ N3 Ui (cm∘ N3 C Y)) (cm∘ N3 X U)) (cm∘ N3 Ui (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U)))
    b1 = ∘assoc N3 {d'} {𝕆'} {Rτ₃ 𝕆} {ext N3 εR (rx N3 ιε⁻¹₃ O')} {𝕆'} Ui (cm∘ N3 C Y) (cm∘ N3 X U)
    b2 : Seq N3 (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U)) (cm∘ N3 C (cm∘ N3 Y (cm∘ N3 X U)))
    b2 = ∘assoc N3 {d'} {𝕆'} {Rτ₃ 𝕆} {ext N3 εR OR} {ext N3 εR (rx N3 ιε⁻¹₃ O')} C Y (cm∘ N3 X U)
    b3 : Seq N3 (cm∘ N3 Y (cm∘ N3 X U)) (cm∘ N3 (cm∘ N3 Y X) U)
    b3 = seq-sym N3 {d'} {𝕆'} {ext N3 εR OR} {cm∘ N3 (cm∘ N3 Y X) U} {cm∘ N3 Y (cm∘ N3 X U)}
                 (∘assoc N3 {d'} {𝕆'} {ext N3 εR OR} {Rτ₃ 𝕆} {ext N3 εR OR} Y X U)
    b4 : Seq N3 (cm∘ N3 (cm∘ N3 Y X) U) (cm∘ N3 (idm N3 (ext N3 εR OR)) U)
    b4 = ∘C N3 {d'} {𝕆'} {ext N3 εR OR} {ext N3 εR OR} {cm∘ N3 Y X} {idm N3 (ext N3 εR OR)} {U} {U}
            (RZ.ι◁ι▷ τ εd O) (seq-refl N3 {d'} {𝕆'} {ext N3 εR OR} U)
    b5 : Seq N3 (cm∘ N3 (idm N3 (ext N3 εR OR)) U) U
    b5 = id∘ N3 {d'} {𝕆'} {ext N3 εR OR} U
    b45 : Seq N3 (cm∘ N3 (cm∘ N3 Y X) U) U
    b45 = seq-trans N3 {d'} {𝕆'} {ext N3 εR OR} {cm∘ N3 (cm∘ N3 Y X) U} {cm∘ N3 (idm N3 (ext N3 εR OR)) U} {U} b4 b5
    b6 : Seq N3 (cm∘ N3 Y (cm∘ N3 X U)) U
    b6 = seq-trans N3 {d'} {𝕆'} {ext N3 εR OR} {cm∘ N3 Y (cm∘ N3 X U)} {cm∘ N3 (cm∘ N3 Y X) U} {U} b3 b45
    b7 : Seq N3 (cm∘ N3 C (cm∘ N3 Y (cm∘ N3 X U))) (cm∘ N3 C U)
    b7 = ∘C N3 {d'} {𝕆'} {ext N3 εR OR} {ext N3 εR (rx N3 ιε⁻¹₃ O')} {C} {C} {cm∘ N3 Y (cm∘ N3 X U)} {U}
            (seq-refl N3 {d'} {ext N3 εR OR} {ext N3 εR (rx N3 ιε⁻¹₃ O')} C) b6
    b8 : Seq N3 (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U)) (cm∘ N3 C U)
    b8 = seq-trans N3 {d'} {𝕆'} {ext N3 εR (rx N3 ιε⁻¹₃ O')} {cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U)}
                   {cm∘ N3 C (cm∘ N3 Y (cm∘ N3 X U))} {cm∘ N3 C U} b2 b7
    b9 : Seq N3 (cm∘ N3 Ui (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U))) (cm∘ N3 Ui (cm∘ N3 C U))
    b9 = ∘C N3 {d'} {𝕆'} {ext N3 εR (rx N3 ιε⁻¹₃ O')} {𝕆'} {Ui} {Ui} {cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U)} {cm∘ N3 C U}
            (seq-refl N3 {d'} {ext N3 εR (rx N3 ιε⁻¹₃ O')} {𝕆'} Ui) b8
    b10 : Seq N3 (cm∘ N3 Ui (cm∘ N3 C U)) (idm N3 𝕆')
    b10 = upRet N3 ιε₃ ιε⁻¹₃ OR dcι ιε∘₃
    b910 : Seq N3 (cm∘ N3 Ui (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U))) (idm N3 𝕆')
    b910 = seq-trans N3 {d'} {𝕆'} {𝕆'} {cm∘ N3 Ui (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U))} {cm∘ N3 Ui (cm∘ N3 C U)} {idm N3 𝕆'}
                     b9 b10

    ι𝕆⁻¹ι𝕆 : Seq N3 (cm∘ N3 ι𝕆⁻¹ ι𝕆) (idm N3 𝕆')
    ι𝕆⁻¹ι𝕆 = seq-trans N3 {d'} {𝕆'} {𝕆'} {cm∘ N3 (cm∘ N3 Ui (cm∘ N3 C Y)) (cm∘ N3 X U)}
                         {cm∘ N3 Ui (cm∘ N3 (cm∘ N3 C Y) (cm∘ N3 X U))} {idm N3 𝕆'} b1 b910
