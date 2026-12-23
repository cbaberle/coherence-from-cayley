{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For any object type over the face, the comparison of the contexts of one
-- object has a right inverse, so that Step32 applies to the restricted
-- object itself.
--
--   ιOιO⁻¹          ∘assoc / ∘C around FaceRestriction.Step30.χcχc (eX's two
--                   χc cancel) and FaceRestriction.Step25.ι𝕆ι𝕆⁻¹; the named
--                   maps are unfolded, and FaceRestriction.Step25's spelling
--                   of its round trip met, by levelwise reflᶠ (b1–b4);
--   hι a            ιO ∘ (ιO⁻¹ ∘ Rτm a) ≈s Rτm a;
--   rpmo f a        Rτm (f ,o a) ≈s ιo Γ ∘ (Rτm f ,o (ιO⁻¹ ∘ Rτm a)),
--                   FaceRestriction.Step32.rpmoH at a′ := ιO⁻¹ ∘ Rτm a.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step33 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; Thᵉ ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.ObjectPairing using (pmo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cv-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq)
open import Cayley.Comparison.Model.Conversions.Step01 using (seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C)
open import Cayley.Comparison.Model.Conversions.Step22 using (χc)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N3)
open import Cayley.Comparison.Model.FaceRestriction.Step04 using (module RP)
open import Cayley.Comparison.Model.FaceRestriction.Step25 using (module IO)
open import Cayley.Comparison.Model.FaceRestriction.Step31 using (module VO)
open import Cayley.Comparison.Model.FaceRestriction.Step26 using (module AC)
open import Cayley.Comparison.Model.FaceRestriction.Step30 using (χcχc)
open import Cayley.Comparison.Model.FaceRestriction.Step32 using (module RPO)

module RT4 {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) (O : DTw N3 (ε N3 {d})) (O' : DTw N3 (ε N3 {d'}))
           (eO : Cv N3 (ε N3 {d'}) O' (rx N3 (RP.ιε₃ τ) (Restr.RτD₃ τ (ε N3) O))) where
  open Restr τ
  open AC τ O O' eO using (eX ; ιO ; ιO⁻¹)

  -- Unfolding ιO and ιO⁻¹ (levelwise reflᶠ: their bodies are spelled
  -- with FaceRestriction.Step26's copies).
  b1 : Seq N3 ιO (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)))
  b1 = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  b2 : Seq N3 ιO⁻¹ (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))
  b2 = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  k1 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))
  k1 = ∘C N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) O')} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {ιO} {(cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)))} {ιO⁻¹} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))} b1 b2

  k2 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))))
  k2 = ∘assoc N3 {Ξ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))

  k3 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O)))
  k3 = ∘C N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(IO.ι𝕆 τ O)} {(IO.ι𝕆 τ O)} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O))} (seq-refl N3 {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O))
          (seq-sym N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))}
                   (∘assoc N3 {Ξ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))

  k4 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))) (IO.ι𝕆⁻¹ τ O)))
  k4 = ∘C N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(IO.ι𝕆 τ O)} {(IO.ι𝕆 τ O)} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))) (IO.ι𝕆⁻¹ τ O))} (seq-refl N3 {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O))
          (∘C N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} {(cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX))} {idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))} {(IO.ι𝕆⁻¹ τ O)} {(IO.ι𝕆⁻¹ τ O)}
              (χcχc N3 {Γ = ε N3 {d'}} {(IO.O' τ O)} {O'} eX (cv-sym N3 {Γ = ε N3 {d'}} {(IO.O' τ O)} {O'} eX))
              (seq-refl N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} (IO.ι𝕆⁻¹ τ O)))

  k5 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))) (IO.ι𝕆⁻¹ τ O))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O))
  k5 = ∘C N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(IO.ι𝕆 τ O)} {(IO.ι𝕆 τ O)} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))) (IO.ι𝕆⁻¹ τ O))} {(IO.ι𝕆⁻¹ τ O)} (seq-refl N3 {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O))
          (id∘ N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(ext N3 (ε N3 {d'}) (IO.O' τ O))} (IO.ι𝕆⁻¹ τ O))

  -- To FaceRestriction.Step25's round trip, spelled as it is there (implicits
  -- inferred).
  b3 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O)) (cm∘ N3 (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O))
  b3 = ((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                     ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }

  ιOιO⁻¹ : Seq N3 (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O)))
  ιOιO⁻¹ =
    seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹)} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} k1
      (seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) O')} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX))) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O)))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))))} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} k2
        (seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) O')} (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX) (IO.ι𝕆⁻¹ τ O))))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O)))} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} k3
          (seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (cm∘ N3 {Θ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (χc N3 {d'} {ε N3} {O'} {IO.O' τ O} (cv-sym N3 {Γ = ε N3 {d'}} {IO.O' τ O} {O'} eX)) (χc N3 {d'} {ε N3} {IO.O' τ O} {O'} eX)) (IO.ι𝕆⁻¹ τ O)))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))) (IO.ι𝕆⁻¹ τ O)))} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} k4
            (seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} (idm N3 (ext N3 (ε N3 {d'}) (IO.O' τ O))) (IO.ι𝕆⁻¹ τ O)))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O))} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} k5
              (seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) (IO.O' τ O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O))} {cm∘ N3 (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O)} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} b3
                (seq-trans N3 {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {cm∘ N3 (IO.ι𝕆 τ O) (IO.ι𝕆⁻¹ τ O)} {_} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))}
                           (IO.ι𝕆ι𝕆⁻¹ τ O)
                           (((record {} ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                                    ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })
                                    ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ })))))))

  module _ {Δ Γ : CTw N3 d} (f : CMap N3 Δ Γ) (a : CMap N3 Δ (ext N3 (ε N3) O)) where

    j1 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (ext N3 (ε N3 {d'}) O')} ιO⁻¹ (Rτm₃ a))) (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (Rτm₃ a))
    j1 = seq-sym N3 {Δ = (Rτ₃ Δ)} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (Rτm₃ a))} {(cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (ext N3 (ε N3 {d'}) O')} ιO⁻¹ (Rτm₃ a)))} (∘assoc N3 {Ξ = (Rτ₃ Δ)} {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹ (Rτm₃ a))

    j2 : Seq N3 (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (Rτm₃ a)) (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))) (Rτm₃ a))
    j2 = ∘C N3 {Θ = (Rτ₃ Δ)} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹)} {idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))} {(Rτm₃ a)} {(Rτm₃ a)} ιOιO⁻¹ (seq-refl N3 {Δ = (Rτ₃ Δ)} {(Rτ₃ (ext N3 (ε N3 {d}) O))} (Rτm₃ a))

    -- ιO ∘ (ιO⁻¹ ∘ Rτm a) ≈s Rτm a.
    hι : Seq N3 (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (ext N3 (ε N3 {d'}) O')} ιO⁻¹ (Rτm₃ a))) (Rτm₃ a)
    hι = seq-trans N3 {Δ = (Rτ₃ Δ)} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO (cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (ext N3 (ε N3 {d'}) O')} ιO⁻¹ (Rτm₃ a)))} {(cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (Rτm₃ a))} {(Rτm₃ a)} j1
           (seq-trans N3 {Δ = (Rτ₃ Δ)} {(Rτ₃ (ext N3 (ε N3 {d}) O))} {(cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (cm∘ N3 {Θ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Δ = (ext N3 (ε N3 {d'}) O')} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} ιO ιO⁻¹) (Rτm₃ a))} {(cm∘ N3 {Θ = (Rτ₃ Δ)} {Δ = (Rτ₃ (ext N3 (ε N3 {d}) O))} {Γ = (Rτ₃ (ext N3 (ε N3 {d}) O))} (idm N3 (Rτ₃ (ext N3 (ε N3 {d}) O))) (Rτm₃ a))} {(Rτm₃ a)} j2 (id∘ N3 {Δ = (Rτ₃ Δ)} {(Rτ₃ (ext N3 (ε N3 {d}) O))} (Rτm₃ a)))

    -- The pairing clause in the brief's form.
    rpmo : Seq N3 (Rτm₃ (pmo N3 O f a)) (cm∘ N3 (VO.ιo τ O O' eO Γ) (pmo N3 O' (Rτm₃ f) (cm∘ N3 ιO⁻¹ (Rτm₃ a))))
    rpmo = RPO.rpmoH τ O O' eO f a (cm∘ N3 ιO⁻¹ (Rτm₃ a)) hι
