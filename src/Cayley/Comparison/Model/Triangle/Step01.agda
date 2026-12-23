{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The hypothesis on composition at the triangle: the label of a composite of
-- two terms is the ternary relation's composition of their labels.
--
--   compˢ     composition over semantic data at d = 2: the model's comp
--             paired with μ₁ μ₂ μ₃ at the vertices, NatI's compN at the
--             edges and NatTri's compT at the triangle (Triangles.Main's
--             clause for comp);
--   CompLab2  the hypothesis on the model's composition family at the
--             triangle, restated over semantic data: the
--             triangle label of compˢ comp a b c s t at a closure (s₀ ,
--             x) is HomT's compT of the triangle labels of s and t at the
--             model's object labels of a, b, c there,
--
--               Tm2 (compˢ comp a b c s t) s₀ x
--               ≅ᶠ compT _ _ _ (snd (Sm2 (toSub a) s₀ x))
--                        _ _ _ (snd (Sm2 (toSub b) s₀ x))
--                        _ _ _ (snd (Sm2 (toSub c) s₀ x)) (Tm2 s s₀ x)
--                        (Tm2 t s₀ x).
--
--             The actual composition satisfies it up to its coercions
--             (Letters.TriangleComposition.Main), hence the
--             heterogeneous ≅ᶠ;
--   compTC    a congruence for compT in all its arguments (objects,
--             edge paths, object triangles, letters, edge letters,
--             triangle letters).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.Step01 where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Generic
open import Cayley.Comparison.Model.Triangle.Statement

module FL2Cmp {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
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

  ----------------------------------------------------------------------
  -- Composition over semantic data.

  compˢ : (comp : M.CompTy) {Γ : Cx} (a b c : ObjS Γ) → TmS Γ (homˢ b c) → TmS Γ (homˢ a b) → TmS Γ (homˢ a c)
  compˢ comp {Γ} a b c s t =
    tmˢ (comp {cM Γ} (oM a) (oM b) (oM c) (mM s) (mM t))
        (λ γ → μ₁ (o₁ a γ) (o₁ b γ) (o₁ c γ) (m₁ s γ) (m₁ t γ))
        (λ γ → μ₂ (o₂ a γ) (o₂ b γ) (o₂ c γ) (m₂ s γ) (m₂ t γ))
        (λ γ → μ₃ (o₃ a γ) (o₃ b γ) (o₃ c γ) (m₃ s γ) (m₃ t γ))
        (λ γ₁ γ₂ γᵣ → HT.N₁₂.compN (o₁₂ a γ₁ γ₂ γᵣ) (o₁₂ b γ₁ γ₂ γᵣ) (o₁₂ c γ₁ γ₂ γᵣ) (m₁₂ s γ₁ γ₂ γᵣ) (m₁₂ t γ₁ γ₂ γᵣ))
        (λ γ₁ γ₂ γᵣ → HT.N₂₃.compN (o₂₃ a γ₁ γ₂ γᵣ) (o₂₃ b γ₁ γ₂ γᵣ) (o₂₃ c γ₁ γ₂ γᵣ) (m₂₃ s γ₁ γ₂ γᵣ) (m₂₃ t γ₁ γ₂ γᵣ))
        (λ γ₁ γ₂ γᵣ → HT.N₁₃.compN (o₁₃ a γ₁ γ₂ γᵣ) (o₁₃ b γ₁ γ₂ γᵣ) (o₁₃ c γ₁ γ₂ γᵣ) (m₁₃ s γ₁ γ₂ γᵣ) (m₁₃ t γ₁ γ₂ γᵣ))
        (λ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ →
           HT.compT (o₁₂ a γ₁ γ₂ γ₁₂) (o₂₃ a γ₂ γ₃ γ₂₃) (o₁₃ a γ₁ γ₃ γ₁₃) (oT a γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)
                    (o₁₂ b γ₁ γ₂ γ₁₂) (o₂₃ b γ₂ γ₃ γ₂₃) (o₁₃ b γ₁ γ₃ γ₁₃) (oT b γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)
                    (o₁₂ c γ₁ γ₂ γ₁₂) (o₂₃ c γ₂ γ₃ γ₂₃) (o₁₃ c γ₁ γ₃ γ₁₃) (oT c γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ)
                    (mT s γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ) (mT t γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ γᵀ))

  ----------------------------------------------------------------------
  -- The hypothesis at the triangle, over semantic data.

  record CompLab2 (comp : M.CompTy) : SSet₁ where
    field
      ct : {Γ : Cx} (a b c : ObjS Γ) (s : TmS Γ (homˢ b c)) (t : TmS Γ (homˢ a b)) (s₀ : C2s Γ) (x : C2x Γ s₀)
         → Tm2 (compˢ comp a b c s t) s₀ x
           ≅ᶠ HT.compT _ _ _ (snd (Sm2 (toSub a) s₀ x)) _ _ _ (snd (Sm2 (toSub b) s₀ x)) _ _ _ (snd (Sm2 (toSub c) s₀ x))
                       (Tm2 s s₀ x) (Tm2 t s₀ x)
  open CompLab2 public

  ----------------------------------------------------------------------
  -- compT at related arguments.

  compTC : {a₁ b₁ c₁ a₁' b₁' c₁' : Ob₁} {a₂ b₂ c₂ a₂' b₂' c₂' : Ob₂} {a₃ b₃ c₃ a₃' b₃' c₃' : Ob₃}
         → a₁ ≡ᶠ a₁' → b₁ ≡ᶠ b₁' → c₁ ≡ᶠ c₁' → a₂ ≡ᶠ a₂' → b₂ ≡ᶠ b₂' → c₂ ≡ᶠ c₂' → a₃ ≡ᶠ a₃' → b₃ ≡ᶠ b₃' → c₃ ≡ᶠ c₃'
         → {pa₁₂ : ι₁ a₁ ≡ a₂} {pa₁₂' : ι₁ a₁' ≡ a₂'} → pa₁₂ ≅ᶠ pa₁₂'
         → {pa₂₃ : ι₂ a₂ ≡ a₃} {pa₂₃' : ι₂ a₂' ≡ a₃'} → pa₂₃ ≅ᶠ pa₂₃'
         → {pa₁₃ : ι₂ (ι₁ a₁) ≡ a₃} {pa₁₃' : ι₂ (ι₁ a₁') ≡ a₃'} → pa₁₃ ≅ᶠ pa₁₃'
         → {paᵀ : TriO pa₁₂ pa₂₃ pa₁₃} {paᵀ' : TriO pa₁₂' pa₂₃' pa₁₃'} → paᵀ ≅ᶠ paᵀ'
         → {pb₁₂ : ι₁ b₁ ≡ b₂} {pb₁₂' : ι₁ b₁' ≡ b₂'} → pb₁₂ ≅ᶠ pb₁₂'
         → {pb₂₃ : ι₂ b₂ ≡ b₃} {pb₂₃' : ι₂ b₂' ≡ b₃'} → pb₂₃ ≅ᶠ pb₂₃'
         → {pb₁₃ : ι₂ (ι₁ b₁) ≡ b₃} {pb₁₃' : ι₂ (ι₁ b₁') ≡ b₃'} → pb₁₃ ≅ᶠ pb₁₃'
         → {pbᵀ : TriO pb₁₂ pb₂₃ pb₁₃} {pbᵀ' : TriO pb₁₂' pb₂₃' pb₁₃'} → pbᵀ ≅ᶠ pbᵀ'
         → {pc₁₂ : ι₁ c₁ ≡ c₂} {pc₁₂' : ι₁ c₁' ≡ c₂'} → pc₁₂ ≅ᶠ pc₁₂'
         → {pc₂₃ : ι₂ c₂ ≡ c₃} {pc₂₃' : ι₂ c₂' ≡ c₃'} → pc₂₃ ≅ᶠ pc₂₃'
         → {pc₁₃ : ι₂ (ι₁ c₁) ≡ c₃} {pc₁₃' : ι₂ (ι₁ c₁') ≡ c₃'} → pc₁₃ ≅ᶠ pc₁₃'
         → {pcᵀ : TriO pc₁₂ pc₂₃ pc₁₃} {pcᵀ' : TriO pc₁₂' pc₂₃' pc₁₃'} → pcᵀ ≅ᶠ pcᵀ'
         → {s₁ : H₁ b₁ c₁} {s₁' : H₁ b₁' c₁'} → s₁ ≅ᶠ s₁' → {s₂ : H₂ b₂ c₂} {s₂' : H₂ b₂' c₂'} → s₂ ≅ᶠ s₂'
         → {s₃ : H₃ b₃ c₃} {s₃' : H₃ b₃' c₃'} → s₃ ≅ᶠ s₃'
         → {t₁ : H₁ a₁ b₁} {t₁' : H₁ a₁' b₁'} → t₁ ≅ᶠ t₁' → {t₂ : H₂ a₂ b₂} {t₂' : H₂ a₂' b₂'} → t₂ ≅ᶠ t₂'
         → {t₃ : H₃ a₃ b₃} {t₃' : H₃ a₃' b₃'} → t₃ ≅ᶠ t₃'
         → {s₁₂ : HT.N₁₂.homN pb₁₂ pc₁₂ s₁ s₂} {s₁₂' : HT.N₁₂.homN pb₁₂' pc₁₂' s₁' s₂'} → s₁₂ ≅ᶠ s₁₂'
         → {s₂₃ : HT.N₂₃.homN pb₂₃ pc₂₃ s₂ s₃} {s₂₃' : HT.N₂₃.homN pb₂₃' pc₂₃' s₂' s₃'} → s₂₃ ≅ᶠ s₂₃'
         → {s₁₃ : HT.N₁₃.homN pb₁₃ pc₁₃ s₁ s₃} {s₁₃' : HT.N₁₃.homN pb₁₃' pc₁₃' s₁' s₃'} → s₁₃ ≅ᶠ s₁₃'
         → {t₁₂ : HT.N₁₂.homN pa₁₂ pb₁₂ t₁ t₂} {t₁₂' : HT.N₁₂.homN pa₁₂' pb₁₂' t₁' t₂'} → t₁₂ ≅ᶠ t₁₂'
         → {t₂₃ : HT.N₂₃.homN pa₂₃ pb₂₃ t₂ t₃} {t₂₃' : HT.N₂₃.homN pa₂₃' pb₂₃' t₂' t₃'} → t₂₃ ≅ᶠ t₂₃'
         → {t₁₃ : HT.N₁₃.homN pa₁₃ pb₁₃ t₁ t₃} {t₁₃' : HT.N₁₃.homN pa₁₃' pb₁₃' t₁' t₃'} → t₁₃ ≅ᶠ t₁₃'
         → {sᵀ : HT.homT pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃}
           {sᵀ' : HT.homT pb₁₂' pb₂₃' pb₁₃' pbᵀ' pc₁₂' pc₂₃' pc₁₃' pcᵀ' s₁' s₂' s₃' s₁₂' s₂₃' s₁₃'} → sᵀ ≅ᶠ sᵀ'
         → {tᵀ : HT.homT pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ t₁ t₂ t₃ t₁₂ t₂₃ t₁₃}
           {tᵀ' : HT.homT pa₁₂' pa₂₃' pa₁₃' paᵀ' pb₁₂' pb₂₃' pb₁₃' pbᵀ' t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'} → tᵀ ≅ᶠ tᵀ'
         → HT.compT pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ sᵀ tᵀ
           ≅ᶠ HT.compT pa₁₂' pa₂₃' pa₁₃' paᵀ' pb₁₂' pb₂₃' pb₁₃' pbᵀ' pc₁₂' pc₂₃' pc₁₃' pcᵀ' sᵀ' tᵀ'
  compTC reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
         (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ
