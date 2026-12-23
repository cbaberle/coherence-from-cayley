{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Moving the edges of a triangle to the triangle's own vertices commutes
-- with composition in the naturality relation.
--
-- The letter tower's triangle label (Letters.Base.L2) reads its boundary's
-- edge letters through Pkg.coeE (01, 12) and Pkg.coeC ∘ coeE (02).
-- HomT's compT composes those readings with NatI's compN of the moved
-- packages; the boundary composite (Composition.Step02.bcomp2) composes the
-- native edge letters with compN of the edge's own package and then
-- coerces along DB.  The two agree by naturality of the coercions in
-- compN:
--
--   natE    coeE of a composite (coerced along any path of its vertex
--           letters, given as a path in the total space of the edge
--           relation) is compN of the moved package at coeE of the inputs;
--   natC    the same for coeC (the 02 edge's map against ι₂ ∘ ι₁);
--   tcv     a coercion along a path of boundaries, read in the total
--           space of the letters and the edge relation;
--   triCoe  a ternary relation moved along paths of its three edges.
--
-- Every lemma is proved by J (outer K for the composite's vertex-letter
-- path, which is unrelated to the one coeE carries).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Composition.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)

triCoe : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (T : Tri A₁₂ A₂₃ A₁₃)
         {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {h h' : A₁₂ a₁ a₂} {k k' : A₂₃ a₂ a₃} {l l' : A₁₃ a₁ a₃}
       → h ≡ᶠ h' → k ≡ᶠ k' → l ≡ᶠ l' → T a₁ a₂ a₃ h k l → T a₁ a₂ a₃ h' k' l'
triCoe T reflᶠ reflᶠ reflᶠ t = t

tcv : {B K₀ K₁ : Set} {G : K₀ → K₁ → Set} (v₀ : B → K₀) (v₁ : B → K₁) {r r' : B} (D : r ≡ᶠ r') (z : G (v₀ r) (v₁ r))
    → _≡ᶠ_ {A = Σ K₀ (λ k₀ → Σ K₁ (λ k₁ → G k₀ k₁))} (v₀ r' , v₁ r' , coeᶠ (apᶠ (λ b → G (v₀ b) (v₁ b)) D) z) (v₀ r , v₁ r , z)
tcv v₀ v₁ reflᶠ z = reflᶠ

module NatP {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
            (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where

  open Pkg Xf Hf mf

  natE : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι) (Sm : Clo i j ι S)
         {a₀ b₀ c₀ : Xf i'} {a₁ b₁ c₁ : Xf j'} {a₀' b₀' c₀' : Xf i} {a₁' b₁' c₁' : Xf j}
         (pa₀ : trᵉ Xf e₀ a₀ ≡ᶠ a₀') (pb₀ : trᵉ Xf e₀ b₀ ≡ᶠ b₀') (pc₀ : trᵉ Xf e₀ c₀ ≡ᶠ c₀')
         (pa₁ : trᵉ Xf e₁ a₁ ≡ᶠ a₁') (pb₁ : trᵉ Xf e₁ b₁ ≡ᶠ b₁') (pc₁ : trᵉ Xf e₁ c₁ ≡ᶠ c₁')
         (qa : ι a₀' ≡ a₁') (qb : ι b₀' ≡ b₁') (qc : ι c₀' ≡ c₁')
         {s₀ : Hf i' b₀ c₀} {s₁ : Hf j' b₁ c₁} {t₀ : Hf i' a₀ b₀} {t₁ : Hf j' a₁ b₁}
         {s₀' : Hf i b₀' c₀'} {s₁' : Hf j b₁' c₁'} {t₀' : Hf i a₀' b₀'} {t₁' : Hf j a₁' b₁'}
         (Ps₀ : trH e₀ pb₀ pc₀ s₀ ≡ᶠ s₀') (Ps₁ : trH e₁ pb₁ pc₁ s₁ ≡ᶠ s₁')
         (Pt₀ : trH e₀ pa₀ pb₀ t₀ ≡ᶠ t₀') (Pt₁ : trH e₁ pa₁ pb₁ t₁ ≡ᶠ t₁')
         (h₂₃ : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qb qc s₀' s₁')
         (h₁₂ : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qa qb t₀' t₁')
         {k₀ : Hf i a₀' c₀'} {k₁ : Hf j a₁' c₁'}
         (PK₀ : trH e₀ pa₀ pc₀ (mf i' a₀ b₀ c₀ s₀ t₀) ≡ᶠ k₀) (PK₁ : trH e₁ pa₁ pc₁ (mf j' a₁ b₁ c₁ s₁ t₁) ≡ᶠ k₁)
         {Y : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qa qc k₀ k₁}
       → _≡ᶠ_ {A = Σ (Hf i a₀' c₀') (λ k → Σ (Hf j a₁' c₁') (λ k' → NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qa qc k k'))}
              (k₀ , k₁ , Y)
              (mf i a₀' b₀' c₀' s₀' t₀' , mf j a₁' b₁' c₁' s₁' t₁' , NatI.compN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qa qb qc h₂₃ h₁₂)
       → NatI.compN (trι e₀ e₁ ι) (Hf i') (Hf j') (mf i') (mf j') (trS e₀ e₁ ι S) (trSm e₀ e₁ ι S Sm)
                    (trp e₀ e₁ ι pa₀ pa₁ qa) (trp e₀ e₁ ι pb₀ pb₁ qb) (trp e₀ e₁ ι pc₀ pc₁ qc)
                    (coeE e₀ e₁ ι S Sm pb₀ pc₀ pb₁ pc₁ qb qc Ps₀ Ps₁ h₂₃) (coeE e₀ e₁ ι S Sm pa₀ pb₀ pa₁ pb₁ qa qb Pt₀ Pt₁ h₁₂)
         ≡ᶠ coeE e₀ e₁ ι S Sm pa₀ pc₀ pa₁ pc₁ qa qc PK₀ PK₁ Y
  natE reflᵉ reflᵉ ι S Sm reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ qa qb qc reflᶠ reflᶠ reflᶠ reflᶠ h₂₃ h₁₂ reflᶠ reflᶠ reflᶠ = reflᶠ

  natC : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) (Sm : Clo i j ι S)
         {a₀ b₀ c₀ : Xf i} {a₁ b₁ c₁ : Xf j} (qa : ι a₀ ≡ a₁) (qb : ι b₀ ≡ b₁) (qc : ι c₀ ≡ c₁)
         {s₀ : Hf i b₀ c₀} {s₁ : Hf j b₁ c₁} {t₀ : Hf i a₀ b₀} {t₁ : Hf j a₁ b₁}
         (h₂₃ : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qb qc s₀ s₁)
         (h₁₂ : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qa qb t₀ t₁)
       → NatI.compN ι' (Hf i) (Hf j) (mf i) (mf j) (trSc E S) (trSmc E S Sm) (trpc E qa) (trpc E qb) (trpc E qc)
                    (coeC E S Sm qb qc h₂₃) (coeC E S Sm qa qb h₁₂)
         ≡ᶠ coeC E S Sm qa qc (NatI.compN ι (Hf i) (Hf j) (mf i) (mf j) S Sm qa qb qc h₂₃ h₁₂)
  natC reflᶠ S Sm qa qb qc h₂₃ h₁₂ = reflᶠ
