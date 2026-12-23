{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The category of elements ∫F of a family graph F: an object is an object of
-- the graph with a label, and an arrow is an arrow with a path between
-- labels.
--
-- The pointwise cells of the Cayley side are the ordinary cells of ∫F
-- (Elements.Main), so statements about their four readings become statements
-- about one reading of the language, in ∫F.
--
-- For any graph H with a composition m, any F : H → Fam Q
-- (Q : Ob → ⊤ → Set), and any functoriality
-- witness φ, the category of elements has
--
--   objects   ∫Ob = Σ (a : Ob). Q a tt          (a simplex type and a
--             label);
--   homs      ∫H x y = Σ (u : H a b). F u ŵ ≡ ŵ' (a face, and a path from
--             the face of the label to the label:
--             CayleySide.PointwiseGeneric.PtHom at refl);
--   ∫m        (g , ǧ) ⊙ (f , f̌) = (g ⊙ f , H2 φ ŵ ∙ (ap (F g) f̌ ∙ ǧ)).
--
-- The second component is the pointwise composite of
-- Syntax.RelationalModel's compR (φ pasted by ap₂, at refl relational
-- values) with Evaluation.StrictLifts's compΩ (ap (u₂ tt) ť ∙ š), with the
-- trailing ap₂ at refl dropped; the first component is m on the nose, so the
-- projection ∫F → H is a strict functor (by refl).  ∫Hom is the type family
-- of hom-fibres over a fixed source hom.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.Graph where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Evaluation.StrictLifts using (PO)
import Cayley.Recursion.Step as RCo

-- Paths over, as transports (for the Σ-path decomposition).
POtrE : {A : Set} (P : A → Set) {a a' : A} (p : a ≡ a') (x : P a) (y : P a')
      → (tr P p x ≡ y) ≃ PO P p x y
POtrE P refl x y = ≃-refl

module El {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
          (Q : Ob → ⊤ → Set)
          (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
          (φ : (a b c : Ob) (g : H b c) (f : H a b)
             → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  -- Pointwise application of a path of functions
  -- (CayleySide.PointwiseGeneric's H2).
  H2 : {a b : Ob} {u v : RCo.Fam Ob Q a b} → u ≡ v → (ŵ : Q a tt) → u tt ŵ ≡ v tt ŵ
  H2 r ŵ = happly (happly r tt) ŵ

  -- Objects: a source object with a label.
  ∫Ob : Set
  ∫Ob = Σ Ob (λ a → Q a tt)

  -- The hom-fibre over a source hom u : a → b, between labels.
  ∫Hom : {a b : Ob} → H a b → Q a tt → Q b tt → Set
  ∫Hom {a} {b} u ŵ ŵ' = F a b u tt ŵ ≡ ŵ'

  -- Homs: a source hom with a path from the face of the label to the label.
  ∫H : ∫Ob → ∫Ob → Set
  ∫H x y = Σ (H (fst x) (fst y)) (λ u → ∫Hom u (snd x) (snd y))

  -- The fibre component of a composite.
  ∫c : {a b c : Ob} (g : H b c) (f : H a b) {ŵa : Q a tt} {ŵb : Q b tt} {ŵc : Q c tt}
     → ∫Hom g ŵb ŵc → ∫Hom f ŵa ŵb → ∫Hom (m a b c g f) ŵa ŵc
  ∫c {a} {b} {c} g f {ŵa} ǧ f̌ = H2 (φ a b c g f) ŵa ∙ (ap (F b c g tt) f̌ ∙ ǧ)

  -- Composition.
  ∫m : (x y z : ∫Ob) → ∫H y z → ∫H x y → ∫H x z
  ∫m x y z g f = m (fst x) (fst y) (fst z) (fst g) (fst f) , ∫c (fst g) (fst f) (snd g) (snd f)
