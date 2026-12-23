{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Every term, read over the category of elements, agrees with its four
-- readings on the Cayley side: source, target, relational, and strict lift.
--
-- We call the relation between the five readings the bridge, and write 𝔅.
--
-- For a family graph F : H → Fam Q (Q : Ob → ⊤ → Set, one base world)
-- with functoriality φ, the interpretation at the category of elements
-- ∫F (Elements.Graph.El; I∫ = Interp ∫H ∫m) is related to the Cayley side's
-- four readings at once: the source I₁ = Interp H m, the strict target I₂ =
-- Interp (Fam Q) famcomp, the relational model along F
-- (Syntax.RelationalModel) and the Cayley lifts Ω at the worlds Q – tt
-- (Evaluation.StrictLifts.OmegaF).  A value is related in five components
-- (Elements.Generic):
--
--   𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω             related points (ΣB, ΣBo);
--   𝔅T A g a∫ a₁ a₂ aᵣ aω           related values:
--     hom c d  u∫ ≡ (u₁ , H2 uᵣ ĉ ∙ ǔ), at refl object paths (homB):
--              the ∫-hom is the source hom with the pointwise reading of
--              its relational value and lift
--              (CayleySide.PointwiseGeneric.PtHomE's forward map);
--     Id, IdV  paths over the five paths (PO5), between the fundamental
--              lemma at the two ends;
--     Π, Πo    related arguments (objects: o∫ ≡ (o₂ , ô)) to related
--              results;
--   𝔅o x g : I∫ x ≡ (I₂ x , Ω x)      objects;
--   𝔅S σ, 𝔅t t                      the fundamental lemma; s · t by
--              compB (H2 φ against H2 (φ ∙ refl): ∙-unitʳ), Jc by JB;
--   𝔅oL, 𝔅≈, 𝔅≈s, 𝔅≈t               objects along substitution and the
--              conversions, by Elements.Generic's generic lemmas, with every
--              model's equalities as arguments.
--
-- No translation is read: every term is related by the fundamental
-- lemma, every conversion by outer K.  The clauses follow
-- Naturality.Relation (and so Syntax.RelationalModel) one for one.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Elements.Relation where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (PredF ; px ; hapΩ ; TmΩ ; coeTΩ ; ObΩ ; coeOΩ ; module OmegaF)
open import Cayley.Foundations.Prelude using (_∙_ ; ap)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.Elements.Graph using (module El)
open import Cayley.Comparison.Naturality.Elements.Generic
open import Cayley.Comparison.Naturality.Elements.J using (JNB)

module Bridge {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
              (Q : Ob → ⊤ → Set)
              (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
              (φ : (a b c : Ob) (g : H b c) (f : H a b)
                 → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open Syntax
  open El H m Q F φ public using (∫Ob ; ∫H ; ∫m ; ∫c ; H2)
  module I∫ = Interp ∫H ∫m
  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ public
  module Ω = OmegaF Q tt
  open Ω using (ΩC ; ΩT ; Ωo ; ΩS ; Ωt ; ΩoL ; Ω≈ ; Ω≈s ; Ω≈t ; compΩ)
  open Obj5 {Ob} (λ o → Q o tt) public hiding (∫Ob)

  Fam : Ob → Ob → Set
  Fam = RCo.Fam Ob Q

  ----------------------------------------------------------------------
  -- hom: the ∫-hom is the source hom with the pointwise reading of its
  -- relational value and Ω lift.

  homB : {c∫ d∫ : ∫Ob} {c₁ c₂ d₁ d₂ : Ob} {ĉ : Q c₂ tt} {d̂ : Q d₂ tt}
         (cᵣ : c₁ ≡ c₂) (cb : BO c∫ c₁ c₂ cᵣ ĉ) (dᵣ : d₁ ≡ d₂) (db : BO d∫ d₁ d₂ dᵣ d̂)
       → ∫H c∫ d∫ → (u₁ : H c₁ d₁) (u₂ : Fam c₂ d₂) → homR cᵣ dᵣ u₁ u₂ → u₂ tt ĉ ≡ d̂ → Set
  homB {ĉ = ĉ} refl refl refl refl u∫ u₁ u₂ uᵣ ǔ = u∫ ≡ (u₁ , H2 uᵣ ĉ ∙ ǔ)

  -- The composite: φ against φ ∙ ap₂ famcomp refl refl.
  private
    pairE : {c d : Ob} {ĉ : Q c tt} {d̂ : Q d tt} (u : H c d) {p p' : F c d u tt ĉ ≡ d̂}
          → p ≡ p' → _≡_ {A = ∫H (c , ĉ) (d , d̂)} (u , p) (u , p')
    pairE u refl = refl

    H2∙r : {a c : Ob} {U V : Fam a c} (r : U ≡ V) (ŵ : Q a tt) {d̂ : Q c tt} (X : V tt ŵ ≡ d̂)
         → H2 r ŵ ∙ X ≡ H2 (r ∙ refl) ŵ ∙ X
    H2∙r refl ŵ X = refl

  compB : {a∫ b∫ c∫ : ∫Ob} {a₁ a₂ b₁ b₂ c₁ c₂ : Ob} {â : Q a₂ tt} {b̂ : Q b₂ tt} {ĉ : Q c₂ tt}
          (aᵣ : a₁ ≡ a₂) (ab : BO a∫ a₁ a₂ aᵣ â) (bᵣ : b₁ ≡ b₂) (bb : BO b∫ b₁ b₂ bᵣ b̂)
          (cᵣ : c₁ ≡ c₂) (cb : BO c∫ c₁ c₂ cᵣ ĉ)
          {s∫ : ∫H b∫ c∫} {s₁ : H b₁ c₁} {s₂ : Fam b₂ c₂} {sᵣ : homR bᵣ cᵣ s₁ s₂} {š : s₂ tt b̂ ≡ ĉ}
          {t∫ : ∫H a∫ b∫} {t₁ : H a₁ b₁} {t₂ : Fam a₂ b₂} {tᵣ : homR aᵣ bᵣ t₁ t₂} {ť : t₂ tt â ≡ b̂}
        → homB bᵣ bb cᵣ cb s∫ s₁ s₂ sᵣ š → homB aᵣ ab bᵣ bb t∫ t₁ t₂ tᵣ ť
        → homB aᵣ ab cᵣ cb (∫m a∫ b∫ c∫ s∫ t∫) (m a₁ b₁ c₁ s₁ t₁) (RCo.famcomp Ob Q a₂ b₂ c₂ s₂ t₂)
               (compR aᵣ bᵣ cᵣ sᵣ tᵣ) (compΩ s₂ t₂ ť š)
  compB {a₂ = a} {b₂ = b} {c₂ = c} {â} refl refl refl refl refl refl {s₁ = s₁} {sᵣ = refl} {š} {t₁ = t₁} {tᵣ = refl} {ť} refl refl =
    pairE (m a b c s₁ t₁) (H2∙r (φ a b c s₁ t₁) â (ap (F b c s₁ tt) ť ∙ š))

  ----------------------------------------------------------------------
  -- hom along object substitution, and the composite along conversions
  -- and substitution.

  module _ {X∫ X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} {X𝔅 : B5 X∫ X₁ X₂ Xᵣ Xω} where

    hsB : {fa∫ ga∫ fb∫ gb∫ : X∫ → ∫Ob} {fa₁ ga₁ fb₁ gb₁ : X₁ → Ob} {fa₂ ga₂ fb₂ gb₂ : X₂ → Ob}
          (pa∫ : fa∫ ≡ᶠ ga∫) (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pb∫ : fb∫ ≡ᶠ gb∫) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂)
          {uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {vaᵣ : ObR {Xᵣ = Xᵣ} ga₁ ga₂} {ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {vbᵣ : ObR {Xᵣ = Xᵣ} gb₁ gb₂}
          (Uaᵣ : coeO pa₁ pa₂ uaᵣ ≡ᶠ vaᵣ) (Ubᵣ : coeO pb₁ pb₂ ubᵣ ≡ᶠ vbᵣ)
          {uaω : ObΩ (λ o → Q o tt) {Xω = Xω} fa₂} {vaω : ObΩ (λ o → Q o tt) {Xω = Xω} ga₂}
          {ubω : ObΩ (λ o → Q o tt) {Xω = Xω} fb₂} {vbω : ObΩ (λ o → Q o tt) {Xω = Xω} gb₂}
          (Uaω : coeOΩ (λ o → Q o tt) pa₂ uaω ≡ᶠ vaω) (Ubω : coeOΩ (λ o → Q o tt) pb₂ ubω ≡ᶠ vbω)
          {ua𝔅 : ObB X𝔅 fa∫ fa₁ fa₂ uaᵣ uaω} {va𝔅 : ObB X𝔅 ga∫ ga₁ ga₂ vaᵣ vaω}
          {ub𝔅 : ObB X𝔅 fb∫ fb₁ fb₂ ubᵣ ubω} {vb𝔅 : ObB X𝔅 gb∫ gb₁ gb₂ vbᵣ vbω}
          (Ua𝔅 : coeOB pa∫ pa₁ pa₂ Uaᵣ Uaω ua𝔅 ≡ᶠ va𝔅) (Ub𝔅 : coeOB pb∫ pb₁ pb₂ Ubᵣ Ubω ub𝔅 ≡ᶠ vb𝔅)
          (P∫ : (λ x → ∫H (fa∫ x) (fb∫ x)) ≡ᶠ (λ x → ∫H (ga∫ x) (gb∫ x)))
          (P₁ : (λ x → H (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gb₁ x)))
          (P₂ : (λ x → Fam (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → Fam (ga₂ x) (gb₂ x)))
          (Pᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa₁ x) (fb₁ x)) (λ x → Fam (fa₂ x) (fb₂ x))}
                     (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) (rx P₁ P₂ (λ x₁ x₂ xᵣ → homR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ))))
          (Pω : _≡ᶠ_ {A = PredF Xω (λ x → Fam (fa₂ x) (fb₂ x))}
                     (λ x w u → u tt (uaω x w) ≡ ubω x w) (px P₂ (λ x w u → u tt (vaω x w) ≡ vbω x w)))
        → _≡ᶠ_ {A = RelB X𝔅 (λ x → ∫H (fa∫ x) (fb∫ x)) (λ x → H (fa₁ x) (fb₁ x)) (λ x → Fam (fa₂ x) (fb₂ x))
                        (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) (λ x w u → u tt (uaω x w) ≡ ubω x w)}
               (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
               (rxB P∫ P₁ P₂ Pᵣ Pω
                    (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (vaᵣ x₁ x₂ xᵣ) (va𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (vbᵣ x₁ x₂ xᵣ) (vb𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)))
    hsB reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    ·CB : {fa∫ fb∫ fc∫ : X∫ → ∫Ob} {fa₁ fb₁ fc₁ : X₁ → Ob} {fa₂ fb₂ fc₂ : X₂ → Ob}
          (uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂) (ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂) (ucᵣ : ObR {Xᵣ = Xᵣ} fc₁ fc₂)
          (uaω : ObΩ (λ o → Q o tt) {Xω = Xω} fa₂) (ubω : ObΩ (λ o → Q o tt) {Xω = Xω} fb₂) (ucω : ObΩ (λ o → Q o tt) {Xω = Xω} fc₂)
          (ua𝔅 : ObB X𝔅 fa∫ fa₁ fa₂ uaᵣ uaω) (ub𝔅 : ObB X𝔅 fb∫ fb₁ fb₂ ubᵣ ubω) (uc𝔅 : ObB X𝔅 fc∫ fc₁ fc₂ ucᵣ ucω)
          {s∫ s∫' : (x : X∫) → ∫H (fb∫ x) (fc∫ x)} {s₁ s₁' : (x : X₁) → H (fb₁ x) (fc₁ x)} {s₂ s₂' : (x : X₂) → Fam (fb₂ x) (fc₂ x)}
          (S∫ : s∫ ≡ᶠ s∫') (S₁ : s₁ ≡ᶠ s₁') (S₂ : s₂ ≡ᶠ s₂')
          {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) s₁ s₂}
          {sᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) s₁' s₂'}
          (Sᵣ : coeT {R = λ x₁ x₂ xᵣ → homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)} S₁ S₂ sᵣ ≡ᶠ sᵣ')
          {sω : TmΩ Xω (λ x w u → u tt (ubω x w) ≡ ucω x w) s₂} {sω' : TmΩ Xω (λ x w u → u tt (ubω x w) ≡ ucω x w) s₂'}
          (Sω : coeTΩ {P = λ x w u → u tt (ubω x w) ≡ ucω x w} S₂ sω ≡ᶠ sω')
          {s𝔅 : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                   s∫ s₁ s₂ sᵣ sω}
          {s𝔅' : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                    s∫' s₁' s₂' sᵣ' sω'}
          (S𝔅 : coeTB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                      S∫ S₁ S₂ Sᵣ Sω s𝔅 ≡ᶠ s𝔅')
          {t∫ t∫' : (x : X∫) → ∫H (fa∫ x) (fb∫ x)} {t₁ t₁' : (x : X₁) → H (fa₁ x) (fb₁ x)} {t₂ t₂' : (x : X₂) → Fam (fa₂ x) (fb₂ x)}
          (T∫ : t∫ ≡ᶠ t∫') (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
          {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) t₁ t₂}
          {tᵣ' : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) t₁' t₂'}
          (Tᵣ : coeT {R = λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)} T₁ T₂ tᵣ ≡ᶠ tᵣ')
          {tω : TmΩ Xω (λ x w u → u tt (uaω x w) ≡ ubω x w) t₂} {tω' : TmΩ Xω (λ x w u → u tt (uaω x w) ≡ ubω x w) t₂'}
          (Tω : coeTΩ {P = λ x w u → u tt (uaω x w) ≡ ubω x w} T₂ tω ≡ᶠ tω')
          {t𝔅 : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                   t∫ t₁ t₂ tᵣ tω}
          {t𝔅' : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                    t∫' t₁' t₂' tᵣ' tω'}
          (T𝔅 : coeTB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                      T∫ T₁ T₂ Tᵣ Tω t𝔅 ≡ᶠ t𝔅')
          (W∫ : (λ γ → ∫m (fa∫ γ) (fb∫ γ) (fc∫ γ) (s∫ γ) (t∫ γ)) ≡ᶠ (λ γ → ∫m (fa∫ γ) (fb∫ γ) (fc∫ γ) (s∫' γ) (t∫' γ)))
          (W₁ : (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ)) ≡ᶠ (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁' γ) (t₁' γ)))
          (W₂ : (λ γ → RCo.famcomp Ob Q (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ))
                ≡ᶠ (λ γ → RCo.famcomp Ob Q (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂' γ) (t₂' γ)))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)} W₁ W₂
                     (λ x₁ x₂ xᵣ → compR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ) (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → compR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ) (sᵣ' x₁ x₂ xᵣ) (tᵣ' x₁ x₂ xᵣ)))
          (Wω : coeTΩ {Xω = Xω} {P = λ x w u → u tt (uaω x w) ≡ ucω x w} W₂
                      (λ x w → compΩ (s₂ x) (t₂ x) (tω x w) (sω x w)) ≡ᶠ (λ x w → compΩ (s₂' x) (t₂' x) (tω' x w) (sω' x w)))
        → coeTB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                W∫ W₁ W₂ Wᵣ Wω
                (λ x∫ x₁ x₂ xᵣ xω x𝔅 → compB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
                                             (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
          ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 → compB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
                                               (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (s𝔅' x∫ x₁ x₂ xᵣ xω x𝔅) (t𝔅' x∫ x₁ x₂ xᵣ xω x𝔅))
    ·CB uaᵣ ubᵣ ucᵣ uaω ubω ucω ua𝔅 ub𝔅 uc𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
        reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    ·[]B : {fa∫ ga∫ fb∫ gb∫ fc∫ gc∫ : X∫ → ∫Ob} {fa₁ ga₁ fb₁ gb₁ fc₁ gc₁ : X₁ → Ob} {fa₂ ga₂ fb₂ gb₂ fc₂ gc₂ : X₂ → Ob}
           (pa∫ : fa∫ ≡ᶠ ga∫) (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pb∫ : fb∫ ≡ᶠ gb∫) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂)
           (pc∫ : fc∫ ≡ᶠ gc∫) (pc₁ : fc₁ ≡ᶠ gc₁) (pc₂ : fc₂ ≡ᶠ gc₂)
           {uaᵣ : ObR {Xᵣ = Xᵣ} fa₁ fa₂} {vaᵣ : ObR {Xᵣ = Xᵣ} ga₁ ga₂} {ubᵣ : ObR {Xᵣ = Xᵣ} fb₁ fb₂} {vbᵣ : ObR {Xᵣ = Xᵣ} gb₁ gb₂}
           {ucᵣ : ObR {Xᵣ = Xᵣ} fc₁ fc₂} {vcᵣ : ObR {Xᵣ = Xᵣ} gc₁ gc₂}
           (Uaᵣ : coeO pa₁ pa₂ uaᵣ ≡ᶠ vaᵣ) (Ubᵣ : coeO pb₁ pb₂ ubᵣ ≡ᶠ vbᵣ) (Ucᵣ : coeO pc₁ pc₂ ucᵣ ≡ᶠ vcᵣ)
           {uaω : ObΩ (λ o → Q o tt) {Xω = Xω} fa₂} {vaω : ObΩ (λ o → Q o tt) {Xω = Xω} ga₂}
           {ubω : ObΩ (λ o → Q o tt) {Xω = Xω} fb₂} {vbω : ObΩ (λ o → Q o tt) {Xω = Xω} gb₂}
           {ucω : ObΩ (λ o → Q o tt) {Xω = Xω} fc₂} {vcω : ObΩ (λ o → Q o tt) {Xω = Xω} gc₂}
           (Uaω : coeOΩ (λ o → Q o tt) pa₂ uaω ≡ᶠ vaω) (Ubω : coeOΩ (λ o → Q o tt) pb₂ ubω ≡ᶠ vbω)
           (Ucω : coeOΩ (λ o → Q o tt) pc₂ ucω ≡ᶠ vcω)
           {ua𝔅 : ObB X𝔅 fa∫ fa₁ fa₂ uaᵣ uaω} {va𝔅 : ObB X𝔅 ga∫ ga₁ ga₂ vaᵣ vaω}
           {ub𝔅 : ObB X𝔅 fb∫ fb₁ fb₂ ubᵣ ubω} {vb𝔅 : ObB X𝔅 gb∫ gb₁ gb₂ vbᵣ vbω}
           {uc𝔅 : ObB X𝔅 fc∫ fc₁ fc₂ ucᵣ ucω} {vc𝔅 : ObB X𝔅 gc∫ gc₁ gc₂ vcᵣ vcω}
           (Ua𝔅 : coeOB pa∫ pa₁ pa₂ Uaᵣ Uaω ua𝔅 ≡ᶠ va𝔅) (Ub𝔅 : coeOB pb∫ pb₁ pb₂ Ubᵣ Ubω ub𝔅 ≡ᶠ vb𝔅)
           (Uc𝔅 : coeOB pc∫ pc₁ pc₂ Ucᵣ Ucω uc𝔅 ≡ᶠ vc𝔅)
           -- hom[] at (a , b), (b , c), (a , c), in each model
           (Hab∫ : (λ x → ∫H (fa∫ x) (fb∫ x)) ≡ᶠ (λ x → ∫H (ga∫ x) (gb∫ x))) (Hab₁ : (λ x → H (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gb₁ x)))
           (Hab₂ : (λ x → Fam (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → Fam (ga₂ x) (gb₂ x)))
           (Habᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa₁ x) (fb₁ x)) (λ x → Fam (fa₂ x) (fb₂ x))}
                        (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) (rx Hab₁ Hab₂ (λ x₁ x₂ xᵣ → homR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ))))
           (Habω : _≡ᶠ_ {A = PredF Xω (λ x → Fam (fa₂ x) (fb₂ x))}
                        (λ x w u → u tt (uaω x w) ≡ ubω x w) (px Hab₂ (λ x w u → u tt (vaω x w) ≡ vbω x w)))
           (Hab𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → ∫H (fa∫ x) (fb∫ x)) (λ x → H (fa₁ x) (fb₁ x)) (λ x → Fam (fa₂ x) (fb₂ x))
                                 (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) (λ x w u → u tt (uaω x w) ≡ ubω x w)}
                        (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                        (rxB Hab∫ Hab₁ Hab₂ Habᵣ Habω
                             (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (vaᵣ x₁ x₂ xᵣ) (va𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (vbᵣ x₁ x₂ xᵣ) (vb𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
           (Hbc∫ : (λ x → ∫H (fb∫ x) (fc∫ x)) ≡ᶠ (λ x → ∫H (gb∫ x) (gc∫ x))) (Hbc₁ : (λ x → H (fb₁ x) (fc₁ x)) ≡ᶠ (λ x → H (gb₁ x) (gc₁ x)))
           (Hbc₂ : (λ x → Fam (fb₂ x) (fc₂ x)) ≡ᶠ (λ x → Fam (gb₂ x) (gc₂ x)))
           (Hbcᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fb₁ x) (fc₁ x)) (λ x → Fam (fb₂ x) (fc₂ x))}
                        (λ x₁ x₂ xᵣ → homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) (rx Hbc₁ Hbc₂ (λ x₁ x₂ xᵣ → homR (vbᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ))))
           (Hbcω : _≡ᶠ_ {A = PredF Xω (λ x → Fam (fb₂ x) (fc₂ x))}
                        (λ x w u → u tt (ubω x w) ≡ ucω x w) (px Hbc₂ (λ x w u → u tt (vbω x w) ≡ vcω x w)))
           (Hbc𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → ∫H (fb∫ x) (fc∫ x)) (λ x → H (fb₁ x) (fc₁ x)) (λ x → Fam (fb₂ x) (fc₂ x))
                                 (λ x₁ x₂ xᵣ → homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) (λ x w u → u tt (ubω x w) ≡ ucω x w)}
                        (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                        (rxB Hbc∫ Hbc₁ Hbc₂ Hbcᵣ Hbcω
                             (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (vbᵣ x₁ x₂ xᵣ) (vb𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (vcᵣ x₁ x₂ xᵣ) (vc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
           (Hac∫ : (λ x → ∫H (fa∫ x) (fc∫ x)) ≡ᶠ (λ x → ∫H (ga∫ x) (gc∫ x))) (Hac₁ : (λ x → H (fa₁ x) (fc₁ x)) ≡ᶠ (λ x → H (ga₁ x) (gc₁ x)))
           (Hac₂ : (λ x → Fam (fa₂ x) (fc₂ x)) ≡ᶠ (λ x → Fam (ga₂ x) (gc₂ x)))
           -- sym≈ hom[] at (a , c)
           (SHacᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (ga₁ x) (gc₁ x)) (λ x → Fam (ga₂ x) (gc₂ x))}
                         (λ x₁ x₂ xᵣ → homR (vaᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ))
                         (rx (symᶠ Hac₁) (symᶠ Hac₂) (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ))))
           (SHacω : _≡ᶠ_ {A = PredF Xω (λ x → Fam (ga₂ x) (gc₂ x))}
                         (λ x w u → u tt (vaω x w) ≡ vcω x w) (px (symᶠ Hac₂) (λ x w u → u tt (uaω x w) ≡ ucω x w)))
           (SHac𝔅 : _≡ᶠ_ {A = RelB X𝔅 (λ x → ∫H (ga∫ x) (gc∫ x)) (λ x → H (ga₁ x) (gc₁ x)) (λ x → Fam (ga₂ x) (gc₂ x))
                                  (λ x₁ x₂ xᵣ → homR (vaᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ)) (λ x w u → u tt (vaω x w) ≡ vcω x w)}
                         (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (vaᵣ x₁ x₂ xᵣ) (va𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (vcᵣ x₁ x₂ xᵣ) (vc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                         (rxB (symᶠ Hac∫) (symᶠ Hac₁) (symᶠ Hac₂) SHacᵣ SHacω
                              (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
           {s∫ : (x : X∫) → ∫H (fb∫ x) (fc∫ x)} {s₁ : (x : X₁) → H (fb₁ x) (fc₁ x)} {s₂ : (x : X₂) → Fam (fb₂ x) (fc₂ x)}
           {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)) s₁ s₂} {sω : TmΩ Xω (λ x w u → u tt (ubω x w) ≡ ucω x w) s₂}
           (s𝔅 : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                     s∫ s₁ s₂ sᵣ sω)
           {t∫ : (x : X∫) → ∫H (fa∫ x) (fb∫ x)} {t₁ : (x : X₁) → H (fa₁ x) (fb₁ x)} {t₂ : (x : X₂) → Fam (fa₂ x) (fb₂ x)}
           {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ)) t₁ t₂} {tω : TmΩ Xω (λ x w u → u tt (uaω x w) ≡ ubω x w) t₂}
           (t𝔅 : TmB X𝔅 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                     t∫ t₁ t₂ tᵣ tω)
           (W∫ : (λ γ → ∫m (fa∫ γ) (fb∫ γ) (fc∫ γ) (s∫ γ) (t∫ γ))
                 ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac∫) γ) (∫m (ga∫ γ) (gb∫ γ) (gc∫ γ) (coeᶠ (hap Hbc∫ γ) (s∫ γ)) (coeᶠ (hap Hab∫ γ) (t∫ γ)))))
           (W₁ : (λ γ → m (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ))
                 ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₁) γ) (m (ga₁ γ) (gb₁ γ) (gc₁ γ) (coeᶠ (hap Hbc₁ γ) (s₁ γ)) (coeᶠ (hap Hab₁ γ) (t₁ γ)))))
           (W₂ : (λ γ → RCo.famcomp Ob Q (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ))
                 ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₂) γ) (RCo.famcomp Ob Q (ga₂ γ) (gb₂ γ) (gc₂ γ) (coeᶠ (hap Hbc₂ γ) (s₂ γ)) (coeᶠ (hap Hab₂ γ) (t₂ γ)))))
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (uaᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ)} W₁ W₂
                      (λ x₁ x₂ xᵣ → compR (uaᵣ x₁ x₂ xᵣ) (ubᵣ x₁ x₂ xᵣ) (ucᵣ x₁ x₂ xᵣ) (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                 ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 SHacᵣ x₁ x₂ xᵣ
                                              (m (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁)))
                                              (RCo.famcomp Ob Q (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))))
                                        (compR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ)
                                               (coeᶠ (hap5 Hbcᵣ x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ))
                                               (coeᶠ (hap5 Habᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))))
           (Wω : coeTΩ {Xω = Xω} {P = λ x w u → u tt (uaω x w) ≡ ucω x w} W₂
                       (λ x w → compΩ (s₂ x) (t₂ x) (tω x w) (sω x w))
                 ≡ᶠ (λ x w → coeᶠ (hapΩ SHacω x w (RCo.famcomp Ob Q (ga₂ x) (gb₂ x) (gc₂ x) (coeᶠ (hap Hbc₂ x) (s₂ x)) (coeᶠ (hap Hab₂ x) (t₂ x))))
                                  (compΩ (coeᶠ (hap Hbc₂ x) (s₂ x)) (coeᶠ (hap Hab₂ x) (t₂ x))
                                         (coeᶠ (hapΩ Habω x w (t₂ x)) (tω x w)) (coeᶠ (hapΩ Hbcω x w (s₂ x)) (sω x w)))))
         → coeTB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → homB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)}
                 W∫ W₁ W₂ Wᵣ Wω
                 (λ x∫ x₁ x₂ xᵣ xω x𝔅 → compB (uaᵣ x₁ x₂ xᵣ) (ua𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (ubᵣ x₁ x₂ xᵣ) (ub𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
                                              (ucᵣ x₁ x₂ xᵣ) (uc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
           ≡ᶠ (λ x∫ x₁ x₂ xᵣ xω x𝔅 →
                 coeᶠ (hapB SHac𝔅 x∫ x₁ x₂ xᵣ xω x𝔅
                            (∫m (ga∫ x∫) (gb∫ x∫) (gc∫ x∫) (coeᶠ (hap Hbc∫ x∫) (s∫ x∫)) (coeᶠ (hap Hab∫ x∫) (t∫ x∫)))
                            (m (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁)))
                            (RCo.famcomp Ob Q (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂)))
                            (compR (vaᵣ x₁ x₂ xᵣ) (vbᵣ x₁ x₂ xᵣ) (vcᵣ x₁ x₂ xᵣ)
                                   (coeᶠ (hap5 Hbcᵣ x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᵣ x₁ x₂ xᵣ))
                                   (coeᶠ (hap5 Habᵣ x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᵣ x₁ x₂ xᵣ)))
                            (compΩ (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))
                                   (coeᶠ (hapΩ Habω x₂ xω (t₂ x₂)) (tω x₂ xω)) (coeᶠ (hapΩ Hbcω x₂ xω (s₂ x₂)) (sω x₂ xω))))
                      (compB (vaᵣ x₁ x₂ xᵣ) (va𝔅 x∫ x₁ x₂ xᵣ xω x𝔅) (vbᵣ x₁ x₂ xᵣ) (vb𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
                             (vcᵣ x₁ x₂ xᵣ) (vc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅)
                             (coeᶠ (hapB Hbc𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (s∫ x∫) (s₁ x₁) (s₂ x₂) (sᵣ x₁ x₂ xᵣ) (sω x₂ xω)) (s𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))
                             (coeᶠ (hapB Hab𝔅 x∫ x₁ x₂ xᵣ xω x𝔅 (t∫ x∫) (t₁ x₁) (t₂ x₂) (tᵣ x₁ x₂ xᵣ) (tω x₂ xω)) (t𝔅 x∫ x₁ x₂ xᵣ xω x𝔅))))
    ·[]B reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
         s𝔅 t𝔅 reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ----------------------------------------------------------------------
  -- The model.

  𝔅C : (Γ : Con) → B5 I∫.⟦ Γ ⟧C I₁.⟦ Γ ⟧C I₂.⟦ Γ ⟧C ⟦ Γ ⟧Cᴿ (ΩC Γ)
  𝔅T : {Γ : Con} (A : Ty Γ) {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
     → 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω → I∫.⟦ A ⟧T γ∫ → (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) → ⟦ A ⟧Tᴿ γᵣ a₁ a₂ → ΩT A ω a₂ → Set
  𝔅o : {Γ : Con} (x : Obj Γ) {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
     → 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω → BO (I∫.⟦ x ⟧o γ∫) (I₁.⟦ x ⟧o γ₁) (I₂.⟦ x ⟧o γ₂) (⟦ x ⟧oᴿ γᵣ) (Ωo x ω)
  𝔅S : {Δ Γ : Con} (σ : Sub Δ Γ) {δ∫ : I∫.⟦ Δ ⟧C} {δ₁ : I₁.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} {δᵣ : ⟦ Δ ⟧Cᴿ δ₁ δ₂} {δω : ΩC Δ δ₂}
     → 𝔅C Δ δ∫ δ₁ δ₂ δᵣ δω → 𝔅C Γ (I∫.⟦ σ ⟧S δ∫) (I₁.⟦ σ ⟧S δ₁) (I₂.⟦ σ ⟧S δ₂) (⟦ σ ⟧Sᴿ δᵣ) (ΩS σ δω)
  𝔅t : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
       (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) → 𝔅T A g (I∫.⟦ t ⟧t γ∫) (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂) (⟦ t ⟧tᴿ γᵣ) (Ωt t ω)

  𝔅oL : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ)
      → coeOB {X𝔅 = 𝔅C Δ} (I∫.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (oLᴿ x σ) (ΩoL x σ)
              (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅o x (𝔅S σ δ𝔅)) ≡ᶠ (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅o (x [ σ ]o) {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
  𝔅≈  : {Γ : Con} {A B : Ty Γ} (e : A ≈ B)
      → _≡ᶠ_ {A = RelB (𝔅C Γ) I∫.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → ΩT A {γ} ω)}
             (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
             (rxB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ (Ω≈ e) (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g))
  𝔅≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
      → coeSB {X𝔅 = 𝔅C Δ} {Y𝔅 = 𝔅C Γ} I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ω≈s e) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S σ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
        ≡ᶠ (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S τ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
  𝔅≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t)
      → coeTB {X𝔅 = 𝔅C Γ} {R = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e)
               (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t s {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
        ≡ᶠ (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t t {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)

  𝔅C ε γ∫ γ₁ γ₂ γᵣ ω = ⊤
  𝔅C (Γ ▷ A)         = ΣB (𝔅C Γ) (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
  𝔅C (Γ ▷o)          = ΣBo (𝔅C Γ)

  𝔅T (hom a b) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g u∫ u₁ u₂ uᵣ ǔ = homB (⟦ a ⟧oᴿ γᵣ) (𝔅o a g) (⟦ b ⟧oᴿ γᵣ) (𝔅o b g) u∫ u₁ u₂ uᵣ ǔ
  𝔅T (Id A s t) g p∫ p₁ p₂ pᵣ pω = PO5 (𝔅T A g) p∫ p₁ p₂ pᵣ pω (𝔅t s g) (𝔅t t g)
  𝔅T (IdV A a) g q∫ q₁ q₂ qᵣ qω  = PO5 (𝔅T A (fst g)) q∫ q₁ q₂ qᵣ qω (𝔅t a (fst g)) (snd g)
  𝔅T (Π A B) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g f∫ f₁ f₂ fᵣ fω =
    (a∫ : I∫.⟦ A ⟧T γ∫) (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂) (aω : ΩT A ω a₂)
    (a𝔅 : 𝔅T A g a∫ a₁ a₂ aᵣ aω)
    → 𝔅T B {γ∫ , a∫} {γ₁ , a₁} {γ₂ , a₂} {γᵣ , aᵣ} {ω , aω} (g , a𝔅) (f∫ a∫) (f₁ a₁) (f₂ a₂) (fᵣ a₁ a₂ aᵣ) (fω a₂ aω)
  𝔅T (Πo B) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g f∫ f₁ f₂ fᵣ fω =
    (o∫ : ∫Ob) (o₁ o₂ : Ob) (oᵣ : o₁ ≡ o₂) (ô : Q o₂ tt) (ob : BO o∫ o₁ o₂ oᵣ ô)
    → 𝔅T B {γ∫ , o∫} {γ₁ , o₁} {γ₂ , o₂} {γᵣ , oᵣ} {ω , ô} (g , ob) (f∫ o∫) (f₁ o₁) (f₂ o₂) (fᵣ o₁ o₂ oᵣ) (fω o₂ ô)
  𝔅T (A [ σ ]T) g = 𝔅T A (𝔅S σ g)

  𝔅o oz g       = snd g
  𝔅o (os x) g   = 𝔅o x (fst g)
  𝔅o (oso x) g  = 𝔅o x (fst g)

  𝔅S id g        = g
  𝔅S ε g         = tt
  𝔅S (σ ∘ τ) g   = 𝔅S σ (𝔅S τ g)
  𝔅S wk g        = fst g
  𝔅S wko g       = fst g
  𝔅S (σ , t) g   = 𝔅S σ g , 𝔅t t g
  𝔅S (σ ,o a) g  = 𝔅S σ g , 𝔅o a g
  𝔅S (σ ↑) g     = 𝔅S σ (fst g) , snd g
  𝔅S (σ ↑o) g    = 𝔅S σ (fst g) , snd g
  𝔅S (reflV a) g = (g , 𝔅t a g) , refl

  𝔅t vz g         = snd g
  𝔅t (t [ σ ]t) g = 𝔅t t (𝔅S σ g)
  𝔅t (lam t) g    = λ a∫ a₁ a₂ aᵣ aω a𝔅 → 𝔅t t (g , a𝔅)
  𝔅t (unlam t) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g = 𝔅t t (fst g) (snd γ∫) (snd γ₁) (snd γ₂) (snd γᵣ) (snd ω) (snd g)
  𝔅t (lamo t) g   = λ o∫ o₁ o₂ oᵣ ô ob → 𝔅t t (g , ob)
  𝔅t (unlamo t) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g = 𝔅t t (fst g) (snd γ∫) (snd γ₁) (snd γ₂) (snd γᵣ) (snd ω) (snd g)
  𝔅t (rfl a) g    = refl
  𝔅t (Jc {A = A} {a = a} C {D} eD d) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g =
    JB (𝔅T A (fst (fst g))) (𝔅t a (fst (fst g)))
       (λ z r → I∫.⟦ C ⟧T ((fst (fst γ∫) , z) , r)) (λ z r → I₁.⟦ C ⟧T ((fst (fst γ₁) , z) , r))
       (λ z r → I₂.⟦ C ⟧T ((fst (fst γ₂) , z) , r))
       (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → ⟦ C ⟧Tᴿ {(fst (fst γ₁) , z₁) , r₁} {(fst (fst γ₂) , z₂) , r₂} ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁ c₂)
       (λ z ž r ř c → ΩT C {(fst (fst γ₂) , z) , r} ((fst (fst ω) , ž) , ř) c)
       (λ z∫ z₁ z₂ zᵣ zω z𝔅 r∫ r₁ r₂ rᵣ rω r𝔅 c∫ c₁ c₂ cᵣ cω →
          𝔅T C {(fst (fst γ∫) , z∫) , r∫} {(fst (fst γ₁) , z₁) , r₁} {(fst (fst γ₂) , z₂) , r₂} {(fst (fst γᵣ) , zᵣ) , rᵣ}
               {(fst (fst ω) , zω) , rω} ((fst (fst g) , z𝔅) , r𝔅) c∫ c₁ c₂ cᵣ cω)
       -- the base case at C's own relation at reflV a, written reduced
       (coeᶠ (hapB {R = λ x∫ x₁ x₂ xᵣ xω x𝔅 → 𝔅T D {x∫} {x₁} {x₂} {xᵣ} {xω} x𝔅}
                   {R' = rxB I∫.⟦ eD ⟧≈ I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈ ⟦ eD ⟧≈ᴿ (Ω≈ eD)
                             (λ x∫ x₁ x₂ xᵣ xω x𝔅 → 𝔅T C {(x∫ , I∫.⟦ a ⟧t x∫) , refl} {(x₁ , I₁.⟦ a ⟧t x₁) , refl}
                                                         {(x₂ , I₂.⟦ a ⟧t x₂) , refl} {(xᵣ , ⟦ a ⟧tᴿ xᵣ) , refl}
                                                         {(xω , Ωt a xω) , refl} ((x𝔅 , 𝔅t a x𝔅) , refl))}
                   (𝔅≈ eD) (fst (fst γ∫)) (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (fst (fst ω)) (fst (fst g))
                   (I∫.⟦ d ⟧t (fst (fst γ∫))) (I₁.⟦ d ⟧t (fst (fst γ₁))) (I₂.⟦ d ⟧t (fst (fst γ₂)))
                   (⟦ d ⟧tᴿ (fst (fst γᵣ))) (Ωt d (fst (fst ω))))
             (𝔅t d (fst (fst g))))
       (snd γ∫) (snd γ₁) (snd γ₂) (snd γᵣ) (snd ω) (snd g)
  𝔅t (coe e t) {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g =
    coeᶠ (hapB (𝔅≈ e) γ∫ γ₁ γ₂ γᵣ ω g (I∫.⟦ t ⟧t γ∫) (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂) (⟦ t ⟧tᴿ γᵣ) (Ωt t ω)) (𝔅t t g)
  𝔅t (_·_ {a = a} {b} {c} s t) {γᵣ = γᵣ} g =
    compB (⟦ a ⟧oᴿ γᵣ) (𝔅o a g) (⟦ b ⟧oᴿ γᵣ) (𝔅o b g) (⟦ c ⟧oᴿ γᵣ) (𝔅o c g) (𝔅t s g) (𝔅t t g)

  𝔅oL x id                  = reflᶠ
  𝔅oL x (_∘_ {Δ = Δ} {Θ} σ τ) =
    oTrB {Y𝔅 = 𝔅C Θ} {X𝔅 = 𝔅C Δ} I∫.⟦ τ ⟧S I₁.⟦ τ ⟧S I₂.⟦ τ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS τ {δ} ω)
         (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S τ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅) (I∫.oL x σ) (I₁.oL x σ) (I₂.oL x σ)
         (I∫.oL (x [ σ ]o) τ) (I₁.oL (x [ σ ]o) τ) (I₂.oL (x [ σ ]o) τ)
         (oLᴿ x σ) (oLᴿ (x [ σ ]o) τ) (oLᴿ x (σ ∘ τ)) (ΩoL x σ) (ΩoL (x [ σ ]o) τ) (ΩoL x (σ ∘ τ))
         (𝔅oL x σ) (𝔅oL (x [ σ ]o) τ)
  𝔅oL x wk                  = reflᶠ
  𝔅oL x wko                 = reflᶠ
  𝔅oL (os x) (σ , t)        = 𝔅oL x σ
  𝔅oL oz (σ ,o a)           = reflᶠ
  𝔅oL (oso x) (σ ,o a)      = 𝔅oL x σ
  𝔅oL (os x) (_↑ {Δ = Δ} {A = A} σ) =
    oApB {Y𝔅 = 𝔅C (Δ ▷ A [ σ ]T)} {X𝔅 = 𝔅C Δ} fst fst fst (λ _ _ yᵣ → fst yᵣ) (λ _ w → fst w) (λ _ _ _ _ _ y𝔅 → fst y𝔅)
         (I∫.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (oLᴿ x σ) (oLᴿ (os x) (_↑ {A = A} σ)) (ΩoL x σ) (ΩoL (os x) (_↑ {A = A} σ)) (𝔅oL x σ)
  𝔅oL oz (σ ↑o)             = reflᶠ
  𝔅oL (oso x) (_↑o {Δ = Δ} σ) =
    oApB {Y𝔅 = 𝔅C (Δ ▷o)} {X𝔅 = 𝔅C Δ} fst fst fst (λ _ _ yᵣ → fst yᵣ) (λ _ w → fst w) (λ _ _ _ _ _ y𝔅 → fst y𝔅)
         (I∫.oL x σ) (I₁.oL x σ) (I₂.oL x σ) (oLᴿ x σ) (oLᴿ (oso x) (σ ↑o)) (ΩoL x σ) (ΩoL (oso x) (σ ↑o)) (𝔅oL x σ)
  𝔅oL (os (os x)) (reflV a) = reflᶠ

  𝔅≈ refl≈          = reflᶠ
  𝔅≈ (sym≈ {A = A} {B} e) =
    symB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ ⟦ sym≈ e ⟧≈ᴿ (Ω≈ e) (Ω≈ (sym≈ e)) (𝔅≈ e)
  𝔅≈ (tr≈ {A = A} {B} {C} e e') =
    trB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I∫.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈
        {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ {γ₁} {γ₂} γᵣ}
        ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ ⟦ tr≈ e e' ⟧≈ᴿ
        {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} {ΩC = λ γ ω → ΩT C {γ} ω} (Ω≈ e) (Ω≈ e') (Ω≈ (tr≈ e e'))
        {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BC = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T C {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
        (𝔅≈ e) (𝔅≈ e')
  𝔅≈ ([]≈ {Γ} {Δ} {A} {B} {σ} e) =
    subB {Y𝔅 = 𝔅C Δ} {X𝔅 = 𝔅C Γ} I∫.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS σ {δ} ω)
         (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S σ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅) I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
         {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ e ⟧≈ᴿ ⟦ []≈ {σ = σ} e ⟧≈ᴿ
         {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} (Ω≈ e) (Ω≈ ([]≈ {σ = σ} e))
         {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ e)
  𝔅≈ ([≈s] {Γ} {Δ} {A} {σ} {τ} e) =
    sB {Y𝔅 = 𝔅C Δ} {X𝔅 = 𝔅C Γ} I∫.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → ΩT A {γ} ω)
       (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ ⟦ [≈s] {A = A} e ⟧≈ᴿ
       (Ω≈s e) (Ω≈ ([≈s] {A = A} e)) (𝔅≈s e)
  𝔅≈ [id]           = reflᶠ
  𝔅≈ [∘]            = reflᶠ
  𝔅≈ (hom[] {Γ} {Δ} {a} {b} {σ}) =
    hsB {X𝔅 = 𝔅C Δ} (I∫.oL a σ) (I₁.oL a σ) (I₂.oL a σ) (I∫.oL b σ) (I₁.oL b σ) (I₂.oL b σ)
        (oLᴿ a σ) (oLᴿ b σ) (ΩoL a σ) (ΩoL b σ) (𝔅oL a σ) (𝔅oL b σ)
        (I∫.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈)
        ⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ (Ω≈ (hom[] {a = a} {b} {σ}))
  𝔅≈ Id[]           = reflᶠ
  𝔅≈ IdV[]          = reflᶠ
  𝔅≈ Π[]            = reflᶠ
  𝔅≈ Πo[]           = reflᶠ
  𝔅≈ IdV↑           = reflᶠ
  𝔅≈ (IdC e es et)  =
    lazyᶠ (IdCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ (Ω≈ e) (𝔅≈ e)
                I∫.⟦ es ⟧≈t I₁.⟦ es ⟧≈t I₂.⟦ es ⟧≈t ⟦ es ⟧≈tᴿ (Ω≈t es) (𝔅≈t es)
                I∫.⟦ et ⟧≈t I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t ⟦ et ⟧≈tᴿ (Ω≈t et) (𝔅≈t et)
                I∫.⟦ IdC e es et ⟧≈ I₁.⟦ IdC e es et ⟧≈ I₂.⟦ IdC e es et ⟧≈ ⟦ IdC e es et ⟧≈ᴿ (Ω≈ (IdC e es et)))
  𝔅≈ (ΠC {Γ} {A} {A'} {B} {B'} d e) =
    ΠCB I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ d ⟧≈ᴿ
        {ΩA = λ γ ω → ΩT A {γ} ω} {ΩA' = λ γ ω → ΩT A' {γ} ω} (Ω≈ d)
        {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BA' = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ d)
        ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (Ω≈ ([]≈ {σ = wk {A = A}} d))
        (subB {Y𝔅 = 𝔅C (Γ ▷ A)} {X𝔅 = 𝔅C Γ} I∫.⟦ wk {A = A} ⟧S I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S
              (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS (wk {A = A}) {δ} ω) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S (wk {A = A}) {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
              I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ}
              ⟦ d ⟧≈ᴿ ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT A' {γ} ω} (Ω≈ d) (Ω≈ ([]≈ {σ = wk {A = A}} d))
              {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ d))
        I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ {xa₁} {xa₂} xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ {xa₁} {xa₂} xaᵣ} ⟦ e ⟧≈ᴿ
        {ΩB = λ xa ω → ΩT B {xa} ω} {ΩB' = λ xa ω → ΩT B' {xa} ω} (Ω≈ e)
        {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} {BB' = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B' {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} (𝔅≈ e)
        I∫.⟦ ΠC d e ⟧≈ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ ⟦ ΠC d e ⟧≈ᴿ (Ω≈ (ΠC d e))
  𝔅≈ (ΠoC {Γ} {B} {B'} e) =
    ΠoCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ {xa₁} {xa₂} xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ {xa₁} {xa₂} xaᵣ} ⟦ e ⟧≈ᴿ
         {ΩB = λ xo ω → ΩT B {xo} ω} {ΩB' = λ xo ω → ΩT B' {xo} ω} (Ω≈ e)
         {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} {BB' = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B' {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} (𝔅≈ e)
         ⟦ ΠoC e ⟧≈ᴿ (Ω≈ (ΠoC e))

  𝔅≈s refl≈s        = reflᶠ
  𝔅≈s (sym≈s e)     = symSB I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ ⟦ sym≈s e ⟧≈sᴿ (Ω≈s e) (Ω≈s (sym≈s e)) (𝔅≈s e)
  𝔅≈s (tr≈s e e')   =
    trSB I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s I∫.⟦ e' ⟧≈s I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s ⟦ e ⟧≈sᴿ ⟦ e' ⟧≈sᴿ ⟦ tr≈s e e' ⟧≈sᴿ
         (Ω≈s e) (Ω≈s e') (Ω≈s (tr≈s e e')) (𝔅≈s e) (𝔅≈s e')
  𝔅≈s (∘C {Γ} {Δ} {Θ} e e') =
    ∘CB {X𝔅 = 𝔅C Θ} {Y𝔅 = 𝔅C Δ} {Z𝔅 = 𝔅C Γ} I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ω≈s e) (𝔅≈s e)
        I∫.⟦ e' ⟧≈s I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s ⟦ e' ⟧≈sᴿ (Ω≈s e') (𝔅≈s e')
        I∫.⟦ ∘C e e' ⟧≈s I₁.⟦ ∘C e e' ⟧≈s I₂.⟦ ∘C e e' ⟧≈s ⟦ ∘C e e' ⟧≈sᴿ (Ω≈s (∘C e e'))
  𝔅≈s id∘           = reflᶠ
  𝔅≈s ∘id           = reflᶠ
  𝔅≈s ∘∘            = reflᶠ
  𝔅≈s wk∘,          = reflᶠ
  𝔅≈s wko∘,o        = reflᶠ
  𝔅≈s ,∘            = reflᶠ
  𝔅≈s (,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ}) =
    ,o∘B {X𝔅 = 𝔅C Θ} {Y𝔅 = 𝔅C Γ} (λ γ → I∫.⟦ σ ⟧S (I∫.⟦ τ ⟧S γ)) (λ γ → I₁.⟦ σ ⟧S (I₁.⟦ τ ⟧S γ)) (λ γ → I₂.⟦ σ ⟧S (I₂.⟦ τ ⟧S γ))
         (λ θ₁ θ₂ θᵣ → ⟦ σ ⟧Sᴿ (⟦ τ ⟧Sᴿ θᵣ)) (λ θ ω → ΩS σ (ΩS τ ω)) (λ θ∫ θ₁ θ₂ θᵣ θω θ𝔅 → 𝔅S σ (𝔅S τ θ𝔅))
         (I∫.oL a τ) (I₁.oL a τ) (I₂.oL a τ) (oLᴿ a τ) (ΩoL a τ)
         ⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈sᴿ (Ω≈s (,o∘ {σ = σ} {a} {τ})) (𝔅oL a τ)
  𝔅≈s η             = reflᶠ
  𝔅≈s ηo            = reflᶠ
  𝔅≈s εη            = reflᶠ
  𝔅≈s (,C {Γ} {Δ} {A = A} e et) =
    lazyᶠ (,CB {X𝔅 = 𝔅C Δ} {Y𝔅 = 𝔅C Γ} I∫.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → ΩT A {γ} ω)
               (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ω≈s e) (𝔅≈s e)
               ⟦ [≈s] {A = A} e ⟧≈ᴿ (Ω≈ ([≈s] {A = A} e))
               (sB {Y𝔅 = 𝔅C Δ} {X𝔅 = 𝔅C Γ} I∫.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → ΩT A {γ} ω)
                   (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ ⟦ [≈s] {A = A} e ⟧≈ᴿ
                   (Ω≈s e) (Ω≈ ([≈s] {A = A} e)) (𝔅≈s e))
               I∫.⟦ et ⟧≈t I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t ⟦ et ⟧≈tᴿ (Ω≈t et) (𝔅≈t et)
               I∫.⟦ ,C {A = A} e et ⟧≈s I₁.⟦ ,C {A = A} e et ⟧≈s I₂.⟦ ,C {A = A} e et ⟧≈s ⟦ ,C {A = A} e et ⟧≈sᴿ
               (Ω≈s (,C {A = A} e et)))
  𝔅≈s (,oC {Γ} {Δ} {a = a} e) =
    ,oCB {X𝔅 = 𝔅C Δ} {Y𝔅 = 𝔅C Γ} I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ω≈s e) (𝔅≈s e)
         (λ δ₁ δ₂ δᵣ → ⟦ a ⟧oᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → Ωo a {δ} ω) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅o a {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
         ⟦ ,oC {a = a} e ⟧≈sᴿ (Ω≈s (,oC {a = a} e))
  𝔅≈s ↑-def         = reflᶠ
  𝔅≈s ↑o-def        = reflᶠ
  𝔅≈s (reflV≈ {Γ} {a = a} E) =
    reflVB {X𝔅 = 𝔅C Γ} I∫.⟦ a ⟧t I₁.⟦ a ⟧t I₂.⟦ a ⟧t (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → Ωt a {γ} ω) (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t a {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
           I∫.⟦ E ⟧≈ I₁.⟦ E ⟧≈ I₂.⟦ E ⟧≈ ⟦ E ⟧≈ᴿ (Ω≈ E) (𝔅≈ E)
           I∫.⟦ reflV≈ {a = a} E ⟧≈s I₁.⟦ reflV≈ {a = a} E ⟧≈s I₂.⟦ reflV≈ {a = a} E ⟧≈s ⟦ reflV≈ {a = a} E ⟧≈sᴿ
           (Ω≈s (reflV≈ {a = a} E))

  𝔅≈t refl≈t        = reflᶠ
  𝔅≈t (sym≈t e)     = symTB I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ ⟦ sym≈t e ⟧≈tᴿ (Ω≈t e) (Ω≈t (sym≈t e)) (𝔅≈t e)
  𝔅≈t (tr≈t e e')   =
    trTB I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t I∫.⟦ e' ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e ⟧≈tᴿ ⟦ e' ⟧≈tᴿ ⟦ tr≈t e e' ⟧≈tᴿ
         (Ω≈t e) (Ω≈t e') (Ω≈t (tr≈t e e')) (𝔅≈t e) (𝔅≈t e')
  𝔅≈t (coe-irr {Γ} {A} {B} e e' {t}) =
    coeIrrB I∫.⟦ e ⟧≈ I∫.⟦ e' ⟧≈ I₁.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈
            {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ
            {ΩB = λ γ ω → ΩT B {γ} ω} {ΩA = λ γ ω → ΩT A {γ} ω} (Ω≈ e) (Ω≈ e')
            {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ e) (𝔅≈ e')
            (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t t {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
            I∫.⟦ coe-irr e e' {t} ⟧≈t I₁.⟦ coe-irr e e' {t} ⟧≈t I₂.⟦ coe-irr e e' {t} ⟧≈t ⟦ coe-irr e e' {t} ⟧≈tᴿ
            (Ω≈t (coe-irr e e' {t}))
  𝔅≈t coe-refl      = reflᶠ
  𝔅≈t (coe-coe {Γ} {A} {B} {C} {e} {e'} {t}) =
    coeCoeB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I∫.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈
            {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ}
            ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ ⟦ tr≈ e e' ⟧≈ᴿ
            {ΩC = λ γ ω → ΩT C {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} {ΩA = λ γ ω → ΩT A {γ} ω} (Ω≈ e) (Ω≈ e') (Ω≈ (tr≈ e e'))
            {BC = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T C {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
            (𝔅≈ e) (𝔅≈ e')
            (trB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I∫.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈
                 {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ {γ₁} {γ₂} γᵣ}
                 ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ ⟦ tr≈ e e' ⟧≈ᴿ
                 {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} {ΩC = λ γ ω → ΩT C {γ} ω} (Ω≈ e) (Ω≈ e') (Ω≈ (tr≈ e e'))
                 {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BC = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T C {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
                 (𝔅≈ e) (𝔅≈ e'))
            (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t t {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
            I∫.⟦ coe-coe {e = e} {e'} {t} ⟧≈t I₁.⟦ coe-coe {e = e} {e'} {t} ⟧≈t I₂.⟦ coe-coe {e = e} {e'} {t} ⟧≈t
            ⟦ coe-coe {e = e} {e'} {t} ⟧≈tᴿ (Ω≈t (coe-coe {e = e} {e'} {t}))
  𝔅≈t (coeC {Γ} {A} {B} {e} e') =
    coeCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ e ⟧≈ᴿ
          {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} (Ω≈ e)
          {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ e)
          I∫.⟦ e' ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴿ (Ω≈t e') (𝔅≈t e') ⟦ coeC {e = e} e' ⟧≈tᴿ (Ω≈t (coeC {e = e} e'))
  𝔅≈t ([]tC {Γ} {Δ} {A} {σ = σ} e) =
    []tCB {X𝔅 = 𝔅C Δ} {Y𝔅 = 𝔅C Γ} I∫.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS σ {δ} ω)
          (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S σ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅) {B = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
          I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e) ⟦ []tC {σ = σ} e ⟧≈tᴿ (Ω≈t ([]tC {σ = σ} e)) (𝔅≈t e)
  𝔅≈t ([≈s]t {Γ} {Δ} {A} {t} {σ} {τ} e) =
    subtB {X𝔅 = 𝔅C Δ} {Y𝔅 = 𝔅C Γ} I∫.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → ΩT A {γ} ω)
          (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) I∫.⟦ t ⟧t I₁.⟦ t ⟧t I₂.⟦ t ⟧t (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → Ωt t {γ} ω)
          (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t t {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ω≈s e) (𝔅≈s e)
          ⟦ [≈s] {A = A} (sym≈s e) ⟧≈ᴿ (Ω≈ ([≈s] {A = A} (sym≈s e)))
          (sB {Y𝔅 = 𝔅C Δ} {X𝔅 = 𝔅C Γ} I∫.⟦ A ⟧T I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ) (λ γ ω → ΩT A {γ} ω)
              (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) I∫.⟦ sym≈s e ⟧≈s I₁.⟦ sym≈s e ⟧≈s I₂.⟦ sym≈s e ⟧≈s ⟦ sym≈s e ⟧≈sᴿ
              ⟦ [≈s] {A = A} (sym≈s e) ⟧≈ᴿ (Ω≈s (sym≈s e)) (Ω≈ ([≈s] {A = A} (sym≈s e)))
              (symSB I∫.⟦ e ⟧≈s I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ ⟦ sym≈s e ⟧≈sᴿ (Ω≈s e) (Ω≈s (sym≈s e)) (𝔅≈s e)))
          I∫.⟦ [≈s]t {A = A} {t} e ⟧≈t I₁.⟦ [≈s]t {A = A} {t} e ⟧≈t I₂.⟦ [≈s]t {A = A} {t} e ⟧≈t
          ⟦ [≈s]t {A = A} {t} e ⟧≈tᴿ (Ω≈t ([≈s]t {A = A} {t} e))
  𝔅≈t [id]t         = reflᶠ
  𝔅≈t [∘]t          = reflᶠ
  𝔅≈t vz[,]         = reflᶠ
  𝔅≈t (coe[] {Γ} {Δ} {A} {B} {e} {t} {σ}) =
    coe[]B {X𝔅 = 𝔅C Δ} {Y𝔅 = 𝔅C Γ} I∫.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS σ {δ} ω)
           (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S σ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅) I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
           {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ e ⟧≈ᴿ
           {ΩB = λ γ ω → ΩT B {γ} ω} {ΩA = λ γ ω → ΩT A {γ} ω} (Ω≈ e)
           {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ e)
           ⟦ []≈ {σ = σ} e ⟧≈ᴿ (Ω≈ ([]≈ {σ = σ} e))
           (subB {Y𝔅 = 𝔅C Δ} {X𝔅 = 𝔅C Γ} I∫.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS σ {δ} ω)
                 (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S σ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅) I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
                 {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ e ⟧≈ᴿ ⟦ []≈ {σ = σ} e ⟧≈ᴿ
                 {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} (Ω≈ e) (Ω≈ ([]≈ {σ = σ} e))
                 {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ e))
           (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t t {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
           I∫.⟦ coe[] {e = e} {t} {σ} ⟧≈t I₁.⟦ coe[] {e = e} {t} {σ} ⟧≈t I₂.⟦ coe[] {e = e} {t} {σ} ⟧≈t
           ⟦ coe[] {e = e} {t} {σ} ⟧≈tᴿ (Ω≈t (coe[] {e = e} {t} {σ}))
  𝔅≈t (·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ}) =
    ·[]B {X𝔅 = 𝔅C Δ} (I∫.oL a σ) (I₁.oL a σ) (I₂.oL a σ) (I∫.oL b σ) (I₁.oL b σ) (I₂.oL b σ)
         (I∫.oL c σ) (I₁.oL c σ) (I₂.oL c σ) (oLᴿ a σ) (oLᴿ b σ) (oLᴿ c σ) (ΩoL a σ) (ΩoL b σ) (ΩoL c σ)
         (𝔅oL a σ) (𝔅oL b σ) (𝔅oL c σ)
         I∫.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈
         ⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ (Ω≈ (hom[] {a = a} {b} {σ}))
         (hsB {X𝔅 = 𝔅C Δ} (I∫.oL a σ) (I₁.oL a σ) (I₂.oL a σ) (I∫.oL b σ) (I₁.oL b σ) (I₂.oL b σ)
              (oLᴿ a σ) (oLᴿ b σ) (ΩoL a σ) (ΩoL b σ) (𝔅oL a σ) (𝔅oL b σ)
              (I∫.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈)
              ⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ (Ω≈ (hom[] {a = a} {b} {σ})))
         I∫.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₁.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = b} {c} {σ} ⟧≈
         ⟦ hom[] {a = b} {c} {σ} ⟧≈ᴿ (Ω≈ (hom[] {a = b} {c} {σ}))
         (hsB {X𝔅 = 𝔅C Δ} (I∫.oL b σ) (I₁.oL b σ) (I₂.oL b σ) (I∫.oL c σ) (I₁.oL c σ) (I₂.oL c σ)
              (oLᴿ b σ) (oLᴿ c σ) (ΩoL b σ) (ΩoL c σ) (𝔅oL b σ) (𝔅oL c σ)
              (I∫.⟦ hom[] {a = b} {c} {σ} ⟧≈) (I₁.⟦ hom[] {a = b} {c} {σ} ⟧≈) (I₂.⟦ hom[] {a = b} {c} {σ} ⟧≈)
              ⟦ hom[] {a = b} {c} {σ} ⟧≈ᴿ (Ω≈ (hom[] {a = b} {c} {σ})))
         I∫.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈
         ⟦ sym≈ (hom[] {a = a} {c} {σ}) ⟧≈ᴿ (Ω≈ (sym≈ (hom[] {a = a} {c} {σ})))
         (symB I∫.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈
               ⟦ hom[] {a = a} {c} {σ} ⟧≈ᴿ ⟦ sym≈ (hom[] {a = a} {c} {σ}) ⟧≈ᴿ
               (Ω≈ (hom[] {a = a} {c} {σ})) (Ω≈ (sym≈ (hom[] {a = a} {c} {σ})))
               (hsB {X𝔅 = 𝔅C Δ} (I∫.oL a σ) (I₁.oL a σ) (I₂.oL a σ) (I∫.oL c σ) (I₁.oL c σ) (I₂.oL c σ)
                    (oLᴿ a σ) (oLᴿ c σ) (ΩoL a σ) (ΩoL c σ) (𝔅oL a σ) (𝔅oL c σ)
                    (I∫.⟦ hom[] {a = a} {c} {σ} ⟧≈) (I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈) (I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈)
                    ⟦ hom[] {a = a} {c} {σ} ⟧≈ᴿ (Ω≈ (hom[] {a = a} {c} {σ}))))
         (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅t s (𝔅S σ δ𝔅)) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅t t (𝔅S σ δ𝔅))
         I∫.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t I₁.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t
         I₂.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t ⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈tᴿ
         (Ω≈t (·[] {a = a} {b} {c} {s} {t} {σ}))
  𝔅≈t (·C {Γ} {a} {b} {c} e e') =
    ·CB {X𝔅 = 𝔅C Γ} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧oᴿ {γ₁} {γ₂} γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ b ⟧oᴿ {γ₁} {γ₂} γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ c ⟧oᴿ {γ₁} {γ₂} γᵣ)
        (λ γ ω → Ωo a {γ} ω) (λ γ ω → Ωo b {γ} ω) (λ γ ω → Ωo c {γ} ω)
        (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅o a {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅o b {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g) (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅o c {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
        I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e) (𝔅≈t e)
        I∫.⟦ e' ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴿ (Ω≈t e') (𝔅≈t e')
        I∫.⟦ ·C e e' ⟧≈t I₁.⟦ ·C e e' ⟧≈t I₂.⟦ ·C e e' ⟧≈t ⟦ ·C e e' ⟧≈tᴿ (Ω≈t (·C e e'))
  𝔅≈t rfl[]         = reflᶠ
  𝔅≈t Jcβ           = reflᶠ
  𝔅≈t (JN {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed) =
    JNB {Δ𝔅 = 𝔅C Δ} {Γ𝔅 = 𝔅C Γ} I∫.⟦ σ ⟧S I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS σ {δ} ω)
        (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S σ {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
        {FA∫ = I∫.⟦ A ⟧T} {FA₁ = I₁.⟦ A ⟧T} {FA₂ = I₂.⟦ A ⟧T} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {ΩA = λ γ ω → ΩT A {γ} ω}
        {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
        {a∫ = I∫.⟦ a ⟧t} {a₁ = I₁.⟦ a ⟧t} {a₂ = I₂.⟦ a ⟧t} {aᵣ = λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴿ {γ₁} {γ₂} γᵣ} {aω = λ γ ω → Ωt a {γ} ω}
        (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t a {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
        {FC∫ = I∫.⟦ C ⟧T} {FC₁ = I₁.⟦ C ⟧T} {FC₂ = I₂.⟦ C ⟧T} {RC = λ ρ₁ ρ₂ ρᵣ → ⟦ C ⟧Tᴿ {ρ₁} {ρ₂} ρᵣ} {ΩC = λ ρ ω → ΩT C {ρ} ω}
        {BC = λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 → 𝔅T C {ρ∫} {ρ₁} {ρ₂} {ρᵣ} {ρω} ρ𝔅}
        {FD∫ = I∫.⟦ D ⟧T} {FD₁ = I₁.⟦ D ⟧T} {FD₂ = I₂.⟦ D ⟧T} {RD = λ γ₁ γ₂ γᵣ → ⟦ D ⟧Tᴿ {γ₁} {γ₂} γᵣ} {ΩD = λ γ ω → ΩT D {γ} ω}
        {BD = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T D {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
        I∫.⟦ e₀ ⟧≈ I₁.⟦ e₀ ⟧≈ I₂.⟦ e₀ ⟧≈ ⟦ e₀ ⟧≈ᴿ (Ω≈ e₀) (𝔅≈ e₀)
        {d∫ = I∫.⟦ d ⟧t} {d₁ = I₁.⟦ d ⟧t} {d₂ = I₂.⟦ d ⟧t} {dᵣ = λ γ₁ γ₂ γᵣ → ⟦ d ⟧tᴿ {γ₁} {γ₂} γᵣ} {dω = λ γ ω → Ωt d {γ} ω}
        (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t d {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
        {FA∫' = I∫.⟦ A' ⟧T} {FA₁' = I₁.⟦ A' ⟧T} {FA₂' = I₂.⟦ A' ⟧T} {RA' = λ δ₁ δ₂ δᵣ → ⟦ A' ⟧Tᴿ {δ₁} {δ₂} δᵣ} {ΩA' = λ δ ω → ΩT A' {δ} ω}
        {BA' = λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅T A' {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅}
        {a∫' = I∫.⟦ a' ⟧t} {a₁' = I₁.⟦ a' ⟧t} {a₂' = I₂.⟦ a' ⟧t} {aᵣ' = λ δ₁ δ₂ δᵣ → ⟦ a' ⟧tᴿ {δ₁} {δ₂} δᵣ} {aω' = λ δ ω → Ωt a' {δ} ω}
        {a𝔅' = λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅t a' {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅}
        {FC∫' = I∫.⟦ C' ⟧T} {FC₁' = I₁.⟦ C' ⟧T} {FC₂' = I₂.⟦ C' ⟧T} {RC' = λ ρ₁ ρ₂ ρᵣ → ⟦ C' ⟧Tᴿ {ρ₁} {ρ₂} ρᵣ} {ΩC' = λ ρ ω → ΩT C' {ρ} ω}
        {BC' = λ ρ∫ ρ₁ ρ₂ ρᵣ ρω ρ𝔅 → 𝔅T C' {ρ∫} {ρ₁} {ρ₂} {ρᵣ} {ρω} ρ𝔅}
        {FD∫' = I∫.⟦ D' ⟧T} {FD₁' = I₁.⟦ D' ⟧T} {FD₂' = I₂.⟦ D' ⟧T} {RD' = λ δ₁ δ₂ δᵣ → ⟦ D' ⟧Tᴿ {δ₁} {δ₂} δᵣ} {ΩD' = λ δ ω → ΩT D' {δ} ω}
        {BD' = λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅T D' {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅}
        I∫.⟦ e₀' ⟧≈ I₁.⟦ e₀' ⟧≈ I₂.⟦ e₀' ⟧≈ ⟦ e₀' ⟧≈ᴿ (Ω≈ e₀') (𝔅≈ e₀')
        {d∫' = I∫.⟦ d' ⟧t} {d₁' = I₁.⟦ d' ⟧t} {d₂' = I₂.⟦ d' ⟧t} {dᵣ' = λ δ₁ δ₂ δᵣ → ⟦ d' ⟧tᴿ {δ₁} {δ₂} δᵣ} {dω' = λ δ ω → Ωt d' {δ} ω}
        {d𝔅' = λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅t d' {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅}
        I∫.⟦ eA ⟧≈ I₁.⟦ eA ⟧≈ I₂.⟦ eA ⟧≈ ⟦ eA ⟧≈ᴿ (Ω≈ eA) (𝔅≈ eA)
        I∫.⟦ ea ⟧≈t I₁.⟦ ea ⟧≈t I₂.⟦ ea ⟧≈t ⟦ ea ⟧≈tᴿ (Ω≈t ea) (𝔅≈t ea)
        I∫.⟦ X ⟧≈ I₁.⟦ X ⟧≈ I₂.⟦ X ⟧≈ ⟦ X ⟧≈ᴿ (Ω≈ X) (𝔅≈ X)
        I∫.⟦ Y ⟧≈ I₁.⟦ Y ⟧≈ I₂.⟦ Y ⟧≈ ⟦ Y ⟧≈ᴿ (Ω≈ Y) (𝔅≈ Y)
        I∫.⟦ eC ⟧≈ I₁.⟦ eC ⟧≈ I₂.⟦ eC ⟧≈ ⟦ eC ⟧≈ᴿ (Ω≈ eC) (𝔅≈ eC)
        I∫.⟦ eD ⟧≈ I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈ ⟦ eD ⟧≈ᴿ (Ω≈ eD) (𝔅≈ eD)
        I∫.⟦ ed ⟧≈t I₁.⟦ ed ⟧≈t I₂.⟦ ed ⟧≈t ⟦ ed ⟧≈tᴿ (Ω≈t ed) (𝔅≈t ed)
        I∫.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
        I₁.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
        I₂.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
        ⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈tᴿ
        (Ω≈t (JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed))
  𝔅≈t (rflC {Γ} {A} {B} e p) =
    rflCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ e ⟧≈ᴿ
          {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT B {γ} ω} (Ω≈ e)
          {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T B {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ e)
          I∫.⟦ p ⟧≈t I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ (Ω≈t p) (𝔅≈t p)
          I∫.⟦ IdC e p p ⟧≈ I₁.⟦ IdC e p p ⟧≈ I₂.⟦ IdC e p p ⟧≈ ⟦ IdC e p p ⟧≈ᴿ (Ω≈ (IdC e p p))
          (lazyᶠ (IdCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ (Ω≈ e) (𝔅≈ e)
                       I∫.⟦ p ⟧≈t I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ (Ω≈t p) (𝔅≈t p)
                       I∫.⟦ p ⟧≈t I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ (Ω≈t p) (𝔅≈t p)
                       I∫.⟦ IdC e p p ⟧≈ I₁.⟦ IdC e p p ⟧≈ I₂.⟦ IdC e p p ⟧≈ ⟦ IdC e p p ⟧≈ᴿ (Ω≈ (IdC e p p))))
          I∫.⟦ rflC e p ⟧≈t I₁.⟦ rflC e p ⟧≈t I₂.⟦ rflC e p ⟧≈t ⟦ rflC e p ⟧≈tᴿ (Ω≈t (rflC e p))
  𝔅≈t unlam-lam     = reflᶠ
  𝔅≈t lam-unlam     = reflᶠ
  𝔅≈t unlamo-lamo   = reflᶠ
  𝔅≈t lamo-unlamo   = reflᶠ
  𝔅≈t lam[]         = reflᶠ
  𝔅≈t lamo[]        = reflᶠ
  𝔅≈t unlam[]       = reflᶠ
  𝔅≈t unlamo[]      = reflᶠ
  𝔅≈t (unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s}) =
    unlamΠCB I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ d ⟧≈ᴿ
             {ΩA' = λ γ ω → ΩT A' {γ} ω} {ΩA = λ γ ω → ΩT A {γ} ω} (Ω≈ d)
             {BA' = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ d)
             ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (Ω≈ ([]≈ {σ = wk {A = A}} d))
             (subB {Y𝔅 = 𝔅C (Γ ▷ A)} {X𝔅 = 𝔅C Γ} I∫.⟦ wk {A = A} ⟧S I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S
                   (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS (wk {A = A}) {δ} ω) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S (wk {A = A}) {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
                   I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ}
                   ⟦ d ⟧≈ᴿ ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT A' {γ} ω}
                   (Ω≈ d) (Ω≈ ([]≈ {σ = wk {A = A}} d))
                   {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ d))
             ⟦ []≈ {σ = wk {A = A'}} (sym≈ d) ⟧≈ᴿ (Ω≈ ([]≈ {σ = wk {A = A'}} (sym≈ d)))
             (subB {Y𝔅 = 𝔅C (Γ ▷ A')} {X𝔅 = 𝔅C Γ} I∫.⟦ wk {A = A'} ⟧S I₁.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S
                   (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A'} ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS (wk {A = A'}) {δ} ω) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S (wk {A = A'}) {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
                   I∫.⟦ sym≈ d ⟧≈ I₁.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ}
                   ⟦ sym≈ d ⟧≈ᴿ ⟦ []≈ {σ = wk {A = A'}} (sym≈ d) ⟧≈ᴿ {ΩA = λ γ ω → ΩT A' {γ} ω} {ΩB = λ γ ω → ΩT A {γ} ω}
                   (Ω≈ (sym≈ d)) (Ω≈ ([]≈ {σ = wk {A = A'}} (sym≈ d)))
                   {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g}
                   (symB I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ ⟦ sym≈ d ⟧≈ᴿ (Ω≈ d) (Ω≈ (sym≈ d)) (𝔅≈ d)))
             I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ {xa₁} {xa₂} xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ {xa₁} {xa₂} xaᵣ} ⟦ e ⟧≈ᴿ
             {ΩB' = λ xa ω → ΩT B' {xa} ω} {ΩB = λ xa ω → ΩT B {xa} ω} (Ω≈ e)
             {BB' = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B' {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} (𝔅≈ e)
             I∫.⟦ e' ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ ⟦ e' ⟧≈ᴿ (Ω≈ e') (𝔅≈ e')
             I∫.⟦ ΠC d e ⟧≈ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ ⟦ ΠC d e ⟧≈ᴿ (Ω≈ (ΠC d e))
             (ΠCB I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ} ⟦ d ⟧≈ᴿ
                  {ΩA = λ γ ω → ΩT A {γ} ω} {ΩA' = λ γ ω → ΩT A' {γ} ω} (Ω≈ d)
                  {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BA' = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ d)
                  ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ (Ω≈ ([]≈ {σ = wk {A = A}} d))
                  (subB {Y𝔅 = 𝔅C (Γ ▷ A)} {X𝔅 = 𝔅C Γ} I∫.⟦ wk {A = A} ⟧S I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S
                        (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ {δ₁} {δ₂} δᵣ) (λ δ ω → ΩS (wk {A = A}) {δ} ω) (λ δ∫ δ₁ δ₂ δᵣ δω δ𝔅 → 𝔅S (wk {A = A}) {δ∫} {δ₁} {δ₂} {δᵣ} {δω} δ𝔅)
                        I∫.⟦ d ⟧≈ I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ {γ₁} {γ₂} γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ {γ₁} {γ₂} γᵣ}
                        ⟦ d ⟧≈ᴿ ⟦ []≈ {σ = wk {A = A}} d ⟧≈ᴿ {ΩA = λ γ ω → ΩT A {γ} ω} {ΩB = λ γ ω → ΩT A' {γ} ω}
                        (Ω≈ d) (Ω≈ ([]≈ {σ = wk {A = A}} d))
                        {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A' {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} (𝔅≈ d))
                  I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ {xa₁} {xa₂} xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ {xa₁} {xa₂} xaᵣ} ⟦ e ⟧≈ᴿ
                  {ΩB = λ xa ω → ΩT B {xa} ω} {ΩB' = λ xa ω → ΩT B' {xa} ω} (Ω≈ e)
                  {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} {BB' = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B' {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} (𝔅≈ e)
                  I∫.⟦ ΠC d e ⟧≈ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ ⟦ ΠC d e ⟧≈ᴿ (Ω≈ (ΠC d e)))
             (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t s {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
             I∫.⟦ unlam-ΠC d e e' {s} ⟧≈t I₁.⟦ unlam-ΠC d e e' {s} ⟧≈t I₂.⟦ unlam-ΠC d e e' {s} ⟧≈t
             ⟦ unlam-ΠC d e e' {s} ⟧≈tᴿ (Ω≈t (unlam-ΠC d e e' {s}))
  𝔅≈t (unlamo-ΠoC {Γ} {B} {B'} e {s}) =
    unlamoΠoCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ {xa₁} {xa₂} xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ {xa₁} {xa₂} xaᵣ} ⟦ e ⟧≈ᴿ
               {ΩB' = λ xo ω → ΩT B' {xo} ω} {ΩB = λ xo ω → ΩT B {xo} ω} (Ω≈ e)
               {BB' = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B' {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} (𝔅≈ e)
               ⟦ ΠoC e ⟧≈ᴿ (Ω≈ (ΠoC e))
               (ΠoCB I∫.⟦ e ⟧≈ I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ {xa₁} {xa₂} xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ {xa₁} {xa₂} xaᵣ} ⟦ e ⟧≈ᴿ
                     {ΩB = λ xo ω → ΩT B {xo} ω} {ΩB' = λ xo ω → ΩT B' {xo} ω} (Ω≈ e)
                     {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} {BB' = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B' {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅} (𝔅≈ e)
                     ⟦ ΠoC e ⟧≈ᴿ (Ω≈ (ΠoC e)))
               (λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅t s {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g)
               I∫.⟦ unlamo-ΠoC e {s} ⟧≈t I₁.⟦ unlamo-ΠoC e {s} ⟧≈t I₂.⟦ unlamo-ΠoC e {s} ⟧≈t ⟦ unlamo-ΠoC e {s} ⟧≈tᴿ
               (Ω≈t (unlamo-ΠoC e {s}))
  𝔅≈t (lamC {Γ} {A} {B} e) =
    lamCB {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅}
          I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e) ⟦ lamC e ⟧≈tᴿ (Ω≈t (lamC e)) (𝔅≈t e)
  𝔅≈t (unlamC {Γ} {A} {B} e) =
    unlamCB {BA = λ γ∫ γ₁ γ₂ γᵣ ω g → 𝔅T A {γ∫} {γ₁} {γ₂} {γᵣ} {ω} g} {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅}
            I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e) ⟦ unlamC e ⟧≈tᴿ (Ω≈t (unlamC e)) (𝔅≈t e)
  𝔅≈t (lamoC {Γ} {B} e) =
    lamoCB {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅}
           I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e) ⟦ lamoC e ⟧≈tᴿ (Ω≈t (lamoC e)) (𝔅≈t e)
  𝔅≈t (unlamoC {Γ} {B} e) =
    unlamoCB {BB = λ xa∫ xa₁ xa₂ xaᵣ xaω xa𝔅 → 𝔅T B {xa∫} {xa₁} {xa₂} {xaᵣ} {xaω} xa𝔅}
             I∫.⟦ e ⟧≈t I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ω≈t e) ⟦ unlamoC e ⟧≈tᴿ (Ω≈t (unlamoC e)) (𝔅≈t e)
