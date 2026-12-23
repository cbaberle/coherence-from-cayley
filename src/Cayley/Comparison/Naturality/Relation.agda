{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Every type, term, and conversion of the outer language preserves a
-- relation between two graphs that lies over a map of objects and is closed
-- under composition.
--
-- This is the relational model of Syntax.RelationalModel, for graphs over
-- two different types of objects.  We call it the naturality relation
-- (NatI).  Restricting a cone to a smaller one, restricting it to a face,
-- and evaluating it at a top simplex are all instances.
--
-- Data.  Two graphs with compositions on two types of objects,
--
--   (Ob', H', m')  "small"     (Ob, H, m)  "big",
--
-- a map of objects ι : Ob' → Ob, and a relation S of letters over it,
-- S a b : H' a b → H (ι a) (ι b) → Set, closed under composition (Sm).
-- The relation is arbitrary: the graph of a strict functor (a full
-- subgraph inclusion, S u' u = u' ≡ u with H' a b = H (ι a) (ι b) on the
-- nose; an inclusion of a subgraph; a face-induced map G_{k+1,k} →
-- G_{k+1,n}), or a relation that is the graph of a map only where the
-- map is functorial (evaluation of a family graph at a label: empty on
-- letters into the evaluated object, so that closure under composition
-- is vacuous where the evaluation is not functorial).
--
-- Every context, type, object, substitution and term of Syntax.Base gets a
-- relational interpretation between its two interpretations
-- (Interp H' m', Interp H m), exactly as in Syntax.RelationalModel, whose
-- relational model is the case Ob' = Ob, ι = id, S = the graph of F:
--
--   ⟦ Γ ⟧Cᴺ γ₁ γ₂      related points; at an object binder, a path
--                       ι o₁ ≡ o₂;
--   ⟦ A ⟧Tᴺ γᵣ a₁ a₂   related values: hom is S at refl object paths;
--                       Id and IdV are paths over (PathOver2); Π sends
--                       related arguments to related results; Πo sends
--                       a small object o₁, a big one o₂ and a path
--                       ι o₁ ≡ o₂ to related results (the restriction:
--                       Πo is contravariant in ι, so the relation is not
--                       a map in either direction there);
--   ⟦ x ⟧oᴺ γᵣ          ι (small object) ≡ big object;
--   ⟦ σ ⟧Sᴺ, ⟦ t ⟧tᴺ     the fundamental lemma: substitutions and terms
--                       preserve the relation;
--   ⟦ e ⟧≈ᴺ, ⟦ e ⟧≈sᴺ, ⟦ e ⟧≈tᴺ   every conversion respects it, as outer
--                       equalities of whole interpretations over
--                       Interp's.
--
-- The model is Syntax.RelationalModel's RelModel with the object relation ι
-- o₁ ≡ o₂ and the letter relation S.  Syntax.RelationalModel's generic
-- lemmas that do not mention objects are reused as they are (they are
-- generic in the two point types); those that do are restated here over ι
-- (ObN, coeON, oApN, oTrN, ΠoCN, lamoCN, unlamoCN, unlamoΠoCN, ,oCN, ,o∘N,
-- hsN, ·CN, ·[]N), each matched on reflᶠ (outer K), Interp's equalities
-- last.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.Relation where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel

------------------------------------------------------------------------
-- The generic lemmas that mention objects, over a map of objects ι.

module ObjN {Ob' Ob : Set} (ι : Ob' → Ob) where

  module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} where

    -- Families of related objects, and their transport.
    ObN : (X₁ → Ob') → (X₂ → Ob) → Set
    ObN f₁ f₂ = (x₁ : X₁) (x₂ : X₂) → Xᵣ x₁ x₂ → ι (f₁ x₁) ≡ f₂ x₂

    coeON : {f₁ g₁ : X₁ → Ob'} {f₂ g₂ : X₂ → Ob} → f₁ ≡ᶠ g₁ → f₂ ≡ᶠ g₂ → ObN f₁ f₂ → ObN g₁ g₂
    coeON reflᶠ reflᶠ h = h

    ΠoCN : {G₁ G₁' : Σ X₁ (λ _ → Ob') → Set} {G₂ G₂' : Σ X₂ (λ _ → Ob) → Set} (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
           {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁ G₂} {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁' G₂'}
         → RB ≡ᶠ rx E₁ E₂ RB'
         → _≡ᶠ_ {A = RelF Xᵣ (λ x → (o : Ob') → G₁ (x , o)) (λ x → (o : Ob) → G₂ (x , o))}
                (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂))
                (rx (apᶠ (λ K x → (o : Ob') → K (x , o)) E₁) (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂)
                    (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB' (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)))
    ΠoCN reflᶠ reflᶠ reflᶠ = reflᶠ

    lamoCN : {G₁ : Σ X₁ (λ _ → Ob') → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set}
             {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁ G₂} {t₁ t₁' : (xo : Σ X₁ (λ _ → Ob')) → G₁ xo} {t₂ t₂' : (xo : Σ X₂ (λ _ → Ob)) → G₂ xo}
             (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
             {tᴿ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) RB t₁ t₂} {t'ᴿ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) RB t₁' t₂'}
           → coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)} {R = RB} T₁ T₂ tᴿ ≡ᶠ t'ᴿ
           → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)}
                  (apᶠ (λ f γ o → f (γ , o)) T₁) (apᶠ (λ f γ o → f (γ , o)) T₂)
                  (λ x₁ x₂ xᵣ o₁ o₂ p → tᴿ (x₁ , o₁) (x₂ , o₂) (xᵣ , p))
             ≡ᶠ (λ x₁ x₂ xᵣ o₁ o₂ p → t'ᴿ (x₁ , o₁) (x₂ , o₂) (xᵣ , p))
    lamoCN reflᶠ reflᶠ reflᶠ = reflᶠ

    unlamoCN : {G₁ : Σ X₁ (λ _ → Ob') → Set} {G₂ : Σ X₂ (λ _ → Ob) → Set}
               {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁ G₂} {t₁ t₁' : (x : X₁) (o : Ob') → G₁ (x , o)} {t₂ t₂' : (x : X₂) (o : Ob) → G₂ (x , o)}
               (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
               {tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) t₁ t₂}
               {t'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) t₁' t₂'}
             → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)}
                    T₁ T₂ tᴿ ≡ᶠ t'ᴿ
             → coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T₁) (apᶠ (λ f γ → f (fst γ) (snd γ)) T₂)
                    (λ xo₁ xo₂ xoᵣ → tᴿ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
               ≡ᶠ (λ xo₁ xo₂ xoᵣ → t'ᴿ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
    unlamoCN reflᶠ reflᶠ reflᶠ = reflᶠ

    unlamoΠoCN : {G₁ G₁' : Σ X₁ (λ _ → Ob') → Set} {G₂ G₂' : Σ X₂ (λ _ → Ob) → Set} (E₁ : G₁ ≡ᶠ G₁') (E₂ : G₂ ≡ᶠ G₂')
                 {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁' G₂'} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)) G₁ G₂}
                 (Eᵣ : RB ≡ᶠ rx E₁ E₂ RB')
                 {s₁ : (x : X₁) (o : Ob') → G₁ (x , o)} {s₂ : (x : X₂) (o : Ob) → G₂ (x , o)}
                 (sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) s₁ s₂)
                 (W₁ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob') → K (x , o)) E₁) (fst xo)) (s₁ (fst xo)) (snd xo))
                       ≡ᶠ (λ xo → coeᶠ (hap E₁ xo) (s₁ (fst xo) (snd xo))))
                 (W₂ : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob) → K (x , o)) E₂) (fst xo)) (s₂ (fst xo)) (snd xo))
                       ≡ᶠ (λ xo → coeᶠ (hap E₂ xo) (s₂ (fst xo) (snd xo))))
               → coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)} {R = RB'} W₁ W₂
                      (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 (ΠoCN E₁ E₂ {RB = RB} {RB' = RB'} Eᵣ) (fst xo₁) (fst xo₂) (fst xoᵣ) (s₁ (fst xo₁)) (s₂ (fst xo₂)))
                                            (sᴿ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
                 ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 Eᵣ xo₁ xo₂ xoᵣ (s₁ (fst xo₁) (snd xo₁)) (s₂ (fst xo₂) (snd xo₂)))
                                          (sᴿ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
    unlamoΠoCN reflᶠ reflᶠ reflᶠ sᴿ reflᶠ reflᶠ = reflᶠ

  module _ {Y₁ Y₂ X₁ X₂ : Set} {Yᵣ : Y₁ → Y₂ → Set} {Xᵣ : X₁ → X₂ → Set} where

    -- Object paths: reindexing, and composition along a substitution.
    oApN : (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂)
           {f₁ g₁ : X₁ → Ob'} {f₂ g₂ : X₂ → Ob} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) {u : ObN {Xᵣ = Xᵣ} f₁ f₂} {v : ObN {Xᵣ = Xᵣ} g₁ g₂}
         → coeON p₁ p₂ u ≡ᶠ v
         → coeON {Xᵣ = Yᵣ} (apᶠ (λ f y → f (t₁ y)) p₁) (apᶠ (λ f y → f (t₂ y)) p₂) (λ y₁ y₂ yᵣ → u (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ))
           ≡ᶠ (λ y₁ y₂ yᵣ → v (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ))
    oApN t₁ t₂ tᵣ reflᶠ reflᶠ reflᶠ = reflᶠ

    oTrN : (t₁ : Y₁ → X₁) (t₂ : Y₂ → X₂) (tᵣ : SubR Yᵣ Xᵣ t₁ t₂)
           {f₁ g₁ : X₁ → Ob'} {f₂ g₂ : X₂ → Ob} (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂)
           {h₁ : Y₁ → Ob'} {h₂ : Y₂ → Ob} (q₁ : (λ y → g₁ (t₁ y)) ≡ᶠ h₁) (q₂ : (λ y → g₂ (t₂ y)) ≡ᶠ h₂)
           {u : ObN {Xᵣ = Xᵣ} f₁ f₂} {v : ObN {Xᵣ = Xᵣ} g₁ g₂} {w : ObN {Xᵣ = Yᵣ} h₁ h₂}
         → coeON p₁ p₂ u ≡ᶠ v → coeON q₁ q₂ (λ y₁ y₂ yᵣ → v (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ w
         → coeON (trᶠ (apᶠ (λ f y → f (t₁ y)) p₁) q₁) (trᶠ (apᶠ (λ f y → f (t₂ y)) p₂) q₂)
                 (λ y₁ y₂ yᵣ → u (t₁ y₁) (t₂ y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ w
    oTrN t₁ t₂ tᵣ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  module _ {X₁ X₂ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} where

    ,oCN : {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂} (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂)
           {σᴿ : SubR Xᵣ Yᵣ f₁ f₂} {τᴿ : SubR Xᵣ Yᵣ g₁ g₂} → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ σᴿ ≡ᶠ τᴿ
         → {a₁ : X₁ → Ob'} {a₂ : X₂ → Ob} (aᴿ : ObN {Xᵣ = Xᵣ} a₁ a₂)
         → coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)} (apᶠ (λ f γ → f γ , a₁ γ) P₁) (apᶠ (λ f γ → f γ , a₂ γ) P₂)
                (λ δ₁ δ₂ δᵣ → σᴿ δ₁ δ₂ δᵣ , aᴿ δ₁ δ₂ δᵣ) ≡ᶠ (λ δ₁ δ₂ δᵣ → τᴿ δ₁ δ₂ δᵣ , aᴿ δ₁ δ₂ δᵣ)
    ,oCN reflᶠ reflᶠ E aᴿ = apᶠ (λ h δ₁ δ₂ δᵣ → h δ₁ δ₂ δᵣ , aᴿ δ₁ δ₂ δᵣ) E

    ,o∘N : {u₁ v₁ : X₁ → Ob'} {u₂ v₂ : X₂ → Ob} (h₁ : X₁ → Y₁) (h₂ : X₂ → Y₂) (hᵣ : SubR Xᵣ Yᵣ h₁ h₂)
           (p₁ : u₁ ≡ᶠ v₁) (p₂ : u₂ ≡ᶠ v₂) {uᴿ : ObN {Xᵣ = Xᵣ} u₁ u₂} {vᴿ : ObN {Xᵣ = Xᵣ} v₁ v₂}
         → coeON {Xᵣ = Xᵣ} p₁ p₂ uᴿ ≡ᶠ vᴿ
         → coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)} (apᶠ (λ f γ → h₁ γ , f γ) p₁) (apᶠ (λ f γ → h₂ γ , f γ) p₂)
                (λ δ₁ δ₂ δᵣ → hᵣ δ₁ δ₂ δᵣ , uᴿ δ₁ δ₂ δᵣ) ≡ᶠ (λ δ₁ δ₂ δᵣ → hᵣ δ₁ δ₂ δᵣ , vᴿ δ₁ δ₂ δᵣ)
    ,o∘N h₁ h₂ hᵣ reflᶠ reflᶠ U = apᶠ (λ w δ₁ δ₂ δᵣ → hᵣ δ₁ δ₂ δᵣ , w δ₁ δ₂ δᵣ) U

------------------------------------------------------------------------
-- The model.

module NatI {Ob' Ob : Set} (ι : Ob' → Ob) (H' : Ob' → Ob' → Set) (H : Ob → Ob → Set)
            (m' : (a b c : Ob') → H' b c → H' a b → H' a c) (m : (a b c : Ob) → H b c → H a b → H a c)
            (S : (a b : Ob') → H' a b → H (ι a) (ι b) → Set)
            (Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
                → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f)) where

  open Syntax
  open ObjN ι
  module I₁ = Interp H' m'
  module I₂ = Interp H m

  -- The letter relation, at a pair of object paths.
  homN : {x₁ y₁ : Ob'} {x₂ y₂ : Ob} → ι x₁ ≡ x₂ → ι y₁ ≡ y₂ → H' x₁ y₁ → H x₂ y₂ → Set
  homN {x} {y} refl refl u u' = S x y u u'

  -- Closure under composition, at object paths.
  compN : {a₁ b₁ c₁ : Ob'} {a₂ b₂ c₂ : Ob} (pa : ι a₁ ≡ a₂) (pb : ι b₁ ≡ b₂) (pc : ι c₁ ≡ c₂)
          {s₁ : H' b₁ c₁} {s₂ : H b₂ c₂} {t₁ : H' a₁ b₁} {t₂ : H a₂ b₂}
        → homN pb pc s₁ s₂ → homN pa pb t₁ t₂ → homN pa pc (m' a₁ b₁ c₁ s₁ t₁) (m a₂ b₂ c₂ s₂ t₂)
  compN {a} {b} {c} refl refl refl sᵣ tᵣ = Sm a b c sᵣ tᵣ

  -- The hom relation along object substitution.
  hsN : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {fa₁ ga₁ fb₁ gb₁ : X₁ → Ob'} {fa₂ ga₂ fb₂ gb₂ : X₂ → Ob}
        (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂)
        {ua : ObN {Xᵣ = Xᵣ} fa₁ fa₂} {va : ObN {Xᵣ = Xᵣ} ga₁ ga₂} {ub : ObN {Xᵣ = Xᵣ} fb₁ fb₂} {vb : ObN {Xᵣ = Xᵣ} gb₁ gb₂}
      → coeON pa₁ pa₂ ua ≡ᶠ va → coeON pb₁ pb₂ ub ≡ᶠ vb
      → (P₁ : (λ x → H' (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H' (ga₁ x) (gb₁ x))) (P₂ : (λ x → H (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → H (ga₂ x) (gb₂ x)))
      → _≡ᶠ_ {A = RelF Xᵣ (λ x → H' (fa₁ x) (fb₁ x)) (λ x → H (fa₂ x) (fb₂ x))}
             (λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) (rx P₁ P₂ (λ x₁ x₂ xᵣ → homN (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ)))
  hsN reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Composition, under a conversion of each factor, and under substitution.
  ·CN : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {fa₁ fb₁ fc₁ : X₁ → Ob'} {fa₂ fb₂ fc₂ : X₂ → Ob}
        (ua : ObN {Xᵣ = Xᵣ} fa₁ fa₂) (ub : ObN {Xᵣ = Xᵣ} fb₁ fb₂) (uc : ObN {Xᵣ = Xᵣ} fc₁ fc₂)
        {s₁ s₁' : (x : X₁) → H' (fb₁ x) (fc₁ x)} {s₂ s₂' : (x : X₂) → H (fb₂ x) (fc₂ x)} (S₁ : s₁ ≡ᶠ s₁') (S₂ : s₂ ≡ᶠ s₂')
        {sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homN (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s₁ s₂}
        {s'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homN (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s₁' s₂'}
        (Sᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homN (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} S₁ S₂ sᴿ ≡ᶠ s'ᴿ)
        {t₁ t₁' : (x : X₁) → H' (fa₁ x) (fb₁ x)} {t₂ t₂' : (x : X₂) → H (fa₂ x) (fb₂ x)} (T₁ : t₁ ≡ᶠ t₁') (T₂ : t₂ ≡ᶠ t₂')
        {tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t₁ t₂}
        {t'ᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t₁' t₂'}
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)} T₁ T₂ tᴿ ≡ᶠ t'ᴿ)
        (W₁ : (λ γ → m' (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ)) ≡ᶠ (λ γ → m' (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁' γ) (t₁' γ)))
        (W₂ : (λ γ → m (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ)) ≡ᶠ (λ γ → m (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂' γ) (t₂' γ)))
      → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} W₁ W₂
             (λ x₁ x₂ xᵣ → compN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (sᴿ x₁ x₂ xᵣ) (tᴿ x₁ x₂ xᵣ))
        ≡ᶠ (λ x₁ x₂ xᵣ → compN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (s'ᴿ x₁ x₂ xᵣ) (t'ᴿ x₁ x₂ xᵣ))
  ·CN ua ub uc reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ·[]N : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set}
         {fa₁ ga₁ fb₁ gb₁ fc₁ gc₁ : X₁ → Ob'} {fa₂ ga₂ fb₂ gb₂ fc₂ gc₂ : X₂ → Ob}
         (pa₁ : fa₁ ≡ᶠ ga₁) (pa₂ : fa₂ ≡ᶠ ga₂) (pb₁ : fb₁ ≡ᶠ gb₁) (pb₂ : fb₂ ≡ᶠ gb₂) (pc₁ : fc₁ ≡ᶠ gc₁) (pc₂ : fc₂ ≡ᶠ gc₂)
         {ua : ObN {Xᵣ = Xᵣ} fa₁ fa₂} {va : ObN {Xᵣ = Xᵣ} ga₁ ga₂} {ub : ObN {Xᵣ = Xᵣ} fb₁ fb₂} {vb : ObN {Xᵣ = Xᵣ} gb₁ gb₂}
         {uc : ObN {Xᵣ = Xᵣ} fc₁ fc₂} {vc : ObN {Xᵣ = Xᵣ} gc₁ gc₂}
         (Ua : coeON pa₁ pa₂ ua ≡ᶠ va) (Ub : coeON pb₁ pb₂ ub ≡ᶠ vb) (Uc : coeON pc₁ pc₂ uc ≡ᶠ vc)
         (Hab₁ : (λ x → H' (fa₁ x) (fb₁ x)) ≡ᶠ (λ x → H' (ga₁ x) (gb₁ x))) (Hab₂ : (λ x → H (fa₂ x) (fb₂ x)) ≡ᶠ (λ x → H (ga₂ x) (gb₂ x)))
         (Hbc₁ : (λ x → H' (fb₁ x) (fc₁ x)) ≡ᶠ (λ x → H' (gb₁ x) (gc₁ x))) (Hbc₂ : (λ x → H (fb₂ x) (fc₂ x)) ≡ᶠ (λ x → H (gb₂ x) (gc₂ x)))
         (Hac₁ : (λ x → H' (fa₁ x) (fc₁ x)) ≡ᶠ (λ x → H' (ga₁ x) (gc₁ x))) (Hac₂ : (λ x → H (fa₂ x) (fc₂ x)) ≡ᶠ (λ x → H (ga₂ x) (gc₂ x)))
         {s₁ : (x : X₁) → H' (fb₁ x) (fc₁ x)} {s₂ : (x : X₂) → H (fb₂ x) (fc₂ x)}
         (sᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homN (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s₁ s₂)
         {t₁ : (x : X₁) → H' (fa₁ x) (fb₁ x)} {t₂ : (x : X₂) → H (fa₂ x) (fb₂ x)}
         (tᴿ : TmR Xᵣ (λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t₁ t₂)
         (W₁ : (λ γ → m' (fa₁ γ) (fb₁ γ) (fc₁ γ) (s₁ γ) (t₁ γ))
               ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₁) γ) (m' (ga₁ γ) (gb₁ γ) (gc₁ γ) (coeᶠ (hap Hbc₁ γ) (s₁ γ)) (coeᶠ (hap Hab₁ γ) (t₁ γ)))))
         (W₂ : (λ γ → m (fa₂ γ) (fb₂ γ) (fc₂ γ) (s₂ γ) (t₂ γ))
               ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac₂) γ) (m (ga₂ γ) (gb₂ γ) (gc₂ γ) (coeᶠ (hap Hbc₂ γ) (s₂ γ)) (coeᶠ (hap Hab₂ γ) (t₂ γ)))))
       → coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homN (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} W₁ W₂
              (λ x₁ x₂ xᵣ → compN (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (sᴿ x₁ x₂ xᵣ) (tᴿ x₁ x₂ xᵣ))
         ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (symR Hac₁ Hac₂ {RA = λ y₁ y₂ yᵣ → homN (ua y₁ y₂ yᵣ) (uc y₁ y₂ yᵣ)}
                                               {RB = λ y₁ y₂ yᵣ → homN (va y₁ y₂ yᵣ) (vc y₁ y₂ yᵣ)}
                                               (hsN pa₁ pa₂ pc₁ pc₂ Ua Uc Hac₁ Hac₂)) x₁ x₂ xᵣ
                                     (m' (ga₁ x₁) (gb₁ x₁) (gc₁ x₁) (coeᶠ (hap Hbc₁ x₁) (s₁ x₁)) (coeᶠ (hap Hab₁ x₁) (t₁ x₁)))
                                     (m (ga₂ x₂) (gb₂ x₂) (gc₂ x₂) (coeᶠ (hap Hbc₂ x₂) (s₂ x₂)) (coeᶠ (hap Hab₂ x₂) (t₂ x₂))))
                               (compN (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ) (vc x₁ x₂ xᵣ)
                                      (coeᶠ (hap5 (hsN pb₁ pb₂ pc₁ pc₂ Ub Uc Hbc₁ Hbc₂) x₁ x₂ xᵣ (s₁ x₁) (s₂ x₂)) (sᴿ x₁ x₂ xᵣ))
                                      (coeᶠ (hap5 (hsN pa₁ pa₂ pb₁ pb₂ Ua Ub Hab₁ Hab₂) x₁ x₂ xᵣ (t₁ x₁) (t₂ x₂)) (tᴿ x₁ x₂ xᵣ))))
  ·[]N reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sᴿ tᴿ reflᶠ reflᶠ = reflᶠ

  ⟦_⟧Cᴺ : (Γ : Con) → I₁.⟦ Γ ⟧C → I₂.⟦ Γ ⟧C → Set
  ⟦_⟧Tᴺ : {Γ : Con} (A : Ty Γ) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
        → ⟦ Γ ⟧Cᴺ γ₁ γ₂ → I₁.⟦ A ⟧T γ₁ → I₂.⟦ A ⟧T γ₂ → Set
  ⟦_⟧oᴺ : {Γ : Con} (x : Obj Γ) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
        → ⟦ Γ ⟧Cᴺ γ₁ γ₂ → ι (I₁.⟦ x ⟧o γ₁) ≡ I₂.⟦ x ⟧o γ₂
  ⟦_⟧Sᴺ : {Δ Γ : Con} (σ : Sub Δ Γ) {δ₁ : I₁.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C}
        → ⟦ Δ ⟧Cᴺ δ₁ δ₂ → ⟦ Γ ⟧Cᴺ (I₁.⟦ σ ⟧S δ₁) (I₂.⟦ σ ⟧S δ₂)
  ⟦_⟧tᴺ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
          (γᵣ : ⟦ Γ ⟧Cᴺ γ₁ γ₂) → ⟦ A ⟧Tᴺ γᵣ (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂)

  oLᴺ    : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ)
         → coeON {Xᵣ = ⟦ Δ ⟧Cᴺ} (I₁.oL x σ) (I₂.oL x σ) (λ δ₁ δ₂ δᵣ → ⟦ x ⟧oᴺ (⟦ σ ⟧Sᴺ δᵣ)) ≡ᶠ (λ δ₁ δ₂ δᵣ → ⟦ x [ σ ]o ⟧oᴺ δᵣ)
  ⟦_⟧≈ᴺ  : {Γ : Con} {A B : Ty Γ} (e : A ≈ B)
         → _≡ᶠ_ {A = RelF ⟦ Γ ⟧Cᴺ I₁.⟦ A ⟧T I₂.⟦ A ⟧T}
                (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ) (rx I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ))
  ⟦_⟧≈sᴺ : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
         → coeS {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴺ δᵣ)
           ≡ᶠ (λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴺ δᵣ)
  ⟦_⟧≈tᴺ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t)
         → coeT {Xᵣ = ⟦ Γ ⟧Cᴺ} {R = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t (λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴺ γᵣ)
           ≡ᶠ (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴺ γᵣ)

  ⟦ ε ⟧Cᴺ γ₁ γ₂     = ⊤
  ⟦ Γ ▷ A ⟧Cᴺ γ₁ γ₂ = ΣR ⟦ Γ ⟧Cᴺ (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ) γ₁ γ₂
  ⟦ Γ ▷o ⟧Cᴺ γ₁ γ₂  = ΣR ⟦ Γ ⟧Cᴺ (λ γ₁ γ₂ γᵣ o₁ o₂ → ι o₁ ≡ o₂) γ₁ γ₂

  ⟦ hom a b ⟧Tᴺ γᵣ u₁ u₂   = homN (⟦ a ⟧oᴺ γᵣ) (⟦ b ⟧oᴺ γᵣ) u₁ u₂
  ⟦ Id A s t ⟧Tᴺ γᵣ p₁ p₂  = PathOver2 (⟦ A ⟧Tᴺ γᵣ) p₁ p₂ (⟦ s ⟧tᴺ γᵣ) (⟦ t ⟧tᴺ γᵣ)
  ⟦ IdV A a ⟧Tᴺ γᵣ q₁ q₂   = PathOver2 (⟦ A ⟧Tᴺ (fst γᵣ)) q₁ q₂ (⟦ a ⟧tᴺ (fst γᵣ)) (snd γᵣ)
  ⟦ Π A B ⟧Tᴺ {γ₁} {γ₂} γᵣ f₁ f₂ =
    (a₁ : I₁.⟦ A ⟧T γ₁) (a₂ : I₂.⟦ A ⟧T γ₂) (aᵣ : ⟦ A ⟧Tᴺ γᵣ a₁ a₂) → ⟦ B ⟧Tᴺ {γ₁ , a₁} {γ₂ , a₂} (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂)
  ⟦ Πo B ⟧Tᴺ {γ₁} {γ₂} γᵣ f₁ f₂ =
    (o₁ : Ob') (o₂ : Ob) (p : ι o₁ ≡ o₂) → ⟦ B ⟧Tᴺ {γ₁ , o₁} {γ₂ , o₂} (γᵣ , p) (f₁ o₁) (f₂ o₂)
  ⟦ A [ σ ]T ⟧Tᴺ γᵣ        = ⟦ A ⟧Tᴺ (⟦ σ ⟧Sᴺ γᵣ)

  ⟦ oz ⟧oᴺ γᵣ    = snd γᵣ
  ⟦ os x ⟧oᴺ γᵣ  = ⟦ x ⟧oᴺ (fst γᵣ)
  ⟦ oso x ⟧oᴺ γᵣ = ⟦ x ⟧oᴺ (fst γᵣ)

  ⟦ id ⟧Sᴺ δᵣ       = δᵣ
  ⟦ ε ⟧Sᴺ δᵣ        = tt
  ⟦ σ ∘ τ ⟧Sᴺ δᵣ    = ⟦ σ ⟧Sᴺ (⟦ τ ⟧Sᴺ δᵣ)
  ⟦ wk ⟧Sᴺ δᵣ       = fst δᵣ
  ⟦ wko ⟧Sᴺ δᵣ      = fst δᵣ
  ⟦ σ , t ⟧Sᴺ δᵣ    = ⟦ σ ⟧Sᴺ δᵣ , ⟦ t ⟧tᴺ δᵣ
  ⟦ σ ,o a ⟧Sᴺ δᵣ   = ⟦ σ ⟧Sᴺ δᵣ , ⟦ a ⟧oᴺ δᵣ
  ⟦ σ ↑ ⟧Sᴺ δᵣ      = ⟦ σ ⟧Sᴺ (fst δᵣ) , snd δᵣ
  ⟦ σ ↑o ⟧Sᴺ δᵣ     = ⟦ σ ⟧Sᴺ (fst δᵣ) , snd δᵣ
  ⟦ reflV a ⟧Sᴺ δᵣ  = (δᵣ , ⟦ a ⟧tᴺ δᵣ) , refl

  ⟦ vz ⟧tᴺ γᵣ         = snd γᵣ
  ⟦ t [ σ ]t ⟧tᴺ γᵣ   = ⟦ t ⟧tᴺ (⟦ σ ⟧Sᴺ γᵣ)
  ⟦ lam t ⟧tᴺ γᵣ      = λ a₁ a₂ aᵣ → ⟦ t ⟧tᴺ (γᵣ , aᵣ)
  ⟦ unlam t ⟧tᴺ γᵣ    = ⟦ t ⟧tᴺ (fst γᵣ) _ _ (snd γᵣ)
  ⟦ lamo t ⟧tᴺ γᵣ     = λ o₁ o₂ p → ⟦ t ⟧tᴺ (γᵣ , p)
  ⟦ unlamo t ⟧tᴺ γᵣ   = ⟦ t ⟧tᴺ (fst γᵣ) _ _ (snd γᵣ)
  ⟦ rfl a ⟧tᴺ γᵣ      = refl
  ⟦ Jc {A = A} {a = a} C {D} eD d ⟧tᴺ {γ₁} {γ₂} γᵣ =
    JR (⟦ A ⟧Tᴺ (fst (fst γᵣ))) (⟦ a ⟧tᴺ (fst (fst γᵣ)))
       (λ z r → I₁.⟦ C ⟧T ((fst (fst γ₁) , z) , r)) (λ z r → I₂.⟦ C ⟧T ((fst (fst γ₂) , z) , r))
       (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → ⟦ C ⟧Tᴺ {(fst (fst γ₁) , z₁) , r₁} {(fst (fst γ₂) , z₂) , r₂} ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁ c₂)
       -- the base case at C's own relation at reflV a, written reduced,
       -- so that the call is on C (as Interp's Jc clause does)
       (coeᶠ (hap5 {R = λ x₁ x₂ xᵣ → ⟦ D ⟧Tᴺ xᵣ}
                   {R' = rx I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈
                            (λ x₁ x₂ xᵣ → ⟦ C ⟧Tᴺ {(x₁ , I₁.⟦ a ⟧t x₁) , refl} {(x₂ , I₂.⟦ a ⟧t x₂) , refl}
                                                 ((xᵣ , ⟦ a ⟧tᴺ xᵣ) , refl))}
                   ⟦ eD ⟧≈ᴺ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (I₁.⟦ d ⟧t (fst (fst γ₁))) (I₂.⟦ d ⟧t (fst (fst γ₂))))
             (⟦ d ⟧tᴺ (fst (fst γᵣ))))
       (snd γ₁) (snd γ₂) (snd γᵣ)
  ⟦ coe e t ⟧tᴺ {γ₁} {γ₂} γᵣ = coeᶠ (hap5 ⟦ e ⟧≈ᴺ γ₁ γ₂ γᵣ (I₁.⟦ t ⟧t γ₁) (I₂.⟦ t ⟧t γ₂)) (⟦ t ⟧tᴺ γᵣ)
  ⟦ _·_ {a = a} {b} {c} s t ⟧tᴺ γᵣ = compN (⟦ a ⟧oᴺ γᵣ) (⟦ b ⟧oᴺ γᵣ) (⟦ c ⟧oᴺ γᵣ) (⟦ s ⟧tᴺ γᵣ) (⟦ t ⟧tᴺ γᵣ)

  oLᴺ x id                  = reflᶠ
  oLᴺ x (_∘_ {Δ = Δ} {Θ} σ τ) = oTrN {Yᵣ = ⟦ Θ ⟧Cᴺ} {Xᵣ = ⟦ Δ ⟧Cᴺ} I₁.⟦ τ ⟧S I₂.⟦ τ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴺ δᵣ) (I₁.oL x σ) (I₂.oL x σ)
                                   (I₁.oL (x [ σ ]o) τ) (I₂.oL (x [ σ ]o) τ) (oLᴺ x σ) (oLᴺ (x [ σ ]o) τ)
  oLᴺ x wk                  = reflᶠ
  oLᴺ x wko                 = reflᶠ
  oLᴺ (os x) (σ , t)        = oLᴺ x σ
  oLᴺ oz (σ ,o a)           = reflᶠ
  oLᴺ (oso x) (σ ,o a)      = oLᴺ x σ
  oLᴺ (os x) (_↑ {Δ = Δ} {A = A} σ) = oApN {Yᵣ = ⟦ Δ ▷ A [ σ ]T ⟧Cᴺ} {Xᵣ = ⟦ Δ ⟧Cᴺ} fst fst (λ _ _ yᵣ → fst yᵣ) (I₁.oL x σ) (I₂.oL x σ) (oLᴺ x σ)
  oLᴺ oz (σ ↑o)             = reflᶠ
  oLᴺ (oso x) (_↑o {Δ = Δ} σ) = oApN {Yᵣ = ⟦ Δ ▷o ⟧Cᴺ} {Xᵣ = ⟦ Δ ⟧Cᴺ} fst fst (λ _ _ yᵣ → fst yᵣ) (I₁.oL x σ) (I₂.oL x σ) (oLᴺ x σ)
  oLᴺ (os (os x)) (reflV a) = reflᶠ

  ⟦ refl≈ ⟧≈ᴺ          = reflᶠ
  ⟦ sym≈ e ⟧≈ᴺ         = symR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴺ
  ⟦ tr≈ {A = A} {B} {C} e e' ⟧≈ᴺ =
    trR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ}
        {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴺ γᵣ} ⟦ e ⟧≈ᴺ ⟦ e' ⟧≈ᴺ
  ⟦ []≈ {A = A} {B} {σ} e ⟧≈ᴺ =
    subR I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴺ δᵣ) I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ}
         {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ} ⟦ e ⟧≈ᴺ
  ⟦ [≈s] {A = A} e ⟧≈ᴺ = sR I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ) I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴺ
  ⟦ [id] ⟧≈ᴺ           = reflᶠ
  ⟦ [∘] ⟧≈ᴺ            = reflᶠ
  ⟦ hom[] {a = a} {b} {σ} ⟧≈ᴺ =
    hsN (I₁.oL a σ) (I₂.oL a σ) (I₁.oL b σ) (I₂.oL b σ) (oLᴺ a σ) (oLᴺ b σ)
        (I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈) (I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈)
  ⟦ Id[] ⟧≈ᴺ           = reflᶠ
  ⟦ IdV[] ⟧≈ᴺ          = reflᶠ
  ⟦ Π[] ⟧≈ᴺ            = reflᶠ
  ⟦ Πo[] ⟧≈ᴺ           = reflᶠ
  ⟦ IdV↑ ⟧≈ᴺ           = reflᶠ
  ⟦ IdC e es et ⟧≈ᴺ    = lazyᶠ (IdCR I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ ⟦ e ⟧≈ᴺ I₁.⟦ es ⟧≈t I₂.⟦ es ⟧≈t ⟦ es ⟧≈tᴺ
                                     I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t ⟦ et ⟧≈tᴺ I₁.⟦ IdC e es et ⟧≈ I₂.⟦ IdC e es et ⟧≈)
  ⟦ ΠC {A = A} {A'} {B} {B'} d e ⟧≈ᴺ =
    ΠCR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ} {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴺ γᵣ} ⟦ d ⟧≈ᴺ
        (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴺ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
              {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴺ γᵣ} ⟦ d ⟧≈ᴺ)
        I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴺ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴺ xaᵣ} ⟦ e ⟧≈ᴺ
        I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈
  ⟦ ΠoC {B = B} {B'} e ⟧≈ᴺ =
    ΠoCN I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴺ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴺ xaᵣ} ⟦ e ⟧≈ᴺ
  ⟦ refl≈s ⟧≈sᴺ        = reflᶠ
  ⟦ sym≈s {Δ} {Γ} e ⟧≈sᴺ = symS {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴺ
  ⟦ tr≈s {Δ} {Γ} e e' ⟧≈sᴺ = trS {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s ⟦ e ⟧≈sᴺ ⟦ e' ⟧≈sᴺ
  ⟦ ∘C {Γ} {Δ} {Θ} e e' ⟧≈sᴺ = ∘CR {Xᵣ = ⟦ Θ ⟧Cᴺ} {Yᵣ = ⟦ Δ ⟧Cᴺ} {Zᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴺ I₁.⟦ e' ⟧≈s I₂.⟦ e' ⟧≈s ⟦ e' ⟧≈sᴺ
                              I₁.⟦ ∘C e e' ⟧≈s I₂.⟦ ∘C e e' ⟧≈s
  ⟦ id∘ ⟧≈sᴺ           = reflᶠ
  ⟦ ∘id ⟧≈sᴺ           = reflᶠ
  ⟦ ∘∘ ⟧≈sᴺ            = reflᶠ
  ⟦ wk∘, ⟧≈sᴺ          = reflᶠ
  ⟦ wko∘,o ⟧≈sᴺ        = reflᶠ
  ⟦ ,∘ ⟧≈sᴺ            = reflᶠ
  ⟦ ,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ} ⟧≈sᴺ =
    ,o∘N {Xᵣ = ⟦ Θ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} (λ γ → I₁.⟦ σ ⟧S (I₁.⟦ τ ⟧S γ)) (λ γ → I₂.⟦ σ ⟧S (I₂.⟦ τ ⟧S γ)) (λ θ₁ θ₂ θᵣ → ⟦ σ ⟧Sᴺ (⟦ τ ⟧Sᴺ θᵣ))
         (I₁.oL a τ) (I₂.oL a τ) (oLᴺ a τ)
  ⟦ η ⟧≈sᴺ             = reflᶠ
  ⟦ ηo ⟧≈sᴺ            = reflᶠ
  ⟦ εη ⟧≈sᴺ            = reflᶠ
  ⟦ ,C {Γ} {Δ} {A = A} e et ⟧≈sᴺ =
    lazyᶠ (,CR {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ) I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴺ
               I₁.⟦ et ⟧≈t I₂.⟦ et ⟧≈t ⟦ et ⟧≈tᴺ I₁.⟦ ,C {A = A} e et ⟧≈s I₂.⟦ ,C {A = A} e et ⟧≈s)
  ⟦ ,oC {Γ} {Δ} {a = a} e ⟧≈sᴺ = ,oCN {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴺ (λ δ₁ δ₂ δᵣ → ⟦ a ⟧oᴺ δᵣ)
  ⟦ ↑-def ⟧≈sᴺ         = reflᶠ
  ⟦ ↑o-def ⟧≈sᴺ        = reflᶠ
  ⟦ reflV≈ {Γ} {a = a} E ⟧≈sᴺ =
    reflVR {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ a ⟧t I₂.⟦ a ⟧t (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴺ γᵣ) I₁.⟦ E ⟧≈ I₂.⟦ E ⟧≈ ⟦ E ⟧≈ᴺ
           I₁.⟦ reflV≈ {a = a} E ⟧≈s I₂.⟦ reflV≈ {a = a} E ⟧≈s
  ⟦ refl≈t ⟧≈tᴺ        = reflᶠ
  ⟦ sym≈t {Γ} {A} e ⟧≈tᴺ = symT {Xᵣ = ⟦ Γ ⟧Cᴺ} {R = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ
  ⟦ tr≈t {Γ} {A} e e' ⟧≈tᴺ =
    trT {Xᵣ = ⟦ Γ ⟧Cᴺ} {R = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e ⟧≈tᴺ ⟦ e' ⟧≈tᴺ
  ⟦ coe-irr {Γ} {A} {B} e e' {t} ⟧≈tᴺ =
    coeIrrR {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈ {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} ⟦ e ⟧≈ᴺ ⟦ e' ⟧≈ᴺ
            (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴺ γᵣ) I₁.⟦ coe-irr e e' {t} ⟧≈t I₂.⟦ coe-irr e e' {t} ⟧≈t
  ⟦ coe-refl ⟧≈tᴺ      = reflᶠ
  ⟦ coe-coe {Γ} {A} {B} {C} {e} {e'} {t} ⟧≈tᴺ =
    coeCoeR {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ {RC = (λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴺ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)}
            ⟦ e ⟧≈ᴺ ⟦ e' ⟧≈ᴺ (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴺ γᵣ)
            I₁.⟦ coe-coe {e = e} {e'} {t} ⟧≈t I₂.⟦ coe-coe {e = e} {e'} {t} ⟧≈t
  ⟦ coeC {Γ} {A} {B} {e} e' ⟧≈tᴺ =
    coeCR {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ)} ⟦ e ⟧≈ᴺ I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴺ
  ⟦ []tC {Γ} {Δ} {A} {σ = σ} e ⟧≈tᴺ =
    []tCR {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴺ δᵣ) {R = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)}
          I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ
  ⟦ [≈s]t {Γ} {Δ} {A} {t} e ⟧≈tᴺ =
    subtR {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ A ⟧T I₂.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ) I₁.⟦ t ⟧t I₂.⟦ t ⟧t (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴺ γᵣ)
          I₁.⟦ e ⟧≈s I₂.⟦ e ⟧≈s ⟦ e ⟧≈sᴺ I₁.⟦ [≈s]t {A = A} {t} e ⟧≈t I₂.⟦ [≈s]t {A = A} {t} e ⟧≈t
  ⟦ [id]t ⟧≈tᴺ         = reflᶠ
  ⟦ [∘]t ⟧≈tᴺ          = reflᶠ
  ⟦ vz[,] ⟧≈tᴺ         = reflᶠ
  ⟦ coe[] {Γ} {Δ} {A} {B} {e} {t} {σ} ⟧≈tᴺ =
    coe[]R {Xᵣ = ⟦ Δ ⟧Cᴺ} {Yᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴺ δᵣ) I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈
           {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} ⟦ e ⟧≈ᴺ (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴺ γᵣ)
           I₁.⟦ coe[] {e = e} {t} {σ} ⟧≈t I₂.⟦ coe[] {e = e} {t} {σ} ⟧≈t
  ⟦ ·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ} ⟧≈tᴺ =
    ·[]N {Xᵣ = ⟦ Δ ⟧Cᴺ} (I₁.oL a σ) (I₂.oL a σ) (I₁.oL b σ) (I₂.oL b σ) (I₁.oL c σ) (I₂.oL c σ) (oLᴺ a σ) (oLᴺ b σ) (oLᴺ c σ)
         I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₁.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = b} {c} {σ} ⟧≈
         I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈
         (λ δ₁ δ₂ δᵣ → ⟦ s ⟧tᴺ (⟦ σ ⟧Sᴺ δᵣ)) (λ δ₁ δ₂ δᵣ → ⟦ t ⟧tᴺ (⟦ σ ⟧Sᴺ δᵣ))
         I₁.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t I₂.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t
  ⟦ ·C {Γ} {a} {b} {c} e e' ⟧≈tᴺ =
    ·CN {Xᵣ = ⟦ Γ ⟧Cᴺ} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧oᴺ γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ b ⟧oᴺ γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ c ⟧oᴺ γᵣ)
        I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ I₁.⟦ e' ⟧≈t I₂.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴺ I₁.⟦ ·C e e' ⟧≈t I₂.⟦ ·C e e' ⟧≈t
  ⟦ rfl[] ⟧≈tᴺ         = reflᶠ
  ⟦ Jcβ ⟧≈tᴺ           = reflᶠ
  ⟦ JN {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed ⟧≈tᴺ =
    JNR {Δᵣ = ⟦ Δ ⟧Cᴺ} {Γᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ σ ⟧S I₂.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴺ δᵣ)
        {FA₁ = I₁.⟦ A ⟧T} {FA₂ = I₂.⟦ A ⟧T} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴺ γᵣ)
        {FC₁ = I₁.⟦ C ⟧T} {FC₂ = I₂.⟦ C ⟧T} {RC = λ ρ₁ ρ₂ ρᵣ → ⟦ C ⟧Tᴺ ρᵣ}
        {FD₁ = I₁.⟦ D ⟧T} {FD₂ = I₂.⟦ D ⟧T} {RD = λ γ₁ γ₂ γᵣ → ⟦ D ⟧Tᴺ γᵣ}
        I₁.⟦ e₀ ⟧≈ I₂.⟦ e₀ ⟧≈ ⟦ e₀ ⟧≈ᴺ (λ γ₁ γ₂ γᵣ → ⟦ d ⟧tᴺ γᵣ)
        {FA₁' = I₁.⟦ A' ⟧T} {FA₂' = I₂.⟦ A' ⟧T} {RA' = λ δ₁ δ₂ δᵣ → ⟦ A' ⟧Tᴺ δᵣ}
        {a₁' = I₁.⟦ a' ⟧t} {a₂' = I₂.⟦ a' ⟧t} {a'ᴿ = λ δ₁ δ₂ δᵣ → ⟦ a' ⟧tᴺ δᵣ}
        {FC₁' = I₁.⟦ C' ⟧T} {FC₂' = I₂.⟦ C' ⟧T} {RC' = λ ρ₁ ρ₂ ρᵣ → ⟦ C' ⟧Tᴺ ρᵣ}
        {FD₁' = I₁.⟦ D' ⟧T} {FD₂' = I₂.⟦ D' ⟧T} {RD' = λ δ₁ δ₂ δᵣ → ⟦ D' ⟧Tᴺ δᵣ}
        I₁.⟦ e₀' ⟧≈ I₂.⟦ e₀' ⟧≈ ⟦ e₀' ⟧≈ᴺ {d₁' = I₁.⟦ d' ⟧t} {d₂' = I₂.⟦ d' ⟧t} {d'ᴿ = λ δ₁ δ₂ δᵣ → ⟦ d' ⟧tᴺ δᵣ}
        I₁.⟦ eA ⟧≈ I₂.⟦ eA ⟧≈ ⟦ eA ⟧≈ᴺ I₁.⟦ ea ⟧≈t I₂.⟦ ea ⟧≈t ⟦ ea ⟧≈tᴺ
        I₁.⟦ X ⟧≈ I₂.⟦ X ⟧≈ ⟦ X ⟧≈ᴺ I₁.⟦ Y ⟧≈ I₂.⟦ Y ⟧≈ ⟦ Y ⟧≈ᴺ
        I₁.⟦ eC ⟧≈ I₂.⟦ eC ⟧≈ ⟦ eC ⟧≈ᴺ I₁.⟦ eD ⟧≈ I₂.⟦ eD ⟧≈ ⟦ eD ⟧≈ᴺ I₁.⟦ ed ⟧≈t I₂.⟦ ed ⟧≈t ⟦ ed ⟧≈tᴺ
        I₁.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
        I₂.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
  ⟦ rflC {Γ} {A} {B} e p ⟧≈tᴺ =
    rflCR {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴺ γᵣ)} ⟦ e ⟧≈ᴺ I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴺ
          I₁.⟦ IdC e p p ⟧≈ I₂.⟦ IdC e p p ⟧≈ I₁.⟦ rflC e p ⟧≈t I₂.⟦ rflC e p ⟧≈t
  ⟦ unlam-lam ⟧≈tᴺ     = reflᶠ
  ⟦ lam-unlam ⟧≈tᴺ     = reflᶠ
  ⟦ unlamo-lamo ⟧≈tᴺ   = reflᶠ
  ⟦ lamo-unlamo ⟧≈tᴺ   = reflᶠ
  ⟦ lam[] ⟧≈tᴺ         = reflᶠ
  ⟦ lamo[] ⟧≈tᴺ        = reflᶠ
  ⟦ unlam[] ⟧≈tᴺ       = reflᶠ
  ⟦ unlamo[] ⟧≈tᴺ      = reflᶠ
  ⟦ unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s} ⟧≈tᴺ =
    unlamΠCR {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ {RA' = (λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴺ γᵣ)} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} ⟦ d ⟧≈ᴺ
      (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴺ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
            {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴺ γᵣ)} ⟦ d ⟧≈ᴺ)
      (subR I₁.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A'} ⟧Sᴺ δᵣ) I₁.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈
            {RA = (λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴺ γᵣ)} {RB = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} (symR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ ⟦ d ⟧≈ᴺ))
      I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴺ xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴺ xaᵣ} ⟦ e ⟧≈ᴺ
      I₁.⟦ e' ⟧≈ I₂.⟦ e' ⟧≈ ⟦ e' ⟧≈ᴺ I₁.⟦ ΠC d e ⟧≈ I₂.⟦ ΠC d e ⟧≈ (λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴺ γᵣ)
      I₁.⟦ unlam-ΠC d e e' {s} ⟧≈t I₂.⟦ unlam-ΠC d e e' {s} ⟧≈t
  ⟦ unlamo-ΠoC {Γ} {B} {B'} e {s} ⟧≈tᴺ =
    unlamoΠoCN {Xᵣ = ⟦ Γ ⟧Cᴺ} I₁.⟦ e ⟧≈ I₂.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴺ xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴺ xaᵣ} ⟦ e ⟧≈ᴺ
               (λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴺ γᵣ) I₁.⟦ unlamo-ΠoC e {s} ⟧≈t I₂.⟦ unlamo-ΠoC e {s} ⟧≈t
  ⟦ lamC {Γ} {A} {B} e ⟧≈tᴺ =
    lamCR {Xᵣ = ⟦ Γ ⟧Cᴺ} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴺ xaᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ
  ⟦ unlamC {Γ} {A} {B} e ⟧≈tᴺ =
    unlamCR {Xᵣ = ⟦ Γ ⟧Cᴺ} {RA = (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴺ γᵣ)} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴺ xaᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ
  ⟦ lamoC {Γ} {B} e ⟧≈tᴺ =
    lamoCN {Xᵣ = ⟦ Γ ⟧Cᴺ} {RB = λ xo₁ xo₂ xoᵣ → ⟦ B ⟧Tᴺ xoᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ
  ⟦ unlamoC {Γ} {B} e ⟧≈tᴺ =
    unlamoCN {Xᵣ = ⟦ Γ ⟧Cᴺ} {RB = λ xo₁ xo₂ xoᵣ → ⟦ B ⟧Tᴺ xoᵣ} I₁.⟦ e ⟧≈t I₂.⟦ e ⟧≈t ⟦ e ⟧≈tᴺ
