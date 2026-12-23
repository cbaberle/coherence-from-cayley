{-# OPTIONS --two-level --without-K --lossy-unification --save-metas #-}

------------------------------------------------------------------------
-- The translation of a translated composite is the explicit template at the
-- instance's point, kept behind an opaque name.
--
-- Written out, this value has a type of about 2 MB, because the point is
-- repeated in every component, and comparing two spellings of it reduces the
-- point.  So the clean form is an opaque name, CVo γ, of a named type, CVT
-- γ, and every lemma that meets it is stated generically in the point:
--
--   𝒞compT-βᵒ  the translated composite is CVo at the instance point;
--   AtCVo      CVo γ is Clean.CV at clean values, from facts about γ's
--              components (AtCV of K5.Step12, with the left side named);
--   ÂCV        the associator component, from the translated associator
--              at γ and γ's components (app14≅: its application,
--              congruently);
--   HatCV      AtCVo from the raw path components (α̂ and the two
--              translated paths before their coercions), so that an
--              instance meets no coercion along the point's own facts.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step13 where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Kernel using (ℬ ; homT)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Generic using (homAtG)
open import Cayley.Correctness.Translation.Composition
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step10 using (module At7)
open import Cayley.Correctness.K5.Step09 using (𝒞coeSub ; compT-def)
open import Cayley.Correctness.K5.Step11 using (module AtC ; module Clean ; AssocBody≡ ; TyCastᵀ ; coe≅')
open import Cayley.Correctness.Translation.Words using (bodyα ; ΠW ; ℕᵉ)
open ℕᵉ
import Cayley.Correctness.K5.K4 as K4E
import Cayley.LowLevels.Level1 as L1
open import Cayley.Correctness.K5.Step12 using (module HatC)

tyOf : {A : Set} → A → Set
tyOf {A} _ = A

-- The translated associator applied to its word, congruently.
app14≅ : {Ob : Set} {H : Ob → Ob → Set} {m : (a b c : Ob) → H b c → H a b → H a c}
         {α₀ α₀' : Interp.⟦_⟧T H m Check.Assocᴸ tt} → α₀ ≡ᶠ α₀' → {y₀ y₀' : Ob} → y₀ ≡ᶠ y₀'
       → {α α' : Interp.⟦_⟧T H m Check.Assocᴸ tt} → α ≡ᶠ α'
       → {G : Interp.⟦_⟧T H m (𝒞T (ΠW (suc zero) bodyα)) (((tt , α₀) , y₀) , α)}
         {G' : Interp.⟦_⟧T H m (𝒞T (ΠW (suc zero) bodyα)) (((tt , α₀') , y₀') , α')} → G ≅ᶠ G'
       → {a a' : Ob} → a ≡ᶠ a' → {â : H y₀ a} {â' : H y₀' a'} → â ≅ᶠ â'
       → {b b' : Ob} → b ≡ᶠ b' → {b̂ : H y₀ b} {b̂' : H y₀' b'} → b̂ ≅ᶠ b̂'
       → {c c' : Ob} → c ≡ᶠ c' → {ĉ : H y₀ c} {ĉ' : H y₀' c'} → ĉ ≅ᶠ ĉ'
       → {g : H b c} {g' : H b' c'} → g ≅ᶠ g' → {ĝ : m y₀ b c g b̂ ≡ ĉ} {ĝ' : m y₀' b' c' g' b̂' ≡ ĉ'} → ĝ ≅ᶠ ĝ'
       → {f : H a b} {f' : H a' b'} → f ≅ᶠ f' → {f̂ : m y₀ a b f â ≡ b̂} {f̂' : m y₀' a' b' f' â' ≡ b̂'} → f̂ ≅ᶠ f̂'
       → {x x' : Ob} → x ≡ᶠ x' → {x̂ : H y₀ x} {x̂' : H y₀' x'} → x̂ ≅ᶠ x̂'
       → {h : H x a} {h' : H x' a'} → h ≅ᶠ h' → {ĥ : m y₀ x a h x̂ ≡ â} {ĥ' : m y₀' x' a' h' x̂' ≡ â'} → ĥ ≅ᶠ ĥ'
       → G a â b b̂ c ĉ g ĝ f f̂ x x̂ h ĥ ≅ᶠ G' a' â' b' b̂' c' ĉ' g' ĝ' f' f̂' x' x̂' h' ĥ'
app14≅ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ)
       (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  -- The type of the clean template at a point, named.
  CVT : ⟦ 𝒞C U₇ ⟧C → Set
  CVT γ = tyOf (AtC.C.CV H m γ (AtC.Âᶜ H m γ) (AtC.t̂̂ᶜ H m γ) (AtC.ŝ̂ᶜ H m γ))

  -- The clean template at a point, behind a name.
  opaque
    CVo : (γ : ⟦ 𝒞C U₇ ⟧C) → CVT γ
    CVo γ = AtC.C.CV H m γ (AtC.Âᶜ H m γ) (AtC.t̂̂ᶜ H m γ) (AtC.ŝ̂ᶜ H m γ)

  opaque
    unfolding CVo
    tmplᵒ : (γ : ⟦ 𝒞C U₇ ⟧C) → ⟦ 𝒞t Tmpl ⟧t γ ≅ᶠ CVo γ
    tmplᵒ γ = AtC.tmplᶜ H m γ

  tmplCoreᵒ : {X : Con} {B : Ty X} (ι : Sub X U₇) (e : TmplT [ ι ]T ≈ B) (γ : ⟦ 𝒞C X ⟧C)
            → ⟦ 𝒞t (coe e (Tmpl [ ι ]t)) ⟧t γ ≅ᶠ CVo (⟦ 𝒞S ι ⟧S γ)
  tmplCoreᵒ {X} {B} ι e γ =
    ≅ᶠ-tr (𝒞coeSub H m {A = TmplT} {B = B} {u = Tmpl} {σ = ι} {e = e} (coe e (Tmpl [ ι ]t)) reflˢ γ)
          (tmplᵒ (⟦ 𝒞S ι ⟧S γ))

  𝒞tmplSubᵒ : {X : Con} {B : Ty X} {ι : Sub X U₇} {e : TmplT [ ι ]T ≈ B}
              (u : Tm X B) → u ≡ˢ coe e (Tmpl [ ι ]t) → (γ : ⟦ 𝒞C X ⟧C) → ⟦ 𝒞t u ⟧t γ ≅ᶠ CVo (⟦ 𝒞S ι ⟧S γ)
  𝒞tmplSubᵒ {ι = ι} {e} .(coe e (Tmpl [ ι ]t)) reflˢ γ = tmplCoreᵒ ι e γ

  -- The translated composite, in clean form behind the name.
  𝒞compT-βᵒ : {Γ X : Con} {a b c : Obj Γ} (s : Tm Γ (hom b c)) (t : Tm Γ (hom a b)) (p : Sub X Γ) (y : Obj X) (bs : Sub X ℬ)
              (wa : Tm X (hom y (a [ p ]o))) (wb : Tm X (hom y (b [ p ]o))) (wc : Tm X (hom y (c [ p ]o)))
              (ŝ : Tm X (homT p y wb wc [ ⟨ s [ p ]t ⟩ ]T)) (t̂ : Tm X (homT p y wa wb [ ⟨ t [ p ]t ⟩ ]T)) (γ : ⟦ 𝒞C X ⟧C)
            → ⟦ 𝒞t (compT s t p y bs wa wb wc ŝ t̂) ⟧t γ
              ≅ᶠ CVo (⟦ 𝒞S (Inst.ιC bs y (a [ p ]o) (b [ p ]o) (c [ p ]o) wa wb wc (coe hom[] (s [ p ]t)) (coe hom[] (t [ p ]t))
                                     (coe (homAtG p y wb wc (s [ p ]t)) ŝ) (coe (homAtG p y wa wb (t [ p ]t)) t̂)) ⟧S γ)
  𝒞compT-βᵒ s t p y bs wa wb wc ŝ t̂ γ = 𝒞tmplSubᵒ (compT s t p y bs wa wb wc ŝ t̂) (compT-def s t p y bs wa wb wc ŝ t̂) γ

  -- The clean form of the template at a point, from facts about the
  -- point's components (K5.Step12.AtCV, with the left side named).
  opaque
    unfolding CVo
    AtCVo : (γ : ⟦ 𝒞C U₇ ⟧C)
           {α₀' : L1.Assoc Ob {H} m} {y₀' : Ob} {α' : L1.Assoc Ob {H} m} {y' : Ob} {ŷ' : H y₀' y'}
           {a' : Ob} {â' : H y₀' a'} {b' : Ob} {b̂' : H y₀' b'} {c' : Ob} {ĉ' : H y₀' c'}
           {wa' : H y' a'} {ŵa' : wa' ⊙ ŷ' ≡ â'} {wb' : H y' b'} {ŵb' : wb' ⊙ ŷ' ≡ b̂'} {wc' : H y' c'} {ŵc' : wc' ⊙ ŷ' ≡ ĉ'}
           {s' : H b' c'} {ŝl' : s' ⊙ b̂' ≡ ĉ'} {t' : H a' b'} {t̂l' : t' ⊙ â' ≡ b̂'} {ŝ' : s' ⊙ wb' ≡ wc'} {t̂' : t' ⊙ wa' ≡ wb'}
           {Â' : (Clean.STw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') (symJ (α' a' b' c' s' t' y' wa')) (Clean.S-Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂')}
           {t̂̂' : (Clean.Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (λ w → w ⊙ ŷ' ≡ b̂') (symJ t̂') ŵb'}
           {ŝ̂' : (Clean.Sw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') (symJ ŝ') ŵc'}
         → (hα₀ : AtC.α₀ H m γ ≡ᶠ α₀') → (hy₀ : AtC.y₀ H m γ ≡ᶠ y₀') → (hα : At7.α H m γ ≡ᶠ α') → (hy : At7.y H m γ ≡ᶠ y') → (hŷ : At7.ŷ H m γ ≅ᶠ ŷ') → (ha : At7.a H m γ ≡ᶠ a') → (hâ : At7.â H m γ ≅ᶠ â') → (hb : At7.b H m γ ≡ᶠ b') → (hb̂ : At7.b̂ H m γ ≅ᶠ b̂') → (hc : At7.c H m γ ≡ᶠ c') → (hĉ : At7.ĉ H m γ ≅ᶠ ĉ') → (hwa : At7.wa H m γ ≅ᶠ wa') → (hŵa : At7.ŵa H m γ ≅ᶠ ŵa') → (hwb : At7.wb H m γ ≅ᶠ wb') → (hŵb : At7.ŵb H m γ ≅ᶠ ŵb') → (hwc : At7.wc H m γ ≅ᶠ wc') → (hŵc : At7.ŵc H m γ ≅ᶠ ŵc') → (hs : At7.s H m γ ≅ᶠ s') → (hŝl : At7.ŝl H m γ ≅ᶠ ŝl') → (ht : At7.t H m γ ≅ᶠ t') → (ht̂l : At7.t̂l H m γ ≅ᶠ t̂l') → (hŝ : At7.ŝ H m γ ≅ᶠ ŝ') → (ht̂ : At7.t̂ H m γ ≅ᶠ t̂') → (hÂ : AtC.Âᶜ H m γ ≅ᶠ Â') → (ht̂̂ : AtC.t̂̂ᶜ H m γ ≅ᶠ t̂̂') → (hŝ̂ : AtC.ŝ̂ᶜ H m γ ≅ᶠ ŝ̂')
         → CVo γ ≅ᶠ Clean.CV H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂' Â' t̂̂' ŝ̂'
    AtCVo γ hα₀ hy₀ hα hy hŷ ha hâ hb hb̂ hc hĉ hwa hŵa hwb hŵb hwc hŵc hs hŝl ht ht̂l hŝ ht̂ hÂ ht̂̂ hŝ̂ =
      HatC.AtCV H m γ hα₀ hy₀ hα hy hŷ ha hâ hb hb̂ hc hĉ hwa hŵa hwb hŵb hwc hŵc hs hŝl ht ht̂l hŝ ht̂ hÂ ht̂̂ hŝ̂

  -- The associator component of the clean template, from facts about the
  -- point's components and the translated associator there.
  ÂCV : (γ : ⟦ 𝒞C U₇ ⟧C)
        {α₀' : L1.Assoc Ob {H} m} {y₀' : Ob} {α' : L1.Assoc Ob {H} m}
        {α̂' : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α₀') , y₀') , α')}
        {a' : Ob} {â' : H y₀' a'} {b' : Ob} {b̂' : H y₀' b'} {c' : Ob} {ĉ' : H y₀' c'}
        {s' : H b' c'} {ŝl' : s' ⊙ b̂' ≡ ĉ'} {t' : H a' b'} {t̂l' : t' ⊙ â' ≡ b̂'}
        {y' : Ob} {ŷ' : H y₀' y'} {wa' : H y' a'} {ŵa' : wa' ⊙ ŷ' ≡ â'}
      → AtC.α₀ H m γ ≡ᶠ α₀' → AtC.y₀ H m γ ≡ᶠ y₀' → At7.α H m γ ≡ᶠ α' → At7.α̂ H m γ ≅ᶠ α̂'
      → At7.a H m γ ≡ᶠ a' → At7.â H m γ ≅ᶠ â' → At7.b H m γ ≡ᶠ b' → At7.b̂ H m γ ≅ᶠ b̂' → At7.c H m γ ≡ᶠ c' → At7.ĉ H m γ ≅ᶠ ĉ'
      → At7.s H m γ ≅ᶠ s' → At7.ŝl H m γ ≅ᶠ ŝl' → At7.t H m γ ≅ᶠ t' → At7.t̂l H m γ ≅ᶠ t̂l'
      → At7.y H m γ ≡ᶠ y' → At7.ŷ H m γ ≅ᶠ ŷ' → At7.wa H m γ ≅ᶠ wa' → At7.ŵa H m γ ≅ᶠ ŵa'
      → AtC.Âᶜ H m γ
        ≅ᶠ coeᶠ (trᶠ (TyCastᵀ H m AssocBody≡ (K4E.Pt.δ H m α₀' y₀' a' â' b' b̂' c' ĉ' s' ŝl' t' t̂l' y' ŷ' wa' ŵa') (α' a' b' c' s' t' y' wa'))
                     (K4E.Pt.T-β H m α₀' y₀' a' â' b' b̂' c' ĉ' s' ŝl' t' t̂l' y' ŷ' wa' ŵa' (α' a' b' c' s' t' y' wa')))
                (α̂' a' â' b' b̂' c' ĉ' s' ŝl' t' t̂l' y' ŷ' wa' ŵa')
  ÂCV γ hα₀ hy₀ hα hα̂ ha hâ hb hb̂ hc hĉ hs hŝl ht ht̂l hy hŷ hwa hŵa =
    coe≅' _ (≅ᶠ-tr (app14≅ hα₀ hy₀ hα hα̂ ha hâ hb hb̂ hc hĉ hs hŝl ht ht̂l hy hŷ hwa hŵa) (≅ᶠ-sym (coe≅ᶠ _ _)))

  -- The same, from the raw path components: the translated associator at
  -- the point and the two translated paths before their coercions, so
  -- that an instance meets no coercion along the point's own facts.
  HatCV : (γ : ⟦ 𝒞C U₇ ⟧C)
         {α₀' : L1.Assoc Ob {H} m} {y₀' : Ob} {α' : L1.Assoc Ob {H} m} {y' : Ob} {ŷ' : H y₀' y'}
         {a' : Ob} {â' : H y₀' a'} {b' : Ob} {b̂' : H y₀' b'} {c' : Ob} {ĉ' : H y₀' c'}
         {wa' : H y' a'} {ŵa' : wa' ⊙ ŷ' ≡ â'} {wb' : H y' b'} {ŵb' : wb' ⊙ ŷ' ≡ b̂'} {wc' : H y' c'} {ŵc' : wc' ⊙ ŷ' ≡ ĉ'}
         {s' : H b' c'} {ŝl' : s' ⊙ b̂' ≡ ĉ'} {t' : H a' b'} {t̂l' : t' ⊙ â' ≡ b̂'} {ŝ' : s' ⊙ wb' ≡ wc'} {t̂' : t' ⊙ wa' ≡ wb'}
         {α̂' : ⟦ 𝒞T (ΠW (suc zero) bodyα) ⟧T (((tt , α₀') , y₀') , α')}
         {t̂̂' : (Clean.Tw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (λ w → w ⊙ ŷ' ≡ b̂') (symJ t̂') ŵb'}
         {ŝ̂' : (Clean.Sw H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') ≡ trJ (Clean.T̂c H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂') (symJ ŝ') ŵc'}
       → (hα₀ : AtC.α₀ H m γ ≡ᶠ α₀') → (hy₀ : AtC.y₀ H m γ ≡ᶠ y₀') → (hα : At7.α H m γ ≡ᶠ α') → (hy : At7.y H m γ ≡ᶠ y') → (hŷ : At7.ŷ H m γ ≅ᶠ ŷ') → (ha : At7.a H m γ ≡ᶠ a') → (hâ : At7.â H m γ ≅ᶠ â') → (hb : At7.b H m γ ≡ᶠ b') → (hb̂ : At7.b̂ H m γ ≅ᶠ b̂') → (hc : At7.c H m γ ≡ᶠ c') → (hĉ : At7.ĉ H m γ ≅ᶠ ĉ') → (hwa : At7.wa H m γ ≅ᶠ wa') → (hŵa : At7.ŵa H m γ ≅ᶠ ŵa') → (hwb : At7.wb H m γ ≅ᶠ wb') → (hŵb : At7.ŵb H m γ ≅ᶠ ŵb') → (hwc : At7.wc H m γ ≅ᶠ wc') → (hŵc : At7.ŵc H m γ ≅ᶠ ŵc') → (hs : At7.s H m γ ≅ᶠ s') → (hŝl : At7.ŝl H m γ ≅ᶠ ŝl') → (ht : At7.t H m γ ≅ᶠ t') → (ht̂l : At7.t̂l H m γ ≅ᶠ t̂l') → (hŝ : At7.ŝ H m γ ≅ᶠ ŝ') → (ht̂ : At7.t̂ H m γ ≅ᶠ t̂') → (hα̂ : At7.α̂ H m γ ≅ᶠ α̂') → (ht̂̂ : At7.t̂̂ H m γ ≅ᶠ t̂̂') → (hŝ̂ : At7.ŝ̂ H m γ ≅ᶠ ŝ̂')
       → CVo γ ≅ᶠ Clean.CV H m α₀' y₀' α' y' ŷ' a' â' b' b̂' c' ĉ' wa' ŵa' wb' ŵb' wc' ŵc' s' ŝl' t' t̂l' ŝ' t̂' (coeᶠ (trᶠ (TyCastᵀ H m AssocBody≡ (K4E.Pt.δ H m α₀' y₀' a' â' b' b̂' c' ĉ' s' ŝl' t' t̂l' y' ŷ' wa' ŵa') (α' a' b' c' s' t' y' wa')) (K4E.Pt.T-β H m α₀' y₀' a' â' b' b̂' c' ĉ' s' ŝl' t' t̂l' y' ŷ' wa' ŵa' (α' a' b' c' s' t' y' wa'))) (α̂' a' â' b' b̂' c' ĉ' s' ŝl' t' t̂l' y' ŷ' wa' ŵa')) t̂̂' ŝ̂'
  HatCV γ hα₀ hy₀ hα hy hŷ ha hâ hb hb̂ hc hĉ hwa hŵa hwb hŵb hwc hŵc hs hŝl ht ht̂l hŝ ht̂ hα̂ ht̂̂ hŝ̂ =
    AtCVo γ hα₀ hy₀ hα hy hŷ ha hâ hb hb̂ hc hĉ hwa hŵa hwb hŵb hwc hŵc hs hŝl ht ht̂l hŝ ht̂
          (ÂCV γ hα₀ hy₀ hα hα̂ ha hâ hb hb̂ hc hĉ hs hŝl ht ht̂l hy hŷ hwa hŵa)
          (HatC.coe≅ᵢ H m (HatC.coe≅ᵢ H m (≅ᶠ-tr (HatC.T̂7 H m γ) ht̂̂)))
          (coe≅' (AtC.Pŝ H m γ) hŝ̂)
