{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The body of K₅ has the shape of the K₅ computed directly from the clauses,
-- for any values of the composites, the associator square, and the pentagon.
--
-- The body of K₅ at a point is BodyF (K5.Step05) at its data, and at the
-- named point the data are clean (K5.Step08): the twice-translated value of
-- (g · f) · h against that of g · (f · h), transported back along the body's
-- value e′ and the path q₀ = α(g,f,h) with its translation q̂₀.  In
-- Cells.K4K5K6, the body of K₅ is SqR R₂ CL₄ CR₄ (π g f h k): the left
-- hemisphere, pasted with ap R₂ of the pentagon cell, against the right
-- hemisphere, which is natTL (· k) of the translated associator (Ŝ3) pasted
-- with the rest.  Here the two are equivalent for any values of the
-- composites, any translated associator square, and any pentagon cell
-- (shape), so that the body at the named point has this shape with
--
--   CL₄  ↦ the value of (g · f) · h,       as a left square (hatSq);
--   Ŝ3   ↦ natTL (· k) T₃ of q̂₀,           as a left square (assocSq);
--   the rest of CR₄ ↦ the value of g · (f · h) (hatSq);
--   π g f h k ↦ e′,                        as the pentagon (pentSq).
--
-- The forms written with J are compared with those written by pattern
-- matching through l₂ of Evaluation.K4Template; the equivalence itself is by
-- path induction on q₀, q̂₀, e′, and the path of the value, after which both
-- sides are ŝ̂ ≡ p̂.
------------------------------------------------------------------------

module Cayley.Correctness.K5.Step17 where

open import Cayley.Foundations.Prelude
open import Cayley.LowLevels.Cells.Squares
import Cayley.LowLevels.Cells.K4K5K6 as M6
open import Cayley.Correctness.Syntax.Base using (module Interp ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ ; l₁ ; l₂ ; l₃)
open import Cayley.Correctness.Evaluation.Generic
open import Cayley.Correctness.K5.Step04 using (symᵒ ; trᵒ)
open import Cayley.Correctness.K5.Step05 using (BodyF)
import Cayley.LowLevels.Level1 as L1

-- An outer equality of inner types is an equivalence.
≡ᶠ→≃ : {A B : Set} → A ≡ᶠ B → A ≃ B
≡ᶠ→≃ reflᶠ = ≃-refl

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m

  ----------------------------------------------------------------------
  -- The same, for any translated composite with k (Cells.K4K5K6's T₃ is the
  -- same composite with ∙ʳ and ap).

  module ShapeT (y₀ z x c : Ob) (ẑ : H y₀ z) (x̂ : H y₀ x) (ĉ : H y₀ c) (k : H z x)
                (T : {w : H x c} → w ⊙ x̂ ≡ ĉ → (w ⊙ k) ⊙ ẑ ≡ ĉ) where

    Â : H x c → Set
    Â w = w ⊙ x̂ ≡ ĉ

    Pδ : H z c → H x c → Set
    Pδ W w = w ⊙ k ≡ W

    P̂ : (W : H z c) → W ⊙ ẑ ≡ ĉ → (w : H x c) → w ⊙ x̂ ≡ ĉ → w ⊙ k ≡ W → Set
    P̂ W Ŵ w ŵ y = T ŵ ≡ trJ (λ v → v ⊙ ẑ ≡ ĉ) (symJ y) Ŵ

    hatSq : {W : H z c} {Ŵ : W ⊙ ẑ ≡ ĉ} {w : H x c} {ŵ : w ⊙ x̂ ≡ ĉ} {y : w ⊙ k ≡ W}
          → P̂ W Ŵ w ŵ y → SqL (_⊙ ẑ) (T ŵ) Ŵ y
    hatSq {Ŵ = Ŵ} {y = y} X = X ∙ʳ l₂ (_⊙ ẑ) y Ŵ

    assocSq : {s₀ t₀ : H x c} {q : s₀ ≡ t₀} {ŝ₀ : Â s₀} {t̂₀ : Â t₀}
            → ŝ₀ ≡ trJ Â (symJ q) t̂₀ → SqL (_⊙ x̂) ŝ₀ t̂₀ q
    assocSq {q = q} {t̂₀ = t̂₀} Q = Q ∙ʳ l₂ (_⊙ x̂) q t̂₀

    pentSq : {W : H z c} {s₀ t₀ : H x c} {q : s₀ ≡ t₀} {ps : Pδ W s₀} {pt : Pδ W t₀}
           → ps ≡ trJ (Pδ W) (symJ q) pt → ps ≡ ap (_⊙ k) q ∙ pt
    pentSq {q = q} {pt = pt} E = E ∙ʳ l₂ (_⊙ k) q pt

    R₂ : {W : H z c} → W ⊙ ẑ ≡ ĉ → {w : H x c} → w ⊙ k ≡ W → (w ⊙ k) ⊙ ẑ ≡ ĉ
    R₂ Ŵ e = ap (_⊙ ẑ) e ∙ Ŵ

    Ŝ3 : {s₀ t₀ : H x c} {q : s₀ ≡ t₀} {ŝ₀ : Â s₀} {t̂₀ : Â t₀}
       → SqL (_⊙ x̂) ŝ₀ t̂₀ q → SqL (_⊙ ẑ) (T ŝ₀) (T t̂₀) (ap (_⊙ k) q)
    Ŝ3 {q = q} S = natTL {L₁ = _⊙ x̂} {b₁ = ĉ} {L₀ = _⊙ ẑ} {b₀ = ĉ} (_⊙ k) T {e = q} S

    opaque
      unfolding symᵒ trᵒ
      shape : {s₀ t₀ : H x c} (q₀ : s₀ ≡ t₀) {ŝ₀ : Â s₀} {t̂₀ : Â t₀} (q̂₀ : ŝ₀ ≡ trJ Â (symJ q₀) t̂₀)
              {W : H z c} {Ŵ : W ⊙ ẑ ≡ ĉ} {ps : Pδ W s₀} {pt : Pδ W t₀} (e′ : ps ≡ trJ (Pδ W) (symJ q₀) pt)
              (ŝ̂ : P̂ W Ŵ s₀ ŝ₀ ps) (p̂ : P̂ W Ŵ t₀ t̂₀ pt)
            → BodyF Â (Pδ W) (P̂ W Ŵ) s₀ t₀ ŝ₀ t̂₀ ps pt q₀ e′ q̂₀ ŝ̂ p̂
              ≃ SqR (R₂ Ŵ) (hatSq {W} {Ŵ} {s₀} {ŝ₀} {ps} ŝ̂)
                    (pasteˡL (Ŝ3 {s₀} {t₀} {q₀} {ŝ₀} {t̂₀} (assocSq {s₀} {t₀} {q₀} {ŝ₀} {t̂₀} q̂₀)) (hatSq {W} {Ŵ} {t₀} {t̂₀} {pt} p̂))
                    (pentSq {W} {s₀} {t₀} {q₀} {ps} {pt} e′)
      shape refl refl {ps = refl} refl ŝ̂ p̂ = ≃-refl

----------------------------------------------------------------------
-- BodyF, transported along equalities of its data (the family of
-- hats included).

trEᴮ : {A₀ : Set} {Pδ : A₀ → Set} {s₀ t₀ : A₀} {q₀ : s₀ ≡ t₀} {ps ps' : Pδ s₀} {pt pt' : Pδ t₀}
    → ps ≡ ps' → pt ≡ pt' → ps ≡ trJ Pδ (symJ q₀) pt → ps' ≡ trJ Pδ (symJ q₀) pt'
trEᴮ refl refl e = e

trQᴮ : {A₀ : Set} {Â : A₀ → Set} {s₀ t₀ : A₀} {q₀ : s₀ ≡ t₀} {ŝ₀ ŝ₀' : Â s₀} {t̂₀ t̂₀' : Â t₀}
    → ŝ₀ ≡ ŝ₀' → t̂₀ ≡ t̂₀' → ŝ₀ ≡ trJ Â (symJ q₀) t̂₀ → ŝ₀' ≡ trJ Â (symJ q₀) t̂₀'
trQᴮ refl refl q = q

trHᴮ : {A₀ : Set} {Â Pδ : A₀ → Set} {P̂ P̂' : (z : A₀) → Â z → Pδ z → Set} {s : A₀} {ŝ ŝ' : Â s} {p p' : Pδ s}
    → P̂ ≡ P̂' → ŝ ≡ ŝ' → p ≡ p' → P̂ s ŝ p → P̂' s ŝ' p'
trHᴮ refl refl refl X = X

BodyFtr : {A₀ : Set} {Â Pδ : A₀ → Set} {P̂ P̂' : (z : A₀) → Â z → Pδ z → Set} (hP : P̂ ≡ P̂')
          {s₀ t₀ : A₀} {q₀ : s₀ ≡ t₀}
          {ŝ₀ ŝ₀' : Â s₀} (pŝ : ŝ₀ ≡ ŝ₀') {t̂₀ t̂₀' : Â t₀} (pt̂ : t̂₀ ≡ t̂₀')
          {ps ps' : Pδ s₀} (pps : ps ≡ ps') {pt pt' : Pδ t₀} (ppt : pt ≡ pt')
          (e′ : ps ≡ trJ Pδ (symJ q₀) pt) (q̂₀ : ŝ₀ ≡ trJ Â (symJ q₀) t̂₀) (ŝ̂ : P̂ s₀ ŝ₀ ps) (p̂ : P̂ t₀ t̂₀ pt)
        → BodyF Â Pδ P̂ s₀ t₀ ŝ₀ t̂₀ ps pt q₀ e′ q̂₀ ŝ̂ p̂
          ≃ BodyF Â Pδ P̂' s₀ t₀ ŝ₀' t̂₀' ps' pt' q₀ (trEᴮ {Pδ = Pδ} {q₀ = q₀} pps ppt e′) (trQᴮ {Â = Â} {q₀ = q₀} pŝ pt̂ q̂₀)
                  (trHᴮ {P̂ = P̂} {P̂'} hP pŝ pps ŝ̂) (trHᴮ {P̂ = P̂} {P̂'} hP pt̂ ppt p̂)
BodyFtr refl refl refl refl refl e′ q̂₀ ŝ̂ p̂ = ≃-refl

-- Two-argument congruence into the universe.
ap2Set : {A B : Set} (F : A → B → Set) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → F a b ≡ F a' b'
ap2Set F refl refl = refl

-- A translated composite in J-form against Cells.K4K5K6's, ∙ʳ and ap.
tm≡ : {A B : Set} (f : A → B) {x w : B} {u v : A} (P : x ≡ f u) (U : u ≡ v) {U' : u ≡ v} → U ≡ U'
    → (Q : f v ≡ w) {Q' : f v ≡ w} → Q ≡ Q' → (P ∙J apJ f U) ∙J Q ≡ P ∙ʳ ap f U' ∙ʳ Q'
tm≡ f P U refl Q refl = l₁ (P ∙J apJ f U) Q ∙ ap (_∙ʳ Q) (l₃ f P U)

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where
  open Interp H m
  open Ev H m
  module M = M6.Cells Ob {H} m

  ----------------------------------------------------------------------
  -- The level-5 body's data at a point whose base associator is the
  -- associator α (the canonical case), in the body's J-forms, against
  -- Cells.K4K5K6's: the lifts V of the trees at the leaves lf g ĝ, …, lf k k̂,
  -- the paths L₄ and A g (f·h) k ∙ʳ ap (g ·) (A f h k), and Cells.K4K5K6's T₃.

  module K5Al (α : L1.Assoc Ob {H} m) (y₀ a b c x z : Ob) (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (x̂ : H y₀ x) (ẑ : H y₀ z)
              (g : H b c) (ĝ : g ⊙ b̂ ≡ ĉ) (f : H a b) (f̂ : f ⊙ â ≡ b̂) (h : H x a) (ĥ : h ⊙ x̂ ≡ â) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) where

    -- The body's data, as K5.Step08 and K5.Step06 spell them.
    ŝcJ : _
    ŝcJ = (α x a c (g ⊙ f) h y₀ x̂ ∙J apJ ((g ⊙ f) ⊙_) ĥ) ∙J ((α a b c g f y₀ â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
    t̂cJ : _
    t̂cJ = (α x b c g (f ⊙ h) y₀ x̂ ∙J apJ (g ⊙_) ((α x a b f h y₀ x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)) ∙J ĝ
    pSJ : _
    pSJ = α x a c (g ⊙ f) h z k ∙J α a b c g f z (h ⊙ k)
    pTJ : _
    pTJ = α x b c g (f ⊙ h) z k ∙J apJ (g ⊙_) (α x a b f h z k)
    TmhkJ : (h ⊙ k) ⊙ ẑ ≡ â
    TmhkJ = (α z x a h k y₀ ẑ ∙J apJ (h ⊙_) k̂) ∙J ĥ
    TmfhJ : (f ⊙ (h ⊙ k)) ⊙ ẑ ≡ b̂
    TmfhJ = (α z a b f (h ⊙ k) y₀ ẑ ∙J apJ (f ⊙_) TmhkJ) ∙J f̂
    TmgfhJ : (g ⊙ (f ⊙ (h ⊙ k))) ⊙ ẑ ≡ ĉ
    TmgfhJ = (α z b c g (f ⊙ (h ⊙ k)) y₀ ẑ ∙J apJ (g ⊙_) TmfhJ) ∙J ĝ
    T₃J : {w : H x c} → w ⊙ x̂ ≡ ĉ → (w ⊙ k) ⊙ ẑ ≡ ĉ
    T₃J {w} ŵ = (α z x c w k y₀ ẑ ∙J apJ (w ⊙_) k̂) ∙J ŵ

    -- Cells.K4K5K6's.
    G : M.Tr y₀ b c g b̂ ĉ
    G = M.lf g ĝ
    F : M.Tr y₀ a b f â b̂
    F = M.lf f f̂
    Hh : M.Tr y₀ x a h x̂ â
    Hh = M.lf h ĥ
    Kk : M.Tr y₀ z x k ẑ x̂
    Kk = M.lf k k̂

    T₃ᴹ : {w : H x c} → w ⊙ x̂ ≡ ĉ → (w ⊙ k) ⊙ ẑ ≡ ĉ
    T₃ᴹ {w} ŵ = M.A α w k ẑ ∙ʳ ap (w ⊙_) k̂ ∙ʳ ŵ

    -- The equalities.
    pŝ : ŝcJ ≡ M.V α ((G M.⊗ F) M.⊗ Hh)
    pŝ = tm≡ ((g ⊙ f) ⊙_) (α x a c (g ⊙ f) h y₀ x̂) ĥ refl ((α a b c g f y₀ â ∙J apJ (g ⊙_) f̂) ∙J ĝ)
               (tm≡ (g ⊙_) (α a b c g f y₀ â) f̂ refl ĝ refl)
    pt̂ : t̂cJ ≡ M.V α (G M.⊗ (F M.⊗ Hh))
    pt̂ = tm≡ (g ⊙_) (α x b c g (f ⊙ h) y₀ x̂) ((α x a b f h y₀ x̂ ∙J apJ (f ⊙_) ĥ) ∙J f̂)
               (tm≡ (f ⊙_) (α x a b f h y₀ x̂) ĥ refl f̂ refl) ĝ refl
    pW : TmgfhJ ≡ M.V α (G M.⊗ (F M.⊗ (Hh M.⊗ Kk)))
    pW = tm≡ (g ⊙_) (α z b c g (f ⊙ (h ⊙ k)) y₀ ẑ) TmfhJ
               (tm≡ (f ⊙_) (α z a b f (h ⊙ k) y₀ ẑ) TmhkJ (tm≡ (h ⊙_) (α z x a h k y₀ ẑ) k̂ refl ĥ refl) f̂ refl) ĝ refl
    pps : pSJ ≡ M.A α (g ⊙ f) h k ∙ʳ M.A α g f (h ⊙ k)
    pps = l₁ (α x a c (g ⊙ f) h z k) (α a b c g f z (h ⊙ k))
    ppt : pTJ ≡ M.A α g (f ⊙ h) k ∙ʳ ap (g ⊙_) (M.A α f h k)
    ppt = l₃ (g ⊙_) (α x b c g (f ⊙ h) z k) (α x a b f h z k)
    pT₃ : (w : H x c) (ŵ : w ⊙ x̂ ≡ ĉ) → T₃J ŵ ≡ T₃ᴹ ŵ
    pT₃ w ŵ = tm≡ (w ⊙_) (α z x c w k y₀ ẑ) k̂ refl ŵ refl

    -- The body's other data, and Cells.K4K5K6's lifts and paths.
    s₀ t₀ : H x c
    s₀ = (g ⊙ f) ⊙ h
    t₀ = g ⊙ (f ⊙ h)
    q₀ : s₀ ≡ t₀
    q₀ = α a b c g f x h
    W : H z c
    W = g ⊙ (f ⊙ (h ⊙ k))

    V3 : W ⊙ ẑ ≡ ĉ
    V3 = M.V α (G M.⊗ (F M.⊗ (Hh M.⊗ Kk)))
    Vgf-h : s₀ ⊙ x̂ ≡ ĉ
    Vgf-h = M.V α ((G M.⊗ F) M.⊗ Hh)
    Vg-fh : t₀ ⊙ x̂ ≡ ĉ
    Vg-fh = M.V α (G M.⊗ (F M.⊗ Hh))
    L₄ : s₀ ⊙ k ≡ W
    L₄ = M.A α (g ⊙ f) h k ∙ʳ M.A α g f (h ⊙ k)
    R₄' : t₀ ⊙ k ≡ W
    R₄' = M.A α g (f ⊙ h) k ∙ʳ ap (g ⊙_) (M.A α f h k)

    module SJ = ShapeT H m y₀ z x c ẑ x̂ ĉ k T₃J
    module SM = ShapeT H m y₀ z x c ẑ x̂ ĉ k T₃ᴹ

    hP : SJ.P̂ W TmgfhJ ≡ SM.P̂ W V3
    hP = funext λ w → funext λ ŵ → funext λ y → ap2Set (λ L R → L ≡ trJ (λ v → v ⊙ ẑ ≡ ĉ) (symJ y) R) (pT₃ w ŵ) pW

    -- A level-5 body given as an outer equality with BodyF at the body's
    -- J-form data (as K5.Step08's Body₃ gives it, at a point whose base
    -- associator is α) is K5B.Body's shape in Cells.K4K5K6's own terms: the
    -- left side V1, the world V3, the paths L₄ and R₄, Cells.K4K5K6's T₃.
    toK5B : {X : Set} {e′ : pSJ ≡ trJ (SJ.Pδ W) (symJ q₀) pTJ} {q̂₀ : ŝcJ ≡ trJ SJ.Â (symJ q₀) t̂cJ}
            {ŝ̂ : SJ.P̂ W TmgfhJ s₀ ŝcJ pSJ} {p̂ : SJ.P̂ W TmgfhJ t₀ t̂cJ pTJ}
          → X ≡ᶠ BodyF SJ.Â (SJ.Pδ W) (SJ.P̂ W TmgfhJ) s₀ t₀ ŝcJ t̂cJ pSJ pTJ q₀ e′ q̂₀ ŝ̂ p̂
          → X ≃ SqR (SM.R₂ V3)
                    (SM.hatSq {W} {V3} {s₀} {Vgf-h} {L₄} (trHᴮ {P̂ = SJ.P̂ W TmgfhJ} {SM.P̂ W V3} hP pŝ pps ŝ̂))
                    (pasteˡL (SM.Ŝ3 {s₀} {t₀} {q₀} {Vgf-h} {Vg-fh} (SM.assocSq {s₀} {t₀} {q₀} {Vgf-h} {Vg-fh}
                                (trQᴮ {Â = SJ.Â} {q₀ = q₀} pŝ pt̂ q̂₀)))
                             (SM.hatSq {W} {V3} {t₀} {Vg-fh} {R₄'} (trHᴮ {P̂ = SJ.P̂ W TmgfhJ} {SM.P̂ W V3} hP pt̂ ppt p̂)))
                    (SM.pentSq {W} {s₀} {t₀} {q₀} {L₄} {R₄'} (trEᴮ {Pδ = SJ.Pδ W} {q₀ = q₀} pps ppt e′))
    toK5B {e′ = e′} {q̂₀} {ŝ̂} {p̂} E =
      ≡ᶠ→≃ E ● BodyFtr hP pŝ pt̂ pps ppt e′ q̂₀ ŝ̂ p̂
             ● SM.shape q₀ (trQᴮ {Â = SJ.Â} {q₀ = q₀} pŝ pt̂ q̂₀) (trEᴮ {Pδ = SJ.Pδ W} {q₀ = q₀} pps ppt e′)
                       (trHᴮ {P̂ = SJ.P̂ W TmgfhJ} {SM.P̂ W V3} hP pŝ pps ŝ̂) (trHᴮ {P̂ = SJ.P̂ W TmgfhJ} {SM.P̂ W V3} hP pt̂ ppt p̂)

    -- toK5B's right side, at Cells.K4K5K6's own hemispheres, translated
    -- associator and pentagon cell, is K5B.Body, on the nose.
    toK5B-β : (π : M.K₄ α)
            → SqR (SM.R₂ V3) (M.K5B.CL₄ α π G F Hh Kk)
                  (pasteˡL (SM.Ŝ3 {s₀} {t₀} {q₀} {Vgf-h} {Vg-fh} (M.Cα α π G F Hh))
                           (pasteʳL {e₁ = M.A α g (f ⊙ h) k} {e₂ = ap (g ⊙_) (M.A α f h k)} (M.K5B.Ŝ4 α π G F Hh Kk) (M.K5B.Ŝ5 α π G F Hh Kk)))
                  (π g f h k)
              ≡ M.K5B.Body α π G F Hh Kk
    toK5B-β π = refl

  ----------------------------------------------------------------------
  -- The path-induction half.  A J-form cell Q
  -- over the lifts (the body's q̂₀ is one: the translated associator at
  -- the lifts) whose step-6 square at refl lifts is π' g f h x̂ has
  -- step-6 square Cells.K4K5K6's Cα α π' G F Hh = ext α π' g f h x̂ ĥ f̂ ĝ at
  -- every lift: ext is π' at refl refl refl on the nose.

  module ExtU (α : L1.Assoc Ob {H} m) (π' : M.K₄ α) (y₀ a b c x z : Ob) (x̂ : H y₀ x) (ẑ : H y₀ z)
              (g : H b c) (f : H a b) (h : H x a) (k : H z x) (k̂ : k ⊙ ẑ ≡ x̂) where

    module KA (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (ĝ : g ⊙ b̂ ≡ ĉ) (f̂ : f ⊙ â ≡ b̂) (ĥ : h ⊙ x̂ ≡ â) =
      K5Al α y₀ a b c x z â b̂ ĉ x̂ ẑ g ĝ f f̂ h ĥ k k̂

    QT : (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (ĝ : g ⊙ b̂ ≡ ĉ) (f̂ : f ⊙ â ≡ b̂) (ĥ : h ⊙ x̂ ≡ â) → Set
    QT â b̂ ĉ ĝ f̂ ĥ = KA.ŝcJ â b̂ ĉ ĝ f̂ ĥ ≡ trJ (KA.SJ.Â â b̂ ĉ ĝ f̂ ĥ) (symJ (KA.q₀ â b̂ ĉ ĝ f̂ ĥ)) (KA.t̂cJ â b̂ ĉ ĝ f̂ ĥ)

    -- The step-6 square of a cell at the lifts (toK5B's S).
    Sq : (â : H y₀ a) (b̂ : H y₀ b) (ĉ : H y₀ c) (ĝ : g ⊙ b̂ ≡ ĉ) (f̂ : f ⊙ â ≡ b̂) (ĥ : h ⊙ x̂ ≡ â)
       → QT â b̂ ĉ ĝ f̂ ĥ → SqL (_⊙ x̂) (KA.Vgf-h â b̂ ĉ ĝ f̂ ĥ) (KA.Vg-fh â b̂ ĉ ĝ f̂ ĥ) (α a b c g f x h)
    Sq â b̂ ĉ ĝ f̂ ĥ Q =
      KA.SM.assocSq â b̂ ĉ ĝ f̂ ĥ {KA.s₀ â b̂ ĉ ĝ f̂ ĥ} {KA.t₀ â b̂ ĉ ĝ f̂ ĥ} {KA.q₀ â b̂ ĉ ĝ f̂ ĥ}
                    {KA.Vgf-h â b̂ ĉ ĝ f̂ ĥ} {KA.Vg-fh â b̂ ĉ ĝ f̂ ĥ}
        (trQᴮ {Â = KA.SJ.Â â b̂ ĉ ĝ f̂ ĥ} {q₀ = KA.q₀ â b̂ ĉ ĝ f̂ ĥ} (KA.pŝ â b̂ ĉ ĝ f̂ ĥ) (KA.pt̂ â b̂ ĉ ĝ f̂ ĥ) Q)
