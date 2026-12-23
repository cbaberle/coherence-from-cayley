{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Along the identity map of a graph, every term of the outer language sends
-- reflexive relational points to reflexive relational values.
--
-- This is the main induction behind identity extension, which
-- Syntax.IdentityExtensionStatements derives from it.
--
-- At the identity data (K = H, n = m, F = id, φ = refl) the relational model
-- of Syntax.RelationalModel relates two copies of Interp H m.  This module
-- builds, by one mutual outer induction on the syntax, the evidence that the
-- relational interpretation is reflexive along the diagonal:
--
--   EvC Γ γ γᵣ        γᵣ : ⟦ Γ ⟧Cᴿ γ γ is reflexivity (objects: loops
--                     that are refl; values: as EvTF says);
--   EvTF A            the predicate "aᵣ : ⟦ A ⟧Tᴿ γᵣ a a is reflexivity",
--                     a family over the context's evidence:
--     hom    the relational value (a loop) is refl, once the objects'
--            loops are;
--     Id     paths over p and pᵣ in the evidence of A, between the
--            fundamental lemma at the two ends;
--     IdV    likewise, from the fundamental lemma at the base point to
--            the variable's evidence;
--     Π, Πo  reflexive arguments (with evidence) to reflexive results;
--   EvO x, EvS σ      objects and substitutions preserve it;
--   FL t              the fundamental lemma: every term's relational
--                     value at a reflexive point is reflexive;
--   Ev≈, Ev≈s, Ev≈t   conversions respect it, as outer equalities of whole
--                     families over Interp's and Syntax.RelationalModel's.
--
-- The construction is that of Syntax.RelationalModel, one level up, and the
-- conversion clauses are Syntax.IdentityExtensionGeneric's generic lemmas,
-- matched on reflᶠ.  Function extensionality for outer equality is not used.
--
-- Syntax.IdentityExtensionStatements derives identity extension from it:
-- every relation is a one-to-one correspondence, and its reflexive elements
-- (contractible, by EvTF) identify it with the identity types.
------------------------------------------------------------------------

module Cayley.Correctness.Syntax.IdentityExtension where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Syntax.IdentityExtensionGeneric

module IdExt {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Syntax
  open RelModel H H m m (λ a b u → u) (λ a b c g f → refl) public

  ----------------------------------------------------------------------
  -- hom and composition.

  -- The relational value of a hom is refl, once the objects' loops are.
  HomEv : {x y : Ob} {pa : x ≡ x} {pb : y ≡ y} {u : H x y} → pa ≡ refl → pb ≡ refl → homR pa pb u u → Set
  HomEv refl refl uᵣ = uᵣ ≡ refl

  homF : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {fa fb : X → Ob}
         {ua : ObR {Xᵣ = Xᵣ} fa fa} {ub : ObR {Xᵣ = Xᵣ} fb fb} (ea : ObE Xᵣ Xₑ ua) (eb : ObE Xᵣ Xₑ ub)
       → EvF Xᵣ Xₑ {F = λ x → H (fa x) (fb x)} (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ))
  ape (homF ea eb) x xᵣ xₑ u uᵣ = HomEv (ea x xᵣ xₑ) (eb x xᵣ xₑ) uᵣ

  -- φ (here refl) pasted with reflexive relations is reflexive.
  compE : {a b c : Ob} {pa : a ≡ a} {pb : b ≡ b} {pc : c ≡ c} (ea : pa ≡ refl) (eb : pb ≡ refl) (ec : pc ≡ refl)
          {s : H b c} {t : H a b} {sᵣ : homR pb pc s s} {tᵣ : homR pa pb t t}
        → HomEv eb ec sᵣ → HomEv ea eb tᵣ → HomEv ea ec (compR pa pb pc sᵣ tᵣ)
  compE refl refl refl refl refl = refl

  -- The hom relation along object substitution.
  hsE : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {fa ga fb gb : X → Ob}
        (pa : fa ≡ᶠ ga) (pb : fb ≡ᶠ gb)
        {ua : ObR {Xᵣ = Xᵣ} fa fa} {va : ObR {Xᵣ = Xᵣ} ga ga} {ub : ObR {Xᵣ = Xᵣ} fb fb} {vb : ObR {Xᵣ = Xᵣ} gb gb}
        (Ua : coeO pa pa ua ≡ᶠ va) (Ub : coeO pb pb ub ≡ᶠ vb)
        {uaₑ : ObE Xᵣ Xₑ ua} {vaₑ : ObE Xᵣ Xₑ va} {ubₑ : ObE Xᵣ Xₑ ub} {vbₑ : ObE Xᵣ Xₑ vb}
        (UEa : coeOE {Xₑ = Xₑ} {u = ua} {v = va} pa Ua uaₑ ≡ᶠ vaₑ) (UEb : coeOE {Xₑ = Xₑ} {u = ub} {v = vb} pb Ub ubₑ ≡ᶠ vbₑ)
        (P : (λ x → H (fa x) (fb x)) ≡ᶠ (λ x → H (ga x) (gb x)))
        (Pᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa x) (fb x)) (λ x → H (fa x) (fb x))}
                   (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) (rx P P (λ x₁ x₂ xᵣ → homR (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ))))
      → homF {Xₑ = Xₑ} uaₑ ubₑ ≡ᶠ ex P Pᵣ (homF {Xₑ = Xₑ} vaₑ vbₑ)
  hsE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ·CE : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {fa fb fc : X → Ob}
        (ua : ObR {Xᵣ = Xᵣ} fa fa) (ub : ObR {Xᵣ = Xᵣ} fb fb) (uc : ObR {Xᵣ = Xᵣ} fc fc)
        (uaₑ : ObE Xᵣ Xₑ ua) (ubₑ : ObE Xᵣ Xₑ ub) (ucₑ : ObE Xᵣ Xₑ uc)
        {s s' : (x : X) → H (fb x) (fc x)} (S : s ≡ᶠ s')
        {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s s} {s'ᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s' s'}
        (Sᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} S S sᵣ ≡ᶠ s'ᵣ)
        {sₑ : TmE Xᵣ Xₑ (homF ubₑ ucₑ) s sᵣ} {s'ₑ : TmE Xᵣ Xₑ (homF ubₑ ucₑ) s' s'ᵣ} (Sₑ : coeTE {E = homF ubₑ ucₑ} S Sᵣ sₑ ≡ᶠ s'ₑ)
        {t t' : (x : X) → H (fa x) (fb x)} (T : t ≡ᶠ t')
        {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t t} {t'ᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t' t'}
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)} T T tᵣ ≡ᶠ t'ᵣ)
        {tₑ : TmE Xᵣ Xₑ (homF uaₑ ubₑ) t tᵣ} {t'ₑ : TmE Xᵣ Xₑ (homF uaₑ ubₑ) t' t'ᵣ} (Tₑ : coeTE {E = homF uaₑ ubₑ} T Tᵣ tₑ ≡ᶠ t'ₑ)
        (W : (λ γ → m (fa γ) (fb γ) (fc γ) (s γ) (t γ)) ≡ᶠ (λ γ → m (fa γ) (fb γ) (fc γ) (s' γ) (t' γ)))
        (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} W W
                   (λ x₁ x₂ xᵣ → compR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
              ≡ᶠ (λ x₁ x₂ xᵣ → compR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (s'ᵣ x₁ x₂ xᵣ) (t'ᵣ x₁ x₂ xᵣ)))
      → coeTE {E = homF uaₑ ucₑ} W Wᵣ (λ x xᵣ xₑ → compE (uaₑ x xᵣ xₑ) (ubₑ x xᵣ xₑ) (ucₑ x xᵣ xₑ) (sₑ x xᵣ xₑ) (tₑ x xᵣ xₑ))
        ≡ᶠ (λ x xᵣ xₑ → compE (uaₑ x xᵣ xₑ) (ubₑ x xᵣ xₑ) (ucₑ x xᵣ xₑ) (s'ₑ x xᵣ xₑ) (t'ₑ x xᵣ xₑ))
  ·CE ua ub uc uaₑ ubₑ ucₑ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ·[]E : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set}
         {fa ga fb gb fc gc : X → Ob} (pa : fa ≡ᶠ ga) (pb : fb ≡ᶠ gb) (pc : fc ≡ᶠ gc)
         {ua : ObR {Xᵣ = Xᵣ} fa fa} {va : ObR {Xᵣ = Xᵣ} ga ga} {ub : ObR {Xᵣ = Xᵣ} fb fb} {vb : ObR {Xᵣ = Xᵣ} gb gb}
         {uc : ObR {Xᵣ = Xᵣ} fc fc} {vc : ObR {Xᵣ = Xᵣ} gc gc}
         (Ua : coeO pa pa ua ≡ᶠ va) (Ub : coeO pb pb ub ≡ᶠ vb) (Uc : coeO pc pc uc ≡ᶠ vc)
         {uaₑ : ObE Xᵣ Xₑ ua} {vaₑ : ObE Xᵣ Xₑ va} {ubₑ : ObE Xᵣ Xₑ ub} {vbₑ : ObE Xᵣ Xₑ vb} {ucₑ : ObE Xᵣ Xₑ uc} {vcₑ : ObE Xᵣ Xₑ vc}
         (UEa : coeOE {Xₑ = Xₑ} {u = ua} {v = va} pa Ua uaₑ ≡ᶠ vaₑ) (UEb : coeOE {Xₑ = Xₑ} {u = ub} {v = vb} pb Ub ubₑ ≡ᶠ vbₑ)
         (UEc : coeOE {Xₑ = Xₑ} {u = uc} {v = vc} pc Uc ucₑ ≡ᶠ vcₑ)
         (Hab : (λ x → H (fa x) (fb x)) ≡ᶠ (λ x → H (ga x) (gb x)))
         (Habᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa x) (fb x)) (λ x → H (fa x) (fb x))}
                      (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) (rx Hab Hab (λ x₁ x₂ xᵣ → homR (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ))))
         (Hbc : (λ x → H (fb x) (fc x)) ≡ᶠ (λ x → H (gb x) (gc x)))
         (Hbcᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fb x) (fc x)) (λ x → H (fb x) (fc x))}
                      (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) (rx Hbc Hbc (λ x₁ x₂ xᵣ → homR (vb x₁ x₂ xᵣ) (vc x₁ x₂ xᵣ))))
         (Hac : (λ x → H (fa x) (fc x)) ≡ᶠ (λ x → H (ga x) (gc x)))
         (Hacᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → H (fa x) (fc x)) (λ x → H (fa x) (fc x))}
                      (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) (rx Hac Hac (λ x₁ x₂ xᵣ → homR (va x₁ x₂ xᵣ) (vc x₁ x₂ xᵣ))))
         {s : (x : X) → H (fb x) (fc x)} {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)) s s}
         (sₑ : TmE Xᵣ Xₑ (homF ubₑ ucₑ) s sᵣ)
         {t : (x : X) → H (fa x) (fb x)} {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ)) t t}
         (tₑ : TmE Xᵣ Xₑ (homF uaₑ ubₑ) t tᵣ)
         (W : (λ γ → m (fa γ) (fb γ) (fc γ) (s γ) (t γ))
              ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac) γ) (m (ga γ) (gb γ) (gc γ) (coeᶠ (hap Hbc γ) (s γ)) (coeᶠ (hap Hab γ) (t γ)))))
         (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → homR (ua x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ)} W W
                    (λ x₁ x₂ xᵣ → compR (ua x₁ x₂ xᵣ) (ub x₁ x₂ xᵣ) (uc x₁ x₂ xᵣ) (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
               ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (symR {Xᵣ = Xᵣ} Hac Hac {RA = λ y₁ y₂ yᵣ → homR (ua y₁ y₂ yᵣ) (uc y₁ y₂ yᵣ)}
                                                      {RB = λ y₁ y₂ yᵣ → homR (va y₁ y₂ yᵣ) (vc y₁ y₂ yᵣ)} Hacᵣ) x₁ x₂ xᵣ
                                            (m (ga x₁) (gb x₁) (gc x₁) (coeᶠ (hap Hbc x₁) (s x₁)) (coeᶠ (hap Hab x₁) (t x₁)))
                                            (m (ga x₂) (gb x₂) (gc x₂) (coeᶠ (hap Hbc x₂) (s x₂)) (coeᶠ (hap Hab x₂) (t x₂))))
                                      (compR (va x₁ x₂ xᵣ) (vb x₁ x₂ xᵣ) (vc x₁ x₂ xᵣ)
                                             (coeᶠ (hap5 Hbcᵣ x₁ x₂ xᵣ (s x₁) (s x₂)) (sᵣ x₁ x₂ xᵣ))
                                             (coeᶠ (hap5 Habᵣ x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ)))))
       → coeTE {E = homF uaₑ ucₑ} W Wᵣ (λ x xᵣ xₑ → compE (uaₑ x xᵣ xₑ) (ubₑ x xᵣ xₑ) (ucₑ x xᵣ xₑ) (sₑ x xᵣ xₑ) (tₑ x xᵣ xₑ))
         ≡ᶠ (λ x xᵣ xₑ → coeᶠ (hapE (symE {Xₑ = Xₑ} Hac Hacᵣ {EA = homF uaₑ ucₑ} {EB = homF vaₑ vcₑ} (hsE pa pc Ua Uc UEa UEc Hac Hacᵣ)) x xᵣ xₑ
                                    (m (ga x) (gb x) (gc x) (coeᶠ (hap Hbc x) (s x)) (coeᶠ (hap Hab x) (t x)))
                                    (compR (va x x xᵣ) (vb x x xᵣ) (vc x x xᵣ)
                                           (coeᶠ (hap5 Hbcᵣ x x xᵣ (s x) (s x)) (sᵣ x x xᵣ))
                                           (coeᶠ (hap5 Habᵣ x x xᵣ (t x) (t x)) (tᵣ x x xᵣ))))
                              (compE (vaₑ x xᵣ xₑ) (vbₑ x xᵣ xₑ) (vcₑ x xᵣ xₑ)
                                     (coeᶠ (hapE (hsE pb pc Ub Uc UEb UEc Hbc Hbcᵣ) x xᵣ xₑ (s x) (sᵣ x x xᵣ)) (sₑ x xᵣ xₑ))
                                     (coeᶠ (hapE (hsE pa pb Ua Ub UEa UEb Hab Habᵣ) x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ))))
  ·[]E reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sₑ tₑ reflᶠ reflᶠ = reflᶠ

  ----------------------------------------------------------------------
  -- The evidence.

  EvC  : (Γ : Con) (γ : I₁.⟦ Γ ⟧C) → ⟦ Γ ⟧Cᴿ γ γ → Set
  EvO  : {Γ : Con} (x : Obj Γ) → ObE ⟦ Γ ⟧Cᴿ (EvC Γ) (λ γ₁ γ₂ γᵣ → ⟦ x ⟧oᴿ γᵣ)
  EvTF : {Γ : Con} (A : Ty Γ) → EvF ⟦ Γ ⟧Cᴿ (EvC Γ) {F = I₁.⟦ A ⟧T} (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ)
  EvS  : {Δ Γ : Con} (σ : Sub Δ Γ) → SubE ⟦ Δ ⟧Cᴿ ⟦ Γ ⟧Cᴿ (EvC Δ) (EvC Γ) I₁.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ)
  FL   : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) → TmE ⟦ Γ ⟧Cᴿ (EvC Γ) (EvTF A) I₁.⟦ t ⟧t (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ)
  oLE  : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ)
       → coeOE {Xₑ = EvC Δ} {u = λ δ₁ δ₂ δᵣ → ⟦ x ⟧oᴿ (⟦ σ ⟧Sᴿ δᵣ)} {v = λ δ₁ δ₂ δᵣ → ⟦ x [ σ ]o ⟧oᴿ δᵣ}
               (I₁.oL x σ) (oLᴿ x σ) (λ δ δᵣ δₑ → EvO x (I₁.⟦ σ ⟧S δ) (⟦ σ ⟧Sᴿ δᵣ) (EvS σ δ δᵣ δₑ))
         ≡ᶠ EvO (x [ σ ]o)
  Ev≈  : {Γ : Con} {A B : Ty Γ} (e : A ≈ B)
       → EvTF A ≡ᶠ ex {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} I₁.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ (EvTF B)
  Ev≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
       → coeSE {Xₑ = EvC Δ} {Yₑ = EvC Γ} {fᵣ = λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ} {gᵣ = λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴿ δᵣ}
               I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (EvS σ) ≡ᶠ EvS τ
  Ev≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t)
       → coeTE {E = EvTF A} {sᵣ = λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴿ γᵣ} {tᵣ = λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ}
               I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (FL s) ≡ᶠ FL t

  EvC ε             = λ _ _ → ⊤
  EvC (Γ ▷ A)       = ΣE ⟦ Γ ⟧Cᴿ (EvC Γ) (EvTF A)
  EvC (Γ ▷o)        = ΣEo ⟦ Γ ⟧Cᴿ (EvC Γ)

  EvO oz γ γᵣ γₑ      = snd γₑ
  EvO (os x) γ γᵣ γₑ  = EvO x (fst γ) (fst γᵣ) (fst γₑ)
  EvO (oso x) γ γᵣ γₑ = EvO x (fst γ) (fst γᵣ) (fst γₑ)

  EvTF (hom a b)   = homF (EvO a) (EvO b)
  EvTF (Id A s t)  = IdF (EvTF A) (FL s) (FL t)
  EvTF {Γ ▷ A} (IdV A a) = IdVF ⟦ Γ ⟧Cᴿ (EvC Γ) (EvTF A) (FL a)
  EvTF (Π A B)     = ΠF (EvTF A) (EvTF B)
  EvTF (Πo B)      = ΠoF (EvTF B)
  EvTF (A [ σ ]T)  = subF (EvTF A) I₁.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) (EvS σ)

  EvS id δ δᵣ δₑ        = δₑ
  EvS ε δ δᵣ δₑ         = tt
  EvS (σ ∘ τ) δ δᵣ δₑ   = EvS σ (I₁.⟦ τ ⟧S δ) (⟦ τ ⟧Sᴿ δᵣ) (EvS τ δ δᵣ δₑ)
  EvS wk δ δᵣ δₑ        = fst δₑ
  EvS wko δ δᵣ δₑ       = fst δₑ
  EvS (σ , t) δ δᵣ δₑ   = EvS σ δ δᵣ δₑ , FL t δ δᵣ δₑ
  EvS (σ ,o a) δ δᵣ δₑ  = EvS σ δ δᵣ δₑ , EvO a δ δᵣ δₑ
  EvS (σ ↑) δ δᵣ δₑ     = EvS σ (fst δ) (fst δᵣ) (fst δₑ) , snd δₑ
  EvS (σ ↑o) δ δᵣ δₑ    = EvS σ (fst δ) (fst δᵣ) (fst δₑ) , snd δₑ
  EvS (reflV a) δ δᵣ δₑ = (δₑ , FL a δ δᵣ δₑ) , refl

  FL vz γ γᵣ γₑ           = snd γₑ
  FL (t [ σ ]t) γ γᵣ γₑ   = FL t (I₁.⟦ σ ⟧S γ) (⟦ σ ⟧Sᴿ γᵣ) (EvS σ γ γᵣ γₑ)
  FL (lam t) γ γᵣ γₑ      = λ a aᵣ aₑ → FL t (γ , a) (γᵣ , aᵣ) (γₑ , aₑ)
  FL (unlam t) γ γᵣ γₑ    = FL t (fst γ) (fst γᵣ) (fst γₑ) (snd γ) (snd γᵣ) (snd γₑ)
  FL (lamo t) γ γᵣ γₑ     = λ o p ep → FL t (γ , o) (γᵣ , p) (γₑ , ep)
  FL (unlamo t) γ γᵣ γₑ   = FL t (fst γ) (fst γᵣ) (fst γₑ) (snd γ) (snd γᵣ) (snd γₑ)
  FL (rfl a) γ γᵣ γₑ      = refl
  FL (Jc {Γ} {A} {a} C {D} eD d) γ γᵣ γₑ =
    JE (⟦ A ⟧Tᴿ (fst (fst γᵣ))) (ape (EvTF A) (fst (fst γ)) (fst (fst γᵣ)) (fst (fst γₑ)))
       (FL a (fst (fst γ)) (fst (fst γᵣ)) (fst (fst γₑ)))
       (λ z r → I₁.⟦ C ⟧T ((fst (fst γ) , z) , r))
       (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → ⟦ C ⟧Tᴿ {(fst (fst γ) , z₁) , r₁} {(fst (fst γ) , z₂) , r₂} ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁ c₂)
       (λ z zᵣ ez r rᵣ er c cᵣ → ape (EvTF C) ((fst (fst γ) , z) , r) ((fst (fst γᵣ) , zᵣ) , rᵣ) ((fst (fst γₑ) , ez) , er) c cᵣ)
       -- the base case at C's own evidence at reflV a, written reduced,
       -- so that the call is on C (as Syntax.RelationalModel's Jc clause does)
       (coeᶠ (hapE {Xᵣ = ⟦ Γ ⟧Cᴿ} {R = λ γ₁ γ₂ γᵣ' → ⟦ D ⟧Tᴿ γᵣ'} {E = EvTF D}
                   {E' = ex {RA = λ γ₁ γ₂ γᵣ' → ⟦ D ⟧Tᴿ γᵣ'}
                            {RB = λ γ₁ γ₂ γᵣ' → ⟦ C ⟧Tᴿ {(γ₁ , I₁.⟦ a ⟧t γ₁) , refl} {(γ₂ , I₂.⟦ a ⟧t γ₂) , refl} ((γᵣ' , ⟦ a ⟧tᴿ γᵣ') , refl)}
                            I₁.⟦ eD ⟧≈ ⟦ eD ⟧≈ᴿ
                            (subF (EvTF C) (λ δ → (δ , I₁.⟦ a ⟧t δ) , refl) (λ δ₁ δ₂ δᵣ → (δᵣ , ⟦ a ⟧tᴿ δᵣ) , refl)
                                  (λ δ δᵣ δₑ → (δₑ , FL a δ δᵣ δₑ) , refl))}
                   (Ev≈ eD) (fst (fst γ)) (fst (fst γᵣ)) (fst (fst γₑ)) (I₁.⟦ d ⟧t (fst (fst γ))) (⟦ d ⟧tᴿ (fst (fst γᵣ))))
             (FL d (fst (fst γ)) (fst (fst γᵣ)) (fst (fst γₑ))))
       (snd (fst γₑ)) (snd γ) (snd γᵣ) (snd γₑ)
  FL (coe {Γ} {A} e t) γ γᵣ γₑ =
    coeᶠ (hapE {Xᵣ = ⟦ Γ ⟧Cᴿ} {R = λ γ₁ γ₂ γᵣ' → ⟦ A ⟧Tᴿ γᵣ'} (Ev≈ e) γ γᵣ γₑ (I₁.⟦ t ⟧t γ) (⟦ t ⟧tᴿ γᵣ)) (FL t γ γᵣ γₑ)
  FL (_·_ {a = a} {b} {c} s t) γ γᵣ γₑ =
    compE (EvO a γ γᵣ γₑ) (EvO b γ γᵣ γₑ) (EvO c γ γᵣ γₑ) (FL s γ γᵣ γₑ) (FL t γ γᵣ γₑ)

  oLE x id                  = reflᶠ
  oLE x (_∘_ {Δ = Δ} {Θ} σ τ) =
    oTrE {Yᵣ = ⟦ Θ ⟧Cᴿ} {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yₑ = EvC Θ} {Xₑ = EvC Δ} I₁.⟦ τ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ τ ⟧Sᴿ δᵣ) (EvS τ)
         (I₁.oL x σ) (I₁.oL (x [ σ ]o) τ) (oLᴿ x σ) (oLᴿ (x [ σ ]o) τ) (oLE x σ) (oLE (x [ σ ]o) τ)
  oLE x wk                  = reflᶠ
  oLE x wko                 = reflᶠ
  oLE (os x) (σ , t)        = oLE x σ
  oLE oz (σ ,o a)           = reflᶠ
  oLE (oso x) (σ ,o a)      = oLE x σ
  oLE (os x) (_↑ {Δ = Δ} {A = A} σ) =
    oApE {Yᵣ = ⟦ Δ ▷ A [ σ ]T ⟧Cᴿ} {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yₑ = EvC (Δ ▷ A [ σ ]T)} {Xₑ = EvC Δ}
         fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ) (I₁.oL x σ) (oLᴿ x σ) (oLE x σ)
  oLE oz (σ ↑o)             = reflᶠ
  oLE (oso x) (_↑o {Δ = Δ} σ) =
    oApE {Yᵣ = ⟦ Δ ▷o ⟧Cᴿ} {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yₑ = EvC (Δ ▷o)} {Xₑ = EvC Δ}
         fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ) (I₁.oL x σ) (oLᴿ x σ) (oLE x σ)
  oLE (os (os x)) (reflV a) = reflᶠ

  Ev≈ refl≈                       = reflᶠ
  Ev≈ (sym≈ {Γ} {A} {B} e)        =
    symE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} I₁.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ {EA = EvTF A} {EB = EvTF B} (Ev≈ e)
  Ev≈ (tr≈ {Γ} {A} {B} {C} e e')  =
    trEv {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ γᵣ}
         I₁.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ I₁.⟦ e' ⟧≈ ⟦ e' ⟧≈ᴿ {EA = EvTF A} {EB = EvTF B} {EC = EvTF C} (Ev≈ e) (Ev≈ e')
  Ev≈ ([]≈ {Γ} {Δ} {A} {B} {σ} e) =
    subE {Yᵣ = ⟦ Δ ⟧Cᴿ} {Xᵣ = ⟦ Γ ⟧Cᴿ} {Yₑ = EvC Δ} {Xₑ = EvC Γ} I₁.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) (EvS σ)
         {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} I₁.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ {EA = EvTF A} {EB = EvTF B} (Ev≈ e)
  Ev≈ ([≈s] {Γ} {Δ} {A} e)        =
    sE {Yᵣ = ⟦ Δ ⟧Cᴿ} {Xᵣ = ⟦ Γ ⟧Cᴿ} {Yₑ = EvC Δ} {Xₑ = EvC Γ} I₁.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) (EvTF A)
       I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ev≈s e)
  Ev≈ [id]                        = reflᶠ
  Ev≈ [∘]                         = reflᶠ
  Ev≈ (hom[] {Γ} {Δ} {a} {b} {σ}) =
    hsE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Xₑ = EvC Δ} (I₁.oL a σ) (I₁.oL b σ) (oLᴿ a σ) (oLᴿ b σ) (oLE a σ) (oLE b σ)
        (I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈) (⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ)
  Ev≈ Id[]                        = reflᶠ
  Ev≈ IdV[]                       = reflᶠ
  Ev≈ Π[]                         = reflᶠ
  Ev≈ Πo[]                        = reflᶠ
  Ev≈ IdV↑                        = reflᶠ
  Ev≈ (IdC {Γ} {A} {B} e es et)   =
    lazyᶠ (IdCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ}
                I₁.⟦ e ⟧≈ ⟦ e ⟧≈ᴿ {EA = EvTF A} {EB = EvTF B} (Ev≈ e) I₁.⟦ es ⟧≈t ⟦ es ⟧≈tᴿ (Ev≈t es)
                I₁.⟦ et ⟧≈t ⟦ et ⟧≈tᴿ (Ev≈t et) I₁.⟦ IdC e es et ⟧≈ ⟦ IdC e es et ⟧≈ᴿ)
  Ev≈ (ΠC {Γ} {A} {A'} {B} {B'} d e) =
    ΠCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ}
        I₁.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ {EA = EvTF A} {EA' = EvTF A'} (Ev≈ d)
        (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
              {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ d ⟧≈ᴿ)
        (subE {Yᵣ = ⟦ Γ ▷ A ⟧Cᴿ} {Xᵣ = ⟦ Γ ⟧Cᴿ} {Yₑ = EvC (Γ ▷ A)} {Xₑ = EvC Γ}
              I₁.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ δᵣ) (EvS (wk {A = A}))
              {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} I₁.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ {EA = EvTF A} {EB = EvTF A'} (Ev≈ d))
        I₁.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} ⟦ e ⟧≈ᴿ
        {EB = EvTF B} {EB' = EvTF B'} (Ev≈ e) I₁.⟦ ΠC d e ⟧≈ ⟦ ΠC d e ⟧≈ᴿ
  Ev≈ (ΠoC {Γ} {B} {B'} e)        =
    ΠoCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} I₁.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ}
         ⟦ e ⟧≈ᴿ {EB = EvTF B} {EB' = EvTF B'} (Ev≈ e)

  Ev≈s refl≈s                     = reflᶠ
  Ev≈s (sym≈s {Δ} {Γ} e)          =
    symSE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ev≈s e)
  Ev≈s (tr≈s {Δ} {Γ} e e')        =
    trSE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ e ⟧≈s I₁.⟦ e' ⟧≈s ⟦ e ⟧≈sᴿ ⟦ e' ⟧≈sᴿ (Ev≈s e) (Ev≈s e')
  Ev≈s (∘C {Γ} {Δ} {Θ} e e')      =
    ∘CE {Xᵣ = ⟦ Θ ⟧Cᴿ} {Yᵣ = ⟦ Δ ⟧Cᴿ} {Zᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Θ} {Yₑ = EvC Δ} {Zₑ = EvC Γ}
        I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ev≈s e) I₁.⟦ e' ⟧≈s ⟦ e' ⟧≈sᴿ (Ev≈s e') I₁.⟦ ∘C e e' ⟧≈s ⟦ ∘C e e' ⟧≈sᴿ
  Ev≈s id∘                        = reflᶠ
  Ev≈s ∘id                        = reflᶠ
  Ev≈s ∘∘                         = reflᶠ
  Ev≈s wk∘,                       = reflᶠ
  Ev≈s wko∘,o                     = reflᶠ
  Ev≈s ,∘                         = reflᶠ
  Ev≈s (,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ}) =
    ,o∘E {Xᵣ = ⟦ Θ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Θ} {Yₑ = EvC Γ}
         (λ γ → I₁.⟦ σ ⟧S (I₁.⟦ τ ⟧S γ)) (λ θ₁ θ₂ θᵣ → ⟦ σ ⟧Sᴿ (⟦ τ ⟧Sᴿ θᵣ))
         (λ θ θᵣ θₑ → EvS σ (I₁.⟦ τ ⟧S θ) (⟦ τ ⟧Sᴿ θᵣ) (EvS τ θ θᵣ θₑ))
         (I₁.oL a τ) (oLᴿ a τ) (oLE a τ) (⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈sᴿ)
  Ev≈s η                          = reflᶠ
  Ev≈s ηo                         = reflᶠ
  Ev≈s εη                         = reflᶠ
  Ev≈s (,C {Γ} {Δ} {A = A} e et)  =
    lazyᶠ (,CE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) (EvTF A)
                I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ev≈s e) I₁.⟦ et ⟧≈t ⟦ et ⟧≈tᴿ (Ev≈t et)
                I₁.⟦ ,C {A = A} e et ⟧≈s ⟦ ,C {A = A} e et ⟧≈sᴿ)
  Ev≈s (,oC {Γ} {Δ} {a = a} e)    =
    ,oCE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ev≈s e)
         (λ δ₁ δ₂ δᵣ → ⟦ a ⟧oᴿ δᵣ) (EvO a) (⟦ ,oC {a = a} e ⟧≈sᴿ)
  Ev≈s ↑-def                      = reflᶠ
  Ev≈s ↑o-def                     = reflᶠ
  Ev≈s (reflV≈ {Γ} {A} {a} E)     =
    reflVE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {EA = EvTF A} I₁.⟦ a ⟧t (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴿ γᵣ) (FL a) I₁.⟦ E ⟧≈ ⟦ E ⟧≈ᴿ (Ev≈ E)
           I₁.⟦ reflV≈ {a = a} E ⟧≈s ⟦ reflV≈ {a = a} E ⟧≈sᴿ

  Ev≈t refl≈t                     = reflᶠ
  Ev≈t (sym≈t {Γ} {A} e)          = symTE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {E = EvTF A} I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e)
  Ev≈t (tr≈t {Γ} {A} e e')        =
    trTE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {E = EvTF A} I₁.⟦ e ⟧≈t I₁.⟦ e' ⟧≈t ⟦ e ⟧≈tᴿ ⟦ e' ⟧≈tᴿ (Ev≈t e) (Ev≈t e')
  Ev≈t (coe-irr {Γ} {A} {B} e e' {t}) =
    coeIrrE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} I₁.⟦ e ⟧≈ I₁.⟦ e' ⟧≈ {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ}
            ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ {EB = EvTF B} {EA = EvTF A} (Ev≈ e) (Ev≈ e') {t = I₁.⟦ t ⟧t} {tᵣ = λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ} (FL t)
            I₁.⟦ coe-irr e e' {t} ⟧≈t ⟦ coe-irr e e' {t} ⟧≈tᴿ
  Ev≈t coe-refl                   = reflᶠ
  Ev≈t (coe-coe {Γ} {A} {B} {C} {e} {e'} {t}) =
    coeCoeE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} I₁.⟦ e ⟧≈ I₁.⟦ e' ⟧≈
            {RC = λ γ₁ γ₂ γᵣ → ⟦ C ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ ⟦ e' ⟧≈ᴿ
            {EC = EvTF C} {EB = EvTF B} {EA = EvTF A} (Ev≈ e) (Ev≈ e') {t = I₁.⟦ t ⟧t} {tᵣ = λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ} (FL t)
            I₁.⟦ coe-coe {e = e} {e'} {t} ⟧≈t ⟦ coe-coe {e = e} {e'} {t} ⟧≈tᴿ
  Ev≈t (coeC {Γ} {A} {B} {e} e')  =
    coeCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} I₁.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
          {EA = EvTF A} {EB = EvTF B} (Ev≈ e) I₁.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴿ (Ev≈t e') (⟦ coeC {e = e} e' ⟧≈tᴿ)
  Ev≈t ([]tC {Γ} {Δ} {A} {σ = σ} e) =
    []tCE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) (EvS σ)
          {E = EvTF A} I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e) (⟦ []tC {σ = σ} e ⟧≈tᴿ)
  Ev≈t ([≈s]t {Γ} {Δ} {A} {t} e)  =
    subtE {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ A ⟧T (λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ) (EvTF A)
          I₁.⟦ t ⟧t (λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ) (FL t) I₁.⟦ e ⟧≈s ⟦ e ⟧≈sᴿ (Ev≈s e)
          I₁.⟦ [≈s]t {A = A} {t} e ⟧≈t ⟦ [≈s]t {A = A} {t} e ⟧≈tᴿ
  Ev≈t [id]t                      = reflᶠ
  Ev≈t [∘]t                       = reflᶠ
  Ev≈t vz[,]                      = reflᶠ
  Ev≈t (coe[] {Γ} {Δ} {A} {B} {e} {t} {σ}) =
    coe[]E {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Δ} {Yₑ = EvC Γ} I₁.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) (EvS σ)
           I₁.⟦ e ⟧≈ {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ {EB = EvTF B} {EA = EvTF A} (Ev≈ e)
           {t = I₁.⟦ t ⟧t} {tᵣ = λ γ₁ γ₂ γᵣ → ⟦ t ⟧tᴿ γᵣ} (FL t) I₁.⟦ coe[] {e = e} {t} {σ} ⟧≈t ⟦ coe[] {e = e} {t} {σ} ⟧≈tᴿ
  Ev≈t (·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ}) =
    ·[]E {Xᵣ = ⟦ Δ ⟧Cᴿ} {Xₑ = EvC Δ} (I₁.oL a σ) (I₁.oL b σ) (I₁.oL c σ) (oLᴿ a σ) (oLᴿ b σ) (oLᴿ c σ)
         (oLE a σ) (oLE b σ) (oLE c σ)
         I₁.⟦ hom[] {a = a} {b} {σ} ⟧≈ ⟦ hom[] {a = a} {b} {σ} ⟧≈ᴿ I₁.⟦ hom[] {a = b} {c} {σ} ⟧≈ ⟦ hom[] {a = b} {c} {σ} ⟧≈ᴿ
         I₁.⟦ hom[] {a = a} {c} {σ} ⟧≈ ⟦ hom[] {a = a} {c} {σ} ⟧≈ᴿ
         {s = λ δ → I₁.⟦ s ⟧t (I₁.⟦ σ ⟧S δ)} {sᵣ = λ δ₁ δ₂ δᵣ → ⟦ s ⟧tᴿ (⟦ σ ⟧Sᴿ δᵣ)}
         (λ δ δᵣ δₑ → FL s (I₁.⟦ σ ⟧S δ) (⟦ σ ⟧Sᴿ δᵣ) (EvS σ δ δᵣ δₑ))
         {t = λ δ → I₁.⟦ t ⟧t (I₁.⟦ σ ⟧S δ)} {tᵣ = λ δ₁ δ₂ δᵣ → ⟦ t ⟧tᴿ (⟦ σ ⟧Sᴿ δᵣ)}
         (λ δ δᵣ δₑ → FL t (I₁.⟦ σ ⟧S δ) (⟦ σ ⟧Sᴿ δᵣ) (EvS σ δ δᵣ δₑ))
         I₁.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t ⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈tᴿ
  Ev≈t (·C {Γ} {a} {b} {c} e e')  =
    ·CE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧oᴿ γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ b ⟧oᴿ γᵣ) (λ γ₁ γ₂ γᵣ → ⟦ c ⟧oᴿ γᵣ)
        (EvO a) (EvO b) (EvO c) I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e) I₁.⟦ e' ⟧≈t ⟦ e' ⟧≈tᴿ (Ev≈t e')
        I₁.⟦ ·C e e' ⟧≈t ⟦ ·C e e' ⟧≈tᴿ
  Ev≈t rfl[]                      = reflᶠ
  Ev≈t Jcβ                        = reflᶠ
  Ev≈t (JN {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed) =
    JNE {Δᵣ = ⟦ Δ ⟧Cᴿ} {Γᵣ = ⟦ Γ ⟧Cᴿ} {Δₑ = EvC Δ} {Γₑ = EvC Γ} I₁.⟦ σ ⟧S (λ δ₁ δ₂ δᵣ → ⟦ σ ⟧Sᴿ δᵣ) (EvS σ)
        {FA = I₁.⟦ A ⟧T} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {EA = EvTF A} (λ γ₁ γ₂ γᵣ → ⟦ a ⟧tᴿ γᵣ) (FL a)
        {FC = I₁.⟦ C ⟧T} {RC = λ ρ₁ ρ₂ ρᵣ → ⟦ C ⟧Tᴿ ρᵣ} {EC = EvTF C}
        {FD = I₁.⟦ D ⟧T} {RD = λ γ₁ γ₂ γᵣ → ⟦ D ⟧Tᴿ γᵣ} {ED = EvTF D}
        I₁.⟦ e₀ ⟧≈ ⟦ e₀ ⟧≈ᴿ (Ev≈ e₀) (λ γ₁ γ₂ γᵣ → ⟦ d ⟧tᴿ γᵣ) (FL d)
        {FA' = I₁.⟦ A' ⟧T} {RA' = λ δ₁ δ₂ δᵣ → ⟦ A' ⟧Tᴿ δᵣ} {EA' = EvTF A'}
        {a' = I₁.⟦ a' ⟧t} {a'ᵣ = λ δ₁ δ₂ δᵣ → ⟦ a' ⟧tᴿ δᵣ} {a'ₑ = FL a'}
        {FC' = I₁.⟦ C' ⟧T} {RC' = λ ρ₁ ρ₂ ρᵣ → ⟦ C' ⟧Tᴿ ρᵣ} {EC' = EvTF C'}
        {FD' = I₁.⟦ D' ⟧T} {RD' = λ δ₁ δ₂ δᵣ → ⟦ D' ⟧Tᴿ δᵣ} {ED' = EvTF D'}
        I₁.⟦ e₀' ⟧≈ ⟦ e₀' ⟧≈ᴿ (Ev≈ e₀') {d' = I₁.⟦ d' ⟧t} {d'ᵣ = λ δ₁ δ₂ δᵣ → ⟦ d' ⟧tᴿ δᵣ} {d'ₑ = FL d'}
        I₁.⟦ eA ⟧≈ ⟦ eA ⟧≈ᴿ (Ev≈ eA) I₁.⟦ ea ⟧≈t ⟦ ea ⟧≈tᴿ (Ev≈t ea)
        I₁.⟦ X ⟧≈ ⟦ X ⟧≈ᴿ (Ev≈ X) I₁.⟦ Y ⟧≈ ⟦ Y ⟧≈ᴿ (Ev≈ Y)
        I₁.⟦ eC ⟧≈ ⟦ eC ⟧≈ᴿ (Ev≈ eC) I₁.⟦ eD ⟧≈ ⟦ eD ⟧≈ᴿ (Ev≈ eD) I₁.⟦ ed ⟧≈t ⟦ ed ⟧≈tᴿ (Ev≈t ed)
        (I₁.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t)
        (⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈tᴿ)
  Ev≈t (rflC {Γ} {A} {B} e p)     =
    rflCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} I₁.⟦ e ⟧≈ {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ B ⟧Tᴿ γᵣ} ⟦ e ⟧≈ᴿ
          {EA = EvTF A} {EB = EvTF B} (Ev≈ e) I₁.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ (Ev≈t p)
          I₁.⟦ IdC e p p ⟧≈ ⟦ IdC e p p ⟧≈ᴿ I₁.⟦ rflC e p ⟧≈t ⟦ rflC e p ⟧≈tᴿ
  Ev≈t unlam-lam                  = reflᶠ
  Ev≈t lam-unlam                  = reflᶠ
  Ev≈t unlamo-lamo                = reflᶠ
  Ev≈t lamo-unlamo                = reflᶠ
  Ev≈t lam[]                      = reflᶠ
  Ev≈t lamo[]                     = reflᶠ
  Ev≈t unlam[]                    = reflᶠ
  Ev≈t unlamo[]                   = reflᶠ
  Ev≈t (unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s}) =
    unlamΠCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RA' = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ}
             I₁.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ {EA = EvTF A} {EA' = EvTF A'} (Ev≈ d)
             (subR I₁.⟦ wk {A = A} ⟧S I₂.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ δᵣ) I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈
                   {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} ⟦ d ⟧≈ᴿ)
             (subE {Yᵣ = ⟦ Γ ▷ A ⟧Cᴿ} {Xᵣ = ⟦ Γ ⟧Cᴿ} {Yₑ = EvC (Γ ▷ A)} {Xₑ = EvC Γ}
                   I₁.⟦ wk {A = A} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A} ⟧Sᴿ δᵣ) (EvS (wk {A = A}))
                   {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} I₁.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ {EA = EvTF A} {EB = EvTF A'} (Ev≈ d))
             (subR I₁.⟦ wk {A = A'} ⟧S I₂.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A'} ⟧Sᴿ δᵣ) I₁.⟦ sym≈ d ⟧≈ I₂.⟦ sym≈ d ⟧≈
                   {RA = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} (symR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ))
             (subE {Yᵣ = ⟦ Γ ▷ A' ⟧Cᴿ} {Xᵣ = ⟦ Γ ⟧Cᴿ} {Yₑ = EvC (Γ ▷ A')} {Xₑ = EvC Γ}
                   I₁.⟦ wk {A = A'} ⟧S (λ δ₁ δ₂ δᵣ → ⟦ wk {A = A'} ⟧Sᴿ δᵣ) (EvS (wk {A = A'}))
                   {RA = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} I₁.⟦ sym≈ d ⟧≈ (symR I₁.⟦ d ⟧≈ I₂.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ)
                   {EA = EvTF A'} {EB = EvTF A}
                   (symE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {RB = λ γ₁ γ₂ γᵣ → ⟦ A' ⟧Tᴿ γᵣ}
                         I₁.⟦ d ⟧≈ ⟦ d ⟧≈ᴿ {EA = EvTF A} {EB = EvTF A'} (Ev≈ d)))
             I₁.⟦ e ⟧≈ {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} ⟦ e ⟧≈ᴿ
             {EB = EvTF B} {EB' = EvTF B'} (Ev≈ e)
             I₁.⟦ e' ⟧≈ ⟦ e' ⟧≈ᴿ (Ev≈ e')
             I₁.⟦ ΠC d e ⟧≈ ⟦ ΠC d e ⟧≈ᴿ
             {s = I₁.⟦ s ⟧t} {sᵣ = λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴿ γᵣ} (FL s)
             I₁.⟦ unlam-ΠC d e e' {s} ⟧≈t ⟦ unlam-ΠC d e e' {s} ⟧≈tᴿ
  Ev≈t (unlamo-ΠoC {Γ} {B} {B'} e {s}) =
    unlamoΠoCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} I₁.⟦ e ⟧≈ {RB' = λ xa₁ xa₂ xaᵣ → ⟦ B' ⟧Tᴿ xaᵣ} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ}
               ⟦ e ⟧≈ᴿ {EB' = EvTF B'} {EB = EvTF B} (Ev≈ e) {s = I₁.⟦ s ⟧t} {sᵣ = λ γ₁ γ₂ γᵣ → ⟦ s ⟧tᴿ γᵣ} (FL s)
               I₁.⟦ unlamo-ΠoC e {s} ⟧≈t ⟦ unlamo-ΠoC e {s} ⟧≈tᴿ
  Ev≈t (lamC {Γ} {A} {B} e)       =
    lamCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {EA = EvTF A} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {EB = EvTF B}
          I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e) ⟦ lamC e ⟧≈tᴿ
  Ev≈t (unlamC {Γ} {A} {B} e)     =
    unlamCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RA = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} {EA = EvTF A} {RB = λ xa₁ xa₂ xaᵣ → ⟦ B ⟧Tᴿ xaᵣ} {EB = EvTF B}
            I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e) ⟦ unlamC e ⟧≈tᴿ
  Ev≈t (lamoC {Γ} {B} e)          =
    lamoCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RB = λ xo₁ xo₂ xoᵣ → ⟦ B ⟧Tᴿ xoᵣ} {EB = EvTF B} I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e) ⟦ lamoC e ⟧≈tᴿ
  Ev≈t (unlamoC {Γ} {B} e)        =
    unlamoCE {Xᵣ = ⟦ Γ ⟧Cᴿ} {Xₑ = EvC Γ} {RB = λ xo₁ xo₂ xoᵣ → ⟦ B ⟧Tᴿ xoᵣ} {EB = EvTF B} I₁.⟦ e ⟧≈t ⟦ e ⟧≈tᴿ (Ev≈t e) ⟦ unlamoC e ⟧≈tᴿ
