{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The outer language, with all its conversions, is interpreted in the
-- simplicial model over Δ^d, given composition of arrows and the rule JN.
--
-- One mutual recursion, clause for clause as Syntax.Base.Interp:
--
--   ⟦ Γ ⟧C   a context tower       (CTw K d),
--   ⟦ A ⟧T   a dependent tower     (DTw K ⟦Γ⟧),
--   ⟦ x ⟧o   a map into 𝕆           (ObjM, Model.ClausesObjects),
--   ⟦ σ ⟧S   a map of context towers,
--   ⟦ t ⟧t   a section,
--   oL x σ   the object-substitution lemma ⟦x⟧ ∘ ⟦σ⟧ ≈s ⟦x [σ]o⟧, by
--            recursion on Syntax.Base's clauses for _[_]o (Interp's oL),
--   ⟦ e ⟧≈   a conversion of towers (Cv),
--   ⟦ e ⟧≈s  Seq,
--   ⟦ e ⟧≈t  Teq,
--
-- each constructor sent to the model's clause of the same name
-- (Model.ClausesObjects.ModelX, Conversions.Step32.ModelC) or to its rule in
-- the conversion interface (Conversions.Interface.ModelConv,
-- Conversions.Step34.ModelConvI). hom[], ,o∘ and ·[] are stated in the model
-- at objects ≈s-related to the composites, and get oL; every other clause is
-- the bare rule.
--
-- The parameters (module Interp) are the composition comp, with its
-- congruence compC and its naturality compN (Interpretation.Composition),
-- and the rule JN (JNᴹ), which Conversions.Main proves.  Their types are
-- named (CompTy, CompCTy, CompNTy, JNTy) for the modules that supply them.
--
-- The one clause of oL not given by the interface as it stands is
-- os (os x) [reflV a]o = x: wk ∘ (wk ∘ reflV a) ≈s id is proved here
-- (wkwkrV) from reflV = ⟨⟨a⟩ , refl⟩ (Model.Reflexivity), wk∘, twice and
-- Conversions.Step21.smPm.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Interpretation.Base where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH)
open import Cayley.Comparison.Model.IdentityTypes using (sm)
open import Cayley.Comparison.Model.Reflexivity using (reflT)
open import Cayley.Comparison.Model.Conversions.Step21 using (smPm)
open import Cayley.Comparison.Model.Conversions.Step34 using (module ModelConvI)
open import Cayley.Correctness.Syntax.Base using (module Syntax)

module IntM {K d : ℕᵉ} (O : DTw K (Sig.ε K {d})) (H : DTw K (prod K (Sig.ext K (Sig.ε K) O) (Sig.ext K (Sig.ε K) O))) where

  open ModelConvI O H public

  ----------------------------------------------------------------------
  -- The types of the parameters.

  CompTy : SSet₁
  CompTy = {Γ : Conᴹ} (a b c : ObjM Γ) → Tmᴹ Γ (homM b c) → Tmᴹ Γ (homM a b) → Tmᴹ Γ (homM a c)

  CompCTy : CompTy → SSet₁
  CompCTy comp = {Γ : Conᴹ} (a b c : ObjM Γ) {s s' : Tmᴹ Γ (homM b c)} {t t' : Tmᴹ Γ (homM a b)}
               → _≈tᴹ_ {Γ} {homM b c} s s' → _≈tᴹ_ {Γ} {homM a b} t t'
               → _≈tᴹ_ {Γ} {homM a c} (comp a b c s t) (comp a b c s' t')

  CompNTy : CompTy → SSet₁
  CompNTy comp =
    {Δ Γ : Conᴹ} (σ : Subᴹ Δ Γ) (a b c : ObjM Γ) {a' b' c' : ObjM Δ}
    (ha : _≈sᴹ_ {Δ} {𝕆ᴹ} (a [ σ ]oM) a') (hb : _≈sᴹ_ {Δ} {𝕆ᴹ} (b [ σ ]oM) b')
    (hc : _≈sᴹ_ {Δ} {𝕆ᴹ} (c [ σ ]oM) c') (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
    → TeqH K {Γ = Δ} {homM a c [ σ ]Tᴹ} {homM a' c'} (hom[]ᴹ {a = a} {c} {σ} ha hc)
           (_[_]tᴹ {A = homM a c} (comp a b c s t) σ)
           (comp a' b' c'
                 (coeᴹ {Δ} {homM b c [ σ ]Tᴹ} {homM b' c'} (hom[]ᴹ {a = b} {c} {σ} hb hc) (_[_]tᴹ {A = homM b c} s σ))
                 (coeᴹ {Δ} {homM a b [ σ ]Tᴹ} {homM a' b'} (hom[]ᴹ {a = a} {b} {σ} ha hb) (_[_]tᴹ {A = homM a b} t σ)))

  JNTy : SSet₁
  JNTy =
    {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {C : Tyᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)}
    {D : Tyᴹ Γ} {e₀ : _≈ᴹ_ {Γ} D (C [ reflVᴹ {Γ} {A} a ]Tᴹ)} {d : Tmᴹ Γ D}
    {A' : Tyᴹ Δ} {a' : Tmᴹ Δ A'} {C' : Tyᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a')}
    {D' : Tyᴹ Δ} {e₀' : _≈ᴹ_ {Δ} D' (C' [ reflVᴹ {Δ} {A'} a' ]Tᴹ)} {d' : Tmᴹ Δ D'}
    {σ : Subᴹ Δ Γ} (eA : _≈ᴹ_ {Δ} A' (A [ σ ]Tᴹ))
    (ea : _≈tᴹ_ {Δ} {A [ σ ]Tᴹ} (coeᴹ {Δ} {A'} {A [ σ ]Tᴹ} eA a') (_[_]tᴹ {A = A} a σ))
    (X : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} ((A' [ wkᴹ {Δ} {A'} ]Tᴹ) [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
              (A [ σ ∘ᴹ wk2ᴹ a' ]Tᴹ))
    (Y : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} (IdVᴹ A' a' [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
              (IdVᴹ A a [ JN₁ᴹ {A = A} a' σ X ]Tᴹ))
    (eC : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} C' (C [ JN₂ᴹ a a' σ X Y ]Tᴹ))
    (eD : _≈ᴹ_ {Δ} D' (D [ σ ]Tᴹ))
    (ed : _≈tᴹ_ {Δ} {D [ σ ]Tᴹ} (coeᴹ {Δ} {D'} {D [ σ ]Tᴹ} eD d') (_[_]tᴹ {A = D} d σ))
    → _≈tᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} {C [ JN₂ᴹ a a' σ X Y ]Tᴹ}
            (coeᴹ {_} {C'} {C [ JN₂ᴹ a a' σ X Y ]Tᴹ} eC (Jcᴹ′ {Δ} {A'} {a'} C' {D'} e₀' d'))
            (_[_]tᴹ {A = C} (Jcᴹ′ {Γ} {A} {a} C {D} e₀ d) (JN₂ᴹ a a' σ X Y))

  ----------------------------------------------------------------------
  -- os (os x) [reflV a]o = x: wk ∘ (wk ∘ reflV a) ≈s id.

  wkwkrV : {Γ : Conᴹ} (A : Tyᴹ Γ) (a : Tmᴹ Γ A)
         → _≈sᴹ_ (wkᴹ {Γ} {A} ∘ᴹ (wkᴹ {Γ ▷ᴹ A} {IdVᴹ A a} ∘ᴹ reflVᴹ {Γ} {A} a)) (idᴹ {Γ})
  wkwkrV {Γ} A a =
    tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = wkᴹ {Γ} {A}}) (wk∘,ᴹ {Γ ▷ᴹ A} {Γ} {IdVᴹ A a} {sm K Γ A a} {reflT K Γ A a}))
          (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = wkᴹ {Γ} {A}}) (smPm K Γ A a e))
                 (wk∘,ᴹ {Γ} {Γ} {A} {idᴹ {Γ}} {coeᴹ {Γ} {A} {A [ idᴹ {Γ} ]Tᴹ} e a}))
    where e = sym≈ᴹ ([id]ᴹ {Γ} {A})

  ----------------------------------------------------------------------
  -- The interpretation.

  module Interp (comp : CompTy) (compC : CompCTy comp) (compN : CompNTy comp) (JNᴹ : JNTy) where

    open RulesI comp compC compN JNᴹ
    open Syntax

    ⟦_⟧C  : Con → Conᴹ
    ⟦_⟧T  : {Γ : Con} → Ty Γ → Tyᴹ ⟦ Γ ⟧C
    ⟦_⟧o  : {Γ : Con} → Obj Γ → ObjM ⟦ Γ ⟧C
    ⟦_⟧S  : {Δ Γ : Con} → Sub Δ Γ → Subᴹ ⟦ Δ ⟧C ⟦ Γ ⟧C
    ⟦_⟧t  : {Γ : Con} {A : Ty Γ} → Tm Γ A → Tmᴹ ⟦ Γ ⟧C ⟦ A ⟧T
    oL    : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ) → _≈sᴹ_ {⟦ Δ ⟧C} {𝕆ᴹ} (⟦ x ⟧o [ ⟦ σ ⟧S ]oM) ⟦ x [ σ ]o ⟧o
    ⟦_⟧≈  : {Γ : Con} {A B : Ty Γ} → A ≈ B → _≈ᴹ_ {⟦ Γ ⟧C} ⟦ A ⟧T ⟦ B ⟧T
    ⟦_⟧≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} → σ ≈s τ → _≈sᴹ_ {⟦ Δ ⟧C} {⟦ Γ ⟧C} ⟦ σ ⟧S ⟦ τ ⟧S
    ⟦_⟧≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} → s ≈t t → _≈tᴹ_ {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ s ⟧t ⟦ t ⟧t

    ⟦ ε ⟧C     = εᴹ
    ⟦ Γ ▷ A ⟧C = ⟦ Γ ⟧C ▷ᴹ ⟦ A ⟧T
    ⟦ Γ ▷o ⟧C  = ⟦ Γ ⟧C ▷oᴹ

    ⟦ hom {Γ} a b ⟧T  = homM {⟦ Γ ⟧C} ⟦ a ⟧o ⟦ b ⟧o
    ⟦ Id {Γ} A s t ⟧T = Idᴹ {⟦ Γ ⟧C} ⟦ A ⟧T ⟦ s ⟧t ⟦ t ⟧t
    ⟦ IdV {Γ} A a ⟧T  = IdVᴹ {⟦ Γ ⟧C} ⟦ A ⟧T ⟦ a ⟧t
    ⟦ Π {Γ} A B ⟧T    = Πᴹ {⟦ Γ ⟧C} ⟦ A ⟧T ⟦ B ⟧T
    ⟦ Πo {Γ} B ⟧T     = Πoᴹ {⟦ Γ ⟧C} ⟦ B ⟧T
    ⟦ A [ σ ]T ⟧T     = ⟦ A ⟧T [ ⟦ σ ⟧S ]Tᴹ

    ⟦ oz {Γ} ⟧o        = ozM {⟦ Γ ⟧C}
    ⟦ os {Γ} {A} x ⟧o  = osM {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ x ⟧o
    ⟦ oso {Γ} x ⟧o     = osoM {⟦ Γ ⟧C} ⟦ x ⟧o

    ⟦ id {Γ} ⟧S                 = idᴹ {⟦ Γ ⟧C}
    ⟦ ε {Δ} ⟧S                  = εSᴹ {⟦ Δ ⟧C}
    ⟦ σ ∘ τ ⟧S                  = ⟦ σ ⟧S ∘ᴹ ⟦ τ ⟧S
    ⟦ wk {Γ} {A} ⟧S             = wkᴹ {⟦ Γ ⟧C} {⟦ A ⟧T}
    ⟦ wko {Γ} ⟧S                = wkoᴹ {⟦ Γ ⟧C}
    ⟦ _,_ {A = A} σ t ⟧S        = _,ᴹ_ {A = ⟦ A ⟧T} ⟦ σ ⟧S ⟦ t ⟧t
    ⟦ σ ,o a ⟧S                 = ⟦ σ ⟧S ,oᴹ ⟦ a ⟧o
    ⟦ _↑ {A = A} σ ⟧S           = _↑ᴹ {A = ⟦ A ⟧T} ⟦ σ ⟧S
    ⟦ σ ↑o ⟧S                   = ⟦ σ ⟧S ↑oᴹ
    ⟦ reflV {Γ} {A} a ⟧S        = reflVᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t

    ⟦ vz {Γ} {A} ⟧t                  = vzᴹ {⟦ Γ ⟧C} {⟦ A ⟧T}
    ⟦ _[_]t {A = A} t σ ⟧t           = _[_]tᴹ {A = ⟦ A ⟧T} ⟦ t ⟧t ⟦ σ ⟧S
    ⟦ lam {Γ} {A} {B} t ⟧t           = lamᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} ⟦ t ⟧t
    ⟦ unlam {Γ} {A} {B} t ⟧t         = unlamᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} ⟦ t ⟧t
    ⟦ lamo {Γ} {B} t ⟧t              = lamoᴹ {⟦ Γ ⟧C} {⟦ B ⟧T} ⟦ t ⟧t
    ⟦ unlamo {Γ} {B} t ⟧t            = unlamoᴹ {⟦ Γ ⟧C} {⟦ B ⟧T} ⟦ t ⟧t
    ⟦ rfl {Γ} {A} a ⟧t               = rflᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t
    ⟦ Jc {Γ} {A} {a} C {D} eD d ⟧t   = Jcᴹ′ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ a ⟧t} ⟦ C ⟧T {⟦ D ⟧T} ⟦ eD ⟧≈ ⟦ d ⟧t
    ⟦ coe {Γ} {A} {B} e t ⟧t         = coeᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} ⟦ e ⟧≈ ⟦ t ⟧t
    ⟦ _·_ {a = a} {b} {c} s t ⟧t     = comp ⟦ a ⟧o ⟦ b ⟧o ⟦ c ⟧o ⟦ s ⟧t ⟦ t ⟧t

    -- Object substitution, clause for clause as _[_]o.
    oL x id = ∘idᴹ {σ = ⟦ x ⟧o}
    oL x (σ ∘ τ) =
      tr≈sᴹ (sym≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {⟦ σ ⟧S} {⟦ τ ⟧S}))
            (tr≈sᴹ (∘Cᴹ (oL x σ) (refl≈sᴹ {σ = ⟦ τ ⟧S})) (oL (x [ σ ]o) τ))
    oL x wk  = refl≈sᴹ
    oL x wko = refl≈sᴹ
    oL (os x) (_,_ {A = A} σ t) =
      tr≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {wkᴹ {_} {⟦ A ⟧T}} {_,ᴹ_ {A = ⟦ A ⟧T} ⟦ σ ⟧S ⟦ t ⟧t})
            (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ⟦ x ⟧o}) (wk∘,ᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S} {⟦ t ⟧t})) (oL x σ))
    oL oz (σ ,o a) = oz,oᴹ {σ = ⟦ σ ⟧S} {⟦ a ⟧o}
    oL (oso {Γ} x) (σ ,o a) =
      tr≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {wkoᴹ {⟦ Γ ⟧C}} {⟦ σ ⟧S ,oᴹ ⟦ a ⟧o})
            (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ⟦ x ⟧o}) (wko∘,oᴹ {σ = ⟦ σ ⟧S} {⟦ a ⟧o})) (oL x σ))
    oL (os x) (_↑ {Γ} {Δ} {A} σ) =
      tr≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {wkᴹ {⟦ Γ ⟧C} {⟦ A ⟧T}} {_↑ᴹ {A = ⟦ A ⟧T} ⟦ σ ⟧S})
     (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ⟦ x ⟧o}) (wk↑ᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S}))
     (tr≈sᴹ (sym≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {⟦ σ ⟧S} {wkᴹ {⟦ Δ ⟧C} {⟦ A ⟧T [ ⟦ σ ⟧S ]Tᴹ}}))
            (∘Cᴹ (oL x σ) (refl≈sᴹ {σ = wkᴹ {⟦ Δ ⟧C} {⟦ A ⟧T [ ⟦ σ ⟧S ]Tᴹ}}))))
    oL oz (σ ↑o) = oz↑oᴹ {σ = ⟦ σ ⟧S}
    oL (oso {Γ} x) (_↑o {Δ = Δ} σ) =
      tr≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {wkoᴹ {⟦ Γ ⟧C}} {⟦ σ ⟧S ↑oᴹ})
     (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ⟦ x ⟧o})
                 (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = wkoᴹ {⟦ Γ ⟧C}}) (↑o-defᴹ {σ = ⟦ σ ⟧S}))
                        (wko∘,oᴹ {σ = ⟦ σ ⟧S ∘ᴹ wkoᴹ {⟦ Δ ⟧C}} {ozM {⟦ Δ ⟧C}})))
     (tr≈sᴹ (sym≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {⟦ σ ⟧S} {wkoᴹ {⟦ Δ ⟧C}}))
            (∘Cᴹ (oL x σ) (refl≈sᴹ {σ = wkoᴹ {⟦ Δ ⟧C}}))))
    oL (os (os x)) (reflV {Γ} {A} a) =
      tr≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o [ wkᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} ]oM} {wkᴹ {_} {IdVᴹ ⟦ A ⟧T ⟦ a ⟧t}} {reflVᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t})
     (tr≈sᴹ (∘∘ᴹ {σ = ⟦ x ⟧o} {wkᴹ {⟦ Γ ⟧C} {⟦ A ⟧T}} {wkᴹ {_} {IdVᴹ ⟦ A ⟧T ⟦ a ⟧t} ∘ᴹ reflVᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} ⟦ a ⟧t})
     (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ⟦ x ⟧o}) (wkwkrV ⟦ A ⟧T ⟦ a ⟧t))
            (∘idᴹ {σ = ⟦ x ⟧o})))

    -- Type conversions.
    ⟦ refl≈ ⟧≈                       = refl≈ᴹ
    ⟦ sym≈ e ⟧≈                      = sym≈ᴹ ⟦ e ⟧≈
    ⟦ tr≈ e e' ⟧≈                    = tr≈ᴹ ⟦ e ⟧≈ ⟦ e' ⟧≈
    ⟦ []≈ {A = A} {B} {σ} e ⟧≈       = []≈ᴹ {A = ⟦ A ⟧T} {⟦ B ⟧T} {⟦ σ ⟧S} ⟦ e ⟧≈
    ⟦ [≈s] {A = A} e ⟧≈              = [≈s]ᴹ {A = ⟦ A ⟧T} ⟦ e ⟧≈s
    ⟦ [id] {Γ} {A} ⟧≈                = [id]ᴹ {⟦ Γ ⟧C} {⟦ A ⟧T}
    ⟦ [∘] {A = A} {σ} {τ} ⟧≈         = [∘]ᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S} {⟦ τ ⟧S}
    ⟦ hom[] {a = a} {b} {σ} ⟧≈       = hom[]ᴹ {a = ⟦ a ⟧o} {⟦ b ⟧o} {⟦ σ ⟧S} (oL a σ) (oL b σ)
    ⟦ Id[] {A = A} {s} {t} {σ} ⟧≈    = Id[]ᴹ′ {A = ⟦ A ⟧T} {⟦ s ⟧t} {⟦ t ⟧t} {⟦ σ ⟧S}
    ⟦ IdV[] {A = A} {a} {σ} ⟧≈       = IdV[]ᴹ′ {A = ⟦ A ⟧T} {⟦ a ⟧t} {⟦ σ ⟧S}
    ⟦ Π[] {A = A} {B} {σ} ⟧≈         = Π[]ᴹ {A = ⟦ A ⟧T} {⟦ B ⟧T} {⟦ σ ⟧S}
    ⟦ Πo[] {B = B} {σ} ⟧≈            = Πo[]ᴹ {B = ⟦ B ⟧T} {⟦ σ ⟧S}
    ⟦ IdV↑ {A = A} {a} {σ} ⟧≈        = IdV↑ᴹ′ {A = ⟦ A ⟧T} {⟦ a ⟧t} {⟦ σ ⟧S}
    ⟦ IdC {s = s} {t} {s'} {t'} e es et ⟧≈ = IdCᴹ′ {s = ⟦ s ⟧t} {⟦ t ⟧t} {⟦ s' ⟧t} {⟦ t' ⟧t} ⟦ e ⟧≈ ⟦ es ⟧≈t ⟦ et ⟧≈t
    ⟦ ΠC {B = B} {B'} dc e ⟧≈        = ΠCᴹ {B = ⟦ B ⟧T} {⟦ B' ⟧T} ⟦ dc ⟧≈ ⟦ e ⟧≈
    ⟦ ΠoC {B = B} {B'} e ⟧≈          = ΠoCᴹ {B = ⟦ B ⟧T} {⟦ B' ⟧T} ⟦ e ⟧≈

    -- Substitution conversions.
    ⟦ refl≈s ⟧≈s                     = refl≈sᴹ
    ⟦ sym≈s e ⟧≈s                    = sym≈sᴹ ⟦ e ⟧≈s
    ⟦ tr≈s e e' ⟧≈s                  = tr≈sᴹ ⟦ e ⟧≈s ⟦ e' ⟧≈s
    ⟦ ∘C e e' ⟧≈s                    = ∘Cᴹ ⟦ e ⟧≈s ⟦ e' ⟧≈s
    ⟦ id∘ {σ = σ} ⟧≈s                = id∘ᴹ {σ = ⟦ σ ⟧S}
    ⟦ ∘id {σ = σ} ⟧≈s                = ∘idᴹ {σ = ⟦ σ ⟧S}
    ⟦ ∘∘ {σ = σ} {τ} {ρ} ⟧≈s         = ∘∘ᴹ {σ = ⟦ σ ⟧S} {⟦ τ ⟧S} {⟦ ρ ⟧S}
    ⟦ wk∘, {A = A} {σ} {t} ⟧≈s       = wk∘,ᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S} {⟦ t ⟧t}
    ⟦ wko∘,o {σ = σ} {a} ⟧≈s         = wko∘,oᴹ {σ = ⟦ σ ⟧S} {⟦ a ⟧o}
    ⟦ ,∘ {A = A} {σ} {t} {τ} ⟧≈s     = ,∘ᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S} {⟦ t ⟧t} {⟦ τ ⟧S}
    ⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈s        = ,o∘ᴹ {σ = ⟦ σ ⟧S} {⟦ a ⟧o} {⟦ τ ⟧S} (oL a τ)
    ⟦ η {Γ} {A} ⟧≈s                  = ηᴹ {⟦ Γ ⟧C} {⟦ A ⟧T}
    ⟦ ηo {Γ} ⟧≈s                     = ηoᴹ {⟦ Γ ⟧C}
    ⟦ εη {σ = σ} ⟧≈s                 = εηᴹ {σ = ⟦ σ ⟧S}
    ⟦ ,C {A = A} e et ⟧≈s            = ,Cᴹ {A = ⟦ A ⟧T} ⟦ e ⟧≈s ⟦ et ⟧≈t
    ⟦ ,oC {a = a} e ⟧≈s              = ,oCᴹ {a = ⟦ a ⟧o} ⟦ e ⟧≈s
    ⟦ ↑-def {A = A} {σ} ⟧≈s          = ↑-defᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S}
    ⟦ ↑o-def {σ = σ} ⟧≈s             = ↑o-defᴹ {σ = ⟦ σ ⟧S}
    ⟦ reflV≈ {Γ} {A} {a} E ⟧≈s       = reflV≈ᴹ′ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ a ⟧t} ⟦ E ⟧≈

    -- Term conversions.
    ⟦ refl≈t ⟧≈t                     = refl≈tᴹ
    ⟦ sym≈t e ⟧≈t                    = sym≈tᴹ ⟦ e ⟧≈t
    ⟦ tr≈t e e' ⟧≈t                  = tr≈tᴹ ⟦ e ⟧≈t ⟦ e' ⟧≈t
    ⟦ coe-irr e e' {t} ⟧≈t           = coe-irrᴹ ⟦ e ⟧≈ ⟦ e' ⟧≈ {⟦ t ⟧t}
    ⟦ coe-refl {Γ} {A} {t} ⟧≈t       = coe-reflᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ t ⟧t}
    ⟦ coe-coe {e = e} {e'} {t} ⟧≈t   = coe-coeᴹ {e = ⟦ e ⟧≈} {⟦ e' ⟧≈} {⟦ t ⟧t}
    ⟦ coeC {e = e} h ⟧≈t             = coeCᴹ {e = ⟦ e ⟧≈} ⟦ h ⟧≈t
    ⟦ []tC {A = A} {σ = σ} h ⟧≈t     = []tCᴹ {A = ⟦ A ⟧T} {σ = ⟦ σ ⟧S} ⟦ h ⟧≈t
    ⟦ [≈s]t {A = A} {t} h ⟧≈t        = [≈s]tᴹ {A = ⟦ A ⟧T} {⟦ t ⟧t} ⟦ h ⟧≈s
    ⟦ [id]t {Γ} {A} {t} ⟧≈t          = [id]tᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ t ⟧t}
    ⟦ [∘]t {A = A} {t} {σ} {τ} ⟧≈t   = [∘]tᴹ {A = ⟦ A ⟧T} {⟦ t ⟧t} {⟦ σ ⟧S} {⟦ τ ⟧S}
    ⟦ vz[,] {A = A} {σ} {t} ⟧≈t      = vz[,]ᴹ {A = ⟦ A ⟧T} {⟦ σ ⟧S} {⟦ t ⟧t}
    ⟦ coe[] {e = e} {t} {σ} ⟧≈t      = coe[]ᴹ {e = ⟦ e ⟧≈} {⟦ t ⟧t} {⟦ σ ⟧S}
    ⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t =
      ·[]ᴹ {a = ⟦ a ⟧o} {⟦ b ⟧o} {⟦ c ⟧o} {⟦ s ⟧t} {⟦ t ⟧t} {⟦ σ ⟧S} (oL a σ) (oL b σ) (oL c σ)
    ⟦ ·C {a = a} {b} {c} h h' ⟧≈t    = ·Cᴹ {a = ⟦ a ⟧o} {⟦ b ⟧o} {⟦ c ⟧o} ⟦ h ⟧≈t ⟦ h' ⟧≈t
    ⟦ rfl[] {A = A} {a} {σ} ⟧≈t      = rfl[]ᴹ {A = ⟦ A ⟧T} {⟦ a ⟧t} {⟦ σ ⟧S}
    ⟦ Jcβ {Γ} {A} {a} {C} {D} {eD} {d} ⟧≈t = Jcβᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ a ⟧t} ⟦ C ⟧T {⟦ D ⟧T} ⟦ eD ⟧≈ ⟦ d ⟧t
    ⟦ rflC {u = u} {u'} e p ⟧≈t      = rflCᴹ {u = ⟦ u ⟧t} {⟦ u' ⟧t} ⟦ e ⟧≈ ⟦ p ⟧≈t
    ⟦ JN {A = A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed ⟧≈t =
      JNᴹ {A = ⟦ A ⟧T} {⟦ a ⟧t} {⟦ C ⟧T} {⟦ D ⟧T} {⟦ e₀ ⟧≈} {⟦ d ⟧t} {⟦ A' ⟧T} {⟦ a' ⟧t} {⟦ C' ⟧T} {⟦ D' ⟧T}
          {⟦ e₀' ⟧≈} {⟦ d' ⟧t} {⟦ σ ⟧S} ⟦ eA ⟧≈ ⟦ ea ⟧≈t ⟦ X ⟧≈ ⟦ Y ⟧≈ ⟦ eC ⟧≈ ⟦ eD ⟧≈ ⟦ ed ⟧≈t
    ⟦ unlam-lam {Γ} {A} {B} {t} ⟧≈t  = unlam-lamᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} {⟦ t ⟧t}
    ⟦ lam-unlam {Γ} {A} {B} {t} ⟧≈t  = lam-unlamᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} {⟦ t ⟧t}
    ⟦ unlamo-lamo {Γ} {B} {t} ⟧≈t    = unlamo-lamoᴹ {⟦ Γ ⟧C} {⟦ B ⟧T} {⟦ t ⟧t}
    ⟦ lamo-unlamo {Γ} {B} {t} ⟧≈t    = lamo-unlamoᴹ {⟦ Γ ⟧C} {⟦ B ⟧T} {⟦ t ⟧t}
    ⟦ lam[] {A = A} {B} {t} {σ} ⟧≈t  = lam[]ᴹ {A = ⟦ A ⟧T} {⟦ B ⟧T} {⟦ t ⟧t} {⟦ σ ⟧S}
    ⟦ lamo[] {B = B} {t} {σ} ⟧≈t     = lamo[]ᴹ {B = ⟦ B ⟧T} {⟦ t ⟧t} {⟦ σ ⟧S}
    ⟦ unlam[] {A = A} {B} {t} {σ} ⟧≈t = unlam[]ᴹ {A = ⟦ A ⟧T} {⟦ B ⟧T} {⟦ t ⟧t} {⟦ σ ⟧S}
    ⟦ unlamo[] {B = B} {t} {σ} ⟧≈t   = unlamo[]ᴹ {B = ⟦ B ⟧T} {⟦ t ⟧t} {⟦ σ ⟧S}
    ⟦ unlam-ΠC {B = B} {B'} dc e e' {s} ⟧≈t =
      unlam-ΠCᴹ {B = ⟦ B ⟧T} {⟦ B' ⟧T} ⟦ dc ⟧≈ ⟦ e ⟧≈ ⟦ e' ⟧≈ {⟦ s ⟧t}
    ⟦ unlamo-ΠoC {B = B} {B'} e {s} ⟧≈t = unlamo-ΠoCᴹ {B = ⟦ B ⟧T} {⟦ B' ⟧T} ⟦ e ⟧≈ {⟦ s ⟧t}
    ⟦ lamC {Γ} {A} {B} h ⟧≈t         = lamCᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} ⟦ h ⟧≈t
    ⟦ unlamC {Γ} {A} {B} h ⟧≈t       = unlamCᴹ {⟦ Γ ⟧C} {⟦ A ⟧T} {⟦ B ⟧T} ⟦ h ⟧≈t
    ⟦ lamoC {Γ} {B} h ⟧≈t            = lamoCᴹ {⟦ Γ ⟧C} {⟦ B ⟧T} ⟦ h ⟧≈t
    ⟦ unlamoC {Γ} {B} h ⟧≈t          = unlamoCᴹ {⟦ Γ ⟧C} {⟦ B ⟧T} ⟦ h ⟧≈t
