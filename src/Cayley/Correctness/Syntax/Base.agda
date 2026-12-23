{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The outer language 𝓛, in which the coherence cells are written: a small
-- dependent type theory with identity types and path induction, and its
-- interpretation in any graph with a composition.
--
-- Contexts, types, objects, substitutions and terms are mutually
-- inductive outer families, with explicit substitution, and three
-- conversion relations (types, substitutions, terms) as data.  The
-- interpretation in a graph with a composition is judgmental: every
-- conversion rule is interpreted by reflᶠ, except
--
--   * hom[], which needs that substitution of objects (a function,
--     not a constructor) commutes with the interpretation (oL; reflᶠ
--     on concrete syntax);
--   * coe-irr, irrelevance of coercions, which uses K for outer
--     equality (available under --two-level);
--   * the congruences and coe-coe, by the evident outer lemmas.
--
-- The signature of 𝓛: composition is a term former _·_, interpreted by the
-- given m; the cells c₃, c₄, … are variables of Π-types, in the signature
-- contexts Σ_k (Translation.Tower).  J is in context form: an eliminator out
-- of the based path space Γ ▷ A ▷ IdV A a, primitively (Jc) with its base
-- case at a type converted to the motive at reflV a; J is the instance at
-- the motive's own type.  Objects are a sort of their own, with substitution
-- computed (_[_]o), so object positions in hom types compute away on
-- concrete syntax.
--
-- As a check, associativity, written in 𝓛, interprets as Assoc of
-- LowLevels.Level1 by refl (Assocᴸ-β in CheckI).
------------------------------------------------------------------------

module Cayley.Correctness.Syntax.Base where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
import Cayley.LowLevels.Level1 as L1

------------------------------------------------------------------------
-- Outer equality.

open import Cayley.Axioms.OuterEquality public

coeᶠ : {A B : Set} → A ≡ᶠ B → A → B
coeᶠ reflᶠ a = a

symᶠ : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → y ≡ᶠ x
symᶠ reflᶠ = reflᶠ

trᶠ : {ℓ : Level} {A : Set ℓ} {x y z : A} → x ≡ᶠ y → y ≡ᶠ z → x ≡ᶠ z
trᶠ reflᶠ q = q

apᶠ : {ℓ ℓ' : Level} {A : Set ℓ} {B : Set ℓ'} (f : A → B) {x y : A} → x ≡ᶠ y → f x ≡ᶠ f y
apᶠ f reflᶠ = reflᶠ

-- Irrelevance of coercions (K for outer equality).
coe-irrᶠ : {A B : Set} (p q : A ≡ᶠ B) (x : A) → coeᶠ p x ≡ᶠ coeᶠ q x
coe-irrᶠ reflᶠ reflᶠ x = reflᶠ

coe-trᶠ : {A B C : Set} (p : A ≡ᶠ B) (q : B ≡ᶠ C) (x : A) → coeᶠ q (coeᶠ p x) ≡ᶠ coeᶠ (trᶠ p q) x
coe-trᶠ reflᶠ q x = reflᶠ

------------------------------------------------------------------------
-- The syntax.

module Syntax where

  infixl 5 _▷_ _▷o
  infixl 8 _[_]T _[_]t _[_]o
  infixl 7 _∘_
  infixr 9 _·_
  infix 4 _≈_ _≈s_ _≈t_

  data Con : SSet
  data Ty  : Con → SSet
  data Obj : Con → SSet
  data Sub : Con → Con → SSet
  data Tm  : (Γ : Con) → Ty Γ → SSet
  _[_]o    : {Γ Δ : Con} → Obj Γ → Sub Δ Γ → Obj Δ
  data _≈_  : {Γ : Con} → Ty Γ → Ty Γ → SSet
  data _≈s_ : {Δ Γ : Con} → Sub Δ Γ → Sub Δ Γ → SSet
  data _≈t_ : {Γ : Con} {A : Ty Γ} → Tm Γ A → Tm Γ A → SSet

  data Con where
    ε    : Con
    _▷_  : (Γ : Con) → Ty Γ → Con
    _▷o  : Con → Con

  data Ty where
    hom   : {Γ : Con} → Obj Γ → Obj Γ → Ty Γ
    Id    : {Γ : Con} (A : Ty Γ) → Tm Γ A → Tm Γ A → Ty Γ
    IdV   : {Γ : Con} (A : Ty Γ) → Tm Γ A → Ty (Γ ▷ A)
    Π     : {Γ : Con} (A : Ty Γ) → Ty (Γ ▷ A) → Ty Γ
    Πo    : {Γ : Con} → Ty (Γ ▷o) → Ty Γ
    _[_]T : {Γ Δ : Con} → Ty Γ → Sub Δ Γ → Ty Δ

  data Obj where
    oz  : {Γ : Con} → Obj (Γ ▷o)
    os  : {Γ : Con} {A : Ty Γ} → Obj Γ → Obj (Γ ▷ A)
    oso : {Γ : Con} → Obj Γ → Obj (Γ ▷o)

  data Sub where
    id    : {Γ : Con} → Sub Γ Γ
    ε     : {Δ : Con} → Sub Δ ε
    _∘_   : {Γ Δ Θ : Con} → Sub Δ Γ → Sub Θ Δ → Sub Θ Γ
    wk    : {Γ : Con} {A : Ty Γ} → Sub (Γ ▷ A) Γ
    wko   : {Γ : Con} → Sub (Γ ▷o) Γ
    _,_   : {Γ Δ : Con} {A : Ty Γ} (σ : Sub Δ Γ) → Tm Δ (A [ σ ]T) → Sub Δ (Γ ▷ A)
    _,o_  : {Γ Δ : Con} → Sub Δ Γ → Obj Δ → Sub Δ (Γ ▷o)
    _↑    : {Γ Δ : Con} {A : Ty Γ} (σ : Sub Δ Γ) → Sub (Δ ▷ A [ σ ]T) (Γ ▷ A)
    _↑o   : {Γ Δ : Con} → Sub Δ Γ → Sub (Δ ▷o) (Γ ▷o)
    reflV : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) → Sub Γ (Γ ▷ A ▷ IdV A a)

  x      [ id ]o      = x
  x      [ σ ∘ τ ]o   = (x [ σ ]o) [ τ ]o
  x      [ wk ]o      = os x
  x      [ wko ]o     = oso x
  os x   [ σ , t ]o   = x [ σ ]o
  oz     [ σ ,o a ]o  = a
  oso x  [ σ ,o a ]o  = x [ σ ]o
  os x   [ σ ↑ ]o     = os (x [ σ ]o)
  oz     [ σ ↑o ]o    = oz
  oso x  [ σ ↑o ]o    = oso (x [ σ ]o)
  os (os x) [ reflV a ]o = x

  data Tm where
    vz     : {Γ : Con} {A : Ty Γ} → Tm (Γ ▷ A) (A [ wk ]T)
    _[_]t  : {Γ Δ : Con} {A : Ty Γ} → Tm Γ A → (σ : Sub Δ Γ) → Tm Δ (A [ σ ]T)
    lam    : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} → Tm (Γ ▷ A) B → Tm Γ (Π A B)
    unlam  : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} → Tm Γ (Π A B) → Tm (Γ ▷ A) B
    lamo   : {Γ : Con} {B : Ty (Γ ▷o)} → Tm (Γ ▷o) B → Tm Γ (Πo B)
    unlamo : {Γ : Con} {B : Ty (Γ ▷o)} → Tm Γ (Πo B) → Tm (Γ ▷o) B
    rfl    : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) → Tm Γ (Id A a a)
    -- J with its base case at a type D converted to the motive at reflV a
    -- (J below is the instance D = C [ reflV a ]T).  With D a variable, the
    -- base-case premise of JN has small indices, as the termination check
    -- of the Cayley translation needs.
    Jc     : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ}
           → D ≈ C [ reflV a ]T → Tm Γ D → Tm (Γ ▷ A ▷ IdV A a) C
    coe    : {Γ : Con} {A B : Ty Γ} → A ≈ B → Tm Γ A → Tm Γ B
    _·_    : {Γ : Con} {a b c : Obj Γ} → Tm Γ (hom b c) → Tm Γ (hom a b) → Tm Γ (hom a c)

  -- Type conversions.
  data _≈_ where
    refl≈ : {Γ : Con} {A : Ty Γ} → A ≈ A
    sym≈  : {Γ : Con} {A B : Ty Γ} → A ≈ B → B ≈ A
    tr≈   : {Γ : Con} {A B C : Ty Γ} → A ≈ B → B ≈ C → A ≈ C
    []≈   : {Γ Δ : Con} {A B : Ty Γ} {σ : Sub Δ Γ} → A ≈ B → A [ σ ]T ≈ B [ σ ]T
    [≈s]  : {Γ Δ : Con} {A : Ty Γ} {σ τ : Sub Δ Γ} → σ ≈s τ → A [ σ ]T ≈ A [ τ ]T
    [id]  : {Γ : Con} {A : Ty Γ} → A [ id ]T ≈ A
    [∘]   : {Γ Δ Θ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {τ : Sub Θ Δ} → A [ σ ]T [ τ ]T ≈ A [ σ ∘ τ ]T
    hom[] : {Γ Δ : Con} {a b : Obj Γ} {σ : Sub Δ Γ} → hom a b [ σ ]T ≈ hom (a [ σ ]o) (b [ σ ]o)
    Id[]  : {Γ Δ : Con} {A : Ty Γ} {s t : Tm Γ A} {σ : Sub Δ Γ}
          → Id A s t [ σ ]T ≈ Id (A [ σ ]T) (s [ σ ]t) (t [ σ ]t)
    IdV[] : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {σ : Sub Δ (Γ ▷ A)}
          → IdV A a [ σ ]T ≈ Id (A [ wk ∘ σ ]T) (a [ wk ∘ σ ]t) (coe [∘] (vz [ σ ]t))
    Π[]   : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {σ : Sub Δ Γ}
          → Π A B [ σ ]T ≈ Π (A [ σ ]T) (B [ σ ↑ ]T)
    Πo[]  : {Γ Δ : Con} {B : Ty (Γ ▷o)} {σ : Sub Δ Γ} → Πo B [ σ ]T ≈ Πo (B [ σ ↑o ]T)
    IdV↑  : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {σ : Sub Δ Γ}
          → IdV A a [ σ ↑ ]T ≈ IdV (A [ σ ]T) (a [ σ ]t)
    IdC   : {Γ : Con} {A B : Ty Γ} {s t : Tm Γ A} {s' t' : Tm Γ B} (e : A ≈ B)
          → coe e s ≈t s' → coe e t ≈t t' → Id A s t ≈ Id B s' t'
    -- Π with explicit components: the domain d, and the codomain over
    -- the context conversion wk , coe vz.
    ΠC    : {Γ : Con} {A A' : Ty Γ} {B : Ty (Γ ▷ A)} {B' : Ty (Γ ▷ A')} (d : A ≈ A')
          → B ≈ B' [ wk , coe ([]≈ d) vz ]T → Π A B ≈ Π A' B'
    ΠoC   : {Γ : Con} {B B' : Ty (Γ ▷o)} → B ≈ B' → Πo B ≈ Πo B'

  -- Substitution conversions.
  data _≈s_ where
    refl≈s : {Δ Γ : Con} {σ : Sub Δ Γ} → σ ≈s σ
    sym≈s  : {Δ Γ : Con} {σ τ : Sub Δ Γ} → σ ≈s τ → τ ≈s σ
    tr≈s   : {Δ Γ : Con} {σ τ ρ : Sub Δ Γ} → σ ≈s τ → τ ≈s ρ → σ ≈s ρ
    ∘C     : {Γ Δ Θ : Con} {σ σ' : Sub Δ Γ} {τ τ' : Sub Θ Δ} → σ ≈s σ' → τ ≈s τ' → σ ∘ τ ≈s σ' ∘ τ'
    id∘    : {Δ Γ : Con} {σ : Sub Δ Γ} → id ∘ σ ≈s σ
    ∘id    : {Δ Γ : Con} {σ : Sub Δ Γ} → σ ∘ id ≈s σ
    ∘∘     : {Γ Δ Θ Ξ : Con} {σ : Sub Δ Γ} {τ : Sub Θ Δ} {ρ : Sub Ξ Θ} → (σ ∘ τ) ∘ ρ ≈s σ ∘ (τ ∘ ρ)
    wk∘,   : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} → wk ∘ (σ , t) ≈s σ
    wko∘,o : {Γ Δ : Con} {σ : Sub Δ Γ} {a : Obj Δ} → wko ∘ (σ ,o a) ≈s σ
    ,∘     : {Γ Δ Θ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} {τ : Sub Θ Δ}
           → (σ , t) ∘ τ ≈s (σ ∘ τ , coe [∘] (t [ τ ]t))
    ,o∘    : {Γ Δ Θ : Con} {σ : Sub Δ Γ} {a : Obj Δ} {τ : Sub Θ Δ} → (σ ,o a) ∘ τ ≈s (σ ∘ τ) ,o (a [ τ ]o)
    η      : {Γ : Con} {A : Ty Γ} → id {Γ ▷ A} ≈s (wk , vz)
    ηo     : {Γ : Con} → id {Γ ▷o} ≈s (wko ,o oz)
    εη     : {Δ : Con} {σ : Sub Δ ε} → σ ≈s ε
    ,C     : {Γ Δ : Con} {A : Ty Γ} {σ σ' : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} {t' : Tm Δ (A [ σ' ]T)}
           → (e : σ ≈s σ') → coe ([≈s] e) t ≈t t' → (σ , t) ≈s (σ' , t')
    ,oC    : {Γ Δ : Con} {σ σ' : Sub Δ Γ} {a : Obj Δ} → σ ≈s σ' → (σ ,o a) ≈s (σ' ,o a)
    ↑-def  : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} → _↑ {A = A} σ ≈s (σ ∘ wk , coe [∘] vz)
    ↑o-def : {Γ Δ : Con} {σ : Sub Δ Γ} → σ ↑o ≈s ((σ ∘ wko) ,o oz)
    -- reflV is the pair (a , refl), along any conversion of its type.
    reflV≈ : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (E : Id A a a ≈ IdV A a [ id , coe (sym≈ [id]) a ]T)
           → reflV a ≈s ((id , coe (sym≈ [id]) a) , coe E (rfl a))

  -- Term conversions.
  data _≈t_ where
    refl≈t  : {Γ : Con} {A : Ty Γ} {t : Tm Γ A} → t ≈t t
    sym≈t   : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} → s ≈t t → t ≈t s
    tr≈t    : {Γ : Con} {A : Ty Γ} {s t u : Tm Γ A} → s ≈t t → t ≈t u → s ≈t u
    coe-irr : {Γ : Con} {A B : Ty Γ} (e e' : A ≈ B) {t : Tm Γ A} → coe e t ≈t coe e' t
    coe-refl : {Γ : Con} {A : Ty Γ} {t : Tm Γ A} → coe refl≈ t ≈t t
    coe-coe : {Γ : Con} {A B C : Ty Γ} {e : A ≈ B} {e' : B ≈ C} {t : Tm Γ A}
            → coe e' (coe e t) ≈t coe (tr≈ e e') t
    coeC    : {Γ : Con} {A B : Ty Γ} {e : A ≈ B} {t t' : Tm Γ A} → t ≈t t' → coe e t ≈t coe e t'
    []tC    : {Γ Δ : Con} {A : Ty Γ} {t t' : Tm Γ A} {σ : Sub Δ Γ} → t ≈t t' → t [ σ ]t ≈t t' [ σ ]t
    [≈s]t   : {Γ Δ : Con} {A : Ty Γ} {t : Tm Γ A} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
            → t [ σ ]t ≈t coe ([≈s] (sym≈s e)) (t [ τ ]t)
    [id]t   : {Γ : Con} {A : Ty Γ} {t : Tm Γ A} → t [ id ]t ≈t coe (sym≈ [id]) t
    [∘]t    : {Γ Δ Θ : Con} {A : Ty Γ} {t : Tm Γ A} {σ : Sub Δ Γ} {τ : Sub Θ Δ}
            → t [ σ ]t [ τ ]t ≈t coe (sym≈ [∘]) (t [ σ ∘ τ ]t)
    vz[,]   : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)}
            → vz [ σ , t ]t ≈t coe (sym≈ (tr≈ [∘] ([≈s] wk∘,))) t
    coe[]   : {Γ Δ : Con} {A B : Ty Γ} {e : A ≈ B} {t : Tm Γ A} {σ : Sub Δ Γ}
            → (coe e t) [ σ ]t ≈t coe ([]≈ e) (t [ σ ]t)
    ·[]     : {Γ Δ : Con} {a b c : Obj Γ} {s : Tm Γ (hom b c)} {t : Tm Γ (hom a b)} {σ : Sub Δ Γ}
            → (s · t) [ σ ]t ≈t coe (sym≈ hom[]) (coe hom[] (s [ σ ]t) · coe hom[] (t [ σ ]t))
    ·C      : {Γ : Con} {a b c : Obj Γ} {s s' : Tm Γ (hom b c)} {t t' : Tm Γ (hom a b)}
            → s ≈t s' → t ≈t t' → s · t ≈t s' · t'
    rfl[]   : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {σ : Sub Δ Γ}
            → (rfl a) [ σ ]t ≈t coe (sym≈ Id[]) (rfl (a [ σ ]t))
    Jcβ     : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {D : Ty Γ}
              {eD : D ≈ C [ reflV a ]T} {d : Tm Γ D}
            → (Jc C eD d) [ reflV a ]t ≈t coe eD d
    rflC    : {Γ : Con} {A B : Ty Γ} {u : Tm Γ A} {u' : Tm Γ B} (e : A ≈ B) (p : coe e u ≈t u')
            → coe (IdC e p p) (rfl u) ≈t rfl u'
    -- J along a morphism of based path spaces over σ, up to conversion
    -- of the type, the base point, the motive and the base case.  The
    -- morphism is (σ , y , q) with y and q coerced; J[] (σ ↑ ↑) and
    -- congruence (σ = id) are instances.  The base cases are at their own
    -- types D, D', so that the premise ed has small indices (Jc).
    JN      : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)}
              {D : Ty Γ} {e₀ : D ≈ C [ reflV a ]T} {d : Tm Γ D}
              {A' : Ty Δ} {a' : Tm Δ A'} {C' : Ty (Δ ▷ A' ▷ IdV A' a')}
              {D' : Ty Δ} {e₀' : D' ≈ C' [ reflV a' ]T} {d' : Tm Δ D'}
              {σ : Sub Δ Γ} (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t)
              (X : A' [ wk ]T [ wk ]T ≈ A [ σ ∘ (wk ∘ wk) ]T)
              (Y : IdV A' a' [ wk ]T ≈ IdV A a [ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ]T)
              (eC : C' ≈ C [ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ]T)
              (eD : D' ≈ D [ σ ]T) (ed : coe eD d' ≈t d [ σ ]t)
            → coe eC (Jc C' e₀' d') ≈t Jc C e₀ d [ (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz ]t
    unlam-lam : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t : Tm (Γ ▷ A) B} → unlam (lam t) ≈t t
    lam-unlam : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t : Tm Γ (Π A B)} → lam (unlam t) ≈t t
    unlamo-lamo : {Γ : Con} {B : Ty (Γ ▷o)} {t : Tm (Γ ▷o) B} → unlamo (lamo t) ≈t t
    lamo-unlamo : {Γ : Con} {B : Ty (Γ ▷o)} {t : Tm Γ (Πo B)} → lamo (unlamo t) ≈t t
    lam[]   : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t : Tm (Γ ▷ A) B} {σ : Sub Δ Γ}
            → (lam t) [ σ ]t ≈t coe (sym≈ Π[]) (lam (t [ σ ↑ ]t))
    lamo[]  : {Γ Δ : Con} {B : Ty (Γ ▷o)} {t : Tm (Γ ▷o) B} {σ : Sub Δ Γ}
            → (lamo t) [ σ ]t ≈t coe (sym≈ Πo[]) (lamo (t [ σ ↑o ]t))
    unlam[] : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t : Tm Γ (Π A B)} {σ : Sub Δ Γ}
            → (unlam t) [ σ ↑ ]t ≈t unlam (coe Π[] (t [ σ ]t))
    unlamo[] : {Γ Δ : Con} {B : Ty (Γ ▷o)} {t : Tm Γ (Πo B)} {σ : Sub Δ Γ}
             → (unlamo t) [ σ ↑o ]t ≈t unlamo (coe Πo[] (t [ σ ]t))
    unlam-ΠC : {Γ : Con} {A A' : Ty Γ} {B : Ty (Γ ▷ A)} {B' : Ty (Γ ▷ A')} (d : A ≈ A')
               (e : B ≈ B' [ wk , coe ([]≈ d) vz ]T) (e' : B [ wk , coe ([]≈ (sym≈ d)) vz ]T ≈ B')
               {s : Tm Γ (Π A B)}
             → unlam (coe (ΠC d e) s) ≈t coe e' (unlam s [ wk , coe ([]≈ (sym≈ d)) vz ]t)
    unlamo-ΠoC : {Γ : Con} {B B' : Ty (Γ ▷o)} (e : B ≈ B') {s : Tm Γ (Πo B)}
               → unlamo (coe (ΠoC e) s) ≈t coe e (unlamo s)
    lamC    : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t t' : Tm (Γ ▷ A) B} → t ≈t t' → lam t ≈t lam t'
    unlamC  : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {t t' : Tm Γ (Π A B)} → t ≈t t' → unlam t ≈t unlam t'
    lamoC   : {Γ : Con} {B : Ty (Γ ▷o)} {t t' : Tm (Γ ▷o) B} → t ≈t t' → lamo t ≈t lamo t'
    unlamoC : {Γ : Con} {B : Ty (Γ ▷o)} {t t' : Tm Γ (Πo B)} → t ≈t t' → unlamo t ≈t unlamo t'

  -- J at the motive's own base type, and its β-law.
  J : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a))
    → Tm Γ (C [ reflV a ]T) → Tm (Γ ▷ A ▷ IdV A a) C
  J C d = Jc C refl≈ d

  Jβ : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {d : Tm Γ (C [ reflV a ]T)}
     → (J C d) [ reflV a ]t ≈t d
  Jβ = tr≈t Jcβ coe-refl

------------------------------------------------------------------------
-- The interpretation, in a graph with a composition.  Conversions are
-- interpreted as outer equalities of whole interpretations (functions
-- of the environment), so that congruences under binders need no
-- function extensionality.

hap : {X : Set} {F G : X → Set} → F ≡ᶠ G → (x : X) → F x ≡ᶠ G x
hap reflᶠ x = reflᶠ

-- The eliminator of inner identity types, at semantic data only, so
-- that J-terms whose data agree interpret alike (JN).
Jstd : {Z : Set} {z₀ : Z} (P : (z : Z) → z₀ ≡ z → Set) → P z₀ refl → {z : Z} (q : z₀ ≡ z) → P z q
Jstd P d refl = d

-- An opaque identity on outer paths.  The interpretations of the two
-- congruences that carry term conversions (IdC, of identity types, and
-- ,C, of substitution extensions) are wrapped in it, so that a coercion
-- along a conversion built from them is compared by its derivation's
-- syntax and never evaluated: interpreted term-conversion chains,
-- substituted without sharing, are too large to compare.
-- All other conversions interpret as before, so the coercions of letters
-- and of substitution compute, and closed types such as Assocᴸ interpret
-- on the nose.  Where a closed instance should compute in full, unfold it
-- (opaque unfolding lazyᶠ; in bodies only: Agda does not unfold in type
-- signatures).
opaque
  lazyᶠ : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ᶠ y → x ≡ᶠ y
  lazyᶠ p = p

module Interp {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Syntax

  ⟦_⟧C  : Con → Set
  ⟦_⟧T  : {Γ : Con} → Ty Γ → ⟦ Γ ⟧C → Set
  ⟦_⟧o  : {Γ : Con} → Obj Γ → ⟦ Γ ⟧C → Ob
  ⟦_⟧S  : {Δ Γ : Con} → Sub Δ Γ → ⟦ Δ ⟧C → ⟦ Γ ⟧C
  ⟦_⟧t  : {Γ : Con} {A : Ty Γ} → Tm Γ A → (γ : ⟦ Γ ⟧C) → ⟦ A ⟧T γ
  oL    : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ) → (λ γ → ⟦ x ⟧o (⟦ σ ⟧S γ)) ≡ᶠ ⟦ x [ σ ]o ⟧o
  ⟦_⟧≈  : {Γ : Con} {A B : Ty Γ} → A ≈ B → ⟦ A ⟧T ≡ᶠ ⟦ B ⟧T
  ⟦_⟧≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} → σ ≈s τ → ⟦ σ ⟧S ≡ᶠ ⟦ τ ⟧S
  ⟦_⟧≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} → s ≈t t → ⟦ s ⟧t ≡ᶠ ⟦ t ⟧t

  ⟦ ε ⟧C     = ⊤
  ⟦ Γ ▷ A ⟧C = Σ ⟦ Γ ⟧C ⟦ A ⟧T
  ⟦ Γ ▷o ⟧C  = Σ ⟦ Γ ⟧C (λ _ → Ob)

  ⟦ hom a b ⟧T γ   = H (⟦ a ⟧o γ) (⟦ b ⟧o γ)
  ⟦ Id A s t ⟧T γ  = ⟦ s ⟧t γ ≡ ⟦ t ⟧t γ
  ⟦ IdV A a ⟧T γ   = ⟦ a ⟧t (fst γ) ≡ snd γ
  ⟦ Π A B ⟧T γ     = (a : ⟦ A ⟧T γ) → ⟦ B ⟧T (γ , a)
  ⟦ Πo B ⟧T γ      = (o : Ob) → ⟦ B ⟧T (γ , o)
  ⟦ A [ σ ]T ⟧T γ  = ⟦ A ⟧T (⟦ σ ⟧S γ)

  ⟦ oz ⟧o γ    = snd γ
  ⟦ os x ⟧o γ  = ⟦ x ⟧o (fst γ)
  ⟦ oso x ⟧o γ = ⟦ x ⟧o (fst γ)

  ⟦ id ⟧S γ        = γ
  ⟦ ε ⟧S γ         = tt
  ⟦ σ ∘ τ ⟧S γ     = ⟦ σ ⟧S (⟦ τ ⟧S γ)
  ⟦ wk ⟧S γ        = fst γ
  ⟦ wko ⟧S γ       = fst γ
  ⟦ σ , t ⟧S γ     = ⟦ σ ⟧S γ , ⟦ t ⟧t γ
  ⟦ σ ,o a ⟧S γ    = ⟦ σ ⟧S γ , ⟦ a ⟧o γ
  ⟦ σ ↑ ⟧S γ       = ⟦ σ ⟧S (fst γ) , snd γ
  ⟦ σ ↑o ⟧S γ      = ⟦ σ ⟧S (fst γ) , snd γ
  ⟦ reflV a ⟧S γ   = (γ , ⟦ a ⟧t γ) , refl

  ⟦ vz ⟧t γ         = snd γ
  ⟦ t [ σ ]t ⟧t γ   = ⟦ t ⟧t (⟦ σ ⟧S γ)
  ⟦ lam t ⟧t γ      = λ a → ⟦ t ⟧t (γ , a)
  ⟦ unlam t ⟧t γ    = ⟦ t ⟧t (fst γ) (snd γ)
  ⟦ lamo t ⟧t γ     = λ o → ⟦ t ⟧t (γ , o)
  ⟦ unlamo t ⟧t γ   = ⟦ t ⟧t (fst γ) (snd γ)
  ⟦ rfl a ⟧t γ      = refl
  ⟦ Jc {a = a} C {D} eD d ⟧t ((γ , y) , q) =
    Jstd (λ z r → ⟦ C ⟧T ((γ , z) , r))
         (coeᶠ (hap {F = ⟦ D ⟧T} {G = λ γ' → ⟦ C ⟧T ((γ' , ⟦ a ⟧t γ') , refl)} ⟦ eD ⟧≈ γ) (⟦ d ⟧t γ)) q
  ⟦ coe e t ⟧t γ    = coeᶠ (hap ⟦ e ⟧≈ γ) (⟦ t ⟧t γ)
  ⟦ _·_ {a = a} {b} {c} s t ⟧t γ = m (⟦ a ⟧o γ) (⟦ b ⟧o γ) (⟦ c ⟧o γ) (⟦ s ⟧t γ) (⟦ t ⟧t γ)

  oL x id                 = reflᶠ
  oL x (σ ∘ τ)            = trᶠ (apᶠ (λ f γ → f (⟦ τ ⟧S γ)) (oL x σ)) (oL (x [ σ ]o) τ)
  oL x wk                 = reflᶠ
  oL x wko                = reflᶠ
  oL (os x) (σ , t)       = oL x σ
  oL oz (σ ,o a)          = reflᶠ
  oL (oso x) (σ ,o a)     = oL x σ
  oL (os x) (σ ↑)         = apᶠ (λ f γ → f (fst γ)) (oL x σ)
  oL oz (σ ↑o)            = reflᶠ
  oL (oso x) (σ ↑o)       = apᶠ (λ f γ → f (fst γ)) (oL x σ)
  oL (os (os x)) (reflV a) = reflᶠ

  -- Generic lemmas for the non-judgmental rules (by path induction,
  -- coe-irrg by K).
  private
    H₂ : {X : Set} {f f' g g' : X → Ob} → f ≡ᶠ f' → g ≡ᶠ g'
       → (λ γ → H (f γ) (g γ)) ≡ᶠ (λ γ → H (f' γ) (g' γ))
    H₂ reflᶠ reflᶠ = reflᶠ

    IdCg : {X : Set} {F G : X → Set} (p : F ≡ᶠ G) {s t : (x : X) → F x} {s' t' : (x : X) → G x}
         → (λ x → coeᶠ (hap p x) (s x)) ≡ᶠ s' → (λ x → coeᶠ (hap p x) (t x)) ≡ᶠ t'
         → (λ x → s x ≡ t x) ≡ᶠ (λ x → s' x ≡ t' x)
    IdCg reflᶠ reflᶠ reflᶠ = reflᶠ

    coe-irrg : {X : Set} {F G : X → Set} (p q : F ≡ᶠ G) (t : (x : X) → F x)
             → (λ x → coeᶠ (hap p x) (t x)) ≡ᶠ (λ x → coeᶠ (hap q x) (t x))
    coe-irrg reflᶠ reflᶠ t = reflᶠ

    coe-trg : {X : Set} {F G K : X → Set} (p : F ≡ᶠ G) (q : G ≡ᶠ K) (t : (x : X) → F x)
            → (λ x → coeᶠ (hap q x) (coeᶠ (hap p x) (t x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p q) x) (t x))
    coe-trg reflᶠ q t = reflᶠ

    coe[]g : {X Y : Set} {F G : X → Set} (p : F ≡ᶠ G) (f : Y → X) (t : (x : X) → F x)
           → (λ y → coeᶠ (hap p (f y)) (t (f y)))
             ≡ᶠ (λ y → coeᶠ (hap (apᶠ (λ K y' → K (f y')) p) y) (t (f y)))
    coe[]g reflᶠ f t = reflᶠ

    subg : {X Y : Set} (F : X → Set) {f g : Y → X} (p : f ≡ᶠ g) (t : (x : X) → F x)
         → (λ y → t (f y)) ≡ᶠ (λ y → coeᶠ (hap (apᶠ (λ h y' → F (h y')) (symᶠ p)) y) (t (g y)))
    subg F reflᶠ t = reflᶠ

    pairg : {X Y : Set} (F : X → Set) {f f' : Y → X} (p : f ≡ᶠ f') {t : (y : Y) → F (f y)} {t' : (y : Y) → F (f' y)}
          → (λ y → coeᶠ (hap (apᶠ (λ h y' → F (h y')) p) y) (t y)) ≡ᶠ t'
          → _≡ᶠ_ {A = Y → Σ X F} (λ y → f y , t y) (λ y → f' y , t' y)
    pairg F reflᶠ reflᶠ = reflᶠ

    ·g : {X : Set} {x x' y y' z z' : X → Ob} (px : x ≡ᶠ x') (py : y ≡ᶠ y') (pz : z ≡ᶠ z')
         (s : (γ : X) → H (y γ) (z γ)) (t : (γ : X) → H (x γ) (y γ))
       → (λ γ → m (x γ) (y γ) (z γ) (s γ) (t γ))
         ≡ᶠ (λ γ → coeᶠ (hap (symᶠ (H₂ px pz)) γ)
                    (m (x' γ) (y' γ) (z' γ) (coeᶠ (hap (H₂ py pz) γ) (s γ)) (coeᶠ (hap (H₂ px py) γ) (t γ))))
    ·g reflᶠ reflᶠ reflᶠ s t = reflᶠ

    ΠCg : {X : Set} {F F' : X → Set} {G : Σ X F → Set} {G' : Σ X F' → Set} (p : F ≡ᶠ F')
        → G ≡ᶠ (λ xa → G' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) p) xa) (snd xa)))
        → (λ x → (a : F x) → G (x , a)) ≡ᶠ (λ x → (a : F' x) → G' (x , a))
    ΠCg reflᶠ reflᶠ = reflᶠ

    unlamΠg : {X : Set} {F F' : X → Set} {G : Σ X F → Set} {G' : Σ X F' → Set} (p : F ≡ᶠ F')
              (q : G ≡ᶠ (λ xa → G' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) p) xa) (snd xa))))
              (r : (λ xa → G (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ p)) xa) (snd xa))) ≡ᶠ G')
              (s : (x : X) (a : F x) → G (x , a))
            → (λ xa → coeᶠ (hap (ΠCg p q) (fst xa)) (s (fst xa)) (snd xa))
              ≡ᶠ (λ xa → coeᶠ (hap r xa) (s (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ p)) xa) (snd xa))))
    unlamΠg reflᶠ reflᶠ reflᶠ s = reflᶠ

    unlamoΠg : {X : Set} {G G' : Σ X (λ _ → Ob) → Set} (q : G ≡ᶠ G') (s : (x : X) (o : Ob) → G (x , o))
             → (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : Ob) → K (x , o)) q) (fst xo)) (s (fst xo)) (snd xo))
               ≡ᶠ (λ xo → coeᶠ (hap q xo) (s (fst xo) (snd xo)))
    unlamoΠg reflᶠ s = reflᶠ

    rflg : {X : Set} {F G : X → Set} (P : F ≡ᶠ G) {u : (x : X) → F x} {u' : (x : X) → G x}
           (q : (λ x → coeᶠ (hap P x) (u x)) ≡ᶠ u')
         → (λ x → coeᶠ (hap (IdCg P q q) x) refl) ≡ᶠ (λ (x : X) → refl {x = u' x})
    rflg reflᶠ reflᶠ = reflᶠ

    -- rflg with the path of the coercion as an argument of its own
    -- (the interpretation of IdC is lazy), matched by K.
    rflg' : {X : Set} {F G : X → Set} (P : F ≡ᶠ G) {u : (x : X) → F x} {u' : (x : X) → G x}
            (q : (λ x → coeᶠ (hap P x) (u x)) ≡ᶠ u')
            (R : (λ x → u x ≡ u x) ≡ᶠ (λ x → u' x ≡ u' x))
          → (λ x → coeᶠ (hap R x) refl) ≡ᶠ (λ (x : X) → refl {x = u' x})
    rflg' reflᶠ reflᶠ reflᶠ = reflᶠ

    -- J along a morphism of based path spaces: by outer K, once the type,
    -- the base point, the motive, the base types and the base case are
    -- matched.
    JNg : {D G : Set} (s : D → G) {FA : G → Set} {a : (γ : G) → FA γ}
          {C : Σ (Σ G FA) (λ p → a (fst p) ≡ snd p) → Set} {FD : G → Set}
          (e₀ : FD ≡ᶠ (λ γ → C ((γ , a γ) , refl))) (d : (γ : G) → FD γ)
          {FA' : D → Set} {a' : (δ : D) → FA' δ}
          {C' : Σ (Σ D FA') (λ p → a' (fst p) ≡ snd p) → Set} {FD' : D → Set}
          (e₀' : FD' ≡ᶠ (λ δ → C' ((δ , a' δ) , refl))) {d' : (δ : D) → FD' δ}
          (eA : FA' ≡ᶠ (λ δ → FA (s δ)))
          (ea : (λ δ → coeᶠ (hap eA δ) (a' δ)) ≡ᶠ (λ δ → a (s δ)))
          (X : (λ (ρ : Σ (Σ D FA') (λ p → a' (fst p) ≡ snd p)) → FA' (fst (fst ρ)))
               ≡ᶠ (λ ρ → FA (s (fst (fst ρ)))))
          (Y : (λ (ρ : Σ (Σ D FA') (λ p → a' (fst p) ≡ snd p)) → a' (fst (fst ρ)) ≡ snd (fst ρ))
               ≡ᶠ (λ ρ → a (s (fst (fst ρ))) ≡ coeᶠ (hap X ρ) (snd (fst ρ))))
          (eC : C' ≡ᶠ (λ ρ → C ((s (fst (fst ρ)) , coeᶠ (hap X ρ) (snd (fst ρ))) , coeᶠ (hap Y ρ) (snd ρ))))
          (eD : FD' ≡ᶠ (λ δ → FD (s δ)))
          (ed : (λ δ → coeᶠ (hap eD δ) (d' δ)) ≡ᶠ (λ δ → d (s δ)))
        → (λ ρ → coeᶠ (hap eC ρ) (Jstd (λ z r → C' ((fst (fst ρ) , z) , r))
                                       (coeᶠ (hap e₀' (fst (fst ρ))) (d' (fst (fst ρ)))) (snd ρ)))
          ≡ᶠ (λ ρ → Jstd (λ z r → C ((s (fst (fst ρ)) , z) , r))
                         (coeᶠ (hap e₀ (s (fst (fst ρ)))) (d (s (fst (fst ρ)))))
                         (coeᶠ (hap Y ρ) (snd ρ)))
    JNg s reflᶠ d reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

    Kg : {X : Set} {F : X → Set} (p : F ≡ᶠ F) (t : (x : X) → F x)
       → (λ x → t x) ≡ᶠ (λ x → coeᶠ (hap p x) (t x))
    Kg reflᶠ t = reflᶠ

    ap₂ᶠ : {ℓ ℓ' ℓ'' : Level} {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (f : A → B → C)
           {x x' : A} {y y' : B} → x ≡ᶠ x' → y ≡ᶠ y' → f x y ≡ᶠ f x' y'
    ap₂ᶠ f reflᶠ reflᶠ = reflᶠ

  ⟦ refl≈ ⟧≈         = reflᶠ
  ⟦ sym≈ e ⟧≈        = symᶠ ⟦ e ⟧≈
  ⟦ tr≈ e e' ⟧≈      = trᶠ ⟦ e ⟧≈ ⟦ e' ⟧≈
  ⟦ []≈ {σ = σ} e ⟧≈ = apᶠ (λ F γ → F (⟦ σ ⟧S γ)) ⟦ e ⟧≈
  ⟦ [≈s] {A = A} e ⟧≈ = apᶠ (λ f γ → ⟦ A ⟧T (f γ)) ⟦ e ⟧≈s
  ⟦ [id] ⟧≈          = reflᶠ
  ⟦ [∘] ⟧≈           = reflᶠ
  ⟦ hom[] {a = a} {b} {σ} ⟧≈ = H₂ (oL a σ) (oL b σ)
  ⟦ Id[] ⟧≈          = reflᶠ
  ⟦ IdV[] ⟧≈         = reflᶠ
  ⟦ Π[] ⟧≈           = reflᶠ
  ⟦ Πo[] ⟧≈          = reflᶠ
  ⟦ IdV↑ ⟧≈          = reflᶠ
  ⟦ IdC e es et ⟧≈   = lazyᶠ (IdCg ⟦ e ⟧≈ ⟦ es ⟧≈t ⟦ et ⟧≈t)
  ⟦ ΠC d e ⟧≈        = ΠCg ⟦ d ⟧≈ ⟦ e ⟧≈
  ⟦ ΠoC e ⟧≈         = apᶠ (λ K x → (o : Ob) → K (x , o)) ⟦ e ⟧≈

  ⟦ refl≈s ⟧≈s       = reflᶠ
  ⟦ sym≈s e ⟧≈s      = symᶠ ⟦ e ⟧≈s
  ⟦ tr≈s e e' ⟧≈s    = trᶠ ⟦ e ⟧≈s ⟦ e' ⟧≈s
  ⟦ ∘C e e' ⟧≈s      = ap₂ᶠ (λ f g γ → f (g γ)) ⟦ e ⟧≈s ⟦ e' ⟧≈s
  ⟦ id∘ ⟧≈s          = reflᶠ
  ⟦ ∘id ⟧≈s          = reflᶠ
  ⟦ ∘∘ ⟧≈s           = reflᶠ
  ⟦ wk∘, ⟧≈s         = reflᶠ
  ⟦ wko∘,o ⟧≈s       = reflᶠ
  ⟦ ,∘ ⟧≈s           = reflᶠ
  ⟦ ,o∘ {σ = σ} {a} {τ} ⟧≈s = apᶠ (λ f γ → ⟦ σ ⟧S (⟦ τ ⟧S γ) , f γ) (oL a τ)
  ⟦ η ⟧≈s            = reflᶠ
  ⟦ ηo ⟧≈s           = reflᶠ
  ⟦ εη ⟧≈s           = reflᶠ
  ⟦ ,C {A = A} e et ⟧≈s = lazyᶠ (pairg ⟦ A ⟧T ⟦ e ⟧≈s ⟦ et ⟧≈t)
  ⟦ ,oC {a = a} e ⟧≈s = apᶠ (λ f γ → f γ , ⟦ a ⟧o γ) ⟦ e ⟧≈s
  ⟦ ↑-def ⟧≈s        = reflᶠ
  ⟦ ↑o-def ⟧≈s       = reflᶠ
  ⟦ reflV≈ {a = a} E ⟧≈s = apᶠ (λ g γ → (γ , ⟦ a ⟧t γ) , g γ) (Kg ⟦ E ⟧≈ (λ _ → refl))

  ⟦ refl≈t ⟧≈t       = reflᶠ
  ⟦ sym≈t e ⟧≈t      = symᶠ ⟦ e ⟧≈t
  ⟦ tr≈t e e' ⟧≈t    = trᶠ ⟦ e ⟧≈t ⟦ e' ⟧≈t
  ⟦ coe-irr e e' {t} ⟧≈t = coe-irrg ⟦ e ⟧≈ ⟦ e' ⟧≈ ⟦ t ⟧t
  ⟦ coe-refl ⟧≈t     = reflᶠ
  ⟦ coe-coe {e = e} {e'} {t} ⟧≈t = coe-trg ⟦ e ⟧≈ ⟦ e' ⟧≈ ⟦ t ⟧t
  ⟦ coeC {e = e} e' ⟧≈t = apᶠ (λ f γ → coeᶠ (hap ⟦ e ⟧≈ γ) (f γ)) ⟦ e' ⟧≈t
  ⟦ []tC {σ = σ} e ⟧≈t = apᶠ (λ f γ → f (⟦ σ ⟧S γ)) ⟦ e ⟧≈t
  ⟦ [≈s]t {A = A} {t} e ⟧≈t = subg ⟦ A ⟧T ⟦ e ⟧≈s ⟦ t ⟧t
  ⟦ [id]t ⟧≈t        = reflᶠ
  ⟦ [∘]t ⟧≈t         = reflᶠ
  ⟦ vz[,] ⟧≈t        = reflᶠ
  ⟦ coe[] {e = e} {t} {σ} ⟧≈t = coe[]g ⟦ e ⟧≈ ⟦ σ ⟧S ⟦ t ⟧t
  ⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t =
    ·g (oL a σ) (oL b σ) (oL c σ) (λ γ → ⟦ s ⟧t (⟦ σ ⟧S γ)) (λ γ → ⟦ t ⟧t (⟦ σ ⟧S γ))
  ⟦ ·C {a = a} {b} {c} e e' ⟧≈t =
    ap₂ᶠ (λ f g γ → m (⟦ a ⟧o γ) (⟦ b ⟧o γ) (⟦ c ⟧o γ) (f γ) (g γ)) ⟦ e ⟧≈t ⟦ e' ⟧≈t
  ⟦ rfl[] ⟧≈t        = reflᶠ
  ⟦ Jcβ ⟧≈t          = reflᶠ
  ⟦ JN {A = A} {a = a} {C = C} {e₀ = e₀} {d = d} {A' = A'} {a' = a'} {C' = C'} {e₀' = e₀'} {d' = d'} {σ = σ}
       eA ea X Y eC eD ed ⟧≈t =
    JNg ⟦ σ ⟧S {⟦ A ⟧T} {⟦ a ⟧t} {⟦ C ⟧T} ⟦ e₀ ⟧≈ ⟦ d ⟧t {⟦ A' ⟧T} {⟦ a' ⟧t} {⟦ C' ⟧T} ⟦ e₀' ⟧≈ {⟦ d' ⟧t}
        ⟦ eA ⟧≈ ⟦ ea ⟧≈t ⟦ X ⟧≈ ⟦ Y ⟧≈ ⟦ eC ⟧≈ ⟦ eD ⟧≈ ⟦ ed ⟧≈t
  ⟦ rflC e p ⟧≈t     = rflg' ⟦ e ⟧≈ ⟦ p ⟧≈t (lazyᶠ (IdCg ⟦ e ⟧≈ ⟦ p ⟧≈t ⟦ p ⟧≈t))
  ⟦ unlam-lam ⟧≈t    = reflᶠ
  ⟦ lam-unlam ⟧≈t    = reflᶠ
  ⟦ unlamo-lamo ⟧≈t  = reflᶠ
  ⟦ lamo-unlamo ⟧≈t  = reflᶠ
  ⟦ lam[] ⟧≈t        = reflᶠ
  ⟦ lamo[] ⟧≈t       = reflᶠ
  ⟦ unlam[] ⟧≈t      = reflᶠ
  ⟦ unlamo[] ⟧≈t     = reflᶠ
  ⟦ unlam-ΠC d e e' {s} ⟧≈t = unlamΠg ⟦ d ⟧≈ ⟦ e ⟧≈ ⟦ e' ⟧≈ ⟦ s ⟧t
  ⟦ unlamo-ΠoC e {s} ⟧≈t = unlamoΠg ⟦ e ⟧≈ ⟦ s ⟧t
  ⟦ lamC e ⟧≈t       = apᶠ (λ f γ a → f (γ , a)) ⟦ e ⟧≈t
  ⟦ unlamC e ⟧≈t     = apᶠ (λ f γ → f (fst γ) (snd γ)) ⟦ e ⟧≈t
  ⟦ lamoC e ⟧≈t      = apᶠ (λ f γ o → f (γ , o)) ⟦ e ⟧≈t
  ⟦ unlamoC e ⟧≈t    = apᶠ (λ f γ → f (fst γ) (snd γ)) ⟦ e ⟧≈t

------------------------------------------------------------------------
-- Check: associativity, written in 𝓛, interprets as Level1.Assoc by refl.

module Check where

  open Syntax

  -- A variable of hom type, and weakening of a term of hom type.
  vh : {Γ : Con} {a b : Obj Γ} → Tm (Γ ▷ hom a b) (hom (os a) (os b))
  vh = coe hom[] vz

  wkh : {Γ Δ : Con} {a b : Obj Γ} → Tm Γ (hom a b) → (σ : Sub Δ Γ) → Tm Δ (hom (a [ σ ]o) (b [ σ ]o))
  wkh t σ = coe hom[] (t [ σ ]t)

  -- Objects a b c, letters g : hom b c, f : hom a b, object x, letter h : hom
  -- x a. The contexts, objects and letters' types are pattern synonyms, so
  -- that they are spelled literally wherever they occur: a name and its
  -- unfolding are compared by reducing both sides' interpretations, which for
  -- the translated associator's type unfolds all of it (evaluation). Their
  -- implicit arguments are given, so that they are determined wherever they
  -- occur.
  pattern Γ₃ = ε ▷o ▷o ▷o

  pattern a₃ = oso {ε ▷o ▷o} (oso {ε ▷o} (oz {ε}))
  pattern b₃ = oso {ε ▷o ▷o} (oz {ε ▷o})
  pattern c₃ = oz {ε ▷o ▷o}

  pattern AssocG = hom {Γ₃} b₃ c₃
  pattern Γ₄ = Γ₃ ▷ AssocG
  pattern AssocF = hom {Γ₄} (os {Γ₃} {AssocG} a₃) (os {Γ₃} {AssocG} b₃)
  pattern Γ₅ = Γ₄ ▷ AssocF
  pattern AssocH = hom {Γ₅ ▷o} (oz {Γ₅}) (oso {Γ₅} (os {Γ₄} {AssocF} (os {Γ₃} {AssocG} a₃)))
  pattern Γ₇ = Γ₅ ▷o ▷ AssocH

  -- The associator's body, (g · f) · h ≡ g · (f · h), over Γ₇.  It is
  -- named, not local to Assocᴸ, so that the type of an application of
  -- the associator can be stated (Syntax.Conversions.assocRaw).
  AssocBody : Ty Γ₇
  AssocBody = Id _ ((g · f) · h) (g · (f · h))
    where
      g f h : Tm Γ₇ _
      g = wkh (vh {a = b₃} {c₃}) (wk ∘ wko ∘ wk)
      f = wkh (vh {a = os a₃} {os b₃}) (wko ∘ wk)
      h = vh

  -- The associator's type, one binder at a time (named for the same
  -- reason).
  AssocS₆ : Ty (Γ₅ ▷o)
  AssocS₆ = Π AssocH AssocBody

  AssocS₅ : Ty Γ₅
  AssocS₅ = Πo AssocS₆

  AssocS₄ : Ty Γ₄
  AssocS₄ = Π AssocF AssocS₅

  AssocS₃ : Ty Γ₃
  AssocS₃ = Π AssocG AssocS₄

  AssocS₂ : Ty (ε ▷o ▷o)
  AssocS₂ = Πo AssocS₃

  AssocS₁ : Ty (ε ▷o)
  AssocS₁ = Πo AssocS₂

  Assocᴸ : Ty ε
  Assocᴸ = Πo AssocS₁

module CheckI {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Syntax
  open Interp H m
  open Check

  open L1 Ob using (Assoc)

  Assocᴸ-β : ⟦ Assocᴸ ⟧T tt ≡ Assoc {H} m
  Assocᴸ-β = refl
