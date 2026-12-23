{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- One step of the Cayley recursion: a structure of the next level is a
-- structure of this level together with a top cell for its Yoneda map.
--
-- The recursion is for semicategory structures on graphs with a fixed type
-- of objects Ob.  With one object, Ob = ⊤, it gives ∞-semigroups.
--
-- A structure of level n on a graph H is a level-(n-1) structure s
-- together with a *top cell*: an extension of the hom data that s
-- already provides for the Yoneda map L : H → Yon H to hom data one
-- level higher, against the canonical structure on the strictly
-- associative target Yon H.
--
--   Str (n+1) H  =  Σ (s : Str n H). Top s
--   Top s        =  Σ (h : Hom (Str n) (L s) s (can (Yon H))).
--                     restrict h ≡ ι s
--
-- Only the step is defined here.  The canonical structures `can` on families
-- of function types are the one input that is not syntactic; they are
-- supplied, for every type of objects at once, by Recursion.CanonicalTower,
-- and Recursion.Structures packages the result at a fixed Ob.
------------------------------------------------------------------------

module Cayley.Recursion.Step (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Hom Ob public

------------------------------------------------------------------------
-- Composition, the strict targets, and the Yoneda map.

Comp : Graph → Set
Comp H = (a b c : Ob) → H b c → H a b → H a c

-- The graph of fibrewise functions between Ob'-indexed families.
-- Its composition is function composition, hence strictly associative.
Fam : {Ob' : Set} → (Ob → Ob' → Set) → Graph
Fam {Ob'} P a b = (x : Ob') → P a x → P b x

famcomp : {Ob' : Set} (P : Ob → Ob' → Set) → Comp (Fam P)
famcomp P a b c φ ψ x u = φ x (ψ x u)

-- The Yoneda target of a graph H is the family category of its
-- representables:  Yon H a b = (x : Ob) → H x a → H x b.
YonP : Graph → Ob → Ob → Set
YonP H a x = H x a

Yon : Graph → Graph
Yon H = Fam (YonP H)

-- The Yoneda (Cayley) map of a composition law.
L : {H : Graph} → Comp H → GMap H (Yon H)
L m a b f x g = m x a b f g

------------------------------------------------------------------------
-- Stages of the recursion.

record Stage : Set₂ where
  field
    Str  : Graph → Set₁                       -- structures of this level
    Prev : Graph → Set₁                       -- structures of the level below
    down : {H : Graph} → Str H → Prev H       -- forget the top cell
    mul  : {H : Graph} → Str H → Comp H       -- the underlying composition
    can  : (Ob' : Set) (P : Ob → Ob' → Set) → Str (Fam P)
    -- the hom data for L that a structure already carries, one level down
    ι    : {H : Graph} (s : Str H)
         → Hom Prev (L (mul s)) (down s) (down (can Ob (YonP H)))

open Stage public

-- The type of possible top cells over a structure s.
Top : (st : Stage) {H : Graph} → Str st H → Set₁
Top st {H} s =
  Σ (Hom (Str st) (L (mul st s)) s (can st Ob (YonP H)))
    (λ h → restrict (down st) h ≡ ι st s)

-- What it takes to extend the canonical structures by one level.
Oracle : Stage → Set₁
Oracle st = (Ob' : Set) (P : Ob → Ob' → Set) → Top st (can st Ob' P)

-- Level 0: a composition law.  There is no level below, so the
-- "previous" structures are trivial.
stage₀ : Stage
stage₀ = record
  { Str  = λ H → Lift₁ (Comp H)
  ; Prev = λ _ → ⊤₁
  ; down = λ _ → tt₁
  ; mul  = lower
  ; can  = λ Ob' P → lift (famcomp P)
  ; ι    = λ _ → (λ _ → tt₁) , refl , refl
  }

-- One step of the recursion.
step : (st : Stage) → Oracle st → Stage
step st c = record
  { Str  = λ H → Σ (Str st H) (Top st)
  ; Prev = Str st
  ; down = fst
  ; mul  = λ s → mul st (fst s)
  ; can  = λ Ob' P → can st Ob' P , c Ob' P
  ; ι    = λ s → fst (snd s)
  }
