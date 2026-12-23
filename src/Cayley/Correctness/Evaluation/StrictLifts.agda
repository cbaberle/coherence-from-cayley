{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The strict lifts Ω: every type of the language becomes a predicate on its
-- strict values, saying how they act on worlds, and every term preserves it.
--
-- A world is an arrow y → x of the graph H, for a base object y, and the
-- strict structure on Yon H acts on worlds by application.
--
-- For a graph H, its strict interpretation I₂ = Interp (Yon H) famcomp, and
-- a base world y : Ob, every context, type, object, substitution and term of
-- Syntax.Base gets a unary interpretation over I₂: a predicate on strict
-- values, saying how they act on the worlds (the H-arrows out of y).
--
--   ΩC Γ γ             lifts of a point γ;
--   ΩT A ω a           lifts of a value a, over a lift ω of its point;
--   Ωo x ω             the world of an object x: an arrow y → x;
--   ΩS σ, Ωt t         lifts of points and values;
--   ΩoL x σ            the world of x [ σ ]o is that of x at ΩS σ;
--   Ω≈, Ω≈s, Ω≈t       the conversions, over Interp's, as outer
--                      equalities of whole predicates.
--
-- Clauses: hom asks that u, at the world of the domain, give the world
-- of the codomain (u y ŵa ≡ ŵb); Id and IdV are paths over a path; Π and
-- Πo send lifted arguments (objects: worlds) to lifted results; s · t is
-- the lift of t, carried by the strict s at y, followed by the lift of
-- s; Jc is J in the total space, on the path and the path over it; coe
-- is coercion along Ω≈.  The object clause ranges over Ob only (a world
-- is an arrow of H), so nothing needs comparing at Πo.
--
-- The model is stated once, generically (OmegaG), for a graph G with a
-- composition, a family W of worlds, and an action of G's arrows on the
-- worlds, strictly compatible with the composition (an outer equation);
-- the hom clause asks act u ŵa ≡ ŵb, and the lift of s · t goes along that
-- equation.  The instances are Omega H y (at Yon H, the worlds H y, the
-- action u ↦ u y) and OmegaF Q y (at a family graph Fam Q with Q : Ob → Ob'
-- → Set, the worlds Q – y for y : Ob', the action u ↦ u y; the explicit
-- oracle's strict targets).  In both the equation is reflᶠ, so the lift of
-- s · t is ap (s y) ť ∙ š on the nose, and OmegaF (YonP H) y is Omega H y up
-- to unfolding Yon and YonP.
--
-- This is the model of Syntax.RelationalModel with one side: relational
-- families over two interpretations become predicates over one (PredF; px
-- for rx, hapΩ for hap5, ΣΩ for ΣR), and the generic lemmas are those of
-- Syntax.RelationalModel, named with Ω for R and matched in the same order.
-- Every conversion rule that Interp interprets by reflᶠ is interpreted by
-- reflᶠ here too; the others by generic lemmas over outer equalities,
-- matched on reflᶠ (outer K), with Interp's own equalities taken as
-- arguments and matched last.  IdC and ,C are lazy (lazyᶠ), as in Interp and
-- Syntax.RelationalModel.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.StrictLifts where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Foundations.Prelude using (_∙_ ; ap)
open import Cayley.Correctness.Syntax.RelationalModel using (ap₂ᶠ')
import Cayley.Recursion.Step as RCo

------------------------------------------------------------------------
-- Generic notions.

-- Paths over a path, in a family.
PO : {A : Set} (P : A → Set) {a a' : A} → a ≡ a' → P a → P a' → Set
PO P refl u v = u ≡ v

-- Predicates on the values of a family, over a predicate on points.
PredF : {X : Set} → (X → Set) → (X → Set) → Set₁
PredF {X} Xω F = (x : X) → Xω x → F x → Set

-- The Σ of a predicate on points and a predicate on values over it.
ΣΩ : {X : Set} (Xω : X → Set) {F : X → Set} → PredF Xω F → Σ X F → Set
ΣΩ Xω P xa = Σ (Xω (fst xa)) (λ w → P (fst xa) w (snd xa))

-- Reindexing a predicate along an outer equality of its family.
px : {X : Set} {Xω : X → Set} {F G : X → Set} → F ≡ᶠ G → PredF Xω G → PredF Xω F
px p P x w a = P x w (coeᶠ (hap p x) a)

hapΩ : {X : Set} {Xω : X → Set} {F : X → Set} {P P' : PredF Xω F}
     → P ≡ᶠ P' → (x : X) (w : Xω x) (a : F x) → P x w a ≡ᶠ P' x w a
hapΩ reflᶠ x w a = reflᶠ

-- Lifts of maps of points, and their transport along outer equalities of
-- the maps.
SubΩ : {X Y : Set} (Xω : X → Set) (Yω : Y → Set) → (X → Y) → Set
SubΩ {X} Xω Yω f = (x : X) → Xω x → Yω (f x)

coeSΩ : {X Y : Set} {Xω : X → Set} {Yω : Y → Set} {f g : X → Y} → f ≡ᶠ g → SubΩ Xω Yω f → SubΩ Xω Yω g
coeSΩ reflᶠ h = h

-- Lifts of values, and their transport along outer equalities of the
-- values.
TmΩ : {X : Set} (Xω : X → Set) {F : X → Set} → PredF Xω F → ((x : X) → F x) → Set
TmΩ {X} Xω P s = (x : X) (w : Xω x) → P x w (s x)

coeTΩ : {X : Set} {Xω : X → Set} {F : X → Set} {P : PredF Xω F} {s t : (x : X) → F x}
      → s ≡ᶠ t → TmΩ Xω P s → TmΩ Xω P t
coeTΩ reflᶠ h = h

-- J in the total space: on the path and the path over it.
JΩ : {A : Set} (P : A → Set) {a : A} (ǎ : P a)
     (C : (z : A) → a ≡ z → Set) (Cω : (z : A) (ž : P z) (r : a ≡ z) → PO P r ǎ ž → C z r → Set)
     {d : C a refl} (ď : Cω a ǎ refl refl d)
     {z : A} {ž : P z} (r : a ≡ z) (ř : PO P r ǎ ž)
   → Cω z ž r ř (Jstd C d r)
JΩ P ǎ C Cω ď refl refl = ď

------------------------------------------------------------------------
-- Generic lemmas for the conversions: each matches its outer equalities
-- on reflᶠ (outer K), Interp's own equalities last.  (Lifts of terms are
-- written with a caron, š for s, so that sΩ names only the lemma.)

module _ {X : Set} {Xω : X → Set} where

  symΩ : {F G : X → Set} (p : F ≡ᶠ G) {PA : PredF Xω F} {PB : PredF Xω G}
       → PA ≡ᶠ px p PB → PB ≡ᶠ px (symᶠ p) PA
  symΩ reflᶠ reflᶠ = reflᶠ

  trΩ : {F G L : X → Set} (p : F ≡ᶠ G) (q : G ≡ᶠ L) {PA : PredF Xω F} {PB : PredF Xω G} {PC : PredF Xω L}
      → PA ≡ᶠ px p PB → PB ≡ᶠ px q PC → PA ≡ᶠ px (trᶠ p q) PC
  trΩ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  IdCΩ : {F G : X → Set} (P : F ≡ᶠ G) {PA : PredF Xω F} {PB : PredF Xω G} (PΩ : PA ≡ᶠ px P PB)
         {s t : (x : X) → F x} {s' t' : (x : X) → G x}
         {š : TmΩ Xω PA s} {ť : TmΩ Xω PA t} {š' : TmΩ Xω PB s'} {ť' : TmΩ Xω PB t'}
         (S : (λ x → coeᶠ (hap P x) (s x)) ≡ᶠ s')
         (SΩ : coeTΩ {P = PB} S (λ x w → coeᶠ (hapΩ PΩ x w (s x)) (š x w)) ≡ᶠ š')
         (T : (λ x → coeᶠ (hap P x) (t x)) ≡ᶠ t')
         (TΩ : coeTΩ {P = PB} T (λ x w → coeᶠ (hapΩ PΩ x w (t x)) (ť x w)) ≡ᶠ ť')
         (L : (λ x → s x ≡ t x) ≡ᶠ (λ x → s' x ≡ t' x))
       → _≡ᶠ_ {A = PredF Xω (λ x → s x ≡ t x)}
              (λ x w p → PO (PA x w) p (š x w) (ť x w))
              (px L (λ x w p → PO (PB x w) p (š' x w) (ť' x w)))
  IdCΩ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {Y X : Set} {Yω : Y → Set} {Xω : X → Set} where

  -- (Y: the domain Δ of a substitution, X: its codomain Γ.)
  subΩ : (s : Y → X) (š : SubΩ Yω Xω s) {F G : X → Set} (p : F ≡ᶠ G) {PA : PredF Xω F} {PB : PredF Xω G}
       → PA ≡ᶠ px p PB
       → _≡ᶠ_ {A = PredF Yω (λ y → F (s y))} (λ y w → PA (s y) (š y w))
              (px (apᶠ (λ F y → F (s y)) p) (λ y w → PB (s y) (š y w)))
  subΩ s š reflᶠ reflᶠ = reflᶠ

  sΩ : (FA : X → Set) (PA : PredF Xω FA) {f g : Y → X} (p : f ≡ᶠ g) {σΩ : SubΩ Yω Xω f} {τΩ : SubΩ Yω Xω g}
     → coeSΩ {Xω = Yω} {Yω = Xω} p σΩ ≡ᶠ τΩ
     → _≡ᶠ_ {A = PredF Yω (λ y → FA (f y))} (λ y w → PA (f y) (σΩ y w))
            (px (apᶠ (λ f γ → FA (f γ)) p) (λ y w → PA (g y) (τΩ y w)))
  sΩ FA PA {f = f} reflᶠ E = apᶠ {A = SubΩ Yω Xω f} (λ h y w → PA (f y) (h y w)) E

-- Worlds of objects, for a family Wo of worlds over the objects O (in
-- the model, Wo = H y).
module _ {O : Set} (Wo : O → Set) where

  module _ {X : Set} {Xω : X → Set} where

    -- Families of worlds, and their transport.
    ObΩ : (X → O) → Set
    ObΩ f = (x : X) → Xω x → Wo (f x)

    coeOΩ : {f g : X → O} → f ≡ᶠ g → ObΩ f → ObΩ g
    coeOΩ reflᶠ h = h

    ΠoCΩ : {G G' : Σ X (λ _ → O) → Set} (E : G ≡ᶠ G')
           {PB : PredF (ΣΩ Xω (λ _ _ o → Wo o)) G} {PB' : PredF (ΣΩ Xω (λ _ _ o → Wo o)) G'}
         → PB ≡ᶠ px E PB'
         → _≡ᶠ_ {A = PredF Xω (λ x → (o : O) → G (x , o))}
                (λ x w f → (o : O) (ô : Wo o) → PB (x , o) (w , ô) (f o))
                (px (apᶠ (λ K x → (o : O) → K (x , o)) E)
                    (λ x w f → (o : O) (ô : Wo o) → PB' (x , o) (w , ô) (f o)))
    ΠoCΩ reflᶠ reflᶠ = reflᶠ

    lamoCΩ : {G : Σ X (λ _ → O) → Set} {PB : PredF (ΣΩ Xω (λ _ _ o → Wo o)) G}
             {t t' : (xo : Σ X (λ _ → O)) → G xo} (T : t ≡ᶠ t')
             {ť : TmΩ (ΣΩ Xω (λ _ _ o → Wo o)) PB t} {ť' : TmΩ (ΣΩ Xω (λ _ _ o → Wo o)) PB t'}
           → coeTΩ {Xω = ΣΩ Xω (λ _ _ o → Wo o)} {P = PB} T ť ≡ᶠ ť'
           → coeTΩ {Xω = Xω} {P = λ x w f → (o : O) (ô : Wo o) → PB (x , o) (w , ô) (f o)}
                   (apᶠ (λ f γ o → f (γ , o)) T) (λ x w o ô → ť (x , o) (w , ô))
             ≡ᶠ (λ x w o ô → ť' (x , o) (w , ô))
    lamoCΩ reflᶠ reflᶠ = reflᶠ

    unlamoCΩ : {G : Σ X (λ _ → O) → Set} {PB : PredF (ΣΩ Xω (λ _ _ o → Wo o)) G}
               {t t' : (x : X) (o : O) → G (x , o)} (T : t ≡ᶠ t')
               {ť : TmΩ Xω (λ x w f → (o : O) (ô : Wo o) → PB (x , o) (w , ô) (f o)) t}
               {ť' : TmΩ Xω (λ x w f → (o : O) (ô : Wo o) → PB (x , o) (w , ô) (f o)) t'}
             → coeTΩ {Xω = Xω} {P = λ x w f → (o : O) (ô : Wo o) → PB (x , o) (w , ô) (f o)} T ť ≡ᶠ ť'
             → coeTΩ {Xω = ΣΩ Xω (λ _ _ o → Wo o)} {P = PB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T)
                     (λ xo w → ť (fst xo) (fst w) (snd xo) (snd w))
               ≡ᶠ (λ xo w → ť' (fst xo) (fst w) (snd xo) (snd w))
    unlamoCΩ reflᶠ reflᶠ = reflᶠ

    unlamoΠoCΩ : {G G' : Σ X (λ _ → O) → Set} (E : G ≡ᶠ G')
                 {PB' : PredF (ΣΩ Xω (λ _ _ o → Wo o)) G'} {PB : PredF (ΣΩ Xω (λ _ _ o → Wo o)) G}
                 (EΩ : PB ≡ᶠ px E PB')
                 {s : (x : X) (o : O) → G (x , o)}
                 (š : TmΩ Xω (λ x w f → (o : O) (ô : Wo o) → PB (x , o) (w , ô) (f o)) s)
                 (Ws : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) E) (fst xo)) (s (fst xo)) (snd xo))
                       ≡ᶠ (λ xo → coeᶠ (hap E xo) (s (fst xo) (snd xo))))
               → coeTΩ {Xω = ΣΩ Xω (λ _ _ o → Wo o)} {P = PB'} Ws
                       (λ xo w → coeᶠ (hapΩ (ΠoCΩ E {PB = PB} {PB' = PB'} EΩ) (fst xo) (fst w) (s (fst xo)))
                                      (š (fst xo) (fst w)) (snd xo) (snd w))
                 ≡ᶠ (λ xo w → coeᶠ (hapΩ EΩ xo w (s (fst xo) (snd xo))) (š (fst xo) (fst w) (snd xo) (snd w)))
    unlamoΠoCΩ reflᶠ reflᶠ š reflᶠ = reflᶠ

  module _ {Y X : Set} {Yω : Y → Set} {Xω : X → Set} where

    -- Worlds: reindexing, and composition along a substitution.
    oApΩ : (t : Y → X) (ť : SubΩ Yω Xω t) {f g : X → O} (p : f ≡ᶠ g) {u : ObΩ {Xω = Xω} f} {v : ObΩ {Xω = Xω} g}
         → coeOΩ p u ≡ᶠ v
         → coeOΩ {Xω = Yω} (apᶠ (λ f y → f (t y)) p) (λ y z → u (t y) (ť y z)) ≡ᶠ (λ y z → v (t y) (ť y z))
    oApΩ t ť reflᶠ reflᶠ = reflᶠ

    oTrΩ : (t : Y → X) (ť : SubΩ Yω Xω t) {f g : X → O} (p : f ≡ᶠ g) {h : Y → O} (q : (λ y → g (t y)) ≡ᶠ h)
           {u : ObΩ {Xω = Xω} f} {v : ObΩ {Xω = Xω} g} {w : ObΩ {Xω = Yω} h}
         → coeOΩ p u ≡ᶠ v → coeOΩ q (λ y z → v (t y) (ť y z)) ≡ᶠ w
         → coeOΩ (trᶠ (apᶠ (λ f y → f (t y)) p) q) (λ y z → u (t y) (ť y z)) ≡ᶠ w
    oTrΩ t ť reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  module _ {X Y : Set} {Xω : X → Set} {Yω : Y → Set} where

    ,oCΩ : {f g : X → Y} (P : f ≡ᶠ g) {σΩ : SubΩ Xω Yω f} {τΩ : SubΩ Xω Yω g}
         → coeSΩ {Xω = Xω} {Yω = Yω} P σΩ ≡ᶠ τΩ
         → {a : X → O} (aΩ : ObΩ {Xω = Xω} a)
         → coeSΩ {Xω = Xω} {Yω = ΣΩ Yω (λ _ _ o → Wo o)} (apᶠ (λ f γ → f γ , a γ) P)
                 (λ x w → σΩ x w , aΩ x w) ≡ᶠ (λ x w → τΩ x w , aΩ x w)
    ,oCΩ reflᶠ E aΩ = apᶠ (λ h x w → h x w , aΩ x w) E

    ,o∘Ω : {u v : X → O} (h : X → Y) (ȟ : SubΩ Xω Yω h) (p : u ≡ᶠ v)
           {uΩ : ObΩ {Xω = Xω} u} {vΩ : ObΩ {Xω = Xω} v}
         → coeOΩ p uΩ ≡ᶠ vΩ
         → coeSΩ {Xω = Xω} {Yω = ΣΩ Yω (λ _ _ o → Wo o)} (apᶠ (λ f γ → h γ , f γ) p)
                 (λ x w → ȟ x w , uΩ x w) ≡ᶠ (λ x w → ȟ x w , vΩ x w)
    ,o∘Ω h ȟ reflᶠ U = apᶠ (λ z x w → ȟ x w , z x w) U

module _ {X : Set} {Xω : X → Set} where

  -- Π along a conversion of the domain and of the codomain over it.
  ΠCΩ : {F F' : X → Set} (D : F ≡ᶠ F') {PA : PredF Xω F} {PA' : PredF Xω F'} (DΩ : PA ≡ᶠ px D PA')
        -- the coercion of the bound variable's lift (the model's Ω≈ ([]≈ d))
        (SD : _≡ᶠ_ {A = PredF (ΣΩ Xω PA) (λ y → F (fst y))}
                   (λ y w → PA (fst y) (fst w))
                   (px (apᶠ (λ K ya → K (fst ya)) D) (λ y w → PA' (fst y) (fst w))))
        {G : Σ X F → Set} {G' : Σ X F' → Set}
        (E : G ≡ᶠ (λ xa → G' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))))
        {PB : PredF (ΣΩ Xω PA) G} {PB' : PredF (ΣΩ Xω PA') G'}
        (EΩ : PB ≡ᶠ px {Xω = ΣΩ Xω PA} E (λ xa w → PB' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))
                                                     (fst w , coeᶠ (hapΩ SD xa w (snd xa)) (snd w))))
        (Q : (λ x → (a : F x) → G (x , a)) ≡ᶠ (λ x → (a : F' x) → G' (x , a)))
      → _≡ᶠ_ {A = PredF Xω (λ x → (a : F x) → G (x , a))}
             (λ x w f → (a : F x) (ǎ : PA x w a) → PB (x , a) (w , ǎ) (f a))
             (px Q (λ x w f → (a : F' x) (ǎ : PA' x w a) → PB' (x , a) (w , ǎ) (f a)))
  ΠCΩ reflᶠ reflᶠ reflᶠ reflᶠ EΩ reflᶠ =
    apᶠ (λ P x w f → (a : _) (ǎ : _) → P (x , a) (w , ǎ) (f a)) EΩ

-- Substitution conversions.
module _ {X Y : Set} {Xω : X → Set} {Yω : Y → Set} where

  symSΩ : {f g : X → Y} (P : f ≡ᶠ g) {σΩ : SubΩ Xω Yω f} {τΩ : SubΩ Xω Yω g}
        → coeSΩ {Xω = Xω} {Yω = Yω} P σΩ ≡ᶠ τΩ → coeSΩ {Xω = Xω} {Yω = Yω} (symᶠ P) τΩ ≡ᶠ σΩ
  symSΩ reflᶠ E = symᶠ E

  trSΩ : {f g h : X → Y} (P : f ≡ᶠ g) (Q : g ≡ᶠ h) {σΩ : SubΩ Xω Yω f} {τΩ : SubΩ Xω Yω g} {ρΩ : SubΩ Xω Yω h}
       → coeSΩ {Xω = Xω} {Yω = Yω} P σΩ ≡ᶠ τΩ → coeSΩ {Xω = Xω} {Yω = Yω} Q τΩ ≡ᶠ ρΩ
       → coeSΩ {Xω = Xω} {Yω = Yω} (trᶠ P Q) σΩ ≡ᶠ ρΩ
  trSΩ reflᶠ reflᶠ E E' = trᶠ E E'

  ,CΩ : (FA : Y → Set) (PA : PredF Yω FA)
        {f g : X → Y} (P : f ≡ᶠ g) {σΩ : SubΩ Xω Yω f} {τΩ : SubΩ Xω Yω g} (PΩ : coeSΩ {Xω = Xω} {Yω = Yω} P σΩ ≡ᶠ τΩ)
        {t : (x : X) → FA (f x)} {t' : (x : X) → FA (g x)}
        (T : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA (f γ)) P) x) (t x)) ≡ᶠ t')
        {ť : TmΩ Xω (λ x w → PA (f x) (σΩ x w)) t} {ť' : TmΩ Xω (λ x w → PA (g x) (τΩ x w)) t'}
        (TΩ : coeTΩ {Xω = Xω} {P = λ x w → PA (g x) (τΩ x w)} T
                    (λ x w → coeᶠ (hapΩ (sΩ {Yω = Xω} {Xω = Yω} FA PA P PΩ) x w (t x)) (ť x w))
              ≡ᶠ ť')
        (L : (λ x → f x , t x) ≡ᶠ (λ x → g x , t' x))
      → coeSΩ {Xω = Xω} {Yω = ΣΩ Yω PA} L (λ x w → σΩ x w , ť x w) ≡ᶠ (λ x w → τΩ x w , ť' x w)
  ,CΩ FA PA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X Y Z : Set} {Xω : X → Set} {Yω : Y → Set} {Zω : Z → Set} where

  -- Composition of substitutions (X: Θ, Y: Δ, Z: Γ).
  ∘CΩ : {f f' : Y → Z} (P : f ≡ᶠ f') {σΩ : SubΩ Yω Zω f} {σ'Ω : SubΩ Yω Zω f'}
        (PΩ : coeSΩ {Xω = Yω} {Yω = Zω} P σΩ ≡ᶠ σ'Ω)
        {g g' : X → Y} (Q : g ≡ᶠ g') {τΩ : SubΩ Xω Yω g} {τ'Ω : SubΩ Xω Yω g'}
        (QΩ : coeSΩ {Xω = Xω} {Yω = Yω} Q τΩ ≡ᶠ τ'Ω)
        (Wf : (λ x → f (g x)) ≡ᶠ (λ x → f' (g' x)))
      → coeSΩ {Xω = Xω} {Yω = Zω} Wf (λ x w → σΩ (g x) (τΩ x w)) ≡ᶠ (λ x w → σ'Ω (g' x) (τ'Ω x w))
  ∘CΩ reflᶠ PΩ {g = g} reflᶠ QΩ reflᶠ = ap₂ᶠ' (λ s t x w → s (g x) (t x w)) PΩ QΩ

module _ {X : Set} {Xω : X → Set} where

  reflVΩ : {F : X → Set} {PA : PredF Xω F} (a : (x : X) → F x) (ǎ : TmΩ Xω PA a)
           (E : (λ x → a x ≡ a x) ≡ᶠ (λ x → a x ≡ a x))
           (EΩ : _≡ᶠ_ {A = PredF Xω (λ x → a x ≡ a x)}
                      (λ x w q → PO (PA x w) q (ǎ x w) (ǎ x w))
                      (px E (λ x w q → PO (PA x w) q (ǎ x w) (ǎ x w))))
           (Wr : _≡ᶠ_ {A = X → Σ (Σ X F) (λ p → a (fst p) ≡ snd p)}
                      (λ x → (x , a x) , refl) (λ x → (x , a x) , coeᶠ (hap E x) refl))
         → coeSΩ {Xω = Xω} {Yω = ΣΩ (ΣΩ Xω PA) (λ x w q → PO (PA (fst x) (fst w)) q (ǎ (fst x) (fst w)) (snd w))}
                 Wr (λ x w → (w , ǎ x w) , refl)
           ≡ᶠ (λ x w → (w , ǎ x w) , coeᶠ (hapΩ EΩ x w refl) refl)
  reflVΩ a ǎ reflᶠ reflᶠ reflᶠ = reflᶠ

-- Term conversions.
module _ {X : Set} {Xω : X → Set} where

  symTΩ : {F : X → Set} {P : PredF Xω F} {s t : (x : X) → F x} (Q : s ≡ᶠ t) {š : TmΩ Xω P s} {ť : TmΩ Xω P t}
        → coeTΩ {Xω = Xω} {P = P} Q š ≡ᶠ ť → coeTΩ {Xω = Xω} {P = P} (symᶠ Q) ť ≡ᶠ š
  symTΩ reflᶠ E = symᶠ E

  trTΩ : {F : X → Set} {P : PredF Xω F} {s t u : (x : X) → F x} (Q : s ≡ᶠ t) (Q' : t ≡ᶠ u)
         {š : TmΩ Xω P s} {ť : TmΩ Xω P t} {ǔ : TmΩ Xω P u}
       → coeTΩ {Xω = Xω} {P = P} Q š ≡ᶠ ť → coeTΩ {Xω = Xω} {P = P} Q' ť ≡ᶠ ǔ
       → coeTΩ {Xω = Xω} {P = P} (trᶠ Q Q') š ≡ᶠ ǔ
  trTΩ reflᶠ reflᶠ E E' = trᶠ E E'

  coeIrrΩ : {F G : X → Set} (p q : F ≡ᶠ G) {PB : PredF Xω G} {PA : PredF Xω F}
            (pΩ : PA ≡ᶠ px p PB) (qΩ : PA ≡ᶠ px q PB)
            {t : (x : X) → F x} (ť : TmΩ Xω PA t)
            (Wt : (λ x → coeᶠ (hap p x) (t x)) ≡ᶠ (λ x → coeᶠ (hap q x) (t x)))
          → coeTΩ {Xω = Xω} {P = PB} Wt (λ x w → coeᶠ (hapΩ pΩ x w (t x)) (ť x w))
            ≡ᶠ (λ x w → coeᶠ (hapΩ qΩ x w (t x)) (ť x w))
  coeIrrΩ reflᶠ reflᶠ reflᶠ reflᶠ ť reflᶠ = reflᶠ

  coeCoeΩ : {F G L : X → Set} (p : F ≡ᶠ G) (q : G ≡ᶠ L) {PC : PredF Xω L} {PB : PredF Xω G} {PA : PredF Xω F}
            (pΩ : PA ≡ᶠ px p PB) (qΩ : PB ≡ᶠ px q PC)
            {t : (x : X) → F x} (ť : TmΩ Xω PA t)
            (Wt : (λ x → coeᶠ (hap q x) (coeᶠ (hap p x) (t x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p q) x) (t x)))
          → coeTΩ {Xω = Xω} {P = PC} Wt
                  (λ x w → coeᶠ (hapΩ qΩ x w (coeᶠ (hap p x) (t x))) (coeᶠ (hapΩ pΩ x w (t x)) (ť x w)))
            ≡ᶠ (λ x w → coeᶠ (hapΩ (trΩ p q {PA = PA} {PB = PB} {PC = PC} pΩ qΩ) x w (t x)) (ť x w))
  coeCoeΩ reflᶠ reflᶠ reflᶠ reflᶠ ť reflᶠ = reflᶠ

  coeCΩ : {F G : X → Set} (P : F ≡ᶠ G) {PA : PredF Xω F} {PB : PredF Xω G} (PΩ : PA ≡ᶠ px P PB)
          {t t' : (x : X) → F x} (T : t ≡ᶠ t') {ť : TmΩ Xω PA t} {ť' : TmΩ Xω PA t'}
          (TΩ : coeTΩ {Xω = Xω} {P = PA} T ť ≡ᶠ ť')
        → coeTΩ {Xω = Xω} {P = PB} (apᶠ (λ f γ → coeᶠ (hap P γ) (f γ)) T) (λ x w → coeᶠ (hapΩ PΩ x w (t x)) (ť x w))
          ≡ᶠ (λ x w → coeᶠ (hapΩ PΩ x w (t' x)) (ť' x w))
  coeCΩ P PΩ reflᶠ reflᶠ = reflᶠ

  -- Congruences under binders.
  lamCΩ : {F : X → Set} {PA : PredF Xω F} {G : Σ X F → Set} {PB : PredF (ΣΩ Xω PA) G}
          {t t' : (xa : Σ X F) → G xa} (T : t ≡ᶠ t') {ť : TmΩ (ΣΩ Xω PA) PB t} {ť' : TmΩ (ΣΩ Xω PA) PB t'}
        → coeTΩ {Xω = ΣΩ Xω PA} {P = PB} T ť ≡ᶠ ť'
        → coeTΩ {Xω = Xω} {P = λ x w f → (a : F x) (ǎ : PA x w a) → PB (x , a) (w , ǎ) (f a)}
                (apᶠ (λ f γ a → f (γ , a)) T) (λ x w a ǎ → ť (x , a) (w , ǎ))
          ≡ᶠ (λ x w a ǎ → ť' (x , a) (w , ǎ))
  lamCΩ reflᶠ reflᶠ = reflᶠ

  unlamCΩ : {F : X → Set} {PA : PredF Xω F} {G : Σ X F → Set} {PB : PredF (ΣΩ Xω PA) G}
            {t t' : (x : X) (a : F x) → G (x , a)} (T : t ≡ᶠ t')
            {ť : TmΩ Xω (λ x w f → (a : F x) (ǎ : PA x w a) → PB (x , a) (w , ǎ) (f a)) t}
            {ť' : TmΩ Xω (λ x w f → (a : F x) (ǎ : PA x w a) → PB (x , a) (w , ǎ) (f a)) t'}
          → coeTΩ {Xω = Xω} {P = λ x w f → (a : F x) (ǎ : PA x w a) → PB (x , a) (w , ǎ) (f a)} T ť ≡ᶠ ť'
          → coeTΩ {Xω = ΣΩ Xω PA} {P = PB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T)
                  (λ xa w → ť (fst xa) (fst w) (snd xa) (snd w))
            ≡ᶠ (λ xa w → ť' (fst xa) (fst w) (snd xa) (snd w))
  unlamCΩ reflᶠ reflᶠ = reflᶠ

  -- (IdC's Ω is lazy, as Interp's: unfolded only here.)
  opaque
     unfolding lazyᶠ
     rflCΩ : {F G : X → Set} (P : F ≡ᶠ G) {PA : PredF Xω F} {PB : PredF Xω G} (PΩ : PA ≡ᶠ px P PB)
             {u : (x : X) → F x} {u' : (x : X) → G x} {ǔ : TmΩ Xω PA u} {ǔ' : TmΩ Xω PB u'}
             (S : (λ x → coeᶠ (hap P x) (u x)) ≡ᶠ u')
             (SΩ : coeTΩ {Xω = Xω} {P = PB} S (λ x w → coeᶠ (hapΩ PΩ x w (u x)) (ǔ x w)) ≡ᶠ ǔ')
             (L : (λ x → u x ≡ u x) ≡ᶠ (λ x → u' x ≡ u' x))
             (Wr : (λ x → coeᶠ (hap L x) refl) ≡ᶠ (λ x → refl {x = u' x}))
           → coeTΩ {Xω = Xω} {P = λ x w p → PO (PB x w) p (ǔ' x w) (ǔ' x w)} Wr
                   (λ x w → coeᶠ (hapΩ (lazyᶠ (IdCΩ P PΩ S SΩ S SΩ L)) x w refl) refl)
             ≡ᶠ (λ x w → refl)
     rflCΩ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X Y : Set} {Xω : X → Set} {Yω : Y → Set} where

  -- (X: the domain Δ of a substitution, Y: its codomain Γ.)
  []tCΩ : (s : X → Y) (š : SubΩ Xω Yω s) {F : Y → Set} {P : PredF Yω F}
          {t t' : (y : Y) → F y} (T : t ≡ᶠ t') {ť : TmΩ Yω P t} {ť' : TmΩ Yω P t'}
        → coeTΩ {Xω = Yω} {P = P} T ť ≡ᶠ ť'
        → coeTΩ {Xω = Xω} {P = λ x w → P (s x) (š x w)} (apᶠ (λ f γ → f (s γ)) T) (λ x w → ť (s x) (š x w))
          ≡ᶠ (λ x w → ť' (s x) (š x w))
  []tCΩ s š reflᶠ reflᶠ = reflᶠ

  subtΩ : (FA : Y → Set) (PA : PredF Yω FA) (t : (y : Y) → FA y) (ť : TmΩ Yω PA t)
          {f g : X → Y} (P : f ≡ᶠ g) {σΩ : SubΩ Xω Yω f} {τΩ : SubΩ Xω Yω g}
          (PΩ : coeSΩ {Xω = Xω} {Yω = Yω} P σΩ ≡ᶠ τΩ)
          (Wt : (λ x → t (f x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA (h y')) (symᶠ P)) x) (t (g x))))
        → coeTΩ {Xω = Xω} {P = λ x w → PA (f x) (σΩ x w)} Wt (λ x w → ť (f x) (σΩ x w))
          ≡ᶠ (λ x w → coeᶠ (hapΩ (sΩ {Yω = Xω} {Xω = Yω} FA PA (symᶠ P) (symSΩ {Xω = Xω} {Yω = Yω} P PΩ))
                                  x w (t (g x)))
                            (ť (g x) (τΩ x w)))
  subtΩ FA PA t ť reflᶠ reflᶠ reflᶠ = reflᶠ

  coe[]Ω : (s : X → Y) (š : SubΩ Xω Yω s) {F G : Y → Set} (P : F ≡ᶠ G) {PB : PredF Yω G} {PA : PredF Yω F}
           (PΩ : PA ≡ᶠ px P PB) {t : (y : Y) → F y} (ť : TmΩ Yω PA t)
           (Wt : (λ x → coeᶠ (hap P (s x)) (t (s x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s y')) P) x) (t (s x))))
         → coeTΩ {Xω = Xω} {P = λ x w → PB (s x) (š x w)} Wt
                 (λ x w → coeᶠ (hapΩ PΩ (s x) (š x w) (t (s x))) (ť (s x) (š x w)))
           ≡ᶠ (λ x w → coeᶠ (hapΩ (subΩ {Yω = Xω} {Xω = Yω} s š P {PA = PA} {PB = PB} PΩ) x w (t (s x)))
                             (ť (s x) (š x w)))
  coe[]Ω s š reflᶠ reflᶠ ť reflᶠ = reflᶠ

module _ {X : Set} {Xω : X → Set} where

  -- unlam along a Π conversion (unlam-ΠC).
  unlamΠCΩ : {F F' : X → Set} (D : F ≡ᶠ F') {PA' : PredF Xω F'} {PA : PredF Xω F} (DΩ : PA ≡ᶠ px D PA')
             (SD : _≡ᶠ_ {A = PredF (ΣΩ Xω PA) (λ y → F (fst y))}
                        (λ y w → PA (fst y) (fst w))
                        (px (apᶠ (λ K ya → K (fst ya)) D) (λ y w → PA' (fst y) (fst w))))
             (SD' : _≡ᶠ_ {A = PredF (ΣΩ Xω PA') (λ y → F' (fst y))}
                         (λ y w → PA' (fst y) (fst w))
                         (px (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) (λ y w → PA (fst y) (fst w))))
             {G' : Σ X F' → Set} {G : Σ X F → Set}
             (E : G ≡ᶠ (λ xa → G' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))))
             {PB' : PredF (ΣΩ Xω PA') G'} {PB : PredF (ΣΩ Xω PA) G}
             (EΩ : PB ≡ᶠ px {Xω = ΣΩ Xω PA} E (λ xa w → PB' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))
                                                          (fst w , coeᶠ (hapΩ SD xa w (snd xa)) (snd w))))
             (E' : (λ xa → G (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa))) ≡ᶠ G')
             (E'Ω : (λ xa w → PB (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa))
                                 (fst w , coeᶠ (hapΩ SD' xa w (snd xa)) (snd w)))
                    ≡ᶠ px {Xω = ΣΩ Xω PA'} E' PB')
             (Q : (λ x → (a : F x) → G (x , a)) ≡ᶠ (λ x → (a : F' x) → G' (x , a)))
             {s : (x : X) (a : F x) → G (x , a)}
             (š : TmΩ Xω (λ x w f → (a : F x) (ǎ : PA x w a) → PB (x , a) (w , ǎ) (f a)) s)
             (Ws : (λ xa → coeᶠ (hap Q (fst xa)) (s (fst xa)) (snd xa))
                   ≡ᶠ (λ xa → coeᶠ (hap E' xa) (s (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa)))))
           → coeTΩ {Xω = ΣΩ Xω PA'} {P = PB'} Ws
                   (λ xa w → coeᶠ (hapΩ (ΠCΩ D {PA = PA} {PA' = PA'} DΩ SD E {PB = PB} {PB' = PB'} EΩ Q)
                                        (fst xa) (fst w) (s (fst xa)))
                                  (š (fst xa) (fst w)) (snd xa) (snd w))
             ≡ᶠ (λ xa w → coeᶠ (hapΩ E'Ω xa w (s (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa))))
                               (š (fst xa) (fst w) _ (coeᶠ (hapΩ SD' xa w (snd xa)) (snd w))))
  unlamΠCΩ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ š reflᶠ = reflᶠ

-- J along a morphism of based path spaces (JN): Δ is the source of σ,
-- Γ its target; ρ ranges over Δ ▷ A' ▷ IdV A' a'.
module _ {Δ Γ : Set} {Δω : Δ → Set} {Γω : Γ → Set} where

  JNΩ : (s : Δ → Γ) (š : SubΩ Δω Γω s)
        {FA : Γ → Set} {PA : PredF Γω FA}
        {a : (γ : Γ) → FA γ} (ǎ : TmΩ Γω PA a)
        {FC : Σ (Σ Γ FA) (λ p → a (fst p) ≡ snd p) → Set}
        {PC : PredF (ΣΩ (ΣΩ Γω PA) (λ x w q → PO (PA (fst x) (fst w)) q (ǎ (fst x) (fst w)) (snd w))) FC}
        {FD : Γ → Set} {PD : PredF Γω FD}
        (e₀ : FD ≡ᶠ (λ γ → FC ((γ , a γ) , refl)))
        (e₀Ω : PD ≡ᶠ px e₀ (λ γ w → PC ((γ , a γ) , refl) ((w , ǎ γ w) , refl)))
        {d : (γ : Γ) → FD γ} (ď : TmΩ Γω PD d)
        {FA' : Δ → Set} {PA' : PredF Δω FA'}
        {a' : (δ : Δ) → FA' δ} {ǎ' : TmΩ Δω PA' a'}
        {FC' : Σ (Σ Δ FA') (λ p → a' (fst p) ≡ snd p) → Set}
        {PC' : PredF (ΣΩ (ΣΩ Δω PA') (λ x w q → PO (PA' (fst x) (fst w)) q (ǎ' (fst x) (fst w)) (snd w))) FC'}
        {FD' : Δ → Set} {PD' : PredF Δω FD'}
        (e₀' : FD' ≡ᶠ (λ δ → FC' ((δ , a' δ) , refl)))
        (e₀'Ω : PD' ≡ᶠ px e₀' (λ δ w → PC' ((δ , a' δ) , refl) ((w , ǎ' δ w) , refl)))
        {d' : (δ : Δ) → FD' δ} {ď' : TmΩ Δω PD' d'}
        (eA : FA' ≡ᶠ (λ δ → FA (s δ)))
        (eAΩ : PA' ≡ᶠ px eA (λ δ w → PA (s δ) (š δ w)))
        (ea : (λ δ → coeᶠ (hap eA δ) (a' δ)) ≡ᶠ (λ δ → a (s δ)))
        (eaΩ : coeTΩ {Xω = Δω} {P = λ δ w → PA (s δ) (š δ w)} ea
                     (λ δ w → coeᶠ (hapΩ eAΩ δ w (a' δ)) (ǎ' δ w))
               ≡ᶠ (λ δ w → ǎ (s δ) (š δ w)))
        (X : (λ (ρ : Σ (Σ Δ FA') (λ p → a' (fst p) ≡ snd p)) → FA' (fst (fst ρ))) ≡ᶠ (λ ρ → FA (s (fst (fst ρ)))))
        (XΩ : _≡ᶠ_ {A = PredF (ΣΩ (ΣΩ Δω PA') (λ x w q → PO (PA' (fst x) (fst w)) q (ǎ' (fst x) (fst w)) (snd w)))
                              (λ ρ → FA' (fst (fst ρ)))}
                   (λ ρ w → PA' (fst (fst ρ)) (fst (fst w)))
                   (px X (λ ρ w → PA (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w))))))
        (Y : (λ (ρ : Σ (Σ Δ FA') (λ p → a' (fst p) ≡ snd p)) → a' (fst (fst ρ)) ≡ snd (fst ρ))
             ≡ᶠ (λ ρ → a (s (fst (fst ρ))) ≡ coeᶠ (hap X ρ) (snd (fst ρ))))
        (YΩ : _≡ᶠ_ {A = PredF (ΣΩ (ΣΩ Δω PA') (λ x w q → PO (PA' (fst x) (fst w)) q (ǎ' (fst x) (fst w)) (snd w)))
                              (λ ρ → a' (fst (fst ρ)) ≡ snd (fst ρ))}
                   (λ ρ w q → PO (PA' (fst (fst ρ)) (fst (fst w))) q (ǎ' (fst (fst ρ)) (fst (fst w))) (snd (fst w)))
                   (px Y (λ ρ w q → PO (PA (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w)))) q
                                       (ǎ (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w))))
                                       (coeᶠ (hapΩ XΩ ρ w (snd (fst ρ))) (snd (fst w))))))
        (eC : FC' ≡ᶠ (λ ρ → FC ((s (fst (fst ρ)) , coeᶠ (hap X ρ) (snd (fst ρ))) , coeᶠ (hap Y ρ) (snd ρ))))
        (eCΩ : PC' ≡ᶠ px eC (λ ρ w → PC ((s (fst (fst ρ)) , coeᶠ (hap X ρ) (snd (fst ρ))) , coeᶠ (hap Y ρ) (snd ρ))
                                         ((š (fst (fst ρ)) (fst (fst w)) , coeᶠ (hapΩ XΩ ρ w (snd (fst ρ))) (snd (fst w)))
                                          , coeᶠ (hapΩ YΩ ρ w (snd ρ)) (snd w))))
        (eD : FD' ≡ᶠ (λ δ → FD (s δ)))
        (eDΩ : PD' ≡ᶠ px eD (λ δ w → PD (s δ) (š δ w)))
        (ed : (λ δ → coeᶠ (hap eD δ) (d' δ)) ≡ᶠ (λ δ → d (s δ)))
        (edΩ : coeTΩ {Xω = Δω} {P = λ δ w → PD (s δ) (š δ w)} ed
                     (λ δ w → coeᶠ (hapΩ eDΩ δ w (d' δ)) (ď' δ w))
               ≡ᶠ (λ δ w → ď (s δ) (š δ w)))
        (Wj : (λ ρ → coeᶠ (hap eC ρ) (Jstd (λ z r → FC' ((fst (fst ρ) , z) , r))
                                           (coeᶠ (hap e₀' (fst (fst ρ))) (d' (fst (fst ρ)))) (snd ρ)))
              ≡ᶠ (λ ρ → Jstd (λ z r → FC ((s (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀ (s (fst (fst ρ)))) (d (s (fst (fst ρ)))))
                             (coeᶠ (hap Y ρ) (snd ρ))))
      → coeTΩ {Xω = ΣΩ (ΣΩ Δω PA') (λ x w q → PO (PA' (fst x) (fst w)) q (ǎ' (fst x) (fst w)) (snd w))}
              {P = λ ρ w → PC ((s (fst (fst ρ)) , coeᶠ (hap X ρ) (snd (fst ρ))) , coeᶠ (hap Y ρ) (snd ρ))
                              ((š (fst (fst ρ)) (fst (fst w)) , coeᶠ (hapΩ XΩ ρ w (snd (fst ρ))) (snd (fst w)))
                               , coeᶠ (hapΩ YΩ ρ w (snd ρ)) (snd w))}
              Wj
              (λ ρ w → coeᶠ (hapΩ eCΩ ρ w _)
                 (JΩ (PA' (fst (fst ρ)) (fst (fst w))) (ǎ' (fst (fst ρ)) (fst (fst w)))
                     (λ z r → FC' ((fst (fst ρ) , z) , r))
                     (λ z ž r ř c → PC' ((fst (fst ρ) , z) , r) ((fst (fst w) , ž) , ř) c)
                     (coeᶠ (hapΩ e₀'Ω (fst (fst ρ)) (fst (fst w)) (d' (fst (fst ρ)))) (ď' (fst (fst ρ)) (fst (fst w))))
                     (snd ρ) (snd w)))
        ≡ᶠ (λ ρ w →
                JΩ (PA (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w))))
                   (ǎ (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w))))
                   (λ z r → FC ((s (fst (fst ρ)) , z) , r))
                   (λ z ž r ř c → PC ((s (fst (fst ρ)) , z) , r) ((š (fst (fst ρ)) (fst (fst w)) , ž) , ř) c)
                   (coeᶠ (hapΩ e₀Ω (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w))) (d (s (fst (fst ρ)))))
                         (ď (s (fst (fst ρ))) (š (fst (fst ρ)) (fst (fst w)))))
                   (coeᶠ (hap Y ρ) (snd ρ)) (coeᶠ (hapΩ YΩ ρ w (snd ρ)) (snd w)))
  JNΩ s š ǎ reflᶠ reflᶠ ď reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- The model, for a graph G with a composition cG, a family of worlds W
-- (at a fixed base), and an action of G's arrows on the worlds that is
-- strictly compatible with cG (actc, an outer equation).  At Yon H, with
-- worlds H y and the action u ↦ u y, and at any Fam Q, with worlds Q – y,
-- the action is evaluation and actc is reflᶠ (Omega, OmegaF below), so
-- what mentions actc computes away there: the lift of a composite is
-- ap (s y) ť ∙ š on the nose.

module OmegaG {Ob : Set} (G : Ob → Ob → Set) (cG : RCo.Comp Ob G) (W : Ob → Set)
              (act : (a b : Ob) → G a b → W a → W b)
              (actc : (a b d : Ob) (s : G b d) (t : G a b) (w : W a)
                    → act b d s (act a b t w) ≡ᶠ act a d (cG a b d s t) w) where

  open Syntax
  module I₂ = Interp G cG

  -- The lift of a composite: the lift of t, carried by s, followed by the
  -- lift of s.
  compΩ : {a b d : Ob} (s : G b d) (t : G a b) {ŵa : W a} {ŵb : W b} {ŵd : W d}
        → act a b t ŵa ≡ ŵb → act b d s ŵb ≡ ŵd → act a d (cG a b d s t) ŵa ≡ ŵd
  compΩ {a} {b} {d} s t {ŵa} {ŵd = ŵd} ť š =
    coeᶠ (apᶠ (λ v → v ≡ ŵd) (actc a b d s t ŵa)) (ap (act b d s) ť ∙ š)

  -- The hom predicate along object substitution.
  hsΩ : {X : Set} {Xω : X → Set} {fa ga fb gb : X → Ob} (pa : fa ≡ᶠ ga) (pb : fb ≡ᶠ gb)
        {ua : ObΩ W {Xω = Xω} fa} {va : ObΩ W {Xω = Xω} ga}
        {ub : ObΩ W {Xω = Xω} fb} {vb : ObΩ W {Xω = Xω} gb}
      → coeOΩ W pa ua ≡ᶠ va → coeOΩ W pb ub ≡ᶠ vb
      → (P : (λ x → G (fa x) (fb x)) ≡ᶠ (λ x → G (ga x) (gb x)))
      → _≡ᶠ_ {A = PredF Xω (λ x → G (fa x) (fb x))}
             (λ x w u → act (fa x) (fb x) u (ua x w) ≡ ub x w) (px P (λ x w u → act (ga x) (gb x) u (va x w) ≡ vb x w))
  hsΩ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Composition, under a conversion of each factor, and under
  -- substitution.
  ·CΩ : {X : Set} {Xω : X → Set} {fa fb fc : X → Ob}
        (ua : ObΩ W {Xω = Xω} fa) (ub : ObΩ W {Xω = Xω} fb) (uc : ObΩ W {Xω = Xω} fc)
        {s s' : (x : X) → G (fb x) (fc x)} (S : s ≡ᶠ s')
        {š : TmΩ Xω (λ x w u → act (fb x) (fc x) u (ub x w) ≡ uc x w) s}
        {š' : TmΩ Xω (λ x w u → act (fb x) (fc x) u (ub x w) ≡ uc x w) s'}
        (SΩ : coeTΩ {Xω = Xω} {P = λ x w u → act (fb x) (fc x) u (ub x w) ≡ uc x w} S š ≡ᶠ š')
        {t t' : (x : X) → G (fa x) (fb x)} (T : t ≡ᶠ t')
        {ť : TmΩ Xω (λ x w u → act (fa x) (fb x) u (ua x w) ≡ ub x w) t}
        {ť' : TmΩ Xω (λ x w u → act (fa x) (fb x) u (ua x w) ≡ ub x w) t'}
        (TΩ : coeTΩ {Xω = Xω} {P = λ x w u → act (fa x) (fb x) u (ua x w) ≡ ub x w} T ť ≡ᶠ ť')
        (Wc : (λ γ → cG (fa γ) (fb γ) (fc γ) (s γ) (t γ))
              ≡ᶠ (λ γ → cG (fa γ) (fb γ) (fc γ) (s' γ) (t' γ)))
      → coeTΩ {Xω = Xω} {P = λ x w u → act (fa x) (fc x) u (ua x w) ≡ uc x w} Wc
              (λ x w → compΩ (s x) (t x) (ť x w) (š x w))
        ≡ᶠ (λ x w → compΩ (s' x) (t' x) (ť' x w) (š' x w))
  ·CΩ ua ub uc reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ·[]Ω : {X : Set} {Xω : X → Set} {fa ga fb gb fc gc : X → Ob}
         (pa : fa ≡ᶠ ga) (pb : fb ≡ᶠ gb) (pc : fc ≡ᶠ gc)
         {ua : ObΩ W {Xω = Xω} fa} {va : ObΩ W {Xω = Xω} ga}
         {ub : ObΩ W {Xω = Xω} fb} {vb : ObΩ W {Xω = Xω} gb}
         {uc : ObΩ W {Xω = Xω} fc} {vc : ObΩ W {Xω = Xω} gc}
         (Ua : coeOΩ W pa ua ≡ᶠ va) (Ub : coeOΩ W pb ub ≡ᶠ vb) (Uc : coeOΩ W pc uc ≡ᶠ vc)
         (Hab : (λ x → G (fa x) (fb x)) ≡ᶠ (λ x → G (ga x) (gb x)))
         (Hbc : (λ x → G (fb x) (fc x)) ≡ᶠ (λ x → G (gb x) (gc x)))
         (Hac : (λ x → G (fa x) (fc x)) ≡ᶠ (λ x → G (ga x) (gc x)))
         {s : (x : X) → G (fb x) (fc x)} (š : TmΩ Xω (λ x w u → act (fb x) (fc x) u (ub x w) ≡ uc x w) s)
         {t : (x : X) → G (fa x) (fb x)} (ť : TmΩ Xω (λ x w u → act (fa x) (fb x) u (ua x w) ≡ ub x w) t)
         (Wc : (λ γ → cG (fa γ) (fb γ) (fc γ) (s γ) (t γ))
               ≡ᶠ (λ γ → coeᶠ (hap (symᶠ Hac) γ)
                              (cG (ga γ) (gb γ) (gc γ) (coeᶠ (hap Hbc γ) (s γ)) (coeᶠ (hap Hab γ) (t γ)))))
       → coeTΩ {Xω = Xω} {P = λ x w u → act (fa x) (fc x) u (ua x w) ≡ uc x w} Wc
               (λ x w → compΩ (s x) (t x) (ť x w) (š x w))
         ≡ᶠ (λ x w → coeᶠ (hapΩ (symΩ Hac {PA = λ x' w' u → act (fa x') (fc x') u (ua x' w') ≡ uc x' w'}
                                          {PB = λ x' w' u → act (ga x') (gc x') u (va x' w') ≡ vc x' w'}
                                          (hsΩ pa pc Ua Uc Hac)) x w
                                 (cG (ga x) (gb x) (gc x) (coeᶠ (hap Hbc x) (s x)) (coeᶠ (hap Hab x) (t x))))
                           (compΩ (coeᶠ (hap Hbc x) (s x)) (coeᶠ (hap Hab x) (t x))
                                  (coeᶠ (hapΩ (hsΩ pa pb Ua Ub Hab) x w (t x)) (ť x w))
                                  (coeᶠ (hapΩ (hsΩ pb pc Ub Uc Hbc) x w (s x)) (š x w))))
  ·[]Ω reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ š ť reflᶠ = reflᶠ

  ΩC  : (Γ : Con) → I₂.⟦ Γ ⟧C → Set
  ΩT  : {Γ : Con} (A : Ty Γ) {γ : I₂.⟦ Γ ⟧C} → ΩC Γ γ → I₂.⟦ A ⟧T γ → Set
  Ωo  : {Γ : Con} (x : Obj Γ) {γ : I₂.⟦ Γ ⟧C} → ΩC Γ γ → W (I₂.⟦ x ⟧o γ)
  ΩS  : {Δ Γ : Con} (σ : Sub Δ Γ) {δ : I₂.⟦ Δ ⟧C} → ΩC Δ δ → ΩC Γ (I₂.⟦ σ ⟧S δ)
  Ωt  : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γ : I₂.⟦ Γ ⟧C} (ω : ΩC Γ γ) → ΩT A ω (I₂.⟦ t ⟧t γ)

  ΩoL : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ)
      → coeOΩ W {Xω = ΩC Δ} (I₂.oL x σ) (λ δ ω → Ωo x (ΩS σ ω)) ≡ᶠ (λ δ ω → Ωo (x [ σ ]o) ω)
  Ω≈  : {Γ : Con} {A B : Ty Γ} (e : A ≈ B)
      → _≡ᶠ_ {A = PredF (ΩC Γ) I₂.⟦ A ⟧T} (λ γ ω → ΩT A ω) (px I₂.⟦ e ⟧≈ (λ γ ω → ΩT B ω))
  Ω≈s : {Δ Γ : Con} {σ τ : Sub Δ Γ} (e : σ ≈s τ)
      → coeSΩ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ e ⟧≈s (λ δ ω → ΩS σ ω) ≡ᶠ (λ δ ω → ΩS τ ω)
  Ω≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (e : s ≈t t)
      → coeTΩ {Xω = ΩC Γ} {P = λ γ ω → ΩT A ω} I₂.⟦ e ⟧≈t (λ γ ω → Ωt s ω) ≡ᶠ (λ γ ω → Ωt t ω)

  ΩC ε γ       = ⊤
  ΩC (Γ ▷ A) γ = ΣΩ (ΩC Γ) (λ γ ω → ΩT A ω) γ
  ΩC (Γ ▷o) γ  = ΣΩ (ΩC Γ) (λ γ ω o → W o) γ

  ΩT (hom a b) {γ} ω u      = act (I₂.⟦ a ⟧o γ) (I₂.⟦ b ⟧o γ) u (Ωo a ω) ≡ Ωo b ω
  ΩT (Id A s t) ω p         = PO (ΩT A ω) p (Ωt s ω) (Ωt t ω)
  ΩT (IdV A a) ω q          = PO (ΩT A (fst ω)) q (Ωt a (fst ω)) (snd ω)
  ΩT (Π A B) {γ} ω f        = (a : I₂.⟦ A ⟧T γ) (ǎ : ΩT A ω a) → ΩT B {γ , a} (ω , ǎ) (f a)
  ΩT (Πo B) {γ} ω f         = (o : Ob) (ô : W o) → ΩT B {γ , o} (ω , ô) (f o)
  ΩT (A [ σ ]T) ω a         = ΩT A (ΩS σ ω) a

  Ωo oz ω       = snd ω
  Ωo (os x) ω   = Ωo x (fst ω)
  Ωo (oso x) ω  = Ωo x (fst ω)

  ΩS id ω         = ω
  ΩS ε ω          = tt
  ΩS (σ ∘ τ) ω    = ΩS σ (ΩS τ ω)
  ΩS wk ω         = fst ω
  ΩS wko ω        = fst ω
  ΩS (σ , t) ω    = ΩS σ ω , Ωt t ω
  ΩS (σ ,o a) ω   = ΩS σ ω , Ωo a ω
  ΩS (σ ↑) ω      = ΩS σ (fst ω) , snd ω
  ΩS (σ ↑o) ω     = ΩS σ (fst ω) , snd ω
  ΩS (reflV a) ω  = (ω , Ωt a ω) , refl

  Ωt vz ω            = snd ω
  Ωt (t [ σ ]t) ω    = Ωt t (ΩS σ ω)
  Ωt (lam t) ω       = λ a ǎ → Ωt t (ω , ǎ)
  Ωt (unlam t) ω     = Ωt t (fst ω) _ (snd ω)
  Ωt (lamo t) ω      = λ o ô → Ωt t (ω , ô)
  Ωt (unlamo t) ω    = Ωt t (fst ω) _ (snd ω)
  Ωt (rfl a) ω       = refl
  Ωt (Jc {A = A} {a = a} C {D} eD d) {γ} ω =
    JΩ (ΩT A (fst (fst ω))) (Ωt a (fst (fst ω)))
       (λ z r → I₂.⟦ C ⟧T ((fst (fst γ) , z) , r))
       (λ z ž r ř c → ΩT C {(fst (fst γ) , z) , r} ((fst (fst ω) , ž) , ř) c)
       -- the base case at C's own predicate at reflV a, written reduced,
       -- so that the call is on C (as Interp's Jc clause does)
       (coeᶠ (hapΩ {P = λ x w → ΩT D w}
                   {P' = px I₂.⟦ eD ⟧≈ (λ x w → ΩT C {(x , I₂.⟦ a ⟧t x) , refl} ((w , Ωt a w) , refl))}
                   (Ω≈ eD) (fst (fst γ)) (fst (fst ω)) (I₂.⟦ d ⟧t (fst (fst γ))))
             (Ωt d (fst (fst ω))))
       (snd γ) (snd ω)
  Ωt (coe e t) {γ} ω = coeᶠ (hapΩ (Ω≈ e) γ ω (I₂.⟦ t ⟧t γ)) (Ωt t ω)
  Ωt (s · t) {γ} ω   = compΩ (I₂.⟦ s ⟧t γ) (I₂.⟦ t ⟧t γ) (Ωt t ω) (Ωt s ω)

  ΩoL x id                  = reflᶠ
  ΩoL x (_∘_ {Δ = Δ} {Θ} σ τ) =
    oTrΩ W {Yω = ΩC Θ} {Xω = ΩC Δ} I₂.⟦ τ ⟧S (λ δ ω → ΩS τ ω) (I₂.oL x σ) (I₂.oL (x [ σ ]o) τ)
         (ΩoL x σ) (ΩoL (x [ σ ]o) τ)
  ΩoL x wk                  = reflᶠ
  ΩoL x wko                 = reflᶠ
  ΩoL (os x) (σ , t)        = ΩoL x σ
  ΩoL oz (σ ,o a)           = reflᶠ
  ΩoL (oso x) (σ ,o a)      = ΩoL x σ
  ΩoL (os x) (_↑ {Δ = Δ} {A = A} σ) =
    oApΩ W {Yω = ΩC (Δ ▷ A [ σ ]T)} {Xω = ΩC Δ} fst (λ _ w → fst w) (I₂.oL x σ) (ΩoL x σ)
  ΩoL oz (σ ↑o)             = reflᶠ
  ΩoL (oso x) (_↑o {Δ = Δ} σ) =
    oApΩ W {Yω = ΩC (Δ ▷o)} {Xω = ΩC Δ} fst (λ _ w → fst w) (I₂.oL x σ) (ΩoL x σ)
  ΩoL (os (os x)) (reflV a) = reflᶠ

  Ω≈ refl≈          = reflᶠ
  Ω≈ (sym≈ e)       = symΩ I₂.⟦ e ⟧≈ (Ω≈ e)
  Ω≈ (tr≈ {A = A} {B} {C} e e') =
    trΩ I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈ {PA = λ γ ω → ΩT A ω} {PB = λ γ ω → ΩT B ω} {PC = λ γ ω → ΩT C ω} (Ω≈ e) (Ω≈ e')
  Ω≈ ([]≈ {A = A} {B} {σ} e) =
    subΩ I₂.⟦ σ ⟧S (λ δ ω → ΩS σ ω) I₂.⟦ e ⟧≈ {PA = λ γ ω → ΩT A ω} {PB = λ γ ω → ΩT B ω} (Ω≈ e)
  Ω≈ ([≈s] {A = A} e) = sΩ I₂.⟦ A ⟧T (λ γ ω → ΩT A ω) I₂.⟦ e ⟧≈s (Ω≈s e)
  Ω≈ [id]           = reflᶠ
  Ω≈ [∘]            = reflᶠ
  Ω≈ (hom[] {a = a} {b} {σ}) =
    hsΩ (I₂.oL a σ) (I₂.oL b σ) (ΩoL a σ) (ΩoL b σ) (I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈)
  Ω≈ Id[]           = reflᶠ
  Ω≈ IdV[]          = reflᶠ
  Ω≈ Π[]            = reflᶠ
  Ω≈ Πo[]           = reflᶠ
  Ω≈ IdV↑           = reflᶠ
  Ω≈ (IdC e es et)  = lazyᶠ (IdCΩ I₂.⟦ e ⟧≈ (Ω≈ e) I₂.⟦ es ⟧≈t (Ω≈t es) I₂.⟦ et ⟧≈t (Ω≈t et) I₂.⟦ IdC e es et ⟧≈)
  Ω≈ (ΠC {A = A} {A'} {B} {B'} d e) =
    ΠCΩ I₂.⟦ d ⟧≈ {PA = λ γ ω → ΩT A ω} {PA' = λ γ ω → ΩT A' ω} (Ω≈ d)
        (subΩ I₂.⟦ wk {A = A} ⟧S (λ δ ω → ΩS (wk {A = A}) ω) I₂.⟦ d ⟧≈
              {PA = λ γ ω → ΩT A ω} {PB = λ γ ω → ΩT A' ω} (Ω≈ d))
        I₂.⟦ e ⟧≈ {PB = λ xa ω → ΩT B ω} {PB' = λ xa ω → ΩT B' ω} (Ω≈ e)
        I₂.⟦ ΠC d e ⟧≈
  Ω≈ (ΠoC {Γ} {B} {B'} e) =
    ΠoCΩ W {Xω = ΩC Γ} I₂.⟦ e ⟧≈ {PB = λ xo ω → ΩT B ω} {PB' = λ xo ω → ΩT B' ω} (Ω≈ e)

  Ω≈s refl≈s        = reflᶠ
  Ω≈s (sym≈s {Δ} {Γ} e) = symSΩ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ e ⟧≈s (Ω≈s e)
  Ω≈s (tr≈s {Δ} {Γ} e e') = trSΩ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ e ⟧≈s I₂.⟦ e' ⟧≈s (Ω≈s e) (Ω≈s e')
  Ω≈s (∘C {Γ} {Δ} {Θ} e e') =
    ∘CΩ {Xω = ΩC Θ} {Yω = ΩC Δ} {Zω = ΩC Γ} I₂.⟦ e ⟧≈s (Ω≈s e) I₂.⟦ e' ⟧≈s (Ω≈s e') I₂.⟦ ∘C e e' ⟧≈s
  Ω≈s id∘           = reflᶠ
  Ω≈s ∘id           = reflᶠ
  Ω≈s ∘∘            = reflᶠ
  Ω≈s wk∘,          = reflᶠ
  Ω≈s wko∘,o        = reflᶠ
  Ω≈s ,∘            = reflᶠ
  Ω≈s (,o∘ {Γ} {Δ} {Θ} {σ = σ} {a} {τ}) =
    ,o∘Ω W {Xω = ΩC Θ} {Yω = ΩC Γ} (λ γ → I₂.⟦ σ ⟧S (I₂.⟦ τ ⟧S γ)) (λ θ ω → ΩS σ (ΩS τ ω))
         (I₂.oL a τ) (ΩoL a τ)
  Ω≈s η             = reflᶠ
  Ω≈s ηo            = reflᶠ
  Ω≈s εη            = reflᶠ
  Ω≈s (,C {Γ} {Δ} {A = A} e et) =
    lazyᶠ (,CΩ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ A ⟧T (λ γ ω → ΩT A ω) I₂.⟦ e ⟧≈s (Ω≈s e)
               I₂.⟦ et ⟧≈t (Ω≈t et) I₂.⟦ ,C {A = A} e et ⟧≈s)
  Ω≈s (,oC {Γ} {Δ} {a = a} e) = ,oCΩ W {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ e ⟧≈s (Ω≈s e) (λ δ ω → Ωo a ω)
  Ω≈s ↑-def         = reflᶠ
  Ω≈s ↑o-def        = reflᶠ
  Ω≈s (reflV≈ {Γ} {a = a} E) =
    reflVΩ {Xω = ΩC Γ} I₂.⟦ a ⟧t (λ γ ω → Ωt a ω) I₂.⟦ E ⟧≈ (Ω≈ E) I₂.⟦ reflV≈ {a = a} E ⟧≈s

  Ω≈t refl≈t        = reflᶠ
  Ω≈t (sym≈t {Γ} {A} e) = symTΩ {Xω = ΩC Γ} {P = λ γ ω → ΩT A ω} I₂.⟦ e ⟧≈t (Ω≈t e)
  Ω≈t (tr≈t {Γ} {A} e e') = trTΩ {Xω = ΩC Γ} {P = λ γ ω → ΩT A ω} I₂.⟦ e ⟧≈t I₂.⟦ e' ⟧≈t (Ω≈t e) (Ω≈t e')
  Ω≈t (coe-irr {Γ} {A} {B} e e' {t}) =
    coeIrrΩ {Xω = ΩC Γ} I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈ {PB = λ γ ω → ΩT B ω} {PA = λ γ ω → ΩT A ω} (Ω≈ e) (Ω≈ e')
            (λ γ ω → Ωt t ω) I₂.⟦ coe-irr e e' {t} ⟧≈t
  Ω≈t coe-refl      = reflᶠ
  Ω≈t (coe-coe {Γ} {A} {B} {C} {e} {e'} {t}) =
    coeCoeΩ {Xω = ΩC Γ} I₂.⟦ e ⟧≈ I₂.⟦ e' ⟧≈ {PC = λ γ ω → ΩT C ω} {PB = λ γ ω → ΩT B ω} {PA = λ γ ω → ΩT A ω}
            (Ω≈ e) (Ω≈ e') (λ γ ω → Ωt t ω) I₂.⟦ coe-coe {e = e} {e'} {t} ⟧≈t
  Ω≈t (coeC {Γ} {A} {B} {e} e') =
    coeCΩ {Xω = ΩC Γ} I₂.⟦ e ⟧≈ {PA = λ γ ω → ΩT A ω} {PB = λ γ ω → ΩT B ω} (Ω≈ e) I₂.⟦ e' ⟧≈t (Ω≈t e')
  Ω≈t ([]tC {Γ} {Δ} {A} {σ = σ} e) =
    []tCΩ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ σ ⟧S (λ δ ω → ΩS σ ω) {P = λ γ ω → ΩT A ω} I₂.⟦ e ⟧≈t (Ω≈t e)
  Ω≈t ([≈s]t {Γ} {Δ} {A} {t} e) =
    subtΩ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ A ⟧T (λ γ ω → ΩT A ω) I₂.⟦ t ⟧t (λ γ ω → Ωt t ω)
          I₂.⟦ e ⟧≈s (Ω≈s e) I₂.⟦ [≈s]t {A = A} {t} e ⟧≈t
  Ω≈t [id]t         = reflᶠ
  Ω≈t [∘]t          = reflᶠ
  Ω≈t vz[,]         = reflᶠ
  Ω≈t (coe[] {Γ} {Δ} {A} {B} {e} {t} {σ}) =
    coe[]Ω {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ σ ⟧S (λ δ ω → ΩS σ ω) I₂.⟦ e ⟧≈
           {PB = λ γ ω → ΩT B ω} {PA = λ γ ω → ΩT A ω} (Ω≈ e) (λ γ ω → Ωt t ω) I₂.⟦ coe[] {e = e} {t} {σ} ⟧≈t
  Ω≈t (·[] {Γ} {Δ} {a} {b} {c} {s} {t} {σ}) =
    ·[]Ω {Xω = ΩC Δ} (I₂.oL a σ) (I₂.oL b σ) (I₂.oL c σ) (ΩoL a σ) (ΩoL b σ) (ΩoL c σ)
         I₂.⟦ hom[] {a = a} {b} {σ} ⟧≈ I₂.⟦ hom[] {a = b} {c} {σ} ⟧≈ I₂.⟦ hom[] {a = a} {c} {σ} ⟧≈
         (λ δ ω → Ωt s (ΩS σ ω)) (λ δ ω → Ωt t (ΩS σ ω))
         I₂.⟦ ·[] {a = a} {b} {c} {s} {t} {σ} ⟧≈t
  Ω≈t (·C {Γ} {a} {b} {c} e e') =
    ·CΩ {Xω = ΩC Γ} (λ γ ω → Ωo a ω) (λ γ ω → Ωo b ω) (λ γ ω → Ωo c ω)
        I₂.⟦ e ⟧≈t (Ω≈t e) I₂.⟦ e' ⟧≈t (Ω≈t e') I₂.⟦ ·C e e' ⟧≈t
  Ω≈t rfl[]         = reflᶠ
  Ω≈t Jcβ           = reflᶠ
  Ω≈t (JN {Γ} {Δ} {A} {a} {C} {D} {e₀} {d} {A'} {a'} {C'} {D'} {e₀'} {d'} {σ} eA ea X Y eC eD ed) =
    JNΩ {Δω = ΩC Δ} {Γω = ΩC Γ} I₂.⟦ σ ⟧S (λ δ ω → ΩS σ ω)
        {FA = I₂.⟦ A ⟧T} {PA = λ γ ω → ΩT A ω} (λ γ ω → Ωt a ω)
        {FC = I₂.⟦ C ⟧T} {PC = λ ρ ω → ΩT C ω}
        {FD = I₂.⟦ D ⟧T} {PD = λ γ ω → ΩT D ω}
        I₂.⟦ e₀ ⟧≈ (Ω≈ e₀) (λ γ ω → Ωt d ω)
        {FA' = I₂.⟦ A' ⟧T} {PA' = λ δ ω → ΩT A' ω}
        {a' = I₂.⟦ a' ⟧t} {ǎ' = λ δ ω → Ωt a' ω}
        {FC' = I₂.⟦ C' ⟧T} {PC' = λ ρ ω → ΩT C' ω}
        {FD' = I₂.⟦ D' ⟧T} {PD' = λ δ ω → ΩT D' ω}
        I₂.⟦ e₀' ⟧≈ (Ω≈ e₀') {d' = I₂.⟦ d' ⟧t} {ď' = λ δ ω → Ωt d' ω}
        I₂.⟦ eA ⟧≈ (Ω≈ eA) I₂.⟦ ea ⟧≈t (Ω≈t ea)
        I₂.⟦ X ⟧≈ (Ω≈ X) I₂.⟦ Y ⟧≈ (Ω≈ Y)
        I₂.⟦ eC ⟧≈ (Ω≈ eC) I₂.⟦ eD ⟧≈ (Ω≈ eD) I₂.⟦ ed ⟧≈t (Ω≈t ed)
        I₂.⟦ JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed ⟧≈t
  Ω≈t (rflC {Γ} {A} {B} e p) =
    rflCΩ {Xω = ΩC Γ} I₂.⟦ e ⟧≈ {PA = λ γ ω → ΩT A ω} {PB = λ γ ω → ΩT B ω} (Ω≈ e) I₂.⟦ p ⟧≈t (Ω≈t p)
          I₂.⟦ IdC e p p ⟧≈ I₂.⟦ rflC e p ⟧≈t
  Ω≈t unlam-lam     = reflᶠ
  Ω≈t lam-unlam     = reflᶠ
  Ω≈t unlamo-lamo   = reflᶠ
  Ω≈t lamo-unlamo   = reflᶠ
  Ω≈t lam[]         = reflᶠ
  Ω≈t lamo[]        = reflᶠ
  Ω≈t unlam[]       = reflᶠ
  Ω≈t unlamo[]      = reflᶠ
  Ω≈t (unlam-ΠC {Γ} {A} {A'} {B} {B'} d e e' {s}) =
    unlamΠCΩ {Xω = ΩC Γ} I₂.⟦ d ⟧≈ {PA' = λ γ ω → ΩT A' ω} {PA = λ γ ω → ΩT A ω} (Ω≈ d)
      (subΩ I₂.⟦ wk {A = A} ⟧S (λ δ ω → ΩS (wk {A = A}) ω) I₂.⟦ d ⟧≈
            {PA = λ γ ω → ΩT A ω} {PB = λ γ ω → ΩT A' ω} (Ω≈ d))
      (subΩ I₂.⟦ wk {A = A'} ⟧S (λ δ ω → ΩS (wk {A = A'}) ω) I₂.⟦ sym≈ d ⟧≈
            {PA = λ γ ω → ΩT A' ω} {PB = λ γ ω → ΩT A ω} (symΩ I₂.⟦ d ⟧≈ (Ω≈ d)))
      I₂.⟦ e ⟧≈ {PB' = λ xa ω → ΩT B' ω} {PB = λ xa ω → ΩT B ω} (Ω≈ e)
      I₂.⟦ e' ⟧≈ (Ω≈ e') I₂.⟦ ΠC d e ⟧≈ (λ γ ω → Ωt s ω)
      I₂.⟦ unlam-ΠC d e e' {s} ⟧≈t
  Ω≈t (unlamo-ΠoC {Γ} {B} {B'} e {s}) =
    unlamoΠoCΩ W {Xω = ΩC Γ} I₂.⟦ e ⟧≈ {PB' = λ xo ω → ΩT B' ω} {PB = λ xo ω → ΩT B ω} (Ω≈ e)
               (λ γ ω → Ωt s ω) I₂.⟦ unlamo-ΠoC e {s} ⟧≈t
  Ω≈t (lamC {Γ} {A} {B} e) =
    lamCΩ {Xω = ΩC Γ} {PA = λ γ ω → ΩT A ω} {PB = λ xa ω → ΩT B ω} I₂.⟦ e ⟧≈t (Ω≈t e)
  Ω≈t (unlamC {Γ} {A} {B} e) =
    unlamCΩ {Xω = ΩC Γ} {PA = λ γ ω → ΩT A ω} {PB = λ xa ω → ΩT B ω} I₂.⟦ e ⟧≈t (Ω≈t e)
  Ω≈t (lamoC {Γ} {B} e) =
    lamoCΩ W {Xω = ΩC Γ} {PB = λ xo ω → ΩT B ω} I₂.⟦ e ⟧≈t (Ω≈t e)
  Ω≈t (unlamoC {Γ} {B} e) =
    unlamoCΩ W {Xω = ΩC Γ} {PB = λ xo ω → ΩT B ω} I₂.⟦ e ⟧≈t (Ω≈t e)

------------------------------------------------------------------------
-- The instances.

-- At Yon H, with the worlds H y of a base world y : Ob.  The graph and
-- its composition are spelled as Syntax.RelationalModel's and
-- Evaluation.EvaluationRelation's strict side spells them (RCo.Yon Ob H), so
-- that the interpretations are shared.
module Omega {Ob : Set} (H : Ob → Ob → Set) (y : Ob) =
  OmegaG {Ob} (RCo.Yon Ob H) (RCo.famcomp Ob (RCo.YonP Ob H)) (H y) (λ a b u → u y) (λ a b d s t w → reflᶠ)

-- At a family graph Fam Q, Q : Ob → Ob' → Set, with the worlds Q – y of
-- a base world y : Ob' (the explicit oracle's strict targets).  At
-- Q := YonP H it is Omega H y, up to unfolding Yon and YonP (OmegaF-Yon).
module OmegaF {Ob Ob' : Set} (Q : Ob → Ob' → Set) (y : Ob') =
  OmegaG {Ob} (RCo.Fam Ob Q) (RCo.famcomp Ob Q) (λ o → Q o y) (λ a b u → u y) (λ a b d s t w → reflᶠ)
