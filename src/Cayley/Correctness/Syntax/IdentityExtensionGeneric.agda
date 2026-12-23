{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Predicates that say when an element of a relational model over the
-- diagonal is reflexive, and the lemma that each conversion of the language
-- needs about them.
--
-- At the identity data the relational model (Syntax.RelationalModel) relates
-- two copies of one interpretation.  Identity extension
-- (Syntax.IdentityExtension) is proved through a third, unary layer over the
-- diagonal: for a point x, a relational point xᵣ : Xᵣ x x, and evidence
-- xₑ : Xₑ x xᵣ that xᵣ is reflexivity, a type gives a predicate E on the
-- diagonal of its relation,
--
--   EvF Xᵣ Xₑ R = (x : X) (xᵣ : Xᵣ x x) → Xₑ x xᵣ
--                 → (a : F x) → R x x xᵣ a a → Set,
--
-- "aᵣ is reflexivity at a".  Here are the notions over such predicates (ex,
-- hapE; SubE, TmE, ObE and their coercions; ΣE, ΣEo for context extensions;
-- POE, the identity level; JE, J with the evidence) and the generic lemmas
-- for the conversions of Syntax.Base.
--
-- The lemmas are those of Syntax.RelationalModel, one level up: each states
-- an outer equality of whole evidence families (functions of the point, the
-- relational point and the evidence), over Interp's and
-- Syntax.RelationalModel's equalities, and is proved by matching all of them
-- on reflᶠ (outer K): first the components' equalities (Interp's,
-- Syntax.RelationalModel's, then the evidence's), then the composite
-- equalities that Interp and Syntax.RelationalModel assign to the
-- conversion, which are taken as arguments.  So no congruence needs function
-- extensionality for outer equality, as in Syntax.RelationalModel.
------------------------------------------------------------------------

module Cayley.Correctness.Syntax.IdentityExtensionGeneric where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel

------------------------------------------------------------------------
-- Evidence over the diagonal.  The relation of points Xᵣ is an explicit
-- argument of every type former below: it occurs only at the diagonal
-- (Xᵣ x x), from which it cannot be inferred.

-- Predicates on the diagonal of a relational family, over evidence of
-- points.  A record, so that its indices are solved by injectivity (as a
-- Π-type it would be unfolded, and its relations met only at the
-- diagonal, which is not a pattern).
record EvF {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {F : X → Set} (R : RelF Xᵣ F F) : Set₁ where
  constructor evf
  field ape : (x : X) (xᵣ : Xᵣ x x) → Xₑ x xᵣ → (a : F x) → R x x xᵣ a a → Set
open EvF public

-- Reindexing along outer equalities of the family and of its relation.
ex : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {F G : X → Set}
     {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} (p : F ≡ᶠ G) → RA ≡ᶠ rx p p RB → EvF Xᵣ Xₑ RB → EvF Xᵣ Xₑ RA
-- (By a copattern, so that a partial application is neutral and is
-- compared by its arguments.)
ape (ex p pᵣ E) x xᵣ xₑ a aᵣ = ape E x xᵣ xₑ (coeᶠ (hap p x) a) (coeᶠ (hap5 pᵣ x x xᵣ a a) aᵣ)

hapE : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {F : X → Set} {R : RelF Xᵣ F F}
       {E E' : EvF Xᵣ Xₑ R} → E ≡ᶠ E' → (x : X) (xᵣ : Xᵣ x x) (xₑ : Xₑ x xᵣ) (a : F x) (aᵣ : R x x xᵣ a a)
     → ape E x xᵣ xₑ a aᵣ ≡ᶠ ape E' x xᵣ xₑ a aᵣ
hapE reflᶠ x xᵣ xₑ a aᵣ = reflᶠ

-- Evidence of maps of points, of values, and of object paths, and their
-- transport along outer equalities of the underlying data.
SubE : {X Y : Set} (Xᵣ : X → X → Set) (Yᵣ : Y → Y → Set) (Xₑ : (x : X) → Xᵣ x x → Set) (Yₑ : (y : Y) → Yᵣ y y → Set)
       (f : X → Y) → SubR Xᵣ Yᵣ f f → Set
SubE {X} {Y} Xᵣ Yᵣ Xₑ Yₑ f fᵣ = (x : X) (xᵣ : Xᵣ x x) → Xₑ x xᵣ → Yₑ (f x) (fᵣ x x xᵣ)

coeSE : {X Y : Set} {Xᵣ : X → X → Set} {Yᵣ : Y → Y → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {Yₑ : (y : Y) → Yᵣ y y → Set}
        {f g : X → Y} {fᵣ : SubR Xᵣ Yᵣ f f} {gᵣ : SubR Xᵣ Yᵣ g g}
        (p : f ≡ᶠ g) → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} p p fᵣ ≡ᶠ gᵣ → SubE Xᵣ Yᵣ Xₑ Yₑ f fᵣ → SubE Xᵣ Yᵣ Xₑ Yₑ g gᵣ
coeSE reflᶠ reflᶠ h = h

TmE : {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {F : X → Set} {R : RelF Xᵣ F F}
    → EvF Xᵣ Xₑ R → (s : (x : X) → F x) → TmR Xᵣ R s s → Set
TmE {X} Xᵣ Xₑ E s sᵣ = (x : X) (xᵣ : Xᵣ x x) (xₑ : Xₑ x xᵣ) → ape E x xᵣ xₑ (s x) (sᵣ x x xᵣ)

coeTE : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {F : X → Set} {R : RelF Xᵣ F F} {E : EvF Xᵣ Xₑ R}
        {s t : (x : X) → F x} {sᵣ : TmR Xᵣ R s s} {tᵣ : TmR Xᵣ R t t}
        (S : s ≡ᶠ t) → coeT {Xᵣ = Xᵣ} {R = R} S S sᵣ ≡ᶠ tᵣ → TmE Xᵣ Xₑ E s sᵣ → TmE Xᵣ Xₑ E t tᵣ
coeTE reflᶠ reflᶠ h = h

ObE : {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {O : Set} {f : X → O} → ObR {Xᵣ = Xᵣ} f f → Set
ObE {X} Xᵣ Xₑ u = (x : X) (xᵣ : Xᵣ x x) → Xₑ x xᵣ → u x x xᵣ ≡ refl

coeOE : {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {O : Set} {f g : X → O}
        {u : ObR {Xᵣ = Xᵣ} f f} {v : ObR {Xᵣ = Xᵣ} g g}
        (p : f ≡ᶠ g) → coeO p p u ≡ᶠ v → ObE Xᵣ Xₑ u → ObE Xᵣ Xₑ v
coeOE reflᶠ reflᶠ h = h

-- Evidence at a context extension, by a type and by an object.
ΣE : {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {F : X → Set} {R : RelF Xᵣ F F}
   → EvF Xᵣ Xₑ R → (y : Σ X F) → ΣR Xᵣ R y y → Set
ΣE Xᵣ Xₑ E y yᵣ = Σ (Xₑ (fst y) (fst yᵣ)) (λ xₑ → ape E (fst y) (fst yᵣ) xₑ (snd y) (snd yᵣ))

ΣEo : {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {O : Set}
    → (y : Σ X (λ _ → O)) → ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂) y y → Set
ΣEo Xᵣ Xₑ y yᵣ = Σ (Xₑ (fst y) (fst yᵣ)) (λ _ → snd yᵣ ≡ refl)

-- The identity level: paths over a path and a relational path over it,
-- in a predicate on the diagonal.
POE : {A : Set} (R : A → A → Set) (Q : (a : A) → R a a → Set) {s t : A} {sᵣ : R s s} {tᵣ : R t t}
      (p : s ≡ t) → PathOver2 R p p sᵣ tᵣ → Q s sᵣ → Q t tᵣ → Set
POE R Q refl refl es et = es ≡ et

-- J on the based path space of the diagonal, with the evidence: on the
-- path, the relational path over it, and the evidence path over both.
JE : {A : Set} (R : A → A → Set) (Q : (a : A) → R a a → Set) {s : A} {sᵣ : R s s} (es : Q s sᵣ)
     (C : (z : A) → s ≡ z → Set)
     (Cᵣ : (z₁ z₂ : A) (zᵣ : R z₁ z₂) (q₁ : s ≡ z₁) (q₂ : s ≡ z₂) → PathOver2 R q₁ q₂ sᵣ zᵣ → C z₁ q₁ → C z₂ q₂ → Set)
     (M : (z : A) (zᵣ : R z z) (ez : Q z zᵣ) (q : s ≡ z) (qᵣ : PathOver2 R q q sᵣ zᵣ) → POE R Q q qᵣ es ez
        → (c : C z q) → Cᵣ z z zᵣ q q qᵣ c c → Set)
     {d : C s refl} {dᵣ : Cᵣ s s sᵣ refl refl refl d d} (dₑ : M s sᵣ es refl refl refl d dᵣ)
     {z : A} {zᵣ : R z z} (ez : Q z zᵣ) (q : s ≡ z) (qᵣ : PathOver2 R q q sᵣ zᵣ) (eq : POE R Q q qᵣ es ez)
   → M z zᵣ ez q qᵣ eq (Jstd C d q) (JR R sᵣ C C Cᵣ dᵣ q q qᵣ)
JE R Q es C Cᵣ M dₑ ez refl refl refl = dₑ

------------------------------------------------------------------------
-- The evidence families of the type formers (by copatterns, so that they
-- are compared by their arguments).

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  -- Along a map of points.
  subF : {Y : Set} {Yᵣ : Y → Y → Set} {Yₑ : (y : Y) → Yᵣ y y → Set} {F : Y → Set} {R : RelF Yᵣ F F}
         (E : EvF Yᵣ Yₑ R) (f : X → Y) (fᵣ : SubR Xᵣ Yᵣ f f) (fₑ : SubE Xᵣ Yᵣ Xₑ Yₑ f fᵣ)
       → EvF Xᵣ Xₑ {F = λ x → F (f x)} (λ x₁ x₂ xᵣ → R (f x₁) (f x₂) (fᵣ x₁ x₂ xᵣ))
  ape (subF E f fᵣ fₑ) x xᵣ xₑ = ape E (f x) (fᵣ x x xᵣ) (fₑ x xᵣ xₑ)

  -- Identity types: paths over, between the evidence at the ends.
  IdF : {F : X → Set} {R : RelF Xᵣ F F} (E : EvF Xᵣ Xₑ R) {s t : (x : X) → F x} {sᵣ : TmR Xᵣ R s s} {tᵣ : TmR Xᵣ R t t}
        (sₑ : TmE Xᵣ Xₑ E s sᵣ) (tₑ : TmE Xᵣ Xₑ E t tᵣ)
      → EvF Xᵣ Xₑ {F = λ x → s x ≡ t x} (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (R x₁ x₂ xᵣ) p₁ p₂ (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
  ape (IdF {R = R} E sₑ tₑ) x xᵣ xₑ p pᵣ = POE (R x x xᵣ) (ape E x xᵣ xₑ) p pᵣ (sₑ x xᵣ xₑ) (tₑ x xᵣ xₑ)

  -- Π: reflexive arguments (with evidence) to reflexive results.
  ΠF : {F : X → Set} {RA : RelF Xᵣ F F} (EA : EvF Xᵣ Xₑ RA) {G : Σ X F → Set} {RB : RelF (ΣR Xᵣ RA) G G}
       (EB : EvF (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) RB)
     → EvF Xᵣ Xₑ {F = λ x → (a : F x) → G (x , a)}
           (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
  ape (ΠF {F = F} {RA = RA} EA EB) x xᵣ xₑ f fᵣ =
    (a : F x) (aᵣ : RA x x xᵣ a a) (aₑ : ape EA x xᵣ xₑ a aᵣ) → ape EB (x , a) (xᵣ , aᵣ) (xₑ , aₑ) (f a) (fᵣ a a aᵣ)

  -- Πo: objects related by a loop that is refl.
  ΠoF : {O : Set} {G : Σ X (λ _ → O) → Set} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G G}
        (EB : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB)
      → EvF Xᵣ Xₑ {F = λ x → (o : O) → G (x , o)}
            (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂))
  ape (ΠoF {O = O} EB) x xᵣ xₑ f fᵣ = (o : O) (p : o ≡ o) (ep : p ≡ refl) → ape EB (x , o) (xᵣ , p) (xₑ , ep) (f o) (fᵣ o o p)

-- Evidence at the based path space of a type and a point (the context
-- Γ ▷ A ▷ IdV A a), and its relation.
ΣVR : {X : Set} (Xᵣ : X → X → Set) {F : X → Set} (R : RelF Xᵣ F F) {a : (x : X) → F x} (aᵣ : TmR Xᵣ R a a)
    → Σ (Σ X F) (λ p → a (fst p) ≡ snd p) → Σ (Σ X F) (λ p → a (fst p) ≡ snd p) → Set
ΣVR Xᵣ R aᵣ = ΣR (ΣR Xᵣ R) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (R (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (aᵣ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))

IdVF : {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {F : X → Set} {R : RelF Xᵣ F F} (E : EvF Xᵣ Xₑ R)
       {a : (x : X) → F x} {aᵣ : TmR Xᵣ R a a} (aₑ : TmE Xᵣ Xₑ E a aᵣ)
     → EvF (ΣR Xᵣ R) (ΣE Xᵣ Xₑ E) (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (R (fst x₁) (fst x₂) (fst xᵣ)) q₁ q₂ (aᵣ (fst x₁) (fst x₂) (fst xᵣ)) (snd xᵣ))
ape (IdVF Xᵣ Xₑ {R = R} E {aᵣ = aᵣ} aₑ) y yᵣ yₑ q qᵣ =
  POE (R (fst y) (fst y) (fst yᵣ)) (ape E (fst y) (fst yᵣ) (fst yₑ)) q qᵣ (aₑ (fst y) (fst yᵣ) (fst yₑ)) (snd yₑ)

ΣVE : {X : Set} (Xᵣ : X → X → Set) (Xₑ : (x : X) → Xᵣ x x → Set) {F : X → Set} {R : RelF Xᵣ F F} (E : EvF Xᵣ Xₑ R)
      {a : (x : X) → F x} {aᵣ : TmR Xᵣ R a a} (aₑ : TmE Xᵣ Xₑ E a aᵣ)
    → (y : Σ (Σ X F) (λ p → a (fst p) ≡ snd p)) → ΣVR Xᵣ R aᵣ y y → Set
ΣVE Xᵣ Xₑ {R = R} E {aᵣ = aᵣ} aₑ = ΣE (ΣR Xᵣ R) (ΣE Xᵣ Xₑ E) (IdVF Xᵣ Xₑ E {aᵣ = aᵣ} aₑ)

------------------------------------------------------------------------
-- Generic lemmas for the type conversions.

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  symE : {F G : X → Set} {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} (p : F ≡ᶠ G) (pᵣ : RA ≡ᶠ rx p p RB)
         {EA : EvF Xᵣ Xₑ RA} {EB : EvF Xᵣ Xₑ RB}
       → EA ≡ᶠ ex p pᵣ EB → EB ≡ᶠ ex (symᶠ p) (symR {Xᵣ = Xᵣ} p p {RA = RA} {RB = RB} pᵣ) EA
  symE reflᶠ reflᶠ reflᶠ = reflᶠ

  trEv : {F G L : X → Set} {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} {RC : RelF Xᵣ L L}
         (p : F ≡ᶠ G) (pᵣ : RA ≡ᶠ rx p p RB) (q : G ≡ᶠ L) (qᵣ : RB ≡ᶠ rx q q RC)
         {EA : EvF Xᵣ Xₑ RA} {EB : EvF Xᵣ Xₑ RB} {EC : EvF Xᵣ Xₑ RC}
       → EA ≡ᶠ ex p pᵣ EB → EB ≡ᶠ ex q qᵣ EC
       → EA ≡ᶠ ex (trᶠ p q) (trR {Xᵣ = Xᵣ} p p q q {RA = RA} {RB = RB} {RC = RC} pᵣ qᵣ) EC
  trEv reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  IdCE : {F G : X → Set} {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} (P : F ≡ᶠ G) (Pᵣ : RA ≡ᶠ rx P P RB)
         {EA : EvF Xᵣ Xₑ RA} {EB : EvF Xᵣ Xₑ RB} (Pₑ : EA ≡ᶠ ex P Pᵣ EB)
         {s t : (x : X) → F x} {s' t' : (x : X) → G x}
         {sᵣ : TmR Xᵣ RA s s} {tᵣ : TmR Xᵣ RA t t} {s'ᵣ : TmR Xᵣ RB s' s'} {t'ᵣ : TmR Xᵣ RB t' t'}
         {sₑ : TmE Xᵣ Xₑ EA s sᵣ} {tₑ : TmE Xᵣ Xₑ EA t tᵣ} {s'ₑ : TmE Xᵣ Xₑ EB s' s'ᵣ} {t'ₑ : TmE Xᵣ Xₑ EB t' t'ᵣ}
         (S : (λ x → coeᶠ (hap P x) (s x)) ≡ᶠ s')
         (Sᵣ : coeT {R = RB} S S (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (s x₁) (s x₂)) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ s'ᵣ)
         (Sₑ : coeTE {E = EB} S Sᵣ (λ x xᵣ xₑ → coeᶠ (hapE Pₑ x xᵣ xₑ (s x) (sᵣ x x xᵣ)) (sₑ x xᵣ xₑ)) ≡ᶠ s'ₑ)
         (T : (λ x → coeᶠ (hap P x) (t x)) ≡ᶠ t')
         (Tᵣ : coeT {R = RB} T T (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ)) ≡ᶠ t'ᵣ)
         (Tₑ : coeTE {E = EB} T Tᵣ (λ x xᵣ xₑ → coeᶠ (hapE Pₑ x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ)) ≡ᶠ t'ₑ)
         (L : (λ x → s x ≡ t x) ≡ᶠ (λ x → s' x ≡ t' x))
         (Lᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → s x ≡ t x) (λ x → s x ≡ t x)}
                    (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (sᵣ x₁ x₂ xᵣ) (tᵣ x₁ x₂ xᵣ))
                    (rx L L (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (s'ᵣ x₁ x₂ xᵣ) (t'ᵣ x₁ x₂ xᵣ))))
       → IdF EA {sᵣ = sᵣ} {tᵣ = tᵣ} sₑ tₑ ≡ᶠ ex L Lᵣ (IdF EB {sᵣ = s'ᵣ} {tᵣ = t'ᵣ} s'ₑ t'ₑ)
  IdCE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  ΠoCE : {O : Set} {G G' : Σ X (λ _ → O) → Set} (E : G ≡ᶠ G')
         {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G G} {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G' G'}
         (Eᵣ : RB ≡ᶠ rx E E RB')
         {EB : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB} {EB' : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB'}
         (Eₑ : EB ≡ᶠ ex E Eᵣ EB')
       → ΠoF EB ≡ᶠ ex (apᶠ (λ K x → (o : O) → K (x , o)) E) (ΠoCR {Xᵣ = Xᵣ} E E {RB = RB} {RB' = RB'} Eᵣ) (ΠoF EB')
  ΠoCE reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {Y X : Set} {Yᵣ : Y → Y → Set} {Xᵣ : X → X → Set} {Yₑ : (y : Y) → Yᵣ y y → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  -- (Y: the domain Δ of a substitution, X: its codomain Γ.)
  subE : (s : Y → X) (sᵣ : SubR Yᵣ Xᵣ s s) (sₑ : SubE Yᵣ Xᵣ Yₑ Xₑ s sᵣ)
         {F G : X → Set} {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} (p : F ≡ᶠ G) (pᵣ : RA ≡ᶠ rx p p RB)
         {EA : EvF Xᵣ Xₑ RA} {EB : EvF Xᵣ Xₑ RB} → EA ≡ᶠ ex p pᵣ EB
       → subF EA s sᵣ sₑ ≡ᶠ ex (apᶠ (λ F y → F (s y)) p) (subR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} s s sᵣ p p {RA = RA} {RB = RB} pᵣ) (subF EB s sᵣ sₑ)
  subE s sᵣ sₑ reflᶠ reflᶠ reflᶠ = reflᶠ

  sE : (FA : X → Set) (RA : RelF Xᵣ FA FA) (EA : EvF Xᵣ Xₑ RA) {f g : Y → X} (p : f ≡ᶠ g)
       {σᵣ : SubR Yᵣ Xᵣ f f} {τᵣ : SubR Yᵣ Xᵣ g g} (pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Xᵣ} p p σᵣ ≡ᶠ τᵣ)
       {σₑ : SubE Yᵣ Xᵣ Yₑ Xₑ f σᵣ} {τₑ : SubE Yᵣ Xᵣ Yₑ Xₑ g τᵣ}
     → coeSE {Xₑ = Yₑ} {Yₑ = Xₑ} p pᵣ σₑ ≡ᶠ τₑ
     → subF EA f σᵣ σₑ ≡ᶠ ex (apᶠ (λ f γ → FA (f γ)) p) (sR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} FA FA RA p p pᵣ) (subF EA g τᵣ τₑ)
  sE FA RA EA reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Object evidence: reindexing, and composition along a substitution.
  oApE : {O : Set} (t : Y → X) (tᵣ : SubR Yᵣ Xᵣ t t) (tₑ : SubE Yᵣ Xᵣ Yₑ Xₑ t tᵣ)
         {f g : X → O} (p : f ≡ᶠ g) {u : ObR {Xᵣ = Xᵣ} f f} {v : ObR {Xᵣ = Xᵣ} g g} (U : coeO p p u ≡ᶠ v)
         {uₑ : ObE Xᵣ Xₑ u} {vₑ : ObE Xᵣ Xₑ v} → coeOE {Xₑ = Xₑ} {u = u} {v = v} p U uₑ ≡ᶠ vₑ
       → coeOE {Xₑ = Yₑ} {u = λ y₁ y₂ yᵣ → u (t y₁) (t y₂) (tᵣ y₁ y₂ yᵣ)} {v = λ y₁ y₂ yᵣ → v (t y₁) (t y₂) (tᵣ y₁ y₂ yᵣ)}
               (apᶠ (λ f y → f (t y)) p) (oApR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} t t tᵣ p p U)
               (λ y yᵣ yₑ → uₑ (t y) (tᵣ y y yᵣ) (tₑ y yᵣ yₑ))
         ≡ᶠ (λ y yᵣ yₑ → vₑ (t y) (tᵣ y y yᵣ) (tₑ y yᵣ yₑ))
  oApE t tᵣ tₑ reflᶠ reflᶠ reflᶠ = reflᶠ

  oTrE : {O : Set} (t : Y → X) (tᵣ : SubR Yᵣ Xᵣ t t) (tₑ : SubE Yᵣ Xᵣ Yₑ Xₑ t tᵣ)
         {f g : X → O} (p : f ≡ᶠ g) {h : Y → O} (q : (λ y → g (t y)) ≡ᶠ h)
         {u : ObR {Xᵣ = Xᵣ} f f} {v : ObR {Xᵣ = Xᵣ} g g} {w : ObR {Xᵣ = Yᵣ} h h}
         (U : coeO p p u ≡ᶠ v) (W : coeO q q (λ y₁ y₂ yᵣ → v (t y₁) (t y₂) (tᵣ y₁ y₂ yᵣ)) ≡ᶠ w)
         {uₑ : ObE Xᵣ Xₑ u} {vₑ : ObE Xᵣ Xₑ v} {wₑ : ObE Yᵣ Yₑ w}
       → coeOE {Xₑ = Xₑ} {u = u} {v = v} p U uₑ ≡ᶠ vₑ
       → coeOE {Xₑ = Yₑ} {u = λ y₁ y₂ yᵣ → v (t y₁) (t y₂) (tᵣ y₁ y₂ yᵣ)} {v = w} q W
               (λ y yᵣ yₑ → vₑ (t y) (tᵣ y y yᵣ) (tₑ y yᵣ yₑ)) ≡ᶠ wₑ
       → coeOE {Xₑ = Yₑ} {u = λ y₁ y₂ yᵣ → u (t y₁) (t y₂) (tᵣ y₁ y₂ yᵣ)} {v = w}
               (trᶠ (apᶠ (λ f y → f (t y)) p) q) (oTrR {Yᵣ = Yᵣ} {Xᵣ = Xᵣ} t t tᵣ p p q q U W)
               (λ y yᵣ yₑ → uₑ (t y) (tᵣ y y yᵣ) (tₑ y yᵣ yₑ)) ≡ᶠ wₑ
  oTrE t tᵣ tₑ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  -- Π along a conversion of the domain and of the codomain over it.
  ΠCE : {F F' : X → Set} {RA : RelF Xᵣ F F} {RA' : RelF Xᵣ F' F'} (D : F ≡ᶠ F') (Dᵣ : RA ≡ᶠ rx D D RA')
        {EA : EvF Xᵣ Xₑ RA} {EA' : EvF Xᵣ Xₑ RA'} (Dₑ : EA ≡ᶠ ex D Dᵣ EA')
        -- the coercions of the bound variable (the models' ⟦ []≈ d ⟧ at wk)
        (SD : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA) (λ y → F (fst y)) (λ y → F (fst y))}
                   (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))
                   (rx (apᶠ (λ K ya → K (fst ya)) D) (apᶠ (λ K ya → K (fst ya)) D)
                       (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))))
        (SDₑ : subF {Xₑ = ΣE Xᵣ Xₑ EA} EA fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ)
               ≡ᶠ ex (apᶠ (λ K ya → K (fst ya)) D) SD (subF {Xₑ = ΣE Xᵣ Xₑ EA} EA' fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ)))
        {G : Σ X F → Set} {G' : Σ X F' → Set}
        (E : G ≡ᶠ (λ xa → G' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))))
        {RB : RelF (ΣR Xᵣ RA) G G} {RB' : RelF (ΣR Xᵣ RA') G' G'}
        (Eᵣ : RB ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA} E E (λ xa₁ xa₂ xaᵣ → RB' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa₁) (snd xa₁))
                                                         (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa₂) (snd xa₂))
                                                         (fst xaᵣ , coeᶠ (hap5 SD xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
        {EB : EvF (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) RB} {EB' : EvF (ΣR Xᵣ RA') (ΣE Xᵣ Xₑ EA') RB'}
        (Eₑ : EB ≡ᶠ ex E Eᵣ (subF EB' (λ xa → fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))
                                      (λ xa₁ xa₂ xaᵣ → fst xaᵣ , coeᶠ (hap5 SD xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                                      (λ xa xaᵣ xaₑ → fst xaₑ , coeᶠ (hapE SDₑ xa xaᵣ xaₑ (snd xa) (snd xaᵣ)) (snd xaₑ))))
        (Q : (λ x → (a : F x) → G (x , a)) ≡ᶠ (λ x → (a : F' x) → G' (x , a)))
        (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → (a : F x) → G (x , a)) (λ x → (a : F x) → G (x , a))}
                   (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
                   (rx Q Q (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F' x₁) (a₂ : F' x₂) (aᵣ : RA' x₁ x₂ xᵣ a₁ a₂)
                                             → RB' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))))
      → ΠF EA EB ≡ᶠ ex Q Qᵣ (ΠF EA' EB')
  ΠCE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Generic lemmas for the substitution conversions.

module _ {X Y : Set} {Xᵣ : X → X → Set} {Yᵣ : Y → Y → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {Yₑ : (y : Y) → Yᵣ y y → Set} where

  symSE : {f g : X → Y} (P : f ≡ᶠ g) {σᵣ : SubR Xᵣ Yᵣ f f} {τᵣ : SubR Xᵣ Yᵣ g g} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P σᵣ ≡ᶠ τᵣ)
          {σₑ : SubE Xᵣ Yᵣ Xₑ Yₑ f σᵣ} {τₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g τᵣ}
        → coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} P Pᵣ σₑ ≡ᶠ τₑ
        → coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} (symᶠ P) (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P Pᵣ) τₑ ≡ᶠ σₑ
  symSE reflᶠ reflᶠ E = symᶠ E

  trSE : {f g h : X → Y} (P : f ≡ᶠ g) (Q : g ≡ᶠ h) {σᵣ : SubR Xᵣ Yᵣ f f} {τᵣ : SubR Xᵣ Yᵣ g g} {ρᵣ : SubR Xᵣ Yᵣ h h}
         (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P σᵣ ≡ᶠ τᵣ) (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q Q τᵣ ≡ᶠ ρᵣ)
         {σₑ : SubE Xᵣ Yᵣ Xₑ Yₑ f σᵣ} {τₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g τᵣ} {ρₑ : SubE Xᵣ Yᵣ Xₑ Yₑ h ρᵣ}
       → coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} P Pᵣ σₑ ≡ᶠ τₑ → coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} Q Qᵣ τₑ ≡ᶠ ρₑ
       → coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} (trᶠ P Q) (trS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P Q Q Pᵣ Qᵣ) σₑ ≡ᶠ ρₑ
  trSE reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  ,oCE : {f g : X → Y} (P : f ≡ᶠ g) {σᵣ : SubR Xᵣ Yᵣ f f} {τᵣ : SubR Xᵣ Yᵣ g g} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P σᵣ ≡ᶠ τᵣ)
         {σₑ : SubE Xᵣ Yᵣ Xₑ Yₑ f σᵣ} {τₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g τᵣ} (Pₑ : coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} P Pᵣ σₑ ≡ᶠ τₑ)
         {O : Set} {a : X → O} (aᵣ : ObR {Xᵣ = Xᵣ} a a) (aₑ : ObE Xᵣ Xₑ aᵣ)
         (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} (apᶠ (λ f γ → f γ , a γ) P) (apᶠ (λ f γ → f γ , a γ) P)
                    (λ x₁ x₂ xᵣ → σᵣ x₁ x₂ xᵣ , aᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → τᵣ x₁ x₂ xᵣ , aᵣ x₁ x₂ xᵣ))
       → coeSE {Xₑ = Xₑ} {Yₑ = ΣEo Yᵣ Yₑ {O = O}} (apᶠ (λ f γ → f γ , a γ) P) Wᵣ (λ x xᵣ xₑ → σₑ x xᵣ xₑ , aₑ x xᵣ xₑ)
         ≡ᶠ (λ x xᵣ xₑ → τₑ x xᵣ xₑ , aₑ x xᵣ xₑ)
  ,oCE reflᶠ reflᶠ reflᶠ aᵣ aₑ reflᶠ = reflᶠ

  -- (X: the domain Θ, Y: the codomain Γ.)
  ,o∘E : {O : Set} {u v : X → O} (h : X → Y) (hᵣ : SubR Xᵣ Yᵣ h h) (hₑ : SubE Xᵣ Yᵣ Xₑ Yₑ h hᵣ)
         (p : u ≡ᶠ v) {uᵣ : ObR {Xᵣ = Xᵣ} u u} {vᵣ : ObR {Xᵣ = Xᵣ} v v} (U : coeO p p uᵣ ≡ᶠ vᵣ)
         {uₑ : ObE Xᵣ Xₑ uᵣ} {vₑ : ObE Xᵣ Xₑ vᵣ} (Uₑ : coeOE {Xₑ = Xₑ} {u = uᵣ} {v = vᵣ} p U uₑ ≡ᶠ vₑ)
         (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} (apᶠ (λ f γ → h γ , f γ) p) (apᶠ (λ f γ → h γ , f γ) p)
                    (λ x₁ x₂ xᵣ → hᵣ x₁ x₂ xᵣ , uᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → hᵣ x₁ x₂ xᵣ , vᵣ x₁ x₂ xᵣ))
       → coeSE {Xₑ = Xₑ} {Yₑ = ΣEo Yᵣ Yₑ {O = O}} (apᶠ (λ f γ → h γ , f γ) p) Wᵣ (λ x xᵣ xₑ → hₑ x xᵣ xₑ , uₑ x xᵣ xₑ)
         ≡ᶠ (λ x xᵣ xₑ → hₑ x xᵣ xₑ , vₑ x xᵣ xₑ)
  ,o∘E h hᵣ hₑ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (X: the domain Δ, Y: the codomain Γ.)
  ,CE : (FA : Y → Set) (RA : RelF Yᵣ FA FA) (EA : EvF Yᵣ Yₑ RA)
        {f g : X → Y} (P : f ≡ᶠ g) {σᵣ : SubR Xᵣ Yᵣ f f} {τᵣ : SubR Xᵣ Yᵣ g g} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P σᵣ ≡ᶠ τᵣ)
        {σₑ : SubE Xᵣ Yᵣ Xₑ Yₑ f σᵣ} {τₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g τᵣ} (Pₑ : coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} P Pᵣ σₑ ≡ᶠ τₑ)
        {t : (x : X) → FA (f x)} {t' : (x : X) → FA (g x)}
        (T : (λ x → coeᶠ (hap (apᶠ (λ f γ → FA (f γ)) P) x) (t x)) ≡ᶠ t')
        {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → RA (f x₁) (f x₂) (σᵣ x₁ x₂ xᵣ)) t t} {t'ᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ → RA (g x₁) (g x₂) (τᵣ x₁ x₂ xᵣ)) t' t'}
        (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RA (g x₁) (g x₂) (τᵣ x₁ x₂ xᵣ)} T T
                   (λ x₁ x₂ xᵣ → coeᶠ (hap5 (sR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} FA FA RA P P Pᵣ) x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ)) ≡ᶠ t'ᵣ)
        {tₑ : TmE Xᵣ Xₑ (subF EA f σᵣ σₑ) t tᵣ} {t'ₑ : TmE Xᵣ Xₑ (subF EA g τᵣ τₑ) t' t'ᵣ}
        (Tₑ : coeTE {E = subF EA g τᵣ τₑ} T Tᵣ
                    (λ x xᵣ xₑ → coeᶠ (hapE (sE {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} {Yₑ = Xₑ} {Xₑ = Yₑ} FA RA EA P Pᵣ Pₑ) x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ))
              ≡ᶠ t'ₑ)
        (L : (λ x → f x , t x) ≡ᶠ (λ x → g x , t' x))
        (Lᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣR Yᵣ RA} L L (λ x₁ x₂ xᵣ → σᵣ x₁ x₂ xᵣ , tᵣ x₁ x₂ xᵣ) ≡ᶠ (λ x₁ x₂ xᵣ → τᵣ x₁ x₂ xᵣ , t'ᵣ x₁ x₂ xᵣ))
      → coeSE {Xₑ = Xₑ} {Yₑ = ΣE Yᵣ Yₑ EA} L Lᵣ (λ x xᵣ xₑ → σₑ x xᵣ xₑ , tₑ x xᵣ xₑ) ≡ᶠ (λ x xᵣ xₑ → τₑ x xᵣ xₑ , t'ₑ x xᵣ xₑ)
  ,CE FA RA EA reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X Y Z : Set} {Xᵣ : X → X → Set} {Yᵣ : Y → Y → Set} {Zᵣ : Z → Z → Set}
         {Xₑ : (x : X) → Xᵣ x x → Set} {Yₑ : (y : Y) → Yᵣ y y → Set} {Zₑ : (z : Z) → Zᵣ z z → Set} where

  -- Composition of substitutions (X: Θ, Y: Δ, Z: Γ).
  ∘CE : {f f' : Y → Z} (P : f ≡ᶠ f') {σᵣ : SubR Yᵣ Zᵣ f f} {σ'ᵣ : SubR Yᵣ Zᵣ f' f'} (Pᵣ : coeS {Xᵣ = Yᵣ} {Yᵣ = Zᵣ} P P σᵣ ≡ᶠ σ'ᵣ)
        {σₑ : SubE Yᵣ Zᵣ Yₑ Zₑ f σᵣ} {σ'ₑ : SubE Yᵣ Zᵣ Yₑ Zₑ f' σ'ᵣ} (Pₑ : coeSE {Xₑ = Yₑ} {Yₑ = Zₑ} P Pᵣ σₑ ≡ᶠ σ'ₑ)
        {g g' : X → Y} (Q : g ≡ᶠ g') {τᵣ : SubR Xᵣ Yᵣ g g} {τ'ᵣ : SubR Xᵣ Yᵣ g' g'} (Qᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} Q Q τᵣ ≡ᶠ τ'ᵣ)
        {τₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g τᵣ} {τ'ₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g' τ'ᵣ} (Qₑ : coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} Q Qᵣ τₑ ≡ᶠ τ'ₑ)
        (W : (λ x → f (g x)) ≡ᶠ (λ x → f' (g' x)))
        (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Zᵣ} W W (λ x₁ x₂ xᵣ → σᵣ (g x₁) (g x₂) (τᵣ x₁ x₂ xᵣ))
              ≡ᶠ (λ x₁ x₂ xᵣ → σ'ᵣ (g' x₁) (g' x₂) (τ'ᵣ x₁ x₂ xᵣ)))
      → coeSE {Xₑ = Xₑ} {Yₑ = Zₑ} W Wᵣ (λ x xᵣ xₑ → σₑ (g x) (τᵣ x x xᵣ) (τₑ x xᵣ xₑ))
        ≡ᶠ (λ x xᵣ xₑ → σ'ₑ (g' x) (τ'ᵣ x x xᵣ) (τ'ₑ x xᵣ xₑ))
  ∘CE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  reflVE : {F : X → Set} {RA : RelF Xᵣ F F} {EA : EvF Xᵣ Xₑ RA}
           (a : (x : X) → F x) (aᵣ : TmR Xᵣ RA a a) (aₑ : TmE Xᵣ Xₑ EA a aᵣ)
           (E : (λ x → a x ≡ a x) ≡ᶠ (λ x → a x ≡ a x))
           (Eᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → a x ≡ a x) (λ x → a x ≡ a x)}
                      (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))
                      (rx E E (λ x₁ x₂ xᵣ q₁ q₂ → PathOver2 (RA x₁ x₂ xᵣ) q₁ q₂ (aᵣ x₁ x₂ xᵣ) (aᵣ x₁ x₂ xᵣ))))
           (Eₑ : IdF EA {sᵣ = aᵣ} {tᵣ = aᵣ} aₑ aₑ ≡ᶠ ex E Eᵣ (IdF EA {sᵣ = aᵣ} {tᵣ = aᵣ} aₑ aₑ))
           (W : _≡ᶠ_ {A = X → Σ (Σ X F) (λ p → a (fst p) ≡ snd p)} (λ x → (x , a x) , refl) (λ x → (x , a x) , coeᶠ (hap E x) refl))
           (Wᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = ΣVR Xᵣ RA aᵣ} W W (λ x₁ x₂ xᵣ → (xᵣ , aᵣ x₁ x₂ xᵣ) , refl)
                 ≡ᶠ (λ x₁ x₂ xᵣ → (xᵣ , aᵣ x₁ x₂ xᵣ) , coeᶠ (hap5 Eᵣ x₁ x₂ xᵣ refl refl) refl))
         → coeSE {Xₑ = Xₑ} {Yₑ = ΣVE Xᵣ Xₑ EA {aᵣ = aᵣ} aₑ} W Wᵣ (λ x xᵣ xₑ → (xₑ , aₑ x xᵣ xₑ) , refl)
           ≡ᶠ (λ x xᵣ xₑ → (xₑ , aₑ x xᵣ xₑ) , coeᶠ (hapE Eₑ x xᵣ xₑ refl refl) refl)
  reflVE a aᵣ aₑ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

------------------------------------------------------------------------
-- Generic lemmas for the term conversions.

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  symTE : {F : X → Set} {R : RelF Xᵣ F F} {E : EvF Xᵣ Xₑ R} {s t : (x : X) → F x}
          (P : s ≡ᶠ t) {sᵣ : TmR Xᵣ R s s} {tᵣ : TmR Xᵣ R t t} (Pᵣ : coeT {Xᵣ = Xᵣ} {R = R} P P sᵣ ≡ᶠ tᵣ)
          {sₑ : TmE Xᵣ Xₑ E s sᵣ} {tₑ : TmE Xᵣ Xₑ E t tᵣ}
        → coeTE {E = E} P Pᵣ sₑ ≡ᶠ tₑ → coeTE {E = E} (symᶠ P) (symT {Xᵣ = Xᵣ} {R = R} P P Pᵣ) tₑ ≡ᶠ sₑ
  symTE reflᶠ reflᶠ E = symᶠ E

  trTE : {F : X → Set} {R : RelF Xᵣ F F} {E : EvF Xᵣ Xₑ R} {s t u : (x : X) → F x}
         (P : s ≡ᶠ t) (Q : t ≡ᶠ u) {sᵣ : TmR Xᵣ R s s} {tᵣ : TmR Xᵣ R t t} {uᵣ : TmR Xᵣ R u u}
         (Pᵣ : coeT {Xᵣ = Xᵣ} {R = R} P P sᵣ ≡ᶠ tᵣ) (Qᵣ : coeT {Xᵣ = Xᵣ} {R = R} Q Q tᵣ ≡ᶠ uᵣ)
         {sₑ : TmE Xᵣ Xₑ E s sᵣ} {tₑ : TmE Xᵣ Xₑ E t tᵣ} {uₑ : TmE Xᵣ Xₑ E u uᵣ}
       → coeTE {E = E} P Pᵣ sₑ ≡ᶠ tₑ → coeTE {E = E} Q Qᵣ tₑ ≡ᶠ uₑ
       → coeTE {E = E} (trᶠ P Q) (trT {Xᵣ = Xᵣ} {R = R} P P Q Q Pᵣ Qᵣ) sₑ ≡ᶠ uₑ
  trTE reflᶠ reflᶠ reflᶠ reflᶠ E E' = trᶠ E E'

  coeIrrE : {F G : X → Set} (p q : F ≡ᶠ G) {RB : RelF Xᵣ G G} {RA : RelF Xᵣ F F} (Pᵣ : RA ≡ᶠ rx p p RB) (Qᵣ : RA ≡ᶠ rx q q RB)
            {EB : EvF Xᵣ Xₑ RB} {EA : EvF Xᵣ Xₑ RA} (Pₑ : EA ≡ᶠ ex p Pᵣ EB) (Qₑ : EA ≡ᶠ ex q Qᵣ EB)
            {t : (x : X) → F x} {tᵣ : TmR Xᵣ RA t t} (tₑ : TmE Xᵣ Xₑ EA t tᵣ)
            (W : (λ x → coeᶠ (hap p x) (t x)) ≡ᶠ (λ x → coeᶠ (hap q x) (t x)))
            (Wᵣ : coeT {Xᵣ = Xᵣ} {R = RB} W W (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ))
                  ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ)))
          → coeTE {E = EB} W Wᵣ (λ x xᵣ xₑ → coeᶠ (hapE Pₑ x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ))
            ≡ᶠ (λ x xᵣ xₑ → coeᶠ (hapE Qₑ x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ))
  coeIrrE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tₑ reflᶠ reflᶠ = reflᶠ

  coeCoeE : {F G L : X → Set} (p : F ≡ᶠ G) (q : G ≡ᶠ L) {RC : RelF Xᵣ L L} {RB : RelF Xᵣ G G} {RA : RelF Xᵣ F F}
            (Pᵣ : RA ≡ᶠ rx p p RB) (Qᵣ : RB ≡ᶠ rx q q RC)
            {EC : EvF Xᵣ Xₑ RC} {EB : EvF Xᵣ Xₑ RB} {EA : EvF Xᵣ Xₑ RA} (Pₑ : EA ≡ᶠ ex p Pᵣ EB) (Qₑ : EB ≡ᶠ ex q Qᵣ EC)
            {t : (x : X) → F x} {tᵣ : TmR Xᵣ RA t t} (tₑ : TmE Xᵣ Xₑ EA t tᵣ)
            (W : (λ x → coeᶠ (hap q x) (coeᶠ (hap p x) (t x))) ≡ᶠ (λ x → coeᶠ (hap (trᶠ p q) x) (t x)))
            (Wᵣ : coeT {Xᵣ = Xᵣ} {R = RC} W W
                       (λ x₁ x₂ xᵣ → coeᶠ (hap5 Qᵣ x₁ x₂ xᵣ (coeᶠ (hap p x₁) (t x₁)) (coeᶠ (hap p x₂) (t x₂)))
                                          (coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ)))
                  ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (trR {Xᵣ = Xᵣ} p p q q {RA = RA} {RB = RB} {RC = RC} Pᵣ Qᵣ) x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ)))
          → coeTE {E = EC} W Wᵣ
                  (λ x xᵣ xₑ → coeᶠ (hapE Qₑ x xᵣ xₑ (coeᶠ (hap p x) (t x)) (coeᶠ (hap5 Pᵣ x x xᵣ (t x) (t x)) (tᵣ x x xᵣ)))
                                    (coeᶠ (hapE Pₑ x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ)))
            ≡ᶠ (λ x xᵣ xₑ → coeᶠ (hapE (trEv {RA = RA} {RB = RB} {RC = RC} p Pᵣ q Qᵣ {EA = EA} {EB = EB} {EC = EC} Pₑ Qₑ) x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ))
  coeCoeE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ tₑ reflᶠ reflᶠ = reflᶠ

  coeCE : {F G : X → Set} (P : F ≡ᶠ G) {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} (Pᵣ : RA ≡ᶠ rx P P RB)
          {EA : EvF Xᵣ Xₑ RA} {EB : EvF Xᵣ Xₑ RB} (Pₑ : EA ≡ᶠ ex P Pᵣ EB)
          {t t' : (x : X) → F x} (T : t ≡ᶠ t') {tᵣ : TmR Xᵣ RA t t} {t'ᵣ : TmR Xᵣ RA t' t'} (Tᵣ : coeT {Xᵣ = Xᵣ} {R = RA} T T tᵣ ≡ᶠ t'ᵣ)
          {tₑ : TmE Xᵣ Xₑ EA t tᵣ} {t'ₑ : TmE Xᵣ Xₑ EA t' t'ᵣ} (Tₑ : coeTE {E = EA} T Tᵣ tₑ ≡ᶠ t'ₑ)
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = RB} (apᶠ (λ f γ → coeᶠ (hap P γ) (f γ)) T) (apᶠ (λ f γ → coeᶠ (hap P γ) (f γ)) T)
                     (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t x₁) (t x₂)) (tᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (t' x₁) (t' x₂)) (t'ᵣ x₁ x₂ xᵣ)))
        → coeTE {E = EB} (apᶠ (λ f γ → coeᶠ (hap P γ) (f γ)) T) Wᵣ (λ x xᵣ xₑ → coeᶠ (hapE Pₑ x xᵣ xₑ (t x) (tᵣ x x xᵣ)) (tₑ x xᵣ xₑ))
          ≡ᶠ (λ x xᵣ xₑ → coeᶠ (hapE Pₑ x xᵣ xₑ (t' x) (t'ᵣ x x xᵣ)) (t'ₑ x xᵣ xₑ))
  coeCE P Pᵣ Pₑ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- Congruences under binders.
  lamCE : {F : X → Set} {RA : RelF Xᵣ F F} {EA : EvF Xᵣ Xₑ RA} {G : Σ X F → Set} {RB : RelF (ΣR Xᵣ RA) G G}
          {EB : EvF (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) RB} {t t' : (xa : Σ X F) → G xa} (T : t ≡ᶠ t')
          {tᵣ : TmR (ΣR Xᵣ RA) RB t t} {t'ᵣ : TmR (ΣR Xᵣ RA) RB t' t'} (Tᵣ : coeT {Xᵣ = ΣR Xᵣ RA} {R = RB} T T tᵣ ≡ᶠ t'ᵣ)
          {tₑ : TmE (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) EB t tᵣ} {t'ₑ : TmE (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) EB t' t'ᵣ}
          (Tₑ : coeTE {E = EB} T Tᵣ tₑ ≡ᶠ t'ₑ)
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)}
                     (apᶠ (λ f γ a → f (γ , a)) T) (apᶠ (λ f γ a → f (γ , a)) T)
                     (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → tᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ)) ≡ᶠ (λ x₁ x₂ xᵣ a₁ a₂ aᵣ → t'ᵣ (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ)))
        → coeTE {E = ΠF EA EB} (apᶠ (λ f γ a → f (γ , a)) T) Wᵣ (λ x xᵣ xₑ a aᵣ aₑ → tₑ (x , a) (xᵣ , aᵣ) (xₑ , aₑ))
          ≡ᶠ (λ x xᵣ xₑ a aᵣ aₑ → t'ₑ (x , a) (xᵣ , aᵣ) (xₑ , aₑ))
  lamCE reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamCE : {F : X → Set} {RA : RelF Xᵣ F F} {EA : EvF Xᵣ Xₑ RA} {G : Σ X F → Set} {RB : RelF (ΣR Xᵣ RA) G G}
            {EB : EvF (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) RB} {t t' : (x : X) (a : F x) → G (x , a)} (T : t ≡ᶠ t')
            {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) t t}
            {t'ᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) t' t'}
            (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)}
                       T T tᵣ ≡ᶠ t'ᵣ)
            {tₑ : TmE Xᵣ Xₑ (ΠF EA EB) t tᵣ} {t'ₑ : TmE Xᵣ Xₑ (ΠF EA EB) t' t'ᵣ} (Tₑ : coeTE {E = ΠF EA EB} T Tᵣ tₑ ≡ᶠ t'ₑ)
            (Wᵣ : coeT {Xᵣ = ΣR Xᵣ RA} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T) (apᶠ (λ f γ → f (fst γ) (snd γ)) T)
                       (λ xa₁ xa₂ xaᵣ → tᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ))
                  ≡ᶠ (λ xa₁ xa₂ xaᵣ → t'ᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) (snd xa₁) (snd xa₂) (snd xaᵣ)))
          → coeTE {E = EB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T) Wᵣ
                  (λ xa xaᵣ xaₑ → tₑ (fst xa) (fst xaᵣ) (fst xaₑ) (snd xa) (snd xaᵣ) (snd xaₑ))
            ≡ᶠ (λ xa xaᵣ xaₑ → t'ₑ (fst xa) (fst xaᵣ) (fst xaₑ) (snd xa) (snd xaᵣ) (snd xaₑ))
  unlamCE reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  lamoCE : {O : Set} {G : Σ X (λ _ → O) → Set} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G G}
           {EB : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB} {t t' : (xo : Σ X (λ _ → O)) → G xo} (T : t ≡ᶠ t')
           {tᵣ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) RB t t} {t'ᵣ : TmR (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) RB t' t'}
           (Tᵣ : coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB} T T tᵣ ≡ᶠ t'ᵣ)
           {tₑ : TmE (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) EB t tᵣ} {t'ₑ : TmE (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) EB t' t'ᵣ}
           (Tₑ : coeTE {E = EB} T Tᵣ tₑ ≡ᶠ t'ₑ)
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)}
                      (apᶠ (λ f γ o → f (γ , o)) T) (apᶠ (λ f γ o → f (γ , o)) T)
                      (λ x₁ x₂ xᵣ o₁ o₂ p → tᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , p)) ≡ᶠ (λ x₁ x₂ xᵣ o₁ o₂ p → t'ᵣ (x₁ , o₁) (x₂ , o₂) (xᵣ , p)))
         → coeTE {E = ΠoF EB} (apᶠ (λ f γ o → f (γ , o)) T) Wᵣ (λ x xᵣ xₑ o p ep → tₑ (x , o) (xᵣ , p) (xₑ , ep))
           ≡ᶠ (λ x xᵣ xₑ o p ep → t'ₑ (x , o) (xᵣ , p) (xₑ , ep))
  lamoCE reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  unlamoCE : {O : Set} {G : Σ X (λ _ → O) → Set} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G G}
             {EB : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB} {t t' : (x : X) (o : O) → G (x , o)} (T : t ≡ᶠ t')
             {tᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) t t}
             {t'ᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) t' t'}
             (Tᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)}
                        T T tᵣ ≡ᶠ t'ᵣ)
             {tₑ : TmE Xᵣ Xₑ (ΠoF EB) t tᵣ} {t'ₑ : TmE Xᵣ Xₑ (ΠoF EB) t' t'ᵣ} (Tₑ : coeTE {E = ΠoF EB} T Tᵣ tₑ ≡ᶠ t'ₑ)
             (Wᵣ : coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T) (apᶠ (λ f γ → f (fst γ) (snd γ)) T)
                        (λ xo₁ xo₂ xoᵣ → tᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))
                   ≡ᶠ (λ xo₁ xo₂ xoᵣ → t'ᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ)))
           → coeTE {E = EB} (apᶠ (λ f γ → f (fst γ) (snd γ)) T) Wᵣ
                   (λ xo xoᵣ xoₑ → tₑ (fst xo) (fst xoᵣ) (fst xoₑ) (snd xo) (snd xoᵣ) (snd xoₑ))
             ≡ᶠ (λ xo xoᵣ xoₑ → t'ₑ (fst xo) (fst xoᵣ) (fst xoₑ) (snd xo) (snd xoᵣ) (snd xoₑ))
  unlamoCE reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  -- (The interpretations of IdC are lazy: unfolded only here.)
  opaque
    unfolding lazyᶠ
    rflCE : {F G : X → Set} (P : F ≡ᶠ G) {RA : RelF Xᵣ F F} {RB : RelF Xᵣ G G} (Pᵣ : RA ≡ᶠ rx P P RB)
            {EA : EvF Xᵣ Xₑ RA} {EB : EvF Xᵣ Xₑ RB} (Pₑ : EA ≡ᶠ ex P Pᵣ EB)
            {u : (x : X) → F x} {u' : (x : X) → G x} {uᵣ : TmR Xᵣ RA u u} {u'ᵣ : TmR Xᵣ RB u' u'}
            {uₑ : TmE Xᵣ Xₑ EA u uᵣ} {u'ₑ : TmE Xᵣ Xₑ EB u' u'ᵣ}
            (S : (λ x → coeᶠ (hap P x) (u x)) ≡ᶠ u')
            (Sᵣ : coeT {Xᵣ = Xᵣ} {R = RB} S S (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ x₁ x₂ xᵣ (u x₁) (u x₂)) (uᵣ x₁ x₂ xᵣ)) ≡ᶠ u'ᵣ)
            (Sₑ : coeTE {E = EB} S Sᵣ (λ x xᵣ xₑ → coeᶠ (hapE Pₑ x xᵣ xₑ (u x) (uᵣ x x xᵣ)) (uₑ x xᵣ xₑ)) ≡ᶠ u'ₑ)
            (L : (λ x → u x ≡ u x) ≡ᶠ (λ x → u' x ≡ u' x))
            (Lᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → u x ≡ u x) (λ x → u x ≡ u x)}
                       (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RA x₁ x₂ xᵣ) p₁ p₂ (uᵣ x₁ x₂ xᵣ) (uᵣ x₁ x₂ xᵣ))
                       (rx L L (λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (u'ᵣ x₁ x₂ xᵣ) (u'ᵣ x₁ x₂ xᵣ))))
            (W : (λ x → coeᶠ (hap L x) refl) ≡ᶠ (λ x → refl {x = u' x}))
            (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ p₁ p₂ → PathOver2 (RB x₁ x₂ xᵣ) p₁ p₂ (u'ᵣ x₁ x₂ xᵣ) (u'ᵣ x₁ x₂ xᵣ)} W W
                       (λ x₁ x₂ xᵣ → coeᶠ (hap5 Lᵣ x₁ x₂ xᵣ refl refl) refl) ≡ᶠ (λ x₁ x₂ xᵣ → refl))
          → coeTE {E = IdF EB {sᵣ = u'ᵣ} {tᵣ = u'ᵣ} u'ₑ u'ₑ} W Wᵣ
                  (λ x xᵣ xₑ → coeᶠ (hapE (lazyᶠ (IdCE P Pᵣ Pₑ S Sᵣ Sₑ S Sᵣ Sₑ L Lᵣ)) x xᵣ xₑ refl refl) refl)
            ≡ᶠ (λ x xᵣ xₑ → refl)
    rflCE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

module _ {X Y : Set} {Xᵣ : X → X → Set} {Yᵣ : Y → Y → Set} {Xₑ : (x : X) → Xᵣ x x → Set} {Yₑ : (y : Y) → Yᵣ y y → Set} where

  -- (X: the domain Δ of a substitution, Y: its codomain Γ.)
  []tCE : (s : X → Y) (sᵣ : SubR Xᵣ Yᵣ s s) (sₑ : SubE Xᵣ Yᵣ Xₑ Yₑ s sᵣ) {F : Y → Set} {R : RelF Yᵣ F F} {E : EvF Yᵣ Yₑ R}
          {t t' : (y : Y) → F y} (T : t ≡ᶠ t') {tᵣ : TmR Yᵣ R t t} {t'ᵣ : TmR Yᵣ R t' t'} (Tᵣ : coeT {Xᵣ = Yᵣ} {R = R} T T tᵣ ≡ᶠ t'ᵣ)
          {tₑ : TmE Yᵣ Yₑ E t tᵣ} {t'ₑ : TmE Yᵣ Yₑ E t' t'ᵣ} (Tₑ : coeTE {E = E} T Tᵣ tₑ ≡ᶠ t'ₑ)
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → R (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ)} (apᶠ (λ f γ → f (s γ)) T) (apᶠ (λ f γ → f (s γ)) T)
                     (λ x₁ x₂ xᵣ → tᵣ (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ)) ≡ᶠ (λ x₁ x₂ xᵣ → t'ᵣ (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ)))
        → coeTE {E = subF E s sᵣ sₑ} (apᶠ (λ f γ → f (s γ)) T) Wᵣ (λ x xᵣ xₑ → tₑ (s x) (sᵣ x x xᵣ) (sₑ x xᵣ xₑ))
          ≡ᶠ (λ x xᵣ xₑ → t'ₑ (s x) (sᵣ x x xᵣ) (sₑ x xᵣ xₑ))
  []tCE s sᵣ sₑ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  subtE : (FA : Y → Set) (RA : RelF Yᵣ FA FA) (EA : EvF Yᵣ Yₑ RA)
          (t : (y : Y) → FA y) (tᵣ : TmR Yᵣ RA t t) (tₑ : TmE Yᵣ Yₑ EA t tᵣ)
          {f g : X → Y} (P : f ≡ᶠ g) {σᵣ : SubR Xᵣ Yᵣ f f} {τᵣ : SubR Xᵣ Yᵣ g g} (Pᵣ : coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P σᵣ ≡ᶠ τᵣ)
          {σₑ : SubE Xᵣ Yᵣ Xₑ Yₑ f σᵣ} {τₑ : SubE Xᵣ Yᵣ Xₑ Yₑ g τᵣ} (Pₑ : coeSE {Xₑ = Xₑ} {Yₑ = Yₑ} P Pᵣ σₑ ≡ᶠ τₑ)
          (W : (λ x → t (f x)) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ h y' → FA (h y')) (symᶠ P)) x) (t (g x))))
          (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RA (f x₁) (f x₂) (σᵣ x₁ x₂ xᵣ)} W W
                     (λ x₁ x₂ xᵣ → tᵣ (f x₁) (f x₂) (σᵣ x₁ x₂ xᵣ))
                ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (sR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} FA FA RA (symᶠ P) (symᶠ P) (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P Pᵣ))
                                            x₁ x₂ xᵣ (t (g x₁)) (t (g x₂)))
                                      (tᵣ (g x₁) (g x₂) (τᵣ x₁ x₂ xᵣ))))
        → coeTE {E = subF EA f σᵣ σₑ} W Wᵣ (λ x xᵣ xₑ → tₑ (f x) (σᵣ x x xᵣ) (σₑ x xᵣ xₑ))
          ≡ᶠ (λ x xᵣ xₑ → coeᶠ (hapE (sE {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} {Yₑ = Xₑ} {Xₑ = Yₑ} FA RA EA (symᶠ P) (symS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P P Pᵣ)
                                             (symSE P Pᵣ Pₑ)) x xᵣ xₑ (t (g x)) (tᵣ (g x) (g x) (τᵣ x x xᵣ)))
                                   (tₑ (g x) (τᵣ x x xᵣ) (τₑ x xᵣ xₑ)))
  subtE FA RA EA t tᵣ tₑ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ

  coe[]E : (s : X → Y) (sᵣ : SubR Xᵣ Yᵣ s s) (sₑ : SubE Xᵣ Yᵣ Xₑ Yₑ s sᵣ)
           {F G : Y → Set} (P : F ≡ᶠ G) {RB : RelF Yᵣ G G} {RA : RelF Yᵣ F F} (Pᵣ : RA ≡ᶠ rx P P RB)
           {EB : EvF Yᵣ Yₑ RB} {EA : EvF Yᵣ Yₑ RA} (Pₑ : EA ≡ᶠ ex P Pᵣ EB)
           {t : (y : Y) → F y} {tᵣ : TmR Yᵣ RA t t} (tₑ : TmE Yᵣ Yₑ EA t tᵣ)
           (W : (λ x → coeᶠ (hap P (s x)) (t (s x))) ≡ᶠ (λ x → coeᶠ (hap (apᶠ (λ K y' → K (s y')) P) x) (t (s x))))
           (Wᵣ : coeT {Xᵣ = Xᵣ} {R = λ x₁ x₂ xᵣ → RB (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ)} W W
                      (λ x₁ x₂ xᵣ → coeᶠ (hap5 Pᵣ (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ) (t (s x₁)) (t (s x₂))) (tᵣ (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ)))
                 ≡ᶠ (λ x₁ x₂ xᵣ → coeᶠ (hap5 (subR {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} s s sᵣ P P {RA = RA} {RB = RB} Pᵣ) x₁ x₂ xᵣ (t (s x₁)) (t (s x₂)))
                                       (tᵣ (s x₁) (s x₂) (sᵣ x₁ x₂ xᵣ))))
         → coeTE {E = subF EB s sᵣ sₑ} W Wᵣ
                 (λ x xᵣ xₑ → coeᶠ (hapE Pₑ (s x) (sᵣ x x xᵣ) (sₑ x xᵣ xₑ) (t (s x)) (tᵣ (s x) (s x) (sᵣ x x xᵣ))) (tₑ (s x) (sᵣ x x xᵣ) (sₑ x xᵣ xₑ)))
           ≡ᶠ (λ x xᵣ xₑ → coeᶠ (hapE (subE {Yᵣ = Xᵣ} {Xᵣ = Yᵣ} {Yₑ = Xₑ} {Xₑ = Yₑ} s sᵣ sₑ {RA = RA} {RB = RB} P Pᵣ {EA = EA} {EB = EB} Pₑ) x xᵣ xₑ (t (s x)) (tᵣ (s x) (s x) (sᵣ x x xᵣ)))
                                 (tₑ (s x) (sᵣ x x xᵣ) (sₑ x xᵣ xₑ)))
  coe[]E s sᵣ sₑ reflᶠ reflᶠ reflᶠ tₑ reflᶠ reflᶠ = reflᶠ

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  unlamoΠoCE : {O : Set} {G G' : Σ X (λ _ → O) → Set} (E : G ≡ᶠ G')
               {RB' : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G' G'} {RB : RelF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) G G}
               (Eᵣ : RB ≡ᶠ rx E E RB')
               {EB' : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB'} {EB : EvF (ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)) (ΣEo Xᵣ Xₑ) RB}
               (Eₑ : EB ≡ᶠ ex E Eᵣ EB')
               {s : (x : X) (o : O) → G (x , o)}
               {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (o₁ o₂ : O) (p : o₁ ≡ o₂) → RB (x₁ , o₁) (x₂ , o₂) (xᵣ , p) (f₁ o₁) (f₂ o₂)) s s}
               (sₑ : TmE Xᵣ Xₑ (ΠoF EB) s sᵣ)
               (W : (λ xo → coeᶠ (hap (apᶠ (λ K x → (o : O) → K (x , o)) E) (fst xo)) (s (fst xo)) (snd xo))
                    ≡ᶠ (λ xo → coeᶠ (hap E xo) (s (fst xo) (snd xo))))
               (Wᵣ : coeT {Xᵣ = ΣR Xᵣ (λ _ _ _ o₁ o₂ → o₁ ≡ o₂)} {R = RB'} W W
                          (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 (ΠoCR {Xᵣ = Xᵣ} E E {RB = RB} {RB' = RB'} Eᵣ) (fst xo₁) (fst xo₂) (fst xoᵣ) (s (fst xo₁)) (s (fst xo₂)))
                                                (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ)) (snd xo₁) (snd xo₂) (snd xoᵣ))
                     ≡ᶠ (λ xo₁ xo₂ xoᵣ → coeᶠ (hap5 Eᵣ xo₁ xo₂ xoᵣ (s (fst xo₁) (snd xo₁)) (s (fst xo₂) (snd xo₂)))
                                              (sᵣ (fst xo₁) (fst xo₂) (fst xoᵣ) (snd xo₁) (snd xo₂) (snd xoᵣ))))
             → coeTE {E = EB'} W Wᵣ
                     (λ xo xoᵣ xoₑ → coeᶠ (hapE (ΠoCE E {RB = RB} {RB' = RB'} Eᵣ {EB = EB} {EB' = EB'} Eₑ) (fst xo) (fst xoᵣ) (fst xoₑ) (s (fst xo)) (sᵣ (fst xo) (fst xo) (fst xoᵣ)))
                                          (sₑ (fst xo) (fst xoᵣ) (fst xoₑ)) (snd xo) (snd xoᵣ) (snd xoₑ))
               ≡ᶠ (λ xo xoᵣ xoₑ → coeᶠ (hapE Eₑ xo xoᵣ xoₑ (s (fst xo) (snd xo)) (sᵣ (fst xo) (fst xo) (fst xoᵣ) (snd xo) (snd xo) (snd xoᵣ)))
                                       (sₑ (fst xo) (fst xoᵣ) (fst xoₑ) (snd xo) (snd xoᵣ) (snd xoₑ)))
  unlamoΠoCE reflᶠ reflᶠ reflᶠ sₑ reflᶠ reflᶠ = reflᶠ

module _ {X : Set} {Xᵣ : X → X → Set} {Xₑ : (x : X) → Xᵣ x x → Set} where

  -- unlam along a Π conversion (unlam-ΠC).
  unlamΠCE : {F F' : X → Set} {RA : RelF Xᵣ F F} {RA' : RelF Xᵣ F' F'} (D : F ≡ᶠ F') (Dᵣ : RA ≡ᶠ rx D D RA')
             {EA : EvF Xᵣ Xₑ RA} {EA' : EvF Xᵣ Xₑ RA'} (Dₑ : EA ≡ᶠ ex D Dᵣ EA')
             (SD : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA) (λ y → F (fst y)) (λ y → F (fst y))}
                        (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))
                        (rx (apᶠ (λ K ya → K (fst ya)) D) (apᶠ (λ K ya → K (fst ya)) D) (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))))
             (SDₑ : subF {Xₑ = ΣE Xᵣ Xₑ EA} EA fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ)
                    ≡ᶠ ex (apᶠ (λ K ya → K (fst ya)) D) SD (subF {Xₑ = ΣE Xᵣ Xₑ EA} EA' fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ)))
             (SD' : _≡ᶠ_ {A = RelF (ΣR Xᵣ RA') (λ y → F' (fst y)) (λ y → F' (fst y))}
                         (λ y₁ y₂ yᵣ → RA' (fst y₁) (fst y₂) (fst yᵣ))
                         (rx (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) (apᶠ (λ K ya → K (fst ya)) (symᶠ D))
                             (λ y₁ y₂ yᵣ → RA (fst y₁) (fst y₂) (fst yᵣ))))
             (SD'ₑ : subF {Xₑ = ΣE Xᵣ Xₑ EA'} EA' fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ)
                     ≡ᶠ ex (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) SD' (subF {Xₑ = ΣE Xᵣ Xₑ EA'} EA fst (λ _ _ yᵣ → fst yᵣ) (λ _ _ yₑ → fst yₑ)))
             {G : Σ X F → Set} {G' : Σ X F' → Set}
             (E : G ≡ᶠ (λ xa → G' (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))))
             {RB : RelF (ΣR Xᵣ RA) G G} {RB' : RelF (ΣR Xᵣ RA') G' G'}
             (Eᵣ : RB ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA} E E (λ xa₁ xa₂ xaᵣ → RB' (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa₁) (snd xa₁))
                                                              (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa₂) (snd xa₂))
                                                              (fst xaᵣ , coeᶠ (hap5 SD xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))))
             {EB : EvF (ΣR Xᵣ RA) (ΣE Xᵣ Xₑ EA) RB} {EB' : EvF (ΣR Xᵣ RA') (ΣE Xᵣ Xₑ EA') RB'}
             (Eₑ : EB ≡ᶠ ex E Eᵣ (subF EB' (λ xa → fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) D) xa) (snd xa))
                                           (λ xa₁ xa₂ xaᵣ → fst xaᵣ , coeᶠ (hap5 SD xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                                           (λ xa xaᵣ xaₑ → fst xaₑ , coeᶠ (hapE SDₑ xa xaᵣ xaₑ (snd xa) (snd xaᵣ)) (snd xaₑ))))
             (E' : (λ xa → G (fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa))) ≡ᶠ G')
             (E'ᵣ : (λ xa₁ xa₂ xaᵣ → RB (fst xa₁ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa₁) (snd xa₁))
                                        (fst xa₂ , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa₂) (snd xa₂))
                                        (fst xaᵣ , coeᶠ (hap5 SD' xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ)))
                    ≡ᶠ rx {Xᵣ = ΣR Xᵣ RA'} E' E' RB')
             (E'ₑ : subF EB (λ xa → fst xa , coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa))
                            (λ xa₁ xa₂ xaᵣ → fst xaᵣ , coeᶠ (hap5 SD' xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ))
                            (λ xa xaᵣ xaₑ → fst xaₑ , coeᶠ (hapE SD'ₑ xa xaᵣ xaₑ (snd xa) (snd xaᵣ)) (snd xaₑ))
                    ≡ᶠ ex E' E'ᵣ EB')
             (Q : (λ x → (a : F x) → G (x , a)) ≡ᶠ (λ x → (a : F' x) → G' (x , a)))
             (Qᵣ : _≡ᶠ_ {A = RelF Xᵣ (λ x → (a : F x) → G (x , a)) (λ x → (a : F x) → G (x , a))}
                        (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))
                        (rx Q Q (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F' x₁) (a₂ : F' x₂) (aᵣ : RA' x₁ x₂ xᵣ a₁ a₂)
                                                  → RB' (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂))))
             {s : (x : X) (a : F x) → G (x , a)}
             {sᵣ : TmR Xᵣ (λ x₁ x₂ xᵣ f₁ f₂ → (a₁ : F x₁) (a₂ : F x₂) (aᵣ : RA x₁ x₂ xᵣ a₁ a₂) → RB (x₁ , a₁) (x₂ , a₂) (xᵣ , aᵣ) (f₁ a₁) (f₂ a₂)) s s}
             (sₑ : TmE Xᵣ Xₑ (ΠF EA EB) s sᵣ)
             (W : (λ xa → coeᶠ (hap Q (fst xa)) (s (fst xa)) (snd xa))
                  ≡ᶠ (λ xa → coeᶠ (hap E' xa) (s (fst xa) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa) (snd xa)))))
             (Wᵣ : coeT {Xᵣ = ΣR Xᵣ RA'} {R = RB'} W W
                        (λ xa₁ xa₂ xaᵣ → coeᶠ (hap5 Qᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) (s (fst xa₁)) (s (fst xa₂)))
                                              (sᵣ (fst xa₁) (fst xa₂) (fst xaᵣ)) (snd xa₁) (snd xa₂) (snd xaᵣ))
                   ≡ᶠ (λ xa₁ xa₂ xaᵣ → coeᶠ (hap5 E'ᵣ xa₁ xa₂ xaᵣ
                                                  (s (fst xa₁) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa₁) (snd xa₁)))
                                                  (s (fst xa₂) (coeᶠ (hap (apᶠ (λ K ya → K (fst ya)) (symᶠ D)) xa₂) (snd xa₂))))
                                            (sᵣ (fst xa₁) (fst xa₂) (fst xaᵣ) _ _ (coeᶠ (hap5 SD' xa₁ xa₂ xaᵣ (snd xa₁) (snd xa₂)) (snd xaᵣ)))))
           → coeTE {E = EB'} W Wᵣ
                   (λ xa xaᵣ xaₑ → coeᶠ (hapE (ΠCE D Dᵣ Dₑ SD SDₑ E Eᵣ {EB = EB} {EB' = EB'} Eₑ Q Qᵣ) (fst xa) (fst xaᵣ) (fst xaₑ)
                                              (s (fst xa)) (sᵣ (fst xa) (fst xa) (fst xaᵣ)))
                                        (sₑ (fst xa) (fst xaᵣ) (fst xaₑ)) (snd xa) (snd xaᵣ) (snd xaₑ))
             ≡ᶠ (λ xa xaᵣ xaₑ → coeᶠ (hapE E'ₑ xa xaᵣ xaₑ _ _)
                                     (sₑ (fst xa) (fst xaᵣ) (fst xaₑ) _ _ (coeᶠ (hapE SD'ₑ xa xaᵣ xaₑ (snd xa) (snd xaᵣ)) (snd xaₑ))))
  unlamΠCE reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ sₑ reflᶠ reflᶠ = reflᶠ

-- J along a morphism of based path spaces (JN): Δ is the source of σ,
-- Γ its target; ρ ranges over Δ ▷ A' ▷ IdV A' a'.  As
-- Syntax.RelationalModel's JNR, with the evidence: the image point's evidence
-- is σ's, then the coercions along X and Y.
module _ {Δ Γ : Set} {Δᵣ : Δ → Δ → Set} {Γᵣ : Γ → Γ → Set} {Δₑ : (δ : Δ) → Δᵣ δ δ → Set} {Γₑ : (γ : Γ) → Γᵣ γ γ → Set} where

  JNE : (s : Δ → Γ) (sᵣ : SubR Δᵣ Γᵣ s s) (sₑ : SubE Δᵣ Γᵣ Δₑ Γₑ s sᵣ)
        {FA : Γ → Set} {RA : RelF Γᵣ FA FA} {EA : EvF Γᵣ Γₑ RA}
        {a : (γ : Γ) → FA γ} (aᵣ : TmR Γᵣ RA a a) (aₑ : TmE Γᵣ Γₑ EA a aᵣ)
        {FC : Σ (Σ Γ FA) (λ p → a (fst p) ≡ snd p) → Set} {RC : RelF (ΣVR Γᵣ RA aᵣ) FC FC}
        {EC : EvF (ΣVR Γᵣ RA aᵣ) (ΣVE Γᵣ Γₑ EA {aᵣ = aᵣ} aₑ) RC}
        {FD : Γ → Set} {RD : RelF Γᵣ FD FD} {ED : EvF Γᵣ Γₑ RD}
        (e₀ : FD ≡ᶠ (λ γ → FC ((γ , a γ) , refl)))
        (e₀ᵣ : RD ≡ᶠ rx e₀ e₀ (λ γ₁ γ₂ γᵣ → RC ((γ₁ , a γ₁) , refl) ((γ₂ , a γ₂) , refl) ((γᵣ , aᵣ γ₁ γ₂ γᵣ) , refl)))
        (e₀ₑ : ED ≡ᶠ ex e₀ e₀ᵣ (subF EC (λ γ → (γ , a γ) , refl) (λ γ₁ γ₂ γᵣ → (γᵣ , aᵣ γ₁ γ₂ γᵣ) , refl)
                                       (λ γ γᵣ γₑ → (γₑ , aₑ γ γᵣ γₑ) , refl)))
        {d : (γ : Γ) → FD γ} (dᵣ : TmR Γᵣ RD d d) (dₑ : TmE Γᵣ Γₑ ED d dᵣ)
        {FA' : Δ → Set} {RA' : RelF Δᵣ FA' FA'} {EA' : EvF Δᵣ Δₑ RA'}
        {a' : (δ : Δ) → FA' δ} {a'ᵣ : TmR Δᵣ RA' a' a'} {a'ₑ : TmE Δᵣ Δₑ EA' a' a'ᵣ}
        {FC' : Σ (Σ Δ FA') (λ p → a' (fst p) ≡ snd p) → Set} {RC' : RelF (ΣVR Δᵣ RA' a'ᵣ) FC' FC'}
        {EC' : EvF (ΣVR Δᵣ RA' a'ᵣ) (ΣVE Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ) RC'}
        {FD' : Δ → Set} {RD' : RelF Δᵣ FD' FD'} {ED' : EvF Δᵣ Δₑ RD'}
        (e₀' : FD' ≡ᶠ (λ δ → FC' ((δ , a' δ) , refl)))
        (e₀ᵣ' : RD' ≡ᶠ rx e₀' e₀' (λ δ₁ δ₂ δᵣ → RC' ((δ₁ , a' δ₁) , refl) ((δ₂ , a' δ₂) , refl) ((δᵣ , a'ᵣ δ₁ δ₂ δᵣ) , refl)))
        (e₀ₑ' : ED' ≡ᶠ ex e₀' e₀ᵣ' (subF EC' (λ δ → (δ , a' δ) , refl) (λ δ₁ δ₂ δᵣ → (δᵣ , a'ᵣ δ₁ δ₂ δᵣ) , refl)
                                          (λ δ δᵣ δₑ → (δₑ , a'ₑ δ δᵣ δₑ) , refl)))
        {d' : (δ : Δ) → FD' δ} {d'ᵣ : TmR Δᵣ RD' d' d'} {d'ₑ : TmE Δᵣ Δₑ ED' d' d'ᵣ}
        (eA : FA' ≡ᶠ (λ δ → FA (s δ)))
        (eAᵣ : RA' ≡ᶠ rx eA eA (λ δ₁ δ₂ δᵣ → RA (s δ₁) (s δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eAₑ : EA' ≡ᶠ ex eA eAᵣ (subF EA s sᵣ sₑ))
        (ea : (λ δ → coeᶠ (hap eA δ) (a' δ)) ≡ᶠ (λ δ → a (s δ)))
        (eaᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RA (s δ₁) (s δ₂) (sᵣ δ₁ δ₂ δᵣ)} ea ea
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eAᵣ δ₁ δ₂ δᵣ (a' δ₁) (a' δ₂)) (a'ᵣ δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → aᵣ (s δ₁) (s δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eaₑ : coeTE {E = subF EA s sᵣ sₑ} ea eaᵣ (λ δ δᵣ δₑ → coeᶠ (hapE eAₑ δ δᵣ δₑ (a' δ) (a'ᵣ δ δ δᵣ)) (a'ₑ δ δᵣ δₑ))
               ≡ᶠ (λ δ δᵣ δₑ → aₑ (s δ) (sᵣ δ δ δᵣ) (sₑ δ δᵣ δₑ)))
        (eX : (λ (ρ : Σ (Σ Δ FA') (λ p → a' (fst p) ≡ snd p)) → FA' (fst (fst ρ))) ≡ᶠ (λ ρ → FA (s (fst (fst ρ)))))
        (eXᵣ : _≡ᶠ_ {A = RelF (ΣVR Δᵣ RA' a'ᵣ) (λ ρ → FA' (fst (fst ρ))) (λ ρ → FA' (fst (fst ρ)))}
                    (λ ρ₁ ρ₂ ρᵣ → RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                    (rx eX eX (λ ρ₁ ρ₂ ρᵣ → RA (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))))
        (eXₑ : subF {Xₑ = ΣVE Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ} EA' (λ ρ → fst (fst ρ)) (λ _ _ ρᵣ → fst (fst ρᵣ)) (λ _ _ ρₑ → fst (fst ρₑ))
               ≡ᶠ ex eX eXᵣ (subF {Xₑ = ΣVE Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ} EA (λ ρ → s (fst (fst ρ)))
                                  (λ ρ₁ ρ₂ ρᵣ → sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                  (λ ρ ρᵣ ρₑ → sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)))))
        (eY : (λ (ρ : Σ (Σ Δ FA') (λ p → a' (fst p) ≡ snd p)) → a' (fst (fst ρ)) ≡ snd (fst ρ))
              ≡ᶠ (λ ρ → a (s (fst (fst ρ))) ≡ coeᶠ (hap eX ρ) (snd (fst ρ))))
        (eYᵣ : _≡ᶠ_ {A = RelF (ΣVR Δᵣ RA' a'ᵣ) (λ ρ → a' (fst (fst ρ)) ≡ snd (fst ρ)) (λ ρ → a' (fst (fst ρ)) ≡ snd (fst ρ))}
                    (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) q₁ q₂
                                                  (a'ᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (snd (fst ρᵣ)))
                    (rx eY eY (λ ρ₁ ρ₂ ρᵣ q₁ q₂ → PathOver2 (RA (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))) q₁ q₂
                                                          (aᵣ (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                                                          (coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ))))))
        (eYₑ : subF {Xₑ = ΣVE Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ} (IdVF Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ) fst (λ _ _ ρᵣ → fst ρᵣ) (λ _ _ ρₑ → fst ρₑ)
               ≡ᶠ ex eY eYᵣ (subF {Xₑ = ΣVE Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ} (IdVF Γᵣ Γₑ EA {aᵣ = aᵣ} aₑ)
                                  (λ ρ → s (fst (fst ρ)) , coeᶠ (hap eX ρ) (snd (fst ρ)))
                                  (λ ρ₁ ρ₂ ρᵣ → sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                  (λ ρ ρᵣ ρₑ → sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)) , coeᶠ (hapE eXₑ ρ ρᵣ ρₑ (snd (fst ρ)) (snd (fst ρᵣ))) (snd (fst ρₑ)))))
        (eC : FC' ≡ᶠ (λ ρ → FC ((s (fst (fst ρ)) , coeᶠ (hap eX ρ) (snd (fst ρ))) , coeᶠ (hap eY ρ) (snd ρ))))
        (eCᵣ : RC' ≡ᶠ rx eC eC (λ ρ₁ ρ₂ ρᵣ → RC ((s (fst (fst ρ₁)) , coeᶠ (hap eX ρ₁) (snd (fst ρ₁))) , coeᶠ (hap eY ρ₁) (snd ρ₁))
                                                ((s (fst (fst ρ₂)) , coeᶠ (hap eX ρ₂) (snd (fst ρ₂))) , coeᶠ (hap eY ρ₂) (snd ρ₂))
                                                ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                                 , coeᶠ (hap5 eYᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))))
        (eCₑ : EC' ≡ᶠ ex eC eCᵣ
                       (subF EC (λ ρ → (s (fst (fst ρ)) , coeᶠ (hap eX ρ) (snd (fst ρ))) , coeᶠ (hap eY ρ) (snd ρ))
                                (λ ρ₁ ρ₂ ρᵣ → (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                              , coeᶠ (hap5 eYᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))
                                (λ ρ ρᵣ ρₑ → (sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)) , coeᶠ (hapE eXₑ ρ ρᵣ ρₑ (snd (fst ρ)) (snd (fst ρᵣ))) (snd (fst ρₑ)))
                                             , coeᶠ (hapE eYₑ ρ ρᵣ ρₑ (snd ρ) (snd ρᵣ)) (snd ρₑ))))
        (eD : FD' ≡ᶠ (λ δ → FD (s δ)))
        (eDᵣ : RD' ≡ᶠ rx eD eD (λ δ₁ δ₂ δᵣ → RD (s δ₁) (s δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (eDₑ : ED' ≡ᶠ ex eD eDᵣ (subF ED s sᵣ sₑ))
        (ed : (λ δ → coeᶠ (hap eD δ) (d' δ)) ≡ᶠ (λ δ → d (s δ)))
        (edᵣ : coeT {Xᵣ = Δᵣ} {R = λ δ₁ δ₂ δᵣ → RD (s δ₁) (s δ₂) (sᵣ δ₁ δ₂ δᵣ)} ed ed
                    (λ δ₁ δ₂ δᵣ → coeᶠ (hap5 eDᵣ δ₁ δ₂ δᵣ (d' δ₁) (d' δ₂)) (d'ᵣ δ₁ δ₂ δᵣ))
               ≡ᶠ (λ δ₁ δ₂ δᵣ → dᵣ (s δ₁) (s δ₂) (sᵣ δ₁ δ₂ δᵣ)))
        (edₑ : coeTE {E = subF ED s sᵣ sₑ} ed edᵣ (λ δ δᵣ δₑ → coeᶠ (hapE eDₑ δ δᵣ δₑ (d' δ) (d'ᵣ δ δ δᵣ)) (d'ₑ δ δᵣ δₑ))
               ≡ᶠ (λ δ δᵣ δₑ → dₑ (s δ) (sᵣ δ δ δᵣ) (sₑ δ δᵣ δₑ)))
        (W : (λ ρ → coeᶠ (hap eC ρ) (Jstd (λ z r → FC' ((fst (fst ρ) , z) , r)) (coeᶠ (hap e₀' (fst (fst ρ))) (d' (fst (fst ρ)))) (snd ρ)))
             ≡ᶠ (λ ρ → Jstd (λ z r → FC ((s (fst (fst ρ)) , z) , r)) (coeᶠ (hap e₀ (s (fst (fst ρ)))) (d (s (fst (fst ρ)))))
                            (coeᶠ (hap eY ρ) (snd ρ))))
        (Wᵣ : coeT {Xᵣ = ΣVR Δᵣ RA' a'ᵣ}
                   {R = λ ρ₁ ρ₂ ρᵣ → RC ((s (fst (fst ρ₁)) , coeᶠ (hap eX ρ₁) (snd (fst ρ₁))) , coeᶠ (hap eY ρ₁) (snd ρ₁))
                                        ((s (fst (fst ρ₂)) , coeᶠ (hap eX ρ₂) (snd (fst ρ₂))) , coeᶠ (hap eY ρ₂) (snd ρ₂))
                                        ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                         , coeᶠ (hap5 eYᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))}
                   W W
                   (λ ρ₁ ρ₂ ρᵣ → coeᶠ (hap5 eCᵣ ρ₁ ρ₂ ρᵣ _ _)
                      (JR (RA' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))) (a'ᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                          (λ z r → FC' ((fst (fst ρ₁) , z) , r)) (λ z r → FC' ((fst (fst ρ₂) , z) , r))
                          (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC' ((fst (fst ρ₁) , z₁) , r₁) ((fst (fst ρ₂) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ) c₁ c₂)
                          (coeᶠ (hap5 e₀ᵣ' (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) (d' (fst (fst ρ₁))) (d' (fst (fst ρ₂))))
                                (d'ᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                          (snd ρ₁) (snd ρ₂) (snd ρᵣ)))
              ≡ᶠ (λ ρ₁ ρ₂ ρᵣ →
                      JR (RA (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                         (aᵣ (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ))))
                         (λ z r → FC ((s (fst (fst ρ₁)) , z) , r)) (λ z r → FC ((s (fst (fst ρ₂)) , z) , r))
                         (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC ((s (fst (fst ρ₁)) , z₁) , r₁) ((s (fst (fst ρ₂)) , z₂) , r₂)
                                                          ((sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , zᵣ) , rᵣ) c₁ c₂)
                         (coeᶠ (hap5 e₀ᵣ (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))
                                     (d (s (fst (fst ρ₁)))) (d (s (fst (fst ρ₂)))))
                               (dᵣ (s (fst (fst ρ₁))) (s (fst (fst ρ₂))) (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)))))
                         (coeᶠ (hap eY ρ₁) (snd ρ₁)) (coeᶠ (hap eY ρ₂) (snd ρ₂)) (coeᶠ (hap5 eYᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))))
      → coeTE {Xₑ = ΣVE Δᵣ Δₑ EA' {aᵣ = a'ᵣ} a'ₑ}
              {E = subF EC (λ ρ → (s (fst (fst ρ)) , coeᶠ (hap eX ρ) (snd (fst ρ))) , coeᶠ (hap eY ρ) (snd ρ))
                           (λ ρ₁ ρ₂ ρᵣ → (sᵣ (fst (fst ρ₁)) (fst (fst ρ₂)) (fst (fst ρᵣ)) , coeᶠ (hap5 eXᵣ ρ₁ ρ₂ ρᵣ (snd (fst ρ₁)) (snd (fst ρ₂))) (snd (fst ρᵣ)))
                                         , coeᶠ (hap5 eYᵣ ρ₁ ρ₂ ρᵣ (snd ρ₁) (snd ρ₂)) (snd ρᵣ))
                           (λ ρ ρᵣ ρₑ → (sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)) , coeᶠ (hapE eXₑ ρ ρᵣ ρₑ (snd (fst ρ)) (snd (fst ρᵣ))) (snd (fst ρₑ)))
                                        , coeᶠ (hapE eYₑ ρ ρᵣ ρₑ (snd ρ) (snd ρᵣ)) (snd ρₑ))}
              W Wᵣ
              (λ ρ ρᵣ ρₑ → coeᶠ (hapE eCₑ ρ ρᵣ ρₑ _ _)
                 (JE (RA' (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))) (ape EA' (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)))
                     (a'ₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)))
                     (λ z r → FC' ((fst (fst ρ) , z) , r))
                     (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC' ((fst (fst ρ) , z₁) , r₁) ((fst (fst ρ) , z₂) , r₂) ((fst (fst ρᵣ) , zᵣ) , rᵣ) c₁ c₂)
                     (λ z zᵣ ez r rᵣ er c cᵣ → ape EC' ((fst (fst ρ) , z) , r) ((fst (fst ρᵣ) , zᵣ) , rᵣ) ((fst (fst ρₑ) , ez) , er) c cᵣ)
                     (coeᶠ (hapE e₀ₑ' (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)) (d' (fst (fst ρ))) (d'ᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))))
                           (d'ₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ))))
                     (snd (fst ρₑ)) (snd ρ) (snd ρᵣ) (snd ρₑ)))
        ≡ᶠ (λ ρ ρᵣ ρₑ →
              JE (RA (s (fst (fst ρ))) (s (fst (fst ρ))) (sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))))
                 (ape EA (s (fst (fst ρ))) (sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))) (sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ))))
                 (aₑ (s (fst (fst ρ))) (sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))) (sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ))))
                 (λ z r → FC ((s (fst (fst ρ)) , z) , r))
                 (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁ c₂ → RC ((s (fst (fst ρ)) , z₁) , r₁) ((s (fst (fst ρ)) , z₂) , r₂)
                                                  ((sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ)) , zᵣ) , rᵣ) c₁ c₂)
                 (λ z zᵣ ez r rᵣ er c cᵣ → ape EC ((s (fst (fst ρ)) , z) , r) ((sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ)) , zᵣ) , rᵣ)
                                                   ((sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)) , ez) , er) c cᵣ)
                 (coeᶠ (hapE e₀ₑ (s (fst (fst ρ))) (sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))) (sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)))
                             (d (s (fst (fst ρ)))) (dᵣ (s (fst (fst ρ))) (s (fst (fst ρ))) (sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ)))))
                       (dₑ (s (fst (fst ρ))) (sᵣ (fst (fst ρ)) (fst (fst ρ)) (fst (fst ρᵣ))) (sₑ (fst (fst ρ)) (fst (fst ρᵣ)) (fst (fst ρₑ)))))
                 (coeᶠ (hapE eXₑ ρ ρᵣ ρₑ (snd (fst ρ)) (snd (fst ρᵣ))) (snd (fst ρₑ)))
                 (coeᶠ (hap eY ρ) (snd ρ)) (coeᶠ (hap5 eYᵣ ρ ρ ρᵣ (snd ρ) (snd ρ)) (snd ρᵣ))
                 (coeᶠ (hapE eYₑ ρ ρᵣ ρₑ (snd ρ) (snd ρᵣ)) (snd ρₑ)))
  JNE s sᵣ sₑ aᵣ aₑ reflᶠ reflᶠ reflᶠ dᵣ dₑ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
      reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ = reflᶠ
