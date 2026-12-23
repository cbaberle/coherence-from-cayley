{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- A strict cell, together with its lifts at all worlds, is unique.
--
-- So the strict cells that the induction uses at each level need not be
-- computed (Induction.NextLevel).
--
-- For a family graph Fam Q (Q : Ob → Ob' → Set), take its strict model
-- I₂ = Interp (Fam Q) famcomp and its Cayley lifts Ω (OmegaF in
-- Evaluation.StrictLifts, at base worlds y : Ob'), and a cell type ΠW n B
-- whose body B is an identity tower over hom out of the word's first object
-- (Tw in Translation.CellShapes).  Then, at any strict point γ₂ and any Ω
-- points ω,
--
--   strictCellF Q n B tw γ₂ ω
--     : isContr (Σ (I₂.⟦ ΠW n B ⟧T γ₂)
--                  (λ c₂ → (y : Ob') → OmegaF.ΩT Q y (ΠW n B) (ω y) c₂)),
--
-- generically in n.  Its centre is the explicit oracle's strict cell on Fam
-- Q (Induction.Interface).  The proof is the strict analogue of evalCell in
-- Evaluation.CellTypes and of the layers in Evaluation.Restriction:
--
--   * RFam r: a strict point with Ω points over the worlds i = (y , w)
--     of a root r, whose root world is w (ωr, an outer equation); BFam:
--     Ω points over the base worlds y alone.  ContrR G A, ContrB F A: the
--     total space of (strict value, Ω lifts over the worlds) is
--     contractible.
--   * Body.ContrTw, by induction on Tw: at hom r d a singleton by funext,
--     since Fam Q R D is exactly the type of the evaluations at the worlds
--     (y , w) of r (homContr, after ωr); at Id A s t a path type in the
--     total space at A (idContr, through Σ≡E and happly); along a conversion
--     through I₂.⟦ e ⟧≈ and Ω≈ e (contrCong).
--   * Step.stepLayer: the layer Πo (Π (hom oz (oso r)) X), a new object
--     x₁ and a strict letter h₁ : Fam Q x₁ R.  Over the old root's worlds
--     the lifts are reindexed: the old world w with the letter's lift
--     ȟ : h₁ y ô ≡ Ωo r (ω (y , w)) is a singleton (along ωr), contracted
--     at (h₁ y ô , ȟc); what remains is the family rooted at x₁ over its
--     worlds (y , ô) (stepFam).  Then Σ over the strict cell commutes
--     with Π over x₁ and h₁ (Π-Σ-contr).
--   * Base.baseLayer: the layer ΠW zero X, objects a b c and letters
--     g : Fam Q b c, f : Fam Q a b.  The worlds of b and c with the lifts of
--     f and g are singletons, contracted at (f y â , refl) and
--     (g y (f y â) , refl); what remains is the family rooted at a over
--     its worlds (y , â) (baseFam).
--   * AllW, evalW: the induction on the word length, as in
--     Evaluation.CellTypes (ΠW (suc n) X = ΠW n (Πo (Π hom X))).
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.StrictUniqueness where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; module OmegaF ; hapΩ)
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Correctness.Syntax.Conversions using (reflˢ)
open import Cayley.Foundations.Prelude using (_≃_ ; ≃-sym ; _●_ ; isEquiv ; qinv→isEquiv ; isContr ; singl-contr ; funext
                                 ; inv ; inv-η ; _∙_ ; sym ; ap ; apd ; tr ; ∙-invˡ)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; happlyE ; happly₂E ; Σ≡E)
open import Cayley.Foundations.Propositions using (isContr-path)
import Cayley.Recursion.Step as RCo

------------------------------------------------------------------------
-- Generic lemmas.  (The first five are Evaluation.Restriction's, re-proved
-- here so that this module imports neither Evaluation.Restriction's
-- Translation.Tower nor Evaluation.EvaluationRelation.)

coeᶠ-isEquiv : {X Y : Set} (P : X ≡ᶠ Y) → isEquiv (coeᶠ P)
coeᶠ-isEquiv reflᶠ = qinv→isEquiv (λ y → y) (λ _ → refl) (λ _ → refl)

≡ᶠ→≃ : {X Y : Set} → X ≡ᶠ Y → X ≃ Y
≡ᶠ→≃ P = coeᶠ P , coeᶠ-isEquiv P

contr-≃ : {A B : Set} → A ≃ B → isContr B → isContr A
contr-≃ e (b , h) = inv e b , λ a → ap (inv e) (h (fst e a)) ∙ inv-η e a

-- A Π over a contractible type is its value at any point.
Π-contr-at : {C : Set} {D : C → Set} → isContr C → (c : C) → ((c' : C) → D c') ≃ D c
Π-contr-at {C} {D} (c₀ , h) c =
  (λ φ → φ c) , qinv→isEquiv from (λ φ → funext (λ c' → apd φ (k c'))) (λ d → ap (λ q → tr D q d) (∙-invˡ (h c)))
  where
    k : (c' : C) → c ≡ c'
    k c' = sym (h c) ∙ h c'
    from : D c → (c' : C) → D c'
    from d c' = tr D (k c') d

-- The same, curried.
contr₂ : {U : Set} {V : U → Set} {D : (u : U) → V u → Set} → isContr (Σ U V) → (u : U) (v : V u)
       → ((u' : U) (v' : V u') → D u' v') ≃ D u v
contr₂ {U} {V} {D} h u v =
  ((λ f i → f (fst i) (snd i)) , qinv→isEquiv (λ g a b → g (a , b)) (λ _ → refl) (λ _ → refl))
  ● Π-contr-at {D = λ i → D (fst i) (snd i)} h (u , v)

-- Left-based singletons are contractible.
singl-contr' : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
singl-contr' a = (a , refl) , λ { (x , refl) → refl }

-- Currying, from each side.
curryE : {A : Set} {B : A → Set} {Ψ : Σ A B → Set} → ((i : Σ A B) → Ψ i) ≃ ((a : A) (b : B a) → Ψ (a , b))
curryE = (λ k a b → k (a , b)) , qinv→isEquiv (λ k i → k (fst i) (snd i)) (λ _ → refl) (λ _ → refl)

uncurryE : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
         → ((a : A) (b : B a) → C a b) ≃ ((i : Σ A B) → C (fst i) (snd i))
uncurryE = (λ k i → k (fst i) (snd i)) , qinv→isEquiv (λ k a b → k (a , b)) (λ _ → refl) (λ _ → refl)

-- Σ over a Π-type, with the predicate pointwise: products of
-- contractible total spaces.
ΠΣ : {K : Set} {S : K → Set} (R : (k : K) → S k → Set)
   → Σ ((k : K) → S k) (λ s → (k : K) → R k (s k)) ≃ ((k : K) → Σ (S k) (R k))
ΠΣ R = (λ s k → fst s k , snd s k) , qinv→isEquiv (λ t → (λ k → fst (t k)) , (λ k → snd (t k))) (λ _ → refl) (λ _ → refl)

Π-isContr : {K : Set} {P : K → Set} → ((k : K) → isContr (P k)) → isContr ((k : K) → P k)
Π-isContr c = (λ k → fst (c k)) , λ f → funext (λ k → snd (c k) (f k))

Π-Σ-contr : {K : Set} (S : K → Set) (R : (k : K) → S k → Set)
          → ((k : K) → isContr (Σ (S k) (R k))) → isContr (Σ ((k : K) → S k) (λ s → (k : K) → R k (s k)))
Π-Σ-contr S R c = contr-≃ (ΠΣ R) (Π-isContr c)

-- Based singletons along an outer equation of the base, and their point.
outerSingl : {W : Set} (v : W) (Ψ : W → W) (eq : (w : W) → Ψ w ≡ᶠ w) → isContr (Σ W (λ w → v ≡ Ψ w))
outerSingl v Ψ eq = contr-≃ (Σ-fib (λ w → ≡ᶠ→≃ (apᶠ (λ z → v ≡ z) (eq w)))) (singl-contr v)

outerPt : {W : Set} (v : W) (Ψ : W → W) (eq : (w : W) → Ψ w ≡ᶠ w) → v ≡ Ψ v
outerPt v Ψ eq = coeᶠ (apᶠ (λ z → v ≡ z) (symᶠ (eq v))) refl

-- Paths over a path, in a family of predicates, are paths of the total
-- space over it.
POΠE : {I A : Set} (W : I → A → Set) {s t : A} (p : s ≡ t) (š : (i : I) → W i s) (ť : (i : I) → W i t)
     → (tr (λ a → (i : I) → W i a) p š ≡ ť) ≃ ((i : I) → PO (W i) p (š i) (ť i))
POΠE W refl š ť = happlyE

-- The identity level of a contractible total space.
idContr : {I A : Set} (W : I → A → Set) → isContr (Σ A (λ a → (i : I) → W i a))
        → (s t : A) (š : (i : I) → W i s) (ť : (i : I) → W i t)
        → isContr (Σ (s ≡ t) (λ p → (i : I) → PO (W i) p (š i) (ť i)))
idContr W c s t š ť =
  contr-≃ (≃-sym (Σ≡E ● Σ-fib (λ p → POΠE W p š ť))) (isContr-path c (s , š) (t , ť))

-- Along outer equations of the value type and of the predicates.
contrCong : {I A A' : Set} (P : A ≡ᶠ A') {W : I → A → Set} {W' : I → A' → Set}
          → ((i : I) (a : A) → W i a ≡ᶠ W' i (coeᶠ P a))
          → isContr (Σ A (λ a → (i : I) → W i a)) → isContr (Σ A' (λ a → (i : I) → W' i a))
contrCong reflᶠ eW c = contr-≃ (Σ-fib (λ a → Π-fib (λ i → ≡ᶠ→≃ (symᶠ (eW i a))))) c

------------------------------------------------------------------------

module _ {Ob Ob' : Set} (Q : Ob → Ob' → Set) where

  module I₂ = Interp (RCo.Fam Ob Q) (RCo.famcomp Ob Q)

  Fm : Ob → Ob → Set
  Fm = RCo.Fam Ob Q

  ----------------------------------------------------------------------
  -- The hom base: the strict homs out of R are the evaluations at its
  -- worlds, so a strict hom with prescribed values there is unique.

  homContr : {R D : Ob} (v : (i : Σ Ob' (λ y → Q R y)) → Q D (fst i))
           → isContr (Σ (Fm R D) (λ u → (i : Σ Ob' (λ y → Q R y)) → u (fst i) (snd i) ≡ v i))
  homContr {R} {D} v =
    contr-≃ (Σ-fib (λ u → curryE ● ≃-sym (happly₂E {f = u} {g = λ y w → v (y , w)})))
            (singl-contr' (λ y w → v (y , w)))

  ----------------------------------------------------------------------
  -- Families of Ω points.

  -- Rooted at r: over the worlds i = (y , w) of r, whose root world is w.
  record RFam {Γ : Con} (r : Obj Γ) : SSet where
    constructor rfam
    field
      γ₂ : I₂.⟦ Γ ⟧C
      ω  : (i : Σ Ob' (λ y → Q (I₂.⟦ r ⟧o γ₂) y)) → OmegaF.ΩC Q (fst i) Γ γ₂
      ωr : (i : Σ Ob' (λ y → Q (I₂.⟦ r ⟧o γ₂) y)) → OmegaF.Ωo Q (fst i) r (ω i) ≡ᶠ snd i

  ContrR : {Γ : Con} {r : Obj Γ} → RFam r → Ty Γ → Set
  ContrR {Γ} {r} G A =
    isContr (Σ (I₂.⟦ A ⟧T γ₂) (λ a → (i : Σ Ob' (λ y → Q (I₂.⟦ r ⟧o γ₂) y)) → OmegaF.ΩT Q (fst i) A (ω i) a))
    where open RFam G

  -- Over the base worlds alone.
  record BFam (Γ : Con) : SSet where
    constructor bfam
    field
      γ₂ : I₂.⟦ Γ ⟧C
      ω  : (y : Ob') → OmegaF.ΩC Q y Γ γ₂

  ContrB : {Γ : Con} → BFam Γ → Ty Γ → Set
  ContrB {Γ} F A = isContr (Σ (I₂.⟦ A ⟧T γ₂) (λ a → (y : Ob') → OmegaF.ΩT Q y A (ω y) a))
    where open BFam F

  ----------------------------------------------------------------------
  -- The body: every identity tower over hom out of the root.

  module Body {Γ : Con} (r : Obj Γ) (G : RFam r) where
    open RFam G

    ContrHom : (d : Obj Γ) → ContrR G (hom r d)
    ContrHom d =
      contr-≃ (Σ-fib (λ u → Π-fib (λ i →
                 ≡ᶠ→≃ (apᶠ (λ v → u (fst i) v ≡ OmegaF.Ωo Q (fst i) d (ω i)) (ωr i)))))
              (homContr (λ i → OmegaF.Ωo Q (fst i) d (ω i)))

    ContrId : {A : Ty Γ} → ContrR G A → (s t : Tm Γ A) → ContrR G (Id A s t)
    ContrId {A} c s t =
      idContr (λ i → OmegaF.ΩT Q (fst i) A (ω i)) c (I₂.⟦ s ⟧t γ₂) (I₂.⟦ t ⟧t γ₂)
              (λ i → OmegaF.Ωt Q (fst i) s (ω i)) (λ i → OmegaF.Ωt Q (fst i) t (ω i))

    ContrConv : {A A' : Ty Γ} (eq : A ≈ A') → ContrR G A → ContrR G A'
    ContrConv {A} {A'} eq =
      contrCong (hap I₂.⟦ eq ⟧≈ γ₂) {W = λ i → OmegaF.ΩT Q (fst i) A (ω i)} {W' = λ i → OmegaF.ΩT Q (fst i) A' (ω i)}
                (λ i a → hapΩ (OmegaF.Ω≈ Q (fst i) eq) γ₂ (ω i) a)

    ContrTw : {A : Ty Γ} → Tw r A → ContrR G A
    ContrTw (twHom _ d reflˢ) = ContrHom d
    ContrTw (twId tA s t)     = ContrId (ContrTw tA) s t
    ContrTw (twConv eq tA)    = ContrConv eq (ContrTw tA)

  ----------------------------------------------------------------------
  -- The step layer: Πo (Π (hom oz (oso r)) X), a new object x₁ and a
  -- strict letter h₁ : Fm x₁ R into the old root.

  -- Moving the old root's world inward, past the new object and letter.
  permS : {R : Ob} {A₂ : Ob → Set} {Z : (y : Ob') → Q R y → (x : Ob) → Q x y → A₂ x → Set}
          {Ψ : (y : Ob') (w : Q R y) (x : Ob) (ô : Q x y) (h : A₂ x) → Z y w x ô h → Set}
        → ((y : Ob') (w : Q R y) (x : Ob) (ô : Q x y) (h : A₂ x) (ȟ : Z y w x ô h) → Ψ y w x ô h ȟ)
          ≃ ((x : Ob) (h : A₂ x) (y : Ob') (ô : Q x y) (w : Q R y) (ȟ : Z y w x ô h) → Ψ y w x ô h ȟ)
  permS = (λ k x h y ô w ȟ → k y w x ô h ȟ) , qinv→isEquiv (λ k y w x ô h ȟ → k x h y ô w ȟ) (λ _ → refl) (λ _ → refl)

  module Step {Γ : Con} (r : Obj Γ) where

    Γ⁺ : Con
    Γ⁺ = Γ ▷o ▷ hom oz (oso r)

    module _ (G : RFam r) where
      open RFam G

      -- The old root's world of a world of the new object, and the
      -- letter's lift there, along ωr.
      iOld : {x₁ : Ob} (h₁ : Fm x₁ (I₂.⟦ r ⟧o γ₂)) → Σ Ob' (λ y → Q x₁ y) → Σ Ob' (λ y → Q (I₂.⟦ r ⟧o γ₂) y)
      iOld h₁ i' = fst i' , h₁ (fst i') (snd i')

      ȟc : {x₁ : Ob} (h₁ : Fm x₁ (I₂.⟦ r ⟧o γ₂)) (i' : Σ Ob' (λ y → Q x₁ y))
         → h₁ (fst i') (snd i') ≡ OmegaF.Ωo Q (fst i') r (ω (iOld h₁ i'))
      ȟc h₁ i' = outerPt (h₁ (fst i') (snd i')) (λ w → OmegaF.Ωo Q (fst i') r (ω (fst i' , w))) (λ w → ωr (fst i' , w))

      -- The family rooted at the new object.
      stepFam : (x₁ : Ob) (h₁ : Fm x₁ (I₂.⟦ r ⟧o γ₂)) → RFam {Γ⁺} (os oz)
      stepFam x₁ h₁ = rfam ((γ₂ , x₁) , h₁) (λ i' → (ω (iOld h₁ i') , snd i') , ȟc h₁ i') (λ i' → reflᶠ)

      -- The Ω lifts at the layer, as lifts over the new families.
      stepΩ : (X : Ty Γ⁺) (F : I₂.⟦ Πo (Π (hom oz (oso r)) X) ⟧T γ₂)
            → ((i : Σ Ob' (λ y → Q (I₂.⟦ r ⟧o γ₂) y)) → OmegaF.ΩT Q (fst i) (Πo (Π (hom oz (oso r)) X)) (ω i) F)
              ≃ ((x₁ : Ob) (h₁ : Fm x₁ (I₂.⟦ r ⟧o γ₂)) (i' : Σ Ob' (λ y → Q x₁ y))
                 → OmegaF.ΩT Q (fst i') X (RFam.ω (stepFam x₁ h₁) i') (F x₁ h₁))
      stepΩ X F =
          curryE
        ● permS
        ● Π-fib (λ x₁ → Π-fib (λ h₁ → Π-fib (λ y → Π-fib (λ ô →
            contr₂ (outerSingl (h₁ y ô) (λ w → OmegaF.Ωo Q y r (ω (y , w))) (λ w → ωr (y , w)))
                   (h₁ y ô) (ȟc h₁ (y , ô))))))
        ● Π-fib (λ x₁ → Π-fib (λ h₁ → uncurryE))

      stepLayer : (X : Ty Γ⁺) → ((x₁ : Ob) (h₁ : Fm x₁ (I₂.⟦ r ⟧o γ₂)) → ContrR (stepFam x₁ h₁) X)
                → ContrR G (Πo (Π (hom oz (oso r)) X))
      stepLayer X hyp =
        contr-≃ (Σ-fib (stepΩ X))
          (Π-Σ-contr (λ x₁ → I₂.⟦ Π (hom oz (oso r)) X ⟧T (γ₂ , x₁))
                     (λ x₁ F₁ → (h₁ : Fm x₁ (I₂.⟦ r ⟧o γ₂)) (i' : Σ Ob' (λ y → Q x₁ y))
                              → OmegaF.ΩT Q (fst i') X (RFam.ω (stepFam x₁ h₁) i') (F₁ h₁))
            (λ x₁ → Π-Σ-contr (λ h₁ → I₂.⟦ X ⟧T ((γ₂ , x₁) , h₁))
                              (λ h₁ a → (i' : Σ Ob' (λ y → Q x₁ y)) → OmegaF.ΩT Q (fst i') X (RFam.ω (stepFam x₁ h₁) i') a)
                              (λ h₁ → hyp x₁ h₁)))

  ----------------------------------------------------------------------
  -- The base layer: ΠW zero X, objects a b c and letters g : b → c,
  -- f : a → b.

  -- The word first, then the base world and the first world, then each
  -- world next to its letter's lift.
  permB : {Ψ : (y : Ob') (a : Ob) (â : Q a y) (b : Ob) (b̂ : Q b y) (c : Ob) (ĉ : Q c y) (g : Fm b c) (ǧ : g y b̂ ≡ ĉ)
               (f : Fm a b) (f̌ : f y â ≡ b̂) → Set}
        → ((y : Ob') (a : Ob) (â : Q a y) (b : Ob) (b̂ : Q b y) (c : Ob) (ĉ : Q c y) (g : Fm b c) (ǧ : g y b̂ ≡ ĉ)
           (f : Fm a b) (f̌ : f y â ≡ b̂) → Ψ y a â b b̂ c ĉ g ǧ f f̌)
          ≃ ((a b c : Ob) (g : Fm b c) (f : Fm a b) (y : Ob') (â : Q a y) (b̂ : Q b y) (f̌ : f y â ≡ b̂)
             (ĉ : Q c y) (ǧ : g y b̂ ≡ ĉ) → Ψ y a â b b̂ c ĉ g ǧ f f̌)
  permB = (λ k a b c g f y â b̂ f̌ ĉ ǧ → k y a â b b̂ c ĉ g ǧ f f̌)
        , qinv→isEquiv (λ k y a â b b̂ c ĉ g ǧ f f̌ → k a b c g f y â b̂ f̌ ĉ ǧ) (λ _ → refl) (λ _ → refl)

  module Base {Γ : Con} (F : BFam Γ) where
    open BFam F

    Γ₀ : Con
    Γ₀ = Γ ▷W zero

    -- The family rooted at the word's first object: the worlds of b and
    -- c are the composites, with the letters' lifts refl.
    baseFam : (a b c : Ob) (g : Fm b c) (f : Fm a b) → RFam {Γ₀} (fstW zero)
    baseFam a b c g f =
      rfam (((((γ₂ , a) , b) , c) , g) , f)
           (λ i' → ((((ω (fst i') , snd i') , f (fst i') (snd i')) , g (fst i') (f (fst i') (snd i'))) , refl) , refl)
           (λ i' → reflᶠ)

    -- The Ω lifts at the layer, as lifts over the rooted families.
    baseΩ : (X : Ty Γ₀) (C : I₂.⟦ ΠW zero X ⟧T γ₂)
          → ((y : Ob') → OmegaF.ΩT Q y (ΠW zero X) (ω y) C)
            ≃ ((a b c : Ob) (g : Fm b c) (f : Fm a b) (i' : Σ Ob' (λ y → Q a y))
               → OmegaF.ΩT Q (fst i') X (RFam.ω (baseFam a b c g f) i') (C a b c g f))
    baseΩ X C =
        permB
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ y → Π-fib (λ â →
          contr₂ (singl-contr (f y â)) (f y â) refl)))))))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ y → Π-fib (λ â →
          contr₂ (singl-contr (g y (f y â))) (g y (f y â)) refl)))))))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → uncurryE)))))

    baseLayer : (X : Ty Γ₀) → ((a b c : Ob) (g : Fm b c) (f : Fm a b) → ContrR (baseFam a b c g f) X)
              → ContrB F (ΠW zero X)
    baseLayer X hyp =
      contr-≃ (Σ-fib (baseΩ X))
        (Π-Σ-contr (λ a → (b c : Ob) (g : Fm b c) (f : Fm a b) → I₂.⟦ X ⟧T (((((γ₂ , a) , b) , c) , g) , f))
                   (λ a C → (b c : Ob) (g : Fm b c) (f : Fm a b) (i' : Σ Ob' (λ y → Q a y))
                          → OmegaF.ΩT Q (fst i') X (RFam.ω (baseFam a b c g f) i') (C b c g f))
          (λ a → Π-Σ-contr (λ b → (c : Ob) (g : Fm b c) (f : Fm a b) → I₂.⟦ X ⟧T (((((γ₂ , a) , b) , c) , g) , f))
                           (λ b C → (c : Ob) (g : Fm b c) (f : Fm a b) (i' : Σ Ob' (λ y → Q a y))
                                  → OmegaF.ΩT Q (fst i') X (RFam.ω (baseFam a b c g f) i') (C c g f))
          (λ b → Π-Σ-contr (λ c → (g : Fm b c) (f : Fm a b) → I₂.⟦ X ⟧T (((((γ₂ , a) , b) , c) , g) , f))
                           (λ c C → (g : Fm b c) (f : Fm a b) (i' : Σ Ob' (λ y → Q a y))
                                  → OmegaF.ΩT Q (fst i') X (RFam.ω (baseFam a b c g f) i') (C g f))
          (λ c → Π-Σ-contr (λ g → (f : Fm a b) → I₂.⟦ X ⟧T (((((γ₂ , a) , b) , c) , g) , f))
                           (λ g C → (f : Fm a b) (i' : Σ Ob' (λ y → Q a y))
                                  → OmegaF.ΩT Q (fst i') X (RFam.ω (baseFam a b c g f) i') (C f))
          (λ g → Π-Σ-contr (λ f → I₂.⟦ X ⟧T (((((γ₂ , a) , b) , c) , g) , f))
                           (λ f C → (i' : Σ Ob' (λ y → Q a y)) → OmegaF.ΩT Q (fst i') X (RFam.ω (baseFam a b c g f) i') C)
          (λ f → hyp a b c g f))))))

  ----------------------------------------------------------------------
  -- The induction on the word length: plumbing only (as Evaluation.CellTypes).

  -- P at every rooted family of a word of length n.
  AllW : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) (P : RFam {Γ ▷W n} (fstW n) → Set) → Set
  AllW zero    F P = (a b c : Ob) (g : Fm b c) (f : Fm a b) → P (Base.baseFam F a b c g f)
  AllW (suc n) F P =
    AllW n F (λ G → (x₁ : Ob) (h₁ : Fm x₁ (I₂.⟦ fstW n ⟧o (RFam.γ₂ G))) → P (Step.stepFam (fstW n) G x₁ h₁))

  AllW-map : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) {P Q : RFam {Γ ▷W n} (fstW n) → Set}
           → ((G : RFam {Γ ▷W n} (fstW n)) → P G → Q G) → AllW n F P → AllW n F Q
  AllW-map zero    F k h a b c g f = k _ (h a b c g f)
  AllW-map (suc n) F k h = AllW-map n F (λ G hG x₁ h₁ → k _ (hG x₁ h₁)) h

  AllW-intro : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) {P : RFam {Γ ▷W n} (fstW n) → Set}
             → ((G : RFam {Γ ▷W n} (fstW n)) → P G) → AllW n F P
  AllW-intro zero    F k a b c g f = k _
  AllW-intro (suc n) F k = AllW-intro n F (λ G x₁ h₁ → k _)

  -- Through the layers of the word.
  evalW : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) (X : Ty (Γ ▷W n)) → AllW n F (λ G → ContrR G X) → ContrB F (ΠW n X)
  evalW zero    F X h = Base.baseLayer F X h
  evalW (suc n) F X h =
    evalW n F (Πo (Π (hom oz (oso (fstW n))) X)) (AllW-map n F (λ G hG → Step.stepLayer (fstW n) G X hG) h)

  ----------------------------------------------------------------------
  -- A strict cell with its Ω lifts at every base world is unique.

  strictCellF : (n : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W n)) → Tw (fstW n) B
             → (γ₂ : I₂.⟦ Γ ⟧C) (ω : (y : Ob') → OmegaF.ΩC Q y Γ γ₂)
             → isContr (Σ (I₂.⟦ ΠW n B ⟧T γ₂) (λ c₂ → (y : Ob') → OmegaF.ΩT Q y (ΠW n B) (ω y) c₂))
  strictCellF n B tw γ₂ ω =
    evalW n (bfam γ₂ ω) B (AllW-intro n (bfam γ₂ ω) (λ G → Body.ContrTw (fstW n) G tw))
