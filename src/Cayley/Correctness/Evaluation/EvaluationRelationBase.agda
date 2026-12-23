{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- The lemmas behind the evaluation relation that do not mention it: how
-- coercions, transports, and the interpretation of J behave on its three
-- sides.
--
-- The first half is generic: agreement of worlds (WO), paths over five
-- paths in a three-sided relation (POE), congruences for heterogeneous
-- equality with many arguments, and views of J-terms and of the
-- conversions reflV≈ and JN.  The second half is over a graph H with a
-- composition m and a base world y: the evaluation of arrows (EvHomΩ) and
-- its compatibility with composition (mLemmaΩ), the translated variable,
-- reflexivity, and J at a point (vẑ≅, rvPt, JGat), and the components of
-- the morphism of based path spaces in the conversion JN (the lemmas τ…
-- and JNEM…).  Evaluation.EvaluationRelation re-exports everything here.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.EvaluationRelationBase where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (Assocᴸ ; vh)
open import Cayley.Correctness.Syntax.Conversions using (⟨_⟩ ; cc ; _≡ˢ_ ; reflˢ ; _≅_ ; _,≅_ ; tyeq ; tmeq ; substh)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Generic using (module IdVTr)
open import Cayley.Correctness.Translation.Kernel using (rVG ; SReflG ; EV ; JG)
open import Cayley.Correctness.Evaluation.K4Template using (_∙J_ ; apJ ; symJ ; trJ)
open import Cayley.Foundations.Prelude using (ap ; happly ; _∙_ ; ∙-unitʳ)
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; PredF ; hapΩ ; SubΩ ; coeSΩ ; TmΩ ; coeTΩ ; ObΩ ; coeOΩ ; module Omega)
open import Cayley.Correctness.Evaluation.GenericConstructors using (module EvG)
open import Cayley.Correctness.Evaluation.OuterFunext using (funextᶠ ; funext≅ᶠ ; DJ)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᵗ_ ; _≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≅ᶠ-sym ; ≅ᶠ-tr ; ≅→≡ᶠ ; ≡→≅ᶠ ; reflᵗ)
open import Cayley.Correctness.Evaluation.Chaining using (module Chain)
open import Cayley.Correctness.Evaluation.GenericJ using (module JGB)
import Cayley.Recursion.Step as RCo
import Cayley.LowLevels.Level2.Correctness as A3L2

hapS : {X Y : Set} {f g : X → Y} → f ≡ᶠ g → (x : X) → f x ≡ᶠ g x
hapS reflᶠ x = reflᶠ

hapD : {X : Set} {Y : X → Set} {f g : (x : X) → Y x} → f ≡ᶠ g → (x : X) → f x ≡ᶠ g x
hapD reflᶠ x = reflᶠ

-- happly of a path composed with refl on the right.
hh : {X : Set} {Y : X → Set} {Z : (x : X) → Y x → Set} {f g : (x : X) (y : Y x) → Z x y} (P : f ≡ g) (x : X) (y : Y x)
   → happly (happly (P ∙ refl) x) y ≡ happly (happly P x) y
hh refl x y = refl

------------------------------------------------------------------------
-- Worlds.

-- Two worlds agree, over the base world's path and an object path.
WO : {Ob : Set} {H : Ob → Ob → Set} {y₁ y o₁ o₂ : Ob} → y₁ ≡ y → o₁ ≡ o₂ → H y₁ o₁ → H y o₂ → Set
WO refl refl w w' = w ≡ w'

-- The same, with the source object read along an outer equation.
WO3 : {Ob : Set} {H : Ob → Ob → Set} {y₁ y o₁ o' o₂ : Ob} → o₁ ≡ᶠ o' → y₁ ≡ y → o₁ ≡ o₂ → H y₁ o' → H y o₂ → Set
WO3 {H = H} reflᶠ py p w w' = WO {H = H} py p w w'

-- World agreement along a coerced source world, for any two outer
-- readings of the source object (K).
WOC : {Ob : Set} {H : Ob → Ob → Set} {y₁ y o₁ o' o'' o₂ : Ob} (P : o₁ ≡ᶠ o') (P' : o₁ ≡ᶠ o'') (E : H y₁ o'' ≡ᶠ H y₁ o')
      {py : y₁ ≡ y} {p : o₁ ≡ o₂} {w : H y₁ o''} {w' : H y o₂}
    → WO3 {H = H} P' py p w w' → WO3 {H = H} P py p (coeᶠ E w) w'
WOC reflᶠ reflᶠ reflᶠ q = q

WOC≅ : {Ob : Set} {H : Ob → Ob → Set} {y₁ y o₁ o' o'' o₂ : Ob} (P : o₁ ≡ᶠ o') (P' : o₁ ≡ᶠ o'') (E : H y₁ o'' ≡ᶠ H y₁ o')
       {py : y₁ ≡ y} {p : o₁ ≡ o₂} {w : H y₁ o''} {w' : H y o₂} (q : WO3 {H = H} P' py p w w')
     → WOC {H = H} P P' E q ≅ᶠ q
WOC≅ reflᶠ reflᶠ reflᶠ q = hᶠ reflᶠ reflᶠ

-- A world agreement read as one over equal data (K).
WO3≡ : {Ob : Set} {H : Ob → Ob → Set} {y₁ y o₁ o' o₂ y₁' o₁' o₂' : Ob}
       (P : o₁ ≡ᶠ o') {py : y₁ ≡ y} {p : o₁ ≡ o₂} {w : H y₁ o'} {w' : H y o₂}
       {py' : y₁' ≡ y} {p' : o₁' ≡ o₂'} {v : H y₁' o₁'} {v' : H y o₂'}
     → y₁ ≡ᶠ y₁' → o' ≡ᶠ o₁' → o₂ ≡ᶠ o₂' → py ≅ᶠ py' → p ≅ᶠ p' → w ≅ᶠ v → w' ≅ᶠ v'
     → WO3 {H = H} P py p w w' ≡ᶠ WO {H = H} py' p' v v'
WO3≡ reflᶠ reflᶠ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------
-- Paths over five paths, in a three-sided relation between a relational
-- value, its Ω lift, and a translated value: J on the two paths, then on
-- the three paths over.

-- A view of a term as a J-term (FLv): matching jcV fixes the term, its
-- context, and its type as dot patterns, as FL's own clause at Jc does,
-- so that calls under it keep their indices.
data JcV : {Θ : Con} {T : Ty Θ} → Tm Θ T → SSet where
  jcV : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
      → JcV (Jc C eD d)

-- A product of outer types, for JNHyps.
infixr 2 _×₁_
infixr 4 _,₁_
record _×₁_ (P Q : SSet₁) : SSet₁ where
  constructor _,₁_
  field
    π₁ : P
    π₂ : Q

-- The base context of a J-term's view.
vΓ : {Θ : Con} {T : Ty Θ} {t : Tm Θ T} → JcV t → Con
vΓ (jcV {Γ} eD d) = Γ

-- The type and the base point of a J-term's view.
vA : {Θ : Con} {T : Ty Θ} {t : Tm Θ T} (v : JcV t) → Ty (vΓ v)
vA (jcV {A = A} eD d) = A

va : {Θ : Con} {T : Ty Θ} {t : Tm Θ T} (v : JcV t) → Tm (vΓ v) (vA v)
va (jcV {a = a} eD d) = a

-- Views of the conversions reflV≈ and JN, and of the morphism of based
-- path spaces in JN, for the same reason as JcV: the lemmas below take
-- the conversion (or the substitution) whole, so that the termination
-- checker measures their calls as if they were made in the clauses of
-- Ev≈s and Ev≈t at reflV≈ and JN.
data RVw : {Δ Γ : Con} {σ τ : Sub Δ Γ} → σ ≈s τ → SSet where
  rvw : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (E : Id A a a ≈ IdV A a [ id , coe (sym≈ [id]) a ]T) → RVw (reflV≈ {a = a} E)

data JTw : {Ψ Θ : Con} → Sub Ψ Θ → SSet where
  jtw : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
        (X : A' [ wk ]T [ wk ]T ≈ A [ σ ∘ (wk ∘ wk) ]T)
        (Y : IdV A' a' [ wk ]T ≈ IdV A a [ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ]T)
      → JTw ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz)

-- A substitution into a twice-extended context, by its components.
data TripV : {Ψ Θ : Con} → Sub Ψ Θ → SSet where
  tripv : {Ψ Γ : Con} {A : Ty Γ} {a : Tm Γ A} (τ : Sub Ψ Γ) (s : Tm Ψ (A [ τ ]T)) (t : Tm Ψ (IdV A a [ τ , s ]T))
        → TripV ((τ , s) , t)

data JNw : {Θ : Con} {T : Ty Θ} {s t : Tm Θ T} → s ≈t t → SSet where
  jnw : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)}
        {D : Ty Γ} {e₀ : D ≈ C [ reflV a ]T} {d : Tm Γ D}
        {A' : Ty Δ} {a' : Tm Δ A'} {C' : Ty (Δ ▷ A' ▷ IdV A' a')}
        {D' : Ty Δ} {e₀' : D' ≈ C' [ reflV a' ]T} {d' : Tm Δ D'}
        {σ : Sub Δ Γ} (eA : A' ≈ A [ σ ]T) (ea : coe eA a' ≈t a [ σ ]t)
        (X : A' [ wk ]T [ wk ]T ≈ A [ σ ∘ (wk ∘ wk) ]T)
        (Y : IdV A' a' [ wk ]T ≈ IdV A a [ σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t) ]T)
        (eC : C' ≈ C [ ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz) ]T) (eD : D' ≈ D [ σ ]T) (ed : coe eD d' ≈t d [ σ ]t)
      → JNw (JN {e₀ = e₀} {d = d} {e₀' = e₀'} {d' = d'} {σ = σ} eA ea X Y eC eD ed)

-- The base context of the domain, in JN.
wΔ : {Θ : Con} {T : Ty Θ} {s t : Tm Θ T} {eq : s ≈t t} → JNw eq → Con
wΔ (jnw {Δ = Δ} eA ea X Y eC eD ed) = Δ

-- Projections of heterogeneously equal pairs whose first components'
-- types are indexed alike (outer K).
fst≅Σ : {I : Set} (G : I → Set) (H : (i : I) → G i → Set) {i i' : I} → i ≡ᶠ i'
      → {p : Σ (G i) (H i)} {q : Σ (G i') (H i')} → p ≅ᶠ q → fst p ≅ᶠ fst q
fst≅Σ G H reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

snd≅Σ : {I : Set} (G : I → Set) (H : (i : I) → G i → Set) {i i' : I} → i ≡ᶠ i'
      → {p : Σ (G i) (H i)} {q : Σ (G i') (H i')} → p ≅ᶠ q → snd p ≅ᶠ snd q
snd≅Σ G H reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A function of three arguments respects equality of them (K).
cong3≅ : {D G : Set} {R : D → G → Set} {T : (δ : D) (γ₂ : G) → R δ γ₂ → Set}
         (f : (δ : D) (γ₂ : G) (γᵣ : R δ γ₂) → T δ γ₂ γᵣ) {δ δ' : D} {γ₂ γ₂' : G} {γᵣ : R δ γ₂} {γᵣ' : R δ' γ₂'}
       → δ ≡ᶠ δ' → γ₂ ≡ᶠ γ₂' → γᵣ ≅ᶠ γᵣ' → f δ γ₂ γᵣ ≅ᶠ f δ' γ₂' γᵣ'
cong3≅ f reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A dependent function of two arguments, the first along an outer
-- equality, the second heterogeneously (K).
congD≅ : {X : Set} {P : X → Set} {B : (x : X) → P x → Set} (f : (x : X) (w : P x) → B x w)
         {x x' : X} {w : P x} {w' : P x'} → x ≡ᶠ x' → w ≅ᶠ w' → f x w ≅ᶠ f x' w'
congD≅ f reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A dependent function of two arguments, both heterogeneously (K).
cong2≅ : {X : Set} {P : X → Set} {B : (x : X) → P x → Set} (f : (x : X) (w : P x) → B x w)
         {x x' : X} {w : P x} {w' : P x'} → x ≅ᶠ x' → w ≅ᶠ w' → f x w ≅ᶠ f x' w'
cong2≅ f (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

pair4≡ : {D : Set} {F : D → Set} {G : Σ D F → Set} {K : Σ (Σ D F) G → Set} {L : Σ (Σ (Σ D F) G) K → Set} (d : D)
         {a a' : F d} {b : G (d , a)} {b' : G (d , a')} {c : K ((d , a) , b)} {c' : K ((d , a') , b')}
         {f : L (((d , a) , b) , c)} {f' : L (((d , a') , b') , c')}
       → a ≡ᶠ a' → b ≅ᶠ b' → c ≅ᶠ c' → f ≅ᶠ f'
       → _≡ᶠ_ {A = Σ (Σ (Σ (Σ D F) G) K) L} ((((d , a) , b) , c) , f) ((((d , a') , b') , c') , f')
pair4≡ d reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

POE : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : A₂ → Set) (T : A₁ → Set)
      (Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set)
      {s₁ t₁ : A₁} {s₂ t₂ : A₂} {sᵣ : R s₁ s₂} {tᵣ : R t₁ t₂} {š : W s₂} {ť : W t₂} {ŝ : T s₁} {t̂ : T t₁}
      (p₁ : s₁ ≡ t₁) (p₂ : s₂ ≡ t₂) (pᵣ : PathOver2 R p₁ p₂ sᵣ tᵣ) (p̌ : PO W p₂ š ť) (p̂ : ŝ ≡ trJ T (symJ p₁) t̂)
    → Q s₁ s₂ sᵣ š ŝ → Q t₁ t₂ tᵣ ť t̂ → Set
POE R W T Q refl refl refl refl refl sᴱ tᴱ = sᴱ ≡ tᴱ

-- J on the based path space of the evidence model, with the motive and
-- the base case as arguments (FLJ is an instance).  Evidence at J-terms
-- along a morphism of based path spaces (JN) is then compared by outer K
-- (JEN), as Syntax.RelationalModel's JNR compares JR.
JE : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : A₂ → Set) (T : A₁ → Set) (Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set)
     {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} (sᴱ : Q s₁ s₂ sᵣ š ŝ)
     (M : (z₁ : A₁) (z₂ : A₂) (zᵣ : R z₁ z₂) (ž : W z₂) (ẑ : T z₁) (eZ : Q z₁ z₂ zᵣ ž ẑ) (q₁ : s₁ ≡ z₁) (q₂ : s₂ ≡ z₂) (qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ) (q̌ : PO W q₂ š ž) (q̂ : ŝ ≡ trJ T (symJ q₁) ẑ) → POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ → Set)
   → M s₁ s₂ sᵣ š ŝ sᴱ refl refl refl refl refl refl
   → {z₁ : A₁} {z₂ : A₂} {zᵣ : R z₁ z₂} {ž : W z₂} {ẑ : T z₁} (eZ : Q z₁ z₂ zᵣ ž ẑ)
     (q₁ : s₁ ≡ z₁) (q₂ : s₂ ≡ z₂) (qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ) (q̌ : PO W q₂ š ž) (q̂ : ŝ ≡ trJ T (symJ q₁) ẑ)
     (eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ) → M z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂ eQ
JE R W T Q sᴱ M b _ refl refl refl refl refl refl = b

-- The motive of JE.
JEMot : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : A₂ → Set) (T : A₁ → Set) (Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set)
        {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} (sᴱ : Q s₁ s₂ sᵣ š ŝ) → Set₁
JEMot {A₁} {A₂} R W T Q {s₁} {s₂} {sᵣ} {š} {ŝ} sᴱ =
  (z₁ : A₁) (z₂ : A₂) (zᵣ : R z₁ z₂) (ž : W z₂) (ẑ : T z₁) (eZ : Q z₁ z₂ zᵣ ž ẑ) (q₁ : s₁ ≡ z₁) (q₂ : s₂ ≡ z₂) (qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ) (q̌ : PO W q₂ š ž) (q̂ : ŝ ≡ trJ T (symJ q₁) ẑ) → POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ → Set

private
  JEN₂ : {A₁ A₂ : Set} {R : A₁ → A₂ → Set} {W : A₂ → Set} {T : A₁ → Set}
         {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set}
         {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {sᴱ : Q s₁ s₂ sᵣ š ŝ}
         {M M' : JEMot R W T Q sᴱ}
         {b : M s₁ s₂ sᵣ š ŝ sᴱ refl refl refl refl refl refl} {b' : M' s₁ s₂ sᵣ š ŝ sᴱ refl refl refl refl refl refl}
         {z₁ : A₁} {z₂ : A₂} {zᵣ : R z₁ z₂} {ž : W z₂} {ẑ : T z₁} {eZ : Q z₁ z₂ zᵣ ž ẑ} {q₁ : s₁ ≡ z₁} {q₂ : s₂ ≡ z₂} {qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ} {q̌ : PO W q₂ š ž} {q̂ : ŝ ≡ trJ T (symJ q₁) ẑ} {eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ}
         {z₁' : A₁} {z₂' : A₂} {zᵣ' : R z₁' z₂'} {ž' : W z₂'} {ẑ' : T z₁'} {eZ' : Q z₁' z₂' zᵣ' ž' ẑ'} {q₁' : s₁ ≡ z₁'} {q₂' : s₂ ≡ z₂'} {qᵣ' : PathOver2 R q₁' q₂' sᵣ zᵣ'} {q̌' : PO W q₂' š ž'} {q̂' : ŝ ≡ trJ T (symJ q₁') ẑ'} {eQ' : POE R W T Q q₁' q₂' qᵣ' q̌' q̂' sᴱ eZ'}
       → M ≡ᶠ M' → b ≅ᶠ b'
       → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
       → JE R W T Q sᴱ M b eZ q₁ q₂ qᵣ q̌ q̂ eQ ≅ᶠ JE R W T Q sᴱ M' b' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ'
  JEN₂ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  JEN₁' : {A₁ A₂ : Set} {R : A₁ → A₂ → Set} {W : A₂ → Set} {T : A₁ → Set}
          {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set}
          {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {sᴱ : Q s₁ s₂ sᵣ š ŝ}
          {Q' : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set}
          {s₁' : A₁} {s₂' : A₂} {sᵣ' : R s₁' s₂'} {š' : W s₂'} {ŝ' : T s₁'} {sᴱ' : Q' s₁' s₂' sᵣ' š' ŝ'}
          {M : JEMot R W T Q sᴱ} {M' : JEMot R W T Q' sᴱ'}
          {b : M s₁ s₂ sᵣ š ŝ sᴱ refl refl refl refl refl refl} {b' : M' s₁' s₂' sᵣ' š' ŝ' sᴱ' refl refl refl refl refl refl}
          {z₁ : A₁} {z₂ : A₂} {zᵣ : R z₁ z₂} {ž : W z₂} {ẑ : T z₁} {eZ : Q z₁ z₂ zᵣ ž ẑ} {q₁ : s₁ ≡ z₁} {q₂ : s₂ ≡ z₂} {qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ} {q̌ : PO W q₂ š ž} {q̂ : ŝ ≡ trJ T (symJ q₁) ẑ} {eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ}
          {z₁' : A₁} {z₂' : A₂} {zᵣ' : R z₁' z₂'} {ž' : W z₂'} {ẑ' : T z₁'} {eZ' : Q' z₁' z₂' zᵣ' ž' ẑ'} {q₁' : s₁' ≡ z₁'} {q₂' : s₂' ≡ z₂'} {qᵣ' : PathOver2 R q₁' q₂' sᵣ' zᵣ'} {q̌' : PO W q₂' š' ž'} {q̂' : ŝ' ≡ trJ T (symJ q₁') ẑ'} {eQ' : POE R W T Q' q₁' q₂' qᵣ' q̌' q̂' sᴱ' eZ'}
        → Q ≡ᶠ Q'
        → s₁ ≅ᶠ s₁' → s₂ ≅ᶠ s₂' → sᵣ ≅ᶠ sᵣ' → š ≅ᶠ š' → ŝ ≅ᶠ ŝ' → sᴱ ≅ᶠ sᴱ'
        → (EM : (z₁ : A₁) (z₁' : A₁) (z₂ : A₂) (z₂' : A₂) (zᵣ : R z₁ z₂) (zᵣ' : R z₁' z₂') (ž : W z₂) (ž' : W z₂') (ẑ : T z₁) (ẑ' : T z₁') (eZ : Q z₁ z₂ zᵣ ž ẑ) (eZ' : Q' z₁' z₂' zᵣ' ž' ẑ') (q₁ : s₁ ≡ z₁) (q₁' : s₁' ≡ z₁') (q₂ : s₂ ≡ z₂) (q₂' : s₂' ≡ z₂') (qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ) (qᵣ' : PathOver2 R q₁' q₂' sᵣ' zᵣ') (q̌ : PO W q₂ š ž) (q̌' : PO W q₂' š' ž') (q̂ : ŝ ≡ trJ T (symJ q₁) ẑ) (q̂' : ŝ' ≡ trJ T (symJ q₁') ẑ') (eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ) (eQ' : POE R W T Q' q₁' q₂' qᵣ' q̌' q̂' sᴱ' eZ')
            → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
            → M z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂ eQ ≡ᶠ M' z₁' z₂' zᵣ' ž' ẑ' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ')
        → b ≅ᶠ b'
        → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
        → JE R W T Q sᴱ M b eZ q₁ q₂ qᵣ q̌ q̂ eQ ≅ᶠ JE R W T Q' sᴱ' M' b' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ'
  JEN₁' reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) EM =
    JEN₂ (funextᶠ λ z₁ → funextᶠ λ z₂ → funextᶠ λ zᵣ → funextᶠ λ ž → funextᶠ λ ẑ → funextᶠ λ eZ → funextᶠ λ q₁ → funextᶠ λ q₂ → funextᶠ λ qᵣ → funextᶠ λ q̌ → funextᶠ λ q̂ → funextᶠ λ eQ → EM z₁ z₁ z₂ z₂ zᵣ zᵣ ž ž ẑ ẑ eZ eZ q₁ q₁ q₂ q₂ qᵣ qᵣ q̌ q̌ q̂ q̂ eQ eQ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))

  JEN₁ : {A₁ A₂ : Set} {R : A₁ → A₂ → Set} {W : A₂ → Set} {T : A₁ → Set} {R' : A₁ → A₂ → Set} {W' : A₂ → Set} {T' : A₁ → Set}
         {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set}
         {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {sᴱ : Q s₁ s₂ sᵣ š ŝ}
         {Q' : (a₁ : A₁) (a₂ : A₂) → R' a₁ a₂ → W' a₂ → T' a₁ → Set}
         {s₁' : A₁} {s₂' : A₂} {sᵣ' : R' s₁' s₂'} {š' : W' s₂'} {ŝ' : T' s₁'} {sᴱ' : Q' s₁' s₂' sᵣ' š' ŝ'}
         {M : JEMot R W T Q sᴱ} {M' : JEMot R' W' T' Q' sᴱ'}
         {b : M s₁ s₂ sᵣ š ŝ sᴱ refl refl refl refl refl refl} {b' : M' s₁' s₂' sᵣ' š' ŝ' sᴱ' refl refl refl refl refl refl}
         {z₁ : A₁} {z₂ : A₂} {zᵣ : R z₁ z₂} {ž : W z₂} {ẑ : T z₁} {eZ : Q z₁ z₂ zᵣ ž ẑ} {q₁ : s₁ ≡ z₁} {q₂ : s₂ ≡ z₂} {qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ} {q̌ : PO W q₂ š ž} {q̂ : ŝ ≡ trJ T (symJ q₁) ẑ} {eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ}
         {z₁' : A₁} {z₂' : A₂} {zᵣ' : R' z₁' z₂'} {ž' : W' z₂'} {ẑ' : T' z₁'} {eZ' : Q' z₁' z₂' zᵣ' ž' ẑ'} {q₁' : s₁' ≡ z₁'} {q₂' : s₂' ≡ z₂'} {qᵣ' : PathOver2 R' q₁' q₂' sᵣ' zᵣ'} {q̌' : PO W' q₂' š' ž'} {q̂' : ŝ' ≡ trJ T' (symJ q₁') ẑ'} {eQ' : POE R' W' T' Q' q₁' q₂' qᵣ' q̌' q̂' sᴱ' eZ'}
       → R ≡ᶠ R' → W ≡ᶠ W' → T ≡ᶠ T'
       → (EQ : (a₁ : A₁) (a₂ : A₂) (aᵣ : R a₁ a₂) (aᵣ' : R' a₁ a₂) (ǎ : W a₂) (ǎ' : W' a₂) (â : T a₁) (â' : T' a₁)
             → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → Q a₁ a₂ aᵣ ǎ â ≡ᶠ Q' a₁ a₂ aᵣ' ǎ' â')
       → s₁ ≅ᶠ s₁' → s₂ ≅ᶠ s₂' → sᵣ ≅ᶠ sᵣ' → š ≅ᶠ š' → ŝ ≅ᶠ ŝ' → sᴱ ≅ᶠ sᴱ'
       → (EM : (z₁ : A₁) (z₁' : A₁) (z₂ : A₂) (z₂' : A₂) (zᵣ : R z₁ z₂) (zᵣ' : R' z₁' z₂') (ž : W z₂) (ž' : W' z₂') (ẑ : T z₁) (ẑ' : T' z₁') (eZ : Q z₁ z₂ zᵣ ž ẑ) (eZ' : Q' z₁' z₂' zᵣ' ž' ẑ') (q₁ : s₁ ≡ z₁) (q₁' : s₁' ≡ z₁') (q₂ : s₂ ≡ z₂) (q₂' : s₂' ≡ z₂') (qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ) (qᵣ' : PathOver2 R' q₁' q₂' sᵣ' zᵣ') (q̌ : PO W q₂ š ž) (q̌' : PO W' q₂' š' ž') (q̂ : ŝ ≡ trJ T (symJ q₁) ẑ) (q̂' : ŝ' ≡ trJ T' (symJ q₁') ẑ') (eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ) (eQ' : POE R' W' T' Q' q₁' q₂' qᵣ' q̌' q̂' sᴱ' eZ')
         → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
         → M z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂ eQ ≡ᶠ M' z₁' z₂' zᵣ' ž' ẑ' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ')
       → b ≅ᶠ b'
       → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
       → JE R W T Q sᴱ M b eZ q₁ q₂ qᵣ q̌ q̂ eQ ≅ᶠ JE R' W' T' Q' sᴱ' M' b' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ'
  JEN₁ reflᶠ reflᶠ reflᶠ EQ =
    JEN₁' (funextᶠ λ a₁ → funextᶠ λ a₂ → funextᶠ λ aᵣ → funextᶠ λ ǎ → funextᶠ λ â →
             EQ a₁ a₂ aᵣ aᵣ ǎ ǎ â â (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))

JEN : {A₁ A₂ A₁' A₂' : Set} {R : A₁ → A₂ → Set} {W : A₂ → Set} {T : A₁ → Set} {R' : A₁' → A₂' → Set} {W' : A₂' → Set} {T' : A₁' → Set}
      {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set}
      {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {sᴱ : Q s₁ s₂ sᵣ š ŝ}
      {Q' : (a₁ : A₁') (a₂ : A₂') → R' a₁ a₂ → W' a₂ → T' a₁ → Set}
      {s₁' : A₁'} {s₂' : A₂'} {sᵣ' : R' s₁' s₂'} {š' : W' s₂'} {ŝ' : T' s₁'} {sᴱ' : Q' s₁' s₂' sᵣ' š' ŝ'}
      {M : JEMot R W T Q sᴱ} {M' : JEMot R' W' T' Q' sᴱ'}
      {b : M s₁ s₂ sᵣ š ŝ sᴱ refl refl refl refl refl refl} {b' : M' s₁' s₂' sᵣ' š' ŝ' sᴱ' refl refl refl refl refl refl}
      {z₁ : A₁} {z₂ : A₂} {zᵣ : R z₁ z₂} {ž : W z₂} {ẑ : T z₁} {eZ : Q z₁ z₂ zᵣ ž ẑ} {q₁ : s₁ ≡ z₁} {q₂ : s₂ ≡ z₂} {qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ} {q̌ : PO W q₂ š ž} {q̂ : ŝ ≡ trJ T (symJ q₁) ẑ} {eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ}
      {z₁' : A₁'} {z₂' : A₂'} {zᵣ' : R' z₁' z₂'} {ž' : W' z₂'} {ẑ' : T' z₁'} {eZ' : Q' z₁' z₂' zᵣ' ž' ẑ'} {q₁' : s₁' ≡ z₁'} {q₂' : s₂' ≡ z₂'} {qᵣ' : PathOver2 R' q₁' q₂' sᵣ' zᵣ'} {q̌' : PO W' q₂' š' ž'} {q̂' : ŝ' ≡ trJ T' (symJ q₁') ẑ'} {eQ' : POE R' W' T' Q' q₁' q₂' qᵣ' q̌' q̂' sᴱ' eZ'}
      (EA₁ : A₁ ≡ᶠ A₁') (EA₂ : A₂ ≡ᶠ A₂')
      (ER : (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂')
      (EW : (a₂ : A₂) (a₂' : A₂') → a₂ ≅ᶠ a₂' → W a₂ ≡ᶠ W' a₂')
      (ET : (a₁ : A₁) (a₁' : A₁') → a₁ ≅ᶠ a₁' → T a₁ ≡ᶠ T' a₁')
      (EQ : (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') (aᵣ : R a₁ a₂) (aᵣ' : R' a₁' a₂') (ǎ : W a₂) (ǎ' : W' a₂') (â : T a₁) (â' : T' a₁')
          → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → Q a₁ a₂ aᵣ ǎ â ≡ᶠ Q' a₁' a₂' aᵣ' ǎ' â')
    → s₁ ≅ᶠ s₁' → s₂ ≅ᶠ s₂' → sᵣ ≅ᶠ sᵣ' → š ≅ᶠ š' → ŝ ≅ᶠ ŝ' → sᴱ ≅ᶠ sᴱ'
    → (EM : (z₁ : A₁) (z₁' : A₁') (z₂ : A₂) (z₂' : A₂') (zᵣ : R z₁ z₂) (zᵣ' : R' z₁' z₂') (ž : W z₂) (ž' : W' z₂') (ẑ : T z₁) (ẑ' : T' z₁') (eZ : Q z₁ z₂ zᵣ ž ẑ) (eZ' : Q' z₁' z₂' zᵣ' ž' ẑ') (q₁ : s₁ ≡ z₁) (q₁' : s₁' ≡ z₁') (q₂ : s₂ ≡ z₂) (q₂' : s₂' ≡ z₂') (qᵣ : PathOver2 R q₁ q₂ sᵣ zᵣ) (qᵣ' : PathOver2 R' q₁' q₂' sᵣ' zᵣ') (q̌ : PO W q₂ š ž) (q̌' : PO W' q₂' š' ž') (q̂ : ŝ ≡ trJ T (symJ q₁) ẑ) (q̂' : ŝ' ≡ trJ T' (symJ q₁') ẑ') (eQ : POE R W T Q q₁ q₂ qᵣ q̌ q̂ sᴱ eZ) (eQ' : POE R' W' T' Q' q₁' q₂' qᵣ' q̌' q̂' sᴱ' eZ')
      → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
      → M z₁ z₂ zᵣ ž ẑ eZ q₁ q₂ qᵣ q̌ q̂ eQ ≡ᶠ M' z₁' z₂' zᵣ' ž' ẑ' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ')
    → b ≅ᶠ b'
    → z₁ ≅ᶠ z₁' → z₂ ≅ᶠ z₂' → zᵣ ≅ᶠ zᵣ' → ž ≅ᶠ ž' → ẑ ≅ᶠ ẑ' → eZ ≅ᶠ eZ' → q₁ ≅ᶠ q₁' → q₂ ≅ᶠ q₂' → qᵣ ≅ᶠ qᵣ' → q̌ ≅ᶠ q̌' → q̂ ≅ᶠ q̂' → eQ ≅ᶠ eQ'
    → JE R W T Q sᴱ M b eZ q₁ q₂ qᵣ q̌ q̂ eQ ≅ᶠ JE R' W' T' Q' sᴱ' M' b' eZ' q₁' q₂' qᵣ' q̌' q̂' eQ'
JEN reflᶠ reflᶠ ER EW ET EQ =
  JEN₁ (funextᶠ λ a₁ → funextᶠ λ a₂ → ER a₁ a₁ a₂ a₂ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))
       (funextᶠ λ a₂ → EW a₂ a₂ (hᶠ reflᶠ reflᶠ))
       (funextᶠ λ a₁ → ET a₁ a₁ (hᶠ reflᶠ reflᶠ))
       (λ a₁ a₂ aᵣ aᵣ' ǎ ǎ' â â' Zᵣ Ž Ẑ → EQ a₁ a₁ a₂ a₂ aᵣ aᵣ' ǎ ǎ' â â' (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) Zᵣ Ž Ẑ)

-- At refl, with the translated path refl up to an outer equality.
POERefl : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : A₂ → Set) (T : A₁ → Set) (Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set)
          {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {p̂ : ŝ ≡ ŝ} → p̂ ≡ᶠ refl
        → (sᴱ : Q s₁ s₂ sᵣ š ŝ) → POE R W T Q refl refl refl refl p̂ sᴱ sᴱ
POERefl R W T Q reflᶠ sᴱ = refl

-- Reflexivity at heterogeneously equal points, and POERefl along it (K).
refl≅ : {X X' : Set} {x : X} {x' : X'} → x ≅ᶠ x' → refl {x = x} ≅ᶠ refl {x = x'}
refl≅ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

POERefl≅ : {A₁ A₂ A₁' A₂' : Set} {R : A₁ → A₂ → Set} {R' : A₁' → A₂' → Set} {W : A₂ → Set} {W' : A₂' → Set}
           {T : A₁ → Set} {T' : A₁' → Set}
           {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set} {Q' : (a₁ : A₁') (a₂ : A₂') → R' a₁ a₂ → W' a₂ → T' a₁ → Set}
           {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {p̂ : ŝ ≡ ŝ}
           {s₁' : A₁'} {s₂' : A₂'} {sᵣ' : R' s₁' s₂'} {š' : W' s₂'} {ŝ' : T' s₁'} {p̂' : ŝ' ≡ ŝ'}
           (c : p̂ ≡ᶠ refl) (c' : p̂' ≡ᶠ refl) {x : Q s₁ s₂ sᵣ š ŝ} {x' : Q' s₁' s₂' sᵣ' š' ŝ'}
         → x ≅ᶠ x' → POERefl R W T Q c x ≅ᶠ POERefl R' W' T' Q' c' x'
POERefl≅ reflᶠ reflᶠ X = refl≅ X

POERefl≅r : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (W : A₂ → Set) (T : A₁ → Set) (Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set)
            {s₁ : A₁} {s₂ : A₂} {sᵣ : R s₁ s₂} {š : W s₂} {ŝ : T s₁} {p̂ : ŝ ≡ ŝ} (c : p̂ ≡ᶠ refl) (sᴱ : Q s₁ s₂ sᵣ š ŝ)
          → POERefl R W T Q c sᴱ ≅ᶠ refl {x = sᴱ}
POERefl≅r R W T Q reflᶠ sᴱ = hᶠ reflᶠ reflᶠ

-- Cancelling a coercion and its inverse (K).
coeSymK : {X Y : Set} (P : X ≡ᶠ Y) (y : Y) → coeᶠ P (coeᶠ (symᶠ P) y) ≡ᶠ y
coeSymK reflᶠ y = reflᶠ

coeKSym : {X Y : Set} (P : X ≡ᶠ Y) (x : X) → coeᶠ (symᶠ P) (coeᶠ P x) ≡ᶠ x
coeKSym reflᶠ x = reflᶠ

-- The double J at refl, along an equation of its translated path (K).
DJrefl≅ : {A : Set} {a : A} (T : A → Set) (â : T a) (M : (z : A) (q : a ≡ z) (t : T z) → â ≡ trJ T (symJ q) t → Set)
          (d : M a refl â refl) {q̂ : â ≡ trJ T (symJ refl) â} → q̂ ≡ᶠ refl → DJ T â M d a refl â q̂ ≅ᶠ d
DJrefl≅ T â M d reflᶠ = hᶠ reflᶠ reflᶠ

-- POE respects heterogeneous equality of all its data (K, and outer
-- funext for the four families).
module _ {A₁ A₂ : Set} where
  private
    POE≅₂ : {R : A₁ → A₂ → Set} {W : A₂ → Set} {T : A₁ → Set} {Q Q' : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set}
            {s₁ t₁ : A₁} {s₂ t₂ : A₂} {sᵣ : R s₁ s₂} {tᵣ : R t₁ t₂} {š : W s₂} {ť : W t₂} {ŝ : T s₁} {t̂ : T t₁}
            {s₁' t₁' : A₁} {s₂' t₂' : A₂} {sᵣ' : R s₁' s₂'} {tᵣ' : R t₁' t₂'} {š' : W s₂'} {ť' : W t₂'} {ŝ' : T s₁'} {t̂' : T t₁'}
            {p₁ : s₁ ≡ t₁} {p₂ : s₂ ≡ t₂} {pᵣ : PathOver2 R p₁ p₂ sᵣ tᵣ} {p̌ : PO W p₂ š ť} {p̂ : ŝ ≡ trJ T (symJ p₁) t̂}
            {p₁' : s₁' ≡ t₁'} {p₂' : s₂' ≡ t₂'} {pᵣ' : PathOver2 R p₁' p₂' sᵣ' tᵣ'} {p̌' : PO W p₂' š' ť'} {p̂' : ŝ' ≡ trJ T (symJ p₁') t̂'}
            {sᴱ : Q s₁ s₂ sᵣ š ŝ} {tᴱ : Q t₁ t₂ tᵣ ť t̂} {sᴱ' : Q' s₁' s₂' sᵣ' š' ŝ'} {tᴱ' : Q' t₁' t₂' tᵣ' ť' t̂'}
          → Q ≡ᶠ Q'
          → s₁ ≅ᶠ s₁' → t₁ ≅ᶠ t₁' → s₂ ≅ᶠ s₂' → t₂ ≅ᶠ t₂' → sᵣ ≅ᶠ sᵣ' → tᵣ ≅ᶠ tᵣ' → š ≅ᶠ š' → ť ≅ᶠ ť' → ŝ ≅ᶠ ŝ' → t̂ ≅ᶠ t̂'
          → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂' → pᵣ ≅ᶠ pᵣ' → p̌ ≅ᶠ p̌' → p̂ ≅ᶠ p̂' → sᴱ ≅ᶠ sᴱ' → tᴱ ≅ᶠ tᴱ'
          → POE R W T Q p₁ p₂ pᵣ p̌ p̂ sᴱ tᴱ ≡ᶠ POE R W T Q' p₁' p₂' pᵣ' p̌' p̂' sᴱ' tᴱ'
    POE≅₂ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

    POE≅₁ : {R R' : A₁ → A₂ → Set} {W W' : A₂ → Set} {T T' : A₁ → Set}
            {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set} {Q' : (a₁ : A₁) (a₂ : A₂) → R' a₁ a₂ → W' a₂ → T' a₁ → Set}
            {s₁ t₁ : A₁} {s₂ t₂ : A₂} {sᵣ : R s₁ s₂} {tᵣ : R t₁ t₂} {š : W s₂} {ť : W t₂} {ŝ : T s₁} {t̂ : T t₁}
            {s₁' t₁' : A₁} {s₂' t₂' : A₂} {sᵣ' : R' s₁' s₂'} {tᵣ' : R' t₁' t₂'} {š' : W' s₂'} {ť' : W' t₂'} {ŝ' : T' s₁'} {t̂' : T' t₁'}
            {p₁ : s₁ ≡ t₁} {p₂ : s₂ ≡ t₂} {pᵣ : PathOver2 R p₁ p₂ sᵣ tᵣ} {p̌ : PO W p₂ š ť} {p̂ : ŝ ≡ trJ T (symJ p₁) t̂}
            {p₁' : s₁' ≡ t₁'} {p₂' : s₂' ≡ t₂'} {pᵣ' : PathOver2 R' p₁' p₂' sᵣ' tᵣ'} {p̌' : PO W' p₂' š' ť'} {p̂' : ŝ' ≡ trJ T' (symJ p₁') t̂'}
            {sᴱ : Q s₁ s₂ sᵣ š ŝ} {tᴱ : Q t₁ t₂ tᵣ ť t̂} {sᴱ' : Q' s₁' s₂' sᵣ' š' ŝ'} {tᴱ' : Q' t₁' t₂' tᵣ' ť' t̂'}
            (ER : R ≡ᶠ R') (EW : W ≡ᶠ W') (ET : T ≡ᶠ T')
            (EQ : (a₁ a₁' : A₁) (a₂ a₂' : A₂) (aᵣ : R a₁ a₂) (aᵣ' : R' a₁' a₂') (ǎ : W a₂) (ǎ' : W' a₂') (â : T a₁) (â' : T' a₁')
                → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → Q a₁ a₂ aᵣ ǎ â ≡ᶠ Q' a₁' a₂' aᵣ' ǎ' â')
          → s₁ ≅ᶠ s₁' → t₁ ≅ᶠ t₁' → s₂ ≅ᶠ s₂' → t₂ ≅ᶠ t₂' → sᵣ ≅ᶠ sᵣ' → tᵣ ≅ᶠ tᵣ' → š ≅ᶠ š' → ť ≅ᶠ ť' → ŝ ≅ᶠ ŝ' → t̂ ≅ᶠ t̂'
          → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂' → pᵣ ≅ᶠ pᵣ' → p̌ ≅ᶠ p̌' → p̂ ≅ᶠ p̂' → sᴱ ≅ᶠ sᴱ' → tᴱ ≅ᶠ tᴱ'
          → POE R W T Q p₁ p₂ pᵣ p̌ p̂ sᴱ tᴱ ≡ᶠ POE R' W' T' Q' p₁' p₂' pᵣ' p̌' p̂' sᴱ' tᴱ'
    POE≅₁ reflᶠ reflᶠ reflᶠ EQ =
      POE≅₂ (funextᶠ λ a₁ → funextᶠ λ a₂ → funextᶠ λ aᵣ → funextᶠ λ ǎ → funextᶠ λ â →
               EQ a₁ a₁ a₂ a₂ aᵣ aᵣ ǎ ǎ â â (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))

  POE≅ : {A₁' A₂' : Set} {R : A₁ → A₂ → Set} {R' : A₁' → A₂' → Set} {W : A₂ → Set} {W' : A₂' → Set} {T : A₁ → Set} {T' : A₁' → Set}
         {Q : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → W a₂ → T a₁ → Set} {Q' : (a₁ : A₁') (a₂ : A₂') → R' a₁ a₂ → W' a₂ → T' a₁ → Set}
         {s₁ t₁ : A₁} {s₂ t₂ : A₂} {sᵣ : R s₁ s₂} {tᵣ : R t₁ t₂} {š : W s₂} {ť : W t₂} {ŝ : T s₁} {t̂ : T t₁}
         {s₁' t₁' : A₁'} {s₂' t₂' : A₂'} {sᵣ' : R' s₁' s₂'} {tᵣ' : R' t₁' t₂'} {š' : W' s₂'} {ť' : W' t₂'} {ŝ' : T' s₁'} {t̂' : T' t₁'}
         {p₁ : s₁ ≡ t₁} {p₂ : s₂ ≡ t₂} {pᵣ : PathOver2 R p₁ p₂ sᵣ tᵣ} {p̌ : PO W p₂ š ť} {p̂ : ŝ ≡ trJ T (symJ p₁) t̂}
         {p₁' : s₁' ≡ t₁'} {p₂' : s₂' ≡ t₂'} {pᵣ' : PathOver2 R' p₁' p₂' sᵣ' tᵣ'} {p̌' : PO W' p₂' š' ť'} {p̂' : ŝ' ≡ trJ T' (symJ p₁') t̂'}
         {sᴱ : Q s₁ s₂ sᵣ š ŝ} {tᴱ : Q t₁ t₂ tᵣ ť t̂} {sᴱ' : Q' s₁' s₂' sᵣ' š' ŝ'} {tᴱ' : Q' t₁' t₂' tᵣ' ť' t̂'}
         (EA₁ : A₁ ≡ᶠ A₁') (EA₂ : A₂ ≡ᶠ A₂')
         (ER : (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → R a₁ a₂ ≡ᶠ R' a₁' a₂')
         (EW : (a₂ : A₂) (a₂' : A₂') → a₂ ≅ᶠ a₂' → W a₂ ≡ᶠ W' a₂')
         (ET : (a₁ : A₁) (a₁' : A₁') → a₁ ≅ᶠ a₁' → T a₁ ≡ᶠ T' a₁')
         (EQ : (a₁ : A₁) (a₁' : A₁') (a₂ : A₂) (a₂' : A₂') (aᵣ : R a₁ a₂) (aᵣ' : R' a₁' a₂') (ǎ : W a₂) (ǎ' : W' a₂') (â : T a₁) (â' : T' a₁')
             → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → ǎ ≅ᶠ ǎ' → â ≅ᶠ â' → Q a₁ a₂ aᵣ ǎ â ≡ᶠ Q' a₁' a₂' aᵣ' ǎ' â')
       → s₁ ≅ᶠ s₁' → t₁ ≅ᶠ t₁' → s₂ ≅ᶠ s₂' → t₂ ≅ᶠ t₂' → sᵣ ≅ᶠ sᵣ' → tᵣ ≅ᶠ tᵣ' → š ≅ᶠ š' → ť ≅ᶠ ť' → ŝ ≅ᶠ ŝ' → t̂ ≅ᶠ t̂'
       → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂' → pᵣ ≅ᶠ pᵣ' → p̌ ≅ᶠ p̌' → p̂ ≅ᶠ p̂' → sᴱ ≅ᶠ sᴱ' → tᴱ ≅ᶠ tᴱ'
       → POE R W T Q p₁ p₂ pᵣ p̌ p̂ sᴱ tᴱ ≡ᶠ POE R' W' T' Q' p₁' p₂' pᵣ' p̌' p̂' sᴱ' tᴱ'
  POE≅ reflᶠ reflᶠ ER EW ET EQ =
    POE≅₁ (funextᶠ λ a₁ → funextᶠ λ a₂ → ER a₁ a₁ a₂ a₂ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ))
          (funextᶠ λ a₂ → EW a₂ a₂ (hᶠ reflᶠ reflᶠ))
          (funextᶠ λ a₁ → ET a₁ a₁ (hᶠ reflᶠ reflᶠ)) EQ

-- Π-types over equal domains with pointwise equal codomains, and
-- heterogeneous application (outer funext and K).
Π≅ : {X X' : Set} {B : X → Set} {B' : X' → Set} → X ≡ᶠ X' → ((x : X) (x' : X') → x ≅ᶠ x' → B x ≡ᶠ B' x')
   → ((x : X) → B x) ≡ᶠ ((x' : X') → B' x')
Π≅ reflᶠ h = apᶠ (λ F → (x : _) → F x) (funextᶠ λ x → h x x (hᶠ reflᶠ reflᶠ))

private
  app≅₁ : {X : Set} {B B' : X → Set} {f : (x : X) → B x} {g : (x : X) → B' x} {x x' : X}
        → B ≡ᶠ B' → f ≅ᶠ g → x ≅ᶠ x' → f x ≅ᶠ g x'
  app≅₁ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

app≅ : {X X' : Set} {B : X → Set} {B' : X' → Set} {f : (x : X) → B x} {g : (x' : X') → B' x'} {x : X} {x' : X'}
     → X ≡ᶠ X' → ((y : X) (y' : X') → y ≅ᶠ y' → B y ≡ᶠ B' y') → f ≅ᶠ g → x ≅ᶠ x' → f x ≅ᶠ g x'
app≅ reflᶠ h = app≅₁ (funextᶠ λ y → h y y (hᶠ reflᶠ reflᶠ))

-- Π-types over the same domain, and application of heterogeneously equal
-- functions with the same domain.
Π≡ : {X : Set} {B B' : X → Set} → ((x : X) → B x ≡ᶠ B' x) → ((x : X) → B x) ≡ᶠ ((x : X) → B' x)
Π≡ h = apᶠ (λ F → (x : _) → F x) (funextᶠ h)

appS≅ : {X : Set} {B B' : X → Set} {f : (x : X) → B x} {g : (x : X) → B' x}
      → ((x : X) → B x ≡ᶠ B' x) → f ≅ᶠ g → (x : X) → f x ≅ᶠ g x
appS≅ h P x = app≅₁ (funextᶠ h) P (hᶠ reflᶠ reflᶠ)

-- A dependent eleven-argument function respects heterogeneous equality (K).
cong11≅ : {X1 : Set}
          {X2 : (v1 : X1) → Set}
          {X3 : (v1 : X1) (v2 : X2 v1) → Set}
          {X4 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) → Set}
          {X5 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) → Set}
          {X6 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) → Set}
          {X7 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) → Set}
          {X8 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) (v7 : X7 v1 v2 v3 v4 v5 v6) → Set}
          {X9 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) (v7 : X7 v1 v2 v3 v4 v5 v6) (v8 : X8 v1 v2 v3 v4 v5 v6 v7) → Set}
          {X10 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) (v7 : X7 v1 v2 v3 v4 v5 v6) (v8 : X8 v1 v2 v3 v4 v5 v6 v7) (v9 : X9 v1 v2 v3 v4 v5 v6 v7 v8) → Set}
          {X11 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) (v7 : X7 v1 v2 v3 v4 v5 v6) (v8 : X8 v1 v2 v3 v4 v5 v6 v7) (v9 : X9 v1 v2 v3 v4 v5 v6 v7 v8) (v10 : X10 v1 v2 v3 v4 v5 v6 v7 v8 v9) → Set}
          {T : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) (v7 : X7 v1 v2 v3 v4 v5 v6) (v8 : X8 v1 v2 v3 v4 v5 v6 v7) (v9 : X9 v1 v2 v3 v4 v5 v6 v7 v8) (v10 : X10 v1 v2 v3 v4 v5 v6 v7 v8 v9) (v11 : X11 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) → Set}
          (F : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) (v7 : X7 v1 v2 v3 v4 v5 v6) (v8 : X8 v1 v2 v3 v4 v5 v6 v7) (v9 : X9 v1 v2 v3 v4 v5 v6 v7 v8) (v10 : X10 v1 v2 v3 v4 v5 v6 v7 v8 v9) (v11 : X11 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10) → T v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11)
          {v1 : X1} {v1' : X1}
          {v2 : X2 v1} {v2' : X2 v1'}
          {v3 : X3 v1 v2} {v3' : X3 v1' v2'}
          {v4 : X4 v1 v2 v3} {v4' : X4 v1' v2' v3'}
          {v5 : X5 v1 v2 v3 v4} {v5' : X5 v1' v2' v3' v4'}
          {v6 : X6 v1 v2 v3 v4 v5} {v6' : X6 v1' v2' v3' v4' v5'}
          {v7 : X7 v1 v2 v3 v4 v5 v6} {v7' : X7 v1' v2' v3' v4' v5' v6'}
          {v8 : X8 v1 v2 v3 v4 v5 v6 v7} {v8' : X8 v1' v2' v3' v4' v5' v6' v7'}
          {v9 : X9 v1 v2 v3 v4 v5 v6 v7 v8} {v9' : X9 v1' v2' v3' v4' v5' v6' v7' v8'}
          {v10 : X10 v1 v2 v3 v4 v5 v6 v7 v8 v9} {v10' : X10 v1' v2' v3' v4' v5' v6' v7' v8' v9'}
          {v11 : X11 v1 v2 v3 v4 v5 v6 v7 v8 v9 v10} {v11' : X11 v1' v2' v3' v4' v5' v6' v7' v8' v9' v10'}
        → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → v3 ≅ᶠ v3' → v4 ≅ᶠ v4' → v5 ≅ᶠ v5' → v6 ≅ᶠ v6' → v7 ≅ᶠ v7' → v8 ≅ᶠ v8' → v9 ≅ᶠ v9' → v10 ≅ᶠ v10' → v11 ≅ᶠ v11'
        → F v1 v2 v3 v4 v5 v6 v7 v8 v9 v10 v11 ≅ᶠ F v1' v2' v3' v4' v5' v6' v7' v8' v9' v10' v11'
cong11≅ F (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Six-level application of heterogeneously equal functions over equal
-- domains (Π is not injective: the domains and codomain are given).
app6≅ : {X1 X1' : Set} {X2 : X1 → Set} {X2' : X1' → Set}
        {X3 : (v1 : X1) → X2 v1 → Set} {X3' : (v1 : X1') → X2' v1 → Set}
        {X4 : (v1 : X1) (v2 : X2 v1) → X3 v1 v2 → Set} {X4' : (v1 : X1') (v2 : X2' v1) → X3' v1 v2 → Set}
        {X5 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) → X4 v1 v2 v3 → Set}
        {X5' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) → X4' v1 v2 v3 → Set}
        {X6 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) → X5 v1 v2 v3 v4 → Set}
        {X6' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) → X5' v1 v2 v3 v4 → Set}
        {B : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) → X6 v1 v2 v3 v4 v5 → Set}
        {B' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) (v5 : X5' v1 v2 v3 v4) → X6' v1 v2 v3 v4 v5 → Set}
        (E1 : X1 ≡ᶠ X1')
        (E2 : {v1 : X1} {v1' : X1'} → v1 ≅ᶠ v1' → X2 v1 ≡ᶠ X2' v1')
        (E3 : {v1 : X1} {v1' : X1'} {v2 : X2 v1} {v2' : X2' v1'} → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → X3 v1 v2 ≡ᶠ X3' v1' v2')
        (E4 : {v1 : X1} {v1' : X1'} {v2 : X2 v1} {v2' : X2' v1'} {v3 : X3 v1 v2} {v3' : X3' v1' v2'}
            → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → v3 ≅ᶠ v3' → X4 v1 v2 v3 ≡ᶠ X4' v1' v2' v3')
        (E5 : {v1 : X1} {v1' : X1'} {v2 : X2 v1} {v2' : X2' v1'} {v3 : X3 v1 v2} {v3' : X3' v1' v2'}
              {v4 : X4 v1 v2 v3} {v4' : X4' v1' v2' v3'}
            → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → v3 ≅ᶠ v3' → v4 ≅ᶠ v4' → X5 v1 v2 v3 v4 ≡ᶠ X5' v1' v2' v3' v4')
        (E6 : {v1 : X1} {v1' : X1'} {v2 : X2 v1} {v2' : X2' v1'} {v3 : X3 v1 v2} {v3' : X3' v1' v2'}
              {v4 : X4 v1 v2 v3} {v4' : X4' v1' v2' v3'} {v5 : X5 v1 v2 v3 v4} {v5' : X5' v1' v2' v3' v4'}
            → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → v3 ≅ᶠ v3' → v4 ≅ᶠ v4' → v5 ≅ᶠ v5' → X6 v1 v2 v3 v4 v5 ≡ᶠ X6' v1' v2' v3' v4' v5')
        (EB : {v1 : X1} {v1' : X1'} {v2 : X2 v1} {v2' : X2' v1'} {v3 : X3 v1 v2} {v3' : X3' v1' v2'}
              {v4 : X4 v1 v2 v3} {v4' : X4' v1' v2' v3'} {v5 : X5 v1 v2 v3 v4} {v5' : X5' v1' v2' v3' v4'}
              {v6 : X6 v1 v2 v3 v4 v5} {v6' : X6' v1' v2' v3' v4' v5'}
            → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → v3 ≅ᶠ v3' → v4 ≅ᶠ v4' → v5 ≅ᶠ v5' → v6 ≅ᶠ v6' → B v1 v2 v3 v4 v5 v6 ≡ᶠ B' v1' v2' v3' v4' v5' v6')
        {F : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) → B v1 v2 v3 v4 v5 v6}
        {G : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) (v5 : X5' v1 v2 v3 v4) (v6 : X6' v1 v2 v3 v4 v5) → B' v1 v2 v3 v4 v5 v6}
        {v1 : X1} {v1' : X1'} {v2 : X2 v1} {v2' : X2' v1'} {v3 : X3 v1 v2} {v3' : X3' v1' v2'}
        {v4 : X4 v1 v2 v3} {v4' : X4' v1' v2' v3'} {v5 : X5 v1 v2 v3 v4} {v5' : X5' v1' v2' v3' v4'}
        {v6 : X6 v1 v2 v3 v4 v5} {v6' : X6' v1' v2' v3' v4' v5'}
      → F ≅ᶠ G → v1 ≅ᶠ v1' → v2 ≅ᶠ v2' → v3 ≅ᶠ v3' → v4 ≅ᶠ v4' → v5 ≅ᶠ v5' → v6 ≅ᶠ v6'
      → F v1 v2 v3 v4 v5 v6 ≅ᶠ G v1' v2' v3' v4' v5' v6'
app6≅ E1 E2 E3 E4 E5 E6 EB FG Z1 Z2 Z3 Z4 Z5 Z6 =
  app≅ (E6 Z1 Z2 Z3 Z4 Z5) (λ y y' Y → EB Z1 Z2 Z3 Z4 Z5 Y)
   (app≅ (E5 Z1 Z2 Z3 Z4) (λ y y' Y → Π≅ (E6 Z1 Z2 Z3 Z4 Y) (λ z z' Z → EB Z1 Z2 Z3 Z4 Y Z))
    (app≅ (E4 Z1 Z2 Z3) (λ y y' Y → Π≅ (E5 Z1 Z2 Z3 Y) (λ z z' Z → Π≅ (E6 Z1 Z2 Z3 Y Z) (λ w w' W → EB Z1 Z2 Z3 Y Z W)))
     (app≅ (E3 Z1 Z2) (λ y y' Y → Π≅ (E4 Z1 Z2 Y) (λ z z' Z → Π≅ (E5 Z1 Z2 Y Z) (λ w w' W → Π≅ (E6 Z1 Z2 Y Z W)
                                                                         (λ u u' U → EB Z1 Z2 Y Z W U))))
      (app≅ (E2 Z1) (λ y y' Y → Π≅ (E3 Z1 Y) (λ z z' Z → Π≅ (E4 Z1 Y Z) (λ w w' W → Π≅ (E5 Z1 Y Z W)
                                              (λ u u' U → Π≅ (E6 Z1 Y Z W U) (λ r r' R → EB Z1 Y Z W U R)))))
       (app≅ E1 (λ y y' Y → Π≅ (E2 Y) (λ z z' Z → Π≅ (E3 Y Z) (λ w w' W → Π≅ (E4 Y Z W)
                                    (λ u u' U → Π≅ (E5 Y Z W U) (λ r r' R → Π≅ (E6 Y Z W U R) (λ s s' S → EB Y Z W U R S))))))
             FG Z1) Z2) Z3) Z4) Z5) Z6

-- Functions over equal domains, pointwise heterogeneously equal (K).
funext≅D : {X X' : Set} {B : X → Set} {B' : X' → Set} {f : (x : X) → B x} {g : (x' : X') → B' x'}
         → X ≡ᶠ X' → ((x : X) (x' : X') → x ≅ᶠ x' → f x ≅ᶠ g x') → f ≅ᶠ g
funext≅D reflᶠ h = funext≅ᶠ (λ x → h x x (hᶠ reflᶠ reflᶠ))

-- Pairs.
Σ≅ : {X : Set} {B B' : X → Set} (x : X) {b : B x} {b' : B' x} → B ≡ᶠ B' → b ≅ᶠ b'
   → _≅ᶠ_ {Σ X B} {Σ X B'} (x , b) (x , b')
Σ≅ x reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

private
  Σ≅D₁ : {X : Set} {B B' : X → Set} {x x' : X} {b : B x} {b' : B' x'}
       → B ≡ᶠ B' → x ≅ᶠ x' → b ≅ᶠ b' → _≅ᶠ_ {Σ X B} {Σ X B'} (x , b) (x' , b')
  Σ≅D₁ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Pairs in Σ-types over equal bases with pointwise equal families.
Σ≅D : {X X' : Set} {B : X → Set} {B' : X' → Set} {x : X} {x' : X'} {b : B x} {b' : B' x'}
    → X ≡ᶠ X' → ((y : X) (y' : X') → y ≅ᶠ y' → B y ≡ᶠ B' y') → x ≅ᶠ x' → b ≅ᶠ b'
    → _≅ᶠ_ {Σ X B} {Σ X' B'} (x , b) (x' , b')
Σ≅D reflᶠ h = Σ≅D₁ (funextᶠ λ y → h y y (hᶠ reflᶠ reflᶠ))

pairD≡ : {X : Set} {B : X → Set} {x x' : X} {b : B x} {b' : B x'}
       → x ≡ᶠ x' → b ≅ᶠ b' → _≡ᶠ_ {A = Σ X B} (x , b) (x' , b')
pairD≡ reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

pair2≡ : {D : Set} {F : D → Set} {G : Σ D F → Set} (d : D) {a a' : F d} {b : G (d , a)} {b' : G (d , a')}
       → a ≡ᶠ a' → b ≅ᶠ b' → _≡ᶠ_ {A = Σ (Σ D F) G} ((d , a) , b) ((d , a') , b')
pair2≡ d reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

pair3≡ : {D : Set} {F : D → Set} {G : Σ D F → Set} {K : Σ (Σ D F) G → Set} (d : D) {a a' : F d}
         {b : G (d , a)} {b' : G (d , a')} {c : K ((d , a) , b)} {c' : K ((d , a') , b')}
       → a ≡ᶠ a' → b ≅ᶠ b' → c ≅ᶠ c' → _≡ᶠ_ {A = Σ (Σ (Σ D F) G) K} (((d , a) , b) , c) (((d , a') , b') , c')
pair3≡ d reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

apd≅ : {X : Set} {Y : X → Set} (f : (x : X) → Y x) {x x' : X} → x ≡ᶠ x' → f x ≅ᶠ f x'
apd≅ f reflᶠ = hᶠ reflᶠ reflᶠ

-- The second component along an equality of pairs.
sndEq : {X : Set} {F : X → Set} {z z' : Σ X F} → z ≡ᶠ z' → snd z ≅ᶠ snd z'
sndEq reflᶠ = hᶠ reflᶠ reflᶠ

-- A dependent function of a point of the evidence's indices respects
-- equality of them (K): the two interpreted points along outer
-- equalities, the relational point and the Ω lift heterogeneously.
congE≅ : {D G : Set} {R : D → G → Set} {Wo : G → Set} {E : (δ : D) (γ₂ : G) → R δ γ₂ → Wo γ₂ → Set}
         {T : (δ : D) (γ₂ : G) (γᵣ : R δ γ₂) (ω : Wo γ₂) → E δ γ₂ γᵣ ω → Set}
         (f : (δ : D) (γ₂ : G) (γᵣ : R δ γ₂) (ω : Wo γ₂) (e : E δ γ₂ γᵣ ω) → T δ γ₂ γᵣ ω e)
         {δ δ' : D} {γ₂ γ₂' : G} {γᵣ : R δ γ₂} {γᵣ' : R δ' γ₂'} {ω : Wo γ₂} {ω' : Wo γ₂'}
         {e : E δ γ₂ γᵣ ω} {e' : E δ' γ₂' γᵣ' ω'}
       → δ ≡ᶠ δ' → γ₂ ≡ᶠ γ₂' → γᵣ ≅ᶠ γᵣ' → ω ≅ᶠ ω' → e ≅ᶠ e' → f δ γ₂ γᵣ ω e ≅ᶠ f δ' γ₂' γᵣ' ω' e'
congE≅ f reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A relational substitution along equal interpretations, read pointwise (K).
sR≅ : {X₁ X₂ Y₁ Y₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Yᵣ : Y₁ → Y₂ → Set} {f₁ g₁ : X₁ → Y₁} {f₂ g₂ : X₂ → Y₂}
      (P₁ : f₁ ≡ᶠ g₁) (P₂ : f₂ ≡ᶠ g₂) {h : SubR Xᵣ Yᵣ f₁ f₂} {h' : SubR Xᵣ Yᵣ g₁ g₂}
    → coeS {Xᵣ = Xᵣ} {Yᵣ = Yᵣ} P₁ P₂ h ≡ᶠ h' → (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) → h x₁ x₂ xᵣ ≅ᶠ h' x₁ x₂ xᵣ
sR≅ reflᶠ reflᶠ reflᶠ x₁ x₂ xᵣ = hᶠ reflᶠ reflᶠ

-- A relational term along equal interpretations, read pointwise (K).
tR≅ : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {F₁ : X₁ → Set} {F₂ : X₂ → Set} {R : RelF Xᵣ F₁ F₂}
      {s₁ t₁ : (x : X₁) → F₁ x} {s₂ t₂ : (x : X₂) → F₂ x} (P₁ : s₁ ≡ᶠ t₁) (P₂ : s₂ ≡ᶠ t₂)
      {h : TmR Xᵣ R s₁ s₂} {h' : TmR Xᵣ R t₁ t₂}
    → coeT {Xᵣ = Xᵣ} {R = R} P₁ P₂ h ≡ᶠ h' → (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂) → h x₁ x₂ xᵣ ≅ᶠ h' x₁ x₂ xᵣ
tR≅ reflᶠ reflᶠ reflᶠ x₁ x₂ xᵣ = hᶠ reflᶠ reflᶠ

-- The same for Ω's lifts of points, of values, and of worlds (K).
sΩ≅ : {X Y : Set} {Xω : X → Set} {Yω : Y → Set} {f g : X → Y} (P : f ≡ᶠ g) {h : SubΩ Xω Yω f} {h' : SubΩ Xω Yω g}
    → coeSΩ {Xω = Xω} {Yω = Yω} P h ≡ᶠ h' → (x : X) (w : Xω x) → h x w ≅ᶠ h' x w
sΩ≅ reflᶠ reflᶠ x w = hᶠ reflᶠ reflᶠ

tΩ≅ : {X : Set} {Xω : X → Set} {F : X → Set} {P : PredF Xω F} {s t : (x : X) → F x} (Q : s ≡ᶠ t)
      {h : TmΩ Xω P s} {h' : TmΩ Xω P t}
    → coeTΩ {Xω = Xω} {P = P} Q h ≡ᶠ h' → (x : X) (w : Xω x) → h x w ≅ᶠ h' x w
tΩ≅ reflᶠ reflᶠ x w = hᶠ reflᶠ reflᶠ

coeOΩ≅ : {O : Set} (Wo : O → Set) {X : Set} {Xω : X → Set} {f g : X → O} (p : f ≡ᶠ g) (h : ObΩ Wo {Xω = Xω} f)
         (x : X) (w : Xω x) → coeOΩ Wo {Xω = Xω} p h x w ≅ᶠ h x w
coeOΩ≅ Wo reflᶠ h x w = hᶠ reflᶠ reflᶠ

-- The same with the Ω lift.
ap4≅ : {D G : Set} {R : D → G → Set} {Wo : G → Set} (F : (δ : D) (γ₂ : G) → R δ γ₂ → Wo γ₂ → Set) {δ δ' : D} {γ₂ γ₂' : G}
       {γᵣ : R δ γ₂} {γᵣ' : R δ' γ₂'} {ω : Wo γ₂} {ω' : Wo γ₂'}
     → δ ≡ᶠ δ' → γ₂ ≡ᶠ γ₂' → γᵣ ≅ᶠ γᵣ' → ω ≅ᶠ ω' → F δ γ₂ γᵣ ω ≡ᶠ F δ' γ₂' γᵣ' ω'
ap4≅ F reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- A dependent five-argument function respects heterogeneous equality (K).
cong5≅ : {X₁ : Set} {X₂ : X₁ → Set} {X₃ : (a : X₁) → X₂ a → Set} {X₄ : (a : X₁) (b : X₂ a) → X₃ a b → Set}
         {X₅ : (a : X₁) (b : X₂ a) (c : X₃ a b) → X₄ a b c → Set}
         {T : (a : X₁) (b : X₂ a) (c : X₃ a b) (d : X₄ a b c) → X₅ a b c d → Set}
         (f : (a : X₁) (b : X₂ a) (c : X₃ a b) (d : X₄ a b c) (x : X₅ a b c d) → T a b c d x)
         {a a' : X₁} {b : X₂ a} {b' : X₂ a'} {c : X₃ a b} {c' : X₃ a' b'} {d : X₄ a b c} {d' : X₄ a' b' c'}
         {x : X₅ a b c d} {x' : X₅ a' b' c' d'}
       → a ≅ᶠ a' → b ≅ᶠ b' → c ≅ᶠ c' → d ≅ᶠ d' → x ≅ᶠ x' → f a b c d x ≅ᶠ f a' b' c' d' x'
cong5≅ f (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A dependent six-argument function respects heterogeneous equality (K).
cong6≅ : {X₁ : Set} {X₂ : X₁ → Set} {X₃ : (a : X₁) → X₂ a → Set} {X₄ : (a : X₁) (b : X₂ a) → X₃ a b → Set}
         {X₅ : (a : X₁) (b : X₂ a) (c : X₃ a b) → X₄ a b c → Set}
         {X₆ : (a : X₁) (b : X₂ a) (c : X₃ a b) (d : X₄ a b c) → X₅ a b c d → Set}
         {T : (a : X₁) (b : X₂ a) (c : X₃ a b) (d : X₄ a b c) (x : X₅ a b c d) → X₆ a b c d x → Set}
         (f : (a : X₁) (b : X₂ a) (c : X₃ a b) (d : X₄ a b c) (x : X₅ a b c d) (z : X₆ a b c d x) → T a b c d x z)
         {a a' : X₁} {b : X₂ a} {b' : X₂ a'} {c : X₃ a b} {c' : X₃ a' b'} {d : X₄ a b c} {d' : X₄ a' b' c'}
         {x : X₅ a b c d} {x' : X₅ a' b' c' d'} {z : X₆ a b c d x} {z' : X₆ a' b' c' d' x'}
       → a ≅ᶠ a' → b ≅ᶠ b' → c ≅ᶠ c' → d ≅ᶠ d' → x ≅ᶠ x' → z ≅ᶠ z' → f a b c d x z ≅ᶠ f a' b' c' d' x' z'
cong6≅ f (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- A coercion along an equality of Π-types, applied: by outer K, with the
-- funext proof compared by irrelevance.  Applying a coerced Π-evidence
-- then needs no equality of codomains (unlam-ΠC, unlamo-ΠoC).
coeApΠ : {X : Set} {B B' : X → Set} (Q : B ≡ᶠ B') (F : (x : X) → B x) (x : X)
       → coeᶠ (apᶠ (λ K → (x : X) → K x) Q) F x ≡ᶠ coeᶠ (hap Q x) (F x)
coeApΠ reflᶠ F x = reflᶠ

coeIrr₀ : {X Y : Set} (E E' : X ≡ᶠ Y) (x : X) → coeᶠ E x ≡ᶠ coeᶠ E' x
coeIrr₀ reflᶠ reflᶠ x = reflᶠ

coeΠ≡app : {X : Set} {B B' : X → Set} (h : (x : X) → B x ≡ᶠ B' x) (F : (x : X) → B x) (x : X)
         → coeᶠ (Π≡ h) F x ≡ᶠ coeᶠ (h x) (F x)
coeΠ≡app h F x = trᶠ (coeApΠ (funextᶠ h) F x) (coeIrr₀ (hap (funextᶠ h) x) (h x) (F x))

coeΠ≅app : {X X' : Set} {B : X → Set} {B' : X' → Set} (E : X ≡ᶠ X') (h : (x : X) (x' : X') → x ≅ᶠ x' → B x ≡ᶠ B' x')
           (F : (x : X) → B x) (x' : X')
         → coeᶠ (Π≅ E h) F x' ≡ᶠ coeᶠ (h (coeᶠ (symᶠ E) x') x' (coe≅ᶠ (symᶠ E) x')) (F (coeᶠ (symᶠ E) x'))
coeΠ≅app reflᶠ h F x' =
  trᶠ (coeApΠ (funextᶠ λ x → h x x (hᶠ reflᶠ reflᶠ)) F x')
      (coeIrr₀ (hap (funextᶠ λ x → h x x (hᶠ reflᶠ reflᶠ)) x') (h x' x' (coe≅ᶠ reflᶠ x')) (F x'))

-- The same for the nest of Ev≈ at ΠoC (six Π≡), in one step, the
-- codomain equality a variable.
coeΠ≡app6 : {X : Set} {Y : X → Set} {Z : (x : X) → Y x → Set} {W : (x : X) (y : Y x) → Z x y → Set}
            {U : (x : X) (y : Y x) (z : Z x y) → W x y z → Set}
            {V : (x : X) (y : Y x) (z : Z x y) (w : W x y z) → U x y z w → Set}
            {B B' : (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) → V x y z w u → Set}
            (h : (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) (v : V x y z w u) → B x y z w u v ≡ᶠ B' x y z w u v)
            (F : (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) (v : V x y z w u) → B x y z w u v)
            (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) (v : V x y z w u)
          → coeᶠ (Π≡ λ x → Π≡ λ y → Π≡ λ z → Π≡ λ w → Π≡ λ u → Π≡ λ v → h x y z w u v) F x y z w u v ≅ᶠ F x y z w u v
coeΠ≡app6 h F x y z w u v =
  ≅ᶠ-tr (≡→≅ᶠ (trᶠ (hapD (hapD (hapD (hapD (hapD (coeΠ≡app (λ x → Π≡ λ y → Π≡ λ z → Π≡ λ w → Π≡ λ u → Π≡ λ v → h x y z w u v) F x) y) z) w) u) v)
              (trᶠ (hapD (hapD (hapD (hapD (coeΠ≡app (λ y → Π≡ λ z → Π≡ λ w → Π≡ λ u → Π≡ λ v → h x y z w u v) (F x) y) z) w) u) v)
              (trᶠ (hapD (hapD (hapD (coeΠ≡app (λ z → Π≡ λ w → Π≡ λ u → Π≡ λ v → h x y z w u v) (F x y) z) w) u) v)
              (trᶠ (hapD (hapD (coeΠ≡app (λ w → Π≡ λ u → Π≡ λ v → h x y z w u v) (F x y z) w) u) v)
              (trᶠ (hapD (coeΠ≡app (λ u → Π≡ λ v → h x y z w u v) (F x y z w) u) v)
                   (coeΠ≡app (λ v → h x y z w u v) (F x y z w u) v)))))))
        (coe≅ᶠ (h x y z w u v) (F x y z w u v))

-- The same for the nest of Ev≈ at ΠC (six Π≅ over a change of domain).
coeΠ≅app6 : {X1 X1' : Set} {X2 : X1 → Set} {X2' : X1' → Set}
            {X3 : (v1 : X1) → X2 v1 → Set} {X3' : (v1 : X1') → X2' v1 → Set}
            {X4 : (v1 : X1) (v2 : X2 v1) → X3 v1 v2 → Set} {X4' : (v1 : X1') (v2 : X2' v1) → X3' v1 v2 → Set}
            {X5 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) → X4 v1 v2 v3 → Set}
            {X5' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) → X4' v1 v2 v3 → Set}
            {X6 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) → X5 v1 v2 v3 v4 → Set}
            {X6' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) → X5' v1 v2 v3 v4 → Set}
            {B : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) → X6 v1 v2 v3 v4 v5 → Set}
            {B' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) (v5 : X5' v1 v2 v3 v4) → X6' v1 v2 v3 v4 v5 → Set}
            (E1 : X1 ≡ᶠ X1')
            (E2 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → X2 v1 ≡ᶠ X2' v1')
            (E3 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2' → X3 v1 v2 ≡ᶠ X3' v1' v2')
            (E4 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2'
                → (v3 : X3 v1 v2) (v3' : X3' v1' v2') → v3 ≅ᶠ v3' → X4 v1 v2 v3 ≡ᶠ X4' v1' v2' v3')
            (E5 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2'
                → (v3 : X3 v1 v2) (v3' : X3' v1' v2') → v3 ≅ᶠ v3' → (v4 : X4 v1 v2 v3) (v4' : X4' v1' v2' v3') → v4 ≅ᶠ v4'
                → X5 v1 v2 v3 v4 ≡ᶠ X5' v1' v2' v3' v4')
            (E6 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2'
                → (v3 : X3 v1 v2) (v3' : X3' v1' v2') → v3 ≅ᶠ v3' → (v4 : X4 v1 v2 v3) (v4' : X4' v1' v2' v3') → v4 ≅ᶠ v4'
                → (v5 : X5 v1 v2 v3 v4) (v5' : X5' v1' v2' v3' v4') → v5 ≅ᶠ v5'
                → X6 v1 v2 v3 v4 v5 ≡ᶠ X6' v1' v2' v3' v4' v5')
            (h : (v1 : X1) (v1' : X1') (Z1 : v1 ≅ᶠ v1') (v2 : X2 v1) (v2' : X2' v1') (Z2 : v2 ≅ᶠ v2')
                 (v3 : X3 v1 v2) (v3' : X3' v1' v2') (Z3 : v3 ≅ᶠ v3') (v4 : X4 v1 v2 v3) (v4' : X4' v1' v2' v3') (Z4 : v4 ≅ᶠ v4')
                 (v5 : X5 v1 v2 v3 v4) (v5' : X5' v1' v2' v3' v4') (Z5 : v5 ≅ᶠ v5')
                 (v6 : X6 v1 v2 v3 v4 v5) (v6' : X6' v1' v2' v3' v4' v5') → v6 ≅ᶠ v6' → B v1 v2 v3 v4 v5 v6 ≡ᶠ B' v1' v2' v3' v4' v5' v6')
            (F : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) → B v1 v2 v3 v4 v5 v6)
            (v1' : X1') (v2' : X2' v1') (v3' : X3' v1' v2') (v4' : X4' v1' v2' v3') (v5' : X5' v1' v2' v3' v4') (v6' : X6' v1' v2' v3' v4' v5')
            {c1 : X1} {c2 : X2 c1} {c3 : X3 c1 c2} {c4 : X4 c1 c2 c3} {c5 : X5 c1 c2 c3 c4} {c6 : X6 c1 c2 c3 c4 c5}
          → c1 ≅ᶠ v1' → c2 ≅ᶠ v2' → c3 ≅ᶠ v3' → c4 ≅ᶠ v4' → c5 ≅ᶠ v5' → c6 ≅ᶠ v6'
          → coeᶠ (Π≅ E1 λ v1 v1' Z1 → Π≅ (E2 v1 v1' Z1) λ v2 v2' Z2 → Π≅ (E3 v1 v1' Z1 v2 v2' Z2) λ v3 v3' Z3 →
                  Π≅ (E4 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3) λ v4 v4' Z4 → Π≅ (E5 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4) λ v5 v5' Z5 →
                  Π≅ (E6 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
                  h v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5 v6 v6' Z6)
                 F v1' v2' v3' v4' v5' v6'
            ≅ᶠ F c1 c2 c3 c4 c5 c6
coeΠ≅app6 {B' = B'} E1 E2 E3 E4 E5 E6 h F v1' v2' v3' v4' v5' v6' C1 C2 C3 C4 C5 C6 =
  ≅ᶠ-tr (≡→≅ᶠ (trᶠ L1 (trᶠ L2 (trᶠ L3 (trᶠ L4 (trᶠ L5 L6))))))
        (≅ᶠ-tr (coe≅ᶠ _ _)
               (cong6≅ F (≅ᶠ-tr Z1 (≅ᶠ-sym C1)) (≅ᶠ-tr Z2 (≅ᶠ-sym C2)) (≅ᶠ-tr Z3 (≅ᶠ-sym C3))
                         (≅ᶠ-tr Z4 (≅ᶠ-sym C4)) (≅ᶠ-tr Z5 (≅ᶠ-sym C5)) (≅ᶠ-tr Z6 (≅ᶠ-sym C6))))
  where
    H1 = λ v1 v1' Z1 → Π≅ (E2 v1 v1' Z1) λ v2 v2' Z2 → Π≅ (E3 v1 v1' Z1 v2 v2' Z2) λ v3 v3' Z3 →
         Π≅ (E4 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3) λ v4 v4' Z4 → Π≅ (E5 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4) λ v5 v5' Z5 →
         Π≅ (E6 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
         h v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5 v6 v6' Z6
    c₁ = coeᶠ (symᶠ E1) v1'
    Z1 = coe≅ᶠ (symᶠ E1) v1'
    H2 = λ v2 v2' Z2 → Π≅ (E3 c₁ v1' Z1 v2 v2' Z2) λ v3 v3' Z3 →
         Π≅ (E4 c₁ v1' Z1 v2 v2' Z2 v3 v3' Z3) λ v4 v4' Z4 → Π≅ (E5 c₁ v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4) λ v5 v5' Z5 →
         Π≅ (E6 c₁ v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
         h c₁ v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5 v6 v6' Z6
    c₂ = coeᶠ (symᶠ (E2 c₁ v1' Z1)) v2'
    Z2 = coe≅ᶠ (symᶠ (E2 c₁ v1' Z1)) v2'
    H3 = λ v3 v3' Z3 → Π≅ (E4 c₁ v1' Z1 c₂ v2' Z2 v3 v3' Z3) λ v4 v4' Z4 →
         Π≅ (E5 c₁ v1' Z1 c₂ v2' Z2 v3 v3' Z3 v4 v4' Z4) λ v5 v5' Z5 →
         Π≅ (E6 c₁ v1' Z1 c₂ v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
         h c₁ v1' Z1 c₂ v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5 v6 v6' Z6
    c₃ = coeᶠ (symᶠ (E3 c₁ v1' Z1 c₂ v2' Z2)) v3'
    Z3 = coe≅ᶠ (symᶠ (E3 c₁ v1' Z1 c₂ v2' Z2)) v3'
    H4 = λ v4 v4' Z4 → Π≅ (E5 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 v4 v4' Z4) λ v5 v5' Z5 →
         Π≅ (E6 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 v4 v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
         h c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 v4 v4' Z4 v5 v5' Z5 v6 v6' Z6
    c₄ = coeᶠ (symᶠ (E4 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3)) v4'
    Z4 = coe≅ᶠ (symᶠ (E4 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3)) v4'
    H5 = λ v5 v5' Z5 → Π≅ (E6 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
         h c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4 v5 v5' Z5 v6 v6' Z6
    c₅ = coeᶠ (symᶠ (E5 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4)) v5'
    Z5 = coe≅ᶠ (symᶠ (E5 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4)) v5'
    H6 = λ v6 v6' Z6 → h c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4 c₅ v5' Z5 v6 v6' Z6
    c₆ = coeᶠ (symᶠ (E6 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4 c₅ v5' Z5)) v6'
    Z6 = coe≅ᶠ (symᶠ (E6 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4 c₅ v5' Z5)) v6'
    L1 = hapD (hapD (hapD (hapD (hapD (coeΠ≅app E1 H1 F v1') v2') v3') v4') v5') v6'
    L2 = hapD (hapD (hapD (hapD (coeΠ≅app (E2 c₁ v1' Z1) H2 (F c₁) v2') v3') v4') v5') v6'
    L3 = hapD (hapD (hapD (coeΠ≅app (E3 c₁ v1' Z1 c₂ v2' Z2) H3 (F c₁ c₂) v3') v4') v5') v6'
    L4 = hapD (hapD (coeΠ≅app (E4 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3) H4 (F c₁ c₂ c₃) v4') v5') v6'
    L5 = hapD (coeΠ≅app (E5 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4) H5 (F c₁ c₂ c₃ c₄) v5') v6'
    L6 = coeΠ≅app (E6 c₁ v1' Z1 c₂ v2' Z2 c₃ v3' Z3 c₄ v4' Z4 c₅ v5' Z5) H6 (F c₁ c₂ c₃ c₄ c₅) v6'

-- Identity types of equal ends.
≡cong : {X : Set} {x x' y y' : X} → x ≅ᶠ x' → y ≅ᶠ y' → (x ≡ y) ≡ᶠ (x' ≡ y')
≡cong (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

-- A function coerced along a point equality of its family, applied (K).
coeAppW : {X : Set} (F₀ : X → Set) (F₁ : (x : X) → F₀ x → Set) {x x' : X} (W : x ≡ᶠ x')
          (P : ((a : F₀ x) → F₁ x a) ≡ᶠ ((a : F₀ x') → F₁ x' a)) (f : (a : F₀ x) → F₁ x a)
          {a : F₀ x'} {a' : F₀ x} → a ≅ᶠ a' → coeᶠ P f a ≅ᶠ f a'
coeAppW F₀ F₁ reflᶠ reflᶠ f (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

-- Application of three-argument functions along an outer equality.
hap3 : {A : Set} {B : A → Set} {C : (a : A) → B a → Set} {D : (a : A) (b : B a) → C a b → Set}
       {f g : (a : A) (b : B a) (c : C a b) → D a b c} → f ≡ᶠ g → (a : A) (b : B a) (c : C a b) → f a b c ≡ᶠ g a b c
hap3 reflᶠ a b c = reflᶠ

-- A transported family of related objects, applied (K).
coeO≅ : {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {O : Set} {f₁ g₁ : X₁ → O} {f₂ g₂ : X₂ → O}
        (p₁ : f₁ ≡ᶠ g₁) (p₂ : f₂ ≡ᶠ g₂) (h : ObR {Xᵣ = Xᵣ} f₁ f₂) (x₁ : X₁) (x₂ : X₂) (xᵣ : Xᵣ x₁ x₂)
      → coeO {Xᵣ = Xᵣ} p₁ p₂ h x₁ x₂ xᵣ ≅ᶠ h x₁ x₂ xᵣ
coeO≅ reflᶠ reflᶠ h x₁ x₂ xᵣ = hᶠ reflᶠ reflᶠ

-- An opaque coercion: rigid for unification, so a chain of coercions can
-- be stripped with the coercions left to inference.
opaque
  coeV : {X Y : Set} → X ≡ᶠ Y → X → Y
  coeV P x = coeᶠ P x

  coeV≅ : {X Y : Set} (P : X ≡ᶠ Y) (x : X) → coeV P x ≅ᶠ x
  coeV≅ P x = coe≅ᶠ P x

-- The lemma above, for the opaque coercion coeV (the form in which FL
-- computes at a coerced term).
opaque
  unfolding coeV

  coeVΠ≡app6 : {X : Set} {Y : X → Set} {Z : (x : X) → Y x → Set} {W : (x : X) (y : Y x) → Z x y → Set}
               {U : (x : X) (y : Y x) (z : Z x y) → W x y z → Set}
               {V : (x : X) (y : Y x) (z : Z x y) (w : W x y z) → U x y z w → Set}
               {B B' : (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) → V x y z w u → Set}
               (h : (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) (v : V x y z w u) → B x y z w u v ≡ᶠ B' x y z w u v)
               (F : (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) (v : V x y z w u) → B x y z w u v)
               (x : X) (y : Y x) (z : Z x y) (w : W x y z) (u : U x y z w) (v : V x y z w u)
             → coeV (Π≡ λ x → Π≡ λ y → Π≡ λ z → Π≡ λ w → Π≡ λ u → Π≡ λ v → h x y z w u v) F x y z w u v ≅ᶠ F x y z w u v
  coeVΠ≡app6 h F x y z w u v = coeΠ≡app6 h F x y z w u v

-- The same with the coercion an arbitrary proof of the equation of
-- Π-types (outer K): no reduct of it is ever compared (unlam-ΠC).
opaque
  unfolding coeV

  coeVΠ≅app6P : {X1 X1' : Set} {X2 : X1 → Set} {X2' : X1' → Set}
              {X3 : (v1 : X1) → X2 v1 → Set} {X3' : (v1 : X1') → X2' v1 → Set}
              {X4 : (v1 : X1) (v2 : X2 v1) → X3 v1 v2 → Set} {X4' : (v1 : X1') (v2 : X2' v1) → X3' v1 v2 → Set}
              {X5 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) → X4 v1 v2 v3 → Set}
              {X5' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) → X4' v1 v2 v3 → Set}
              {X6 : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) → X5 v1 v2 v3 v4 → Set}
              {X6' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) → X5' v1 v2 v3 v4 → Set}
              {B : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) → X6 v1 v2 v3 v4 v5 → Set}
              {B' : (v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) (v5 : X5' v1 v2 v3 v4) → X6' v1 v2 v3 v4 v5 → Set}
              (P : ((v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) → B v1 v2 v3 v4 v5 v6)
                   ≡ᶠ ((v1 : X1') (v2 : X2' v1) (v3 : X3' v1 v2) (v4 : X4' v1 v2 v3) (v5 : X5' v1 v2 v3 v4) (v6 : X6' v1 v2 v3 v4 v5) → B' v1 v2 v3 v4 v5 v6))
              (E1 : X1 ≡ᶠ X1')
              (E2 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → X2 v1 ≡ᶠ X2' v1')
              (E3 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2' → X3 v1 v2 ≡ᶠ X3' v1' v2')
              (E4 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2'
                  → (v3 : X3 v1 v2) (v3' : X3' v1' v2') → v3 ≅ᶠ v3' → X4 v1 v2 v3 ≡ᶠ X4' v1' v2' v3')
              (E5 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2'
                  → (v3 : X3 v1 v2) (v3' : X3' v1' v2') → v3 ≅ᶠ v3' → (v4 : X4 v1 v2 v3) (v4' : X4' v1' v2' v3') → v4 ≅ᶠ v4'
                  → X5 v1 v2 v3 v4 ≡ᶠ X5' v1' v2' v3' v4')
              (E6 : (v1 : X1) (v1' : X1') → v1 ≅ᶠ v1' → (v2 : X2 v1) (v2' : X2' v1') → v2 ≅ᶠ v2'
                  → (v3 : X3 v1 v2) (v3' : X3' v1' v2') → v3 ≅ᶠ v3' → (v4 : X4 v1 v2 v3) (v4' : X4' v1' v2' v3') → v4 ≅ᶠ v4'
                  → (v5 : X5 v1 v2 v3 v4) (v5' : X5' v1' v2' v3' v4') → v5 ≅ᶠ v5'
                  → X6 v1 v2 v3 v4 v5 ≡ᶠ X6' v1' v2' v3' v4' v5')
              (h : (v1 : X1) (v1' : X1') (Z1 : v1 ≅ᶠ v1') (v2 : X2 v1) (v2' : X2' v1') (Z2 : v2 ≅ᶠ v2')
                   (v3 : X3 v1 v2) (v3' : X3' v1' v2') (Z3 : v3 ≅ᶠ v3') (v4 : X4 v1 v2 v3) (v4' : X4' v1' v2' v3') (Z4 : v4 ≅ᶠ v4')
                   (v5 : X5 v1 v2 v3 v4) (v5' : X5' v1' v2' v3' v4') (Z5 : v5 ≅ᶠ v5')
                   (v6 : X6 v1 v2 v3 v4 v5) (v6' : X6' v1' v2' v3' v4' v5') → v6 ≅ᶠ v6' → B v1 v2 v3 v4 v5 v6 ≡ᶠ B' v1' v2' v3' v4' v5' v6')
              (F : (v1 : X1) (v2 : X2 v1) (v3 : X3 v1 v2) (v4 : X4 v1 v2 v3) (v5 : X5 v1 v2 v3 v4) (v6 : X6 v1 v2 v3 v4 v5) → B v1 v2 v3 v4 v5 v6)
              (v1' : X1') (v2' : X2' v1') (v3' : X3' v1' v2') (v4' : X4' v1' v2' v3') (v5' : X5' v1' v2' v3' v4') (v6' : X6' v1' v2' v3' v4' v5')
              {c1 : X1} {c2 : X2 c1} {c3 : X3 c1 c2} {c4 : X4 c1 c2 c3} {c5 : X5 c1 c2 c3 c4} {c6 : X6 c1 c2 c3 c4 c5}
            → c1 ≅ᶠ v1' → c2 ≅ᶠ v2' → c3 ≅ᶠ v3' → c4 ≅ᶠ v4' → c5 ≅ᶠ v5' → c6 ≅ᶠ v6'
            → coeV P F v1' v2' v3' v4' v5' v6'
              ≅ᶠ F c1 c2 c3 c4 c5 c6
  coeVΠ≅app6P P E1 E2 E3 E4 E5 E6 h F v1' v2' v3' v4' v5' v6' C1 C2 C3 C4 C5 C6 =
    ≅ᶠ-tr (≡→≅ᶠ (hapD (hapD (hapD (hapD (hapD (hapD (coeIrr₀ P (Π≅ E1 λ v1 v1' Z1 → Π≅ (E2 v1 v1' Z1) λ v2 v2' Z2 → Π≅ (E3 v1 v1' Z1 v2 v2' Z2) λ v3 v3' Z3 →
          Π≅ (E4 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3) λ v4 v4' Z4 → Π≅ (E5 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4) λ v5 v5' Z5 →
          Π≅ (E6 v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5) λ v6 v6' Z6 →
          h v1 v1' Z1 v2 v2' Z2 v3 v3' Z3 v4 v4' Z4 v5 v5' Z5 v6 v6' Z6) F) v1') v2') v3') v4') v5') v6'))
          (coeΠ≅app6 E1 E2 E3 E4 E5 E6 h F v1' v2' v3' v4' v5' v6' C1 C2 C3 C4 C5 C6)

-- A family of evidence transported along equalities of its indices (K),
-- generic in the family, so that a transport's body names no call of the
-- evaluation relation.
module _ {X₁ : Set} {R : X₁ → Set} {T : X₁ → Set} (F : (a₁ : X₁) → R a₁ → T a₁ → Set) where
  EvT≡G : {a₁ a₁' : X₁} {aᵣ : R a₁} {aᵣ' : R a₁'} {â : T a₁} {â' : T a₁'}
        → a₁ ≡ᶠ a₁' → aᵣ ≅ᶠ aᵣ' → â ≅ᶠ â' → F a₁ aᵣ â ≡ᶠ F a₁' aᵣ' â'
  EvT≡G reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  EvTrG : {a₁ a₁' : X₁} {aᵣ : R a₁} {aᵣ' : R a₁'} {â : T a₁} {â' : T a₁'}
        → a₁ ≡ᶠ a₁' → aᵣ ≅ᶠ aᵣ' → â ≅ᶠ â' → F a₁ aᵣ â → F a₁' aᵣ' â'
  EvTrG P Pᵣ P̂ x = coeV (EvT≡G P Pᵣ P̂) x

  EvTrG≅ : {a₁ a₁' : X₁} {aᵣ : R a₁} {aᵣ' : R a₁'} {â : T a₁} {â' : T a₁'}
           (P : a₁ ≡ᶠ a₁') (Pᵣ : aᵣ ≅ᶠ aᵣ') (P̂ : â ≅ᶠ â') (x : F a₁ aᵣ â) → EvTrG P Pᵣ P̂ x ≅ᶠ x
  EvTrG≅ P Pᵣ P̂ x = coeV≅ (EvT≡G P Pᵣ P̂) x

-- A coercion of a value heterogeneously equal to y is y (K).
coe≅→≡ : {X Y : Set} (P : X ≡ᶠ Y) {x : X} {y : Y} → x ≅ᶠ y → coeᶠ P x ≡ᶠ y
coe≅→≡ reflᶠ (hᶠ reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → RCo.L Ob m a c (m a b c g f)
              ≡ RCo.famcomp Ob (RCo.YonP Ob H) a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f))
         (y : Ob) where

  open RelModel {Ob} H (RCo.Yon Ob H) m (RCo.famcomp Ob (RCo.YonP Ob H)) (RCo.L Ob m) φ
  open Omega H y using (ΩC ; Ωo ; ΩT ; ΩS ; Ωt ; ΩoL ; Ω≈ ; Ω≈s ; Ω≈t)

  -- The associator that φ evaluates to.
  α₀ : I₁.⟦ Assocᴸ ⟧T tt
  α₀ = A3L2.hA Ob m φ

  -- hom: the relational value at the world of the domain, followed by
  -- the Ω lift, is the translated one, once the objects, the coercion of
  -- the translated hom, the base world, and the worlds of the two
  -- objects are matched.
  EvHomΩ : {a₁ b₁ a' b' a₂ b₂ y₁ : Ob} (eA : a₁ ≡ᶠ a') (eB : b₁ ≡ᶠ b') (E : H a₁ b₁ ≡ᶠ H a' b')
           {u₁ : H a₁ b₁} (ŵa : H y₁ a') (ŵb : H y₁ b') (û : m y₁ a' b' (coeᶠ E u₁) ŵa ≡ ŵb)
           (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂) {u₂ : RCo.Yon Ob H a₂ b₂} (uᵣ : homR pa pb u₁ u₂)
           (py : y₁ ≡ y) (ŵa₂ : H y a₂) (ŵb₂ : H y b₂)
           (qa : WO3 {H = H} eA py pa ŵa ŵa₂) (qb : WO3 {H = H} eB py pb ŵb ŵb₂)
           (ǔ : u₂ y ŵa₂ ≡ ŵb₂) → Set
  EvHomΩ reflᶠ reflᶠ reflᶠ ŵa ŵb û refl refl uᵣ refl _ _ refl refl ǔ =
    happly (happly uᵣ y) ŵa ∙ ǔ ≡ û

  -- Composition: φ evaluated, followed by Ω's composite, is the
  -- translated composite, by path induction on the two relations, the
  -- two lifts' evaluations, the base world, and the base.
  mLemmaΩ : {a₁ b₁ c₁ a' b' c' a₂ b₂ c₂ y₁ : Ob}
            (eA : a₁ ≡ᶠ a') (eB : b₁ ≡ᶠ b') (eC : c₁ ≡ᶠ c')
            (Es : H b₁ c₁ ≡ᶠ H b' c') (Et : H a₁ b₁ ≡ᶠ H a' b') (Ec : H a₁ c₁ ≡ᶠ H a' c')
            {u₁ : H b₁ c₁} {v₁ : H a₁ b₁} (ŵa : H y₁ a') (ŵb : H y₁ b') (ŵc : H y₁ c')
            (Ŝ : m y₁ b' c' (coeᶠ Es u₁) ŵb ≡ ŵc) (T̂ : m y₁ a' b' (coeᶠ Et v₁) ŵa ≡ ŵb)
            (α' : I₁.⟦ Assocᴸ ⟧T tt) (v̂ : m y₁ a' c' (coeᶠ Ec (m a₁ b₁ c₁ u₁ v₁)) ŵa ≡ ŵc)
          → v̂ ≅ᶠ ((α' a' b' c' (coeᶠ Es u₁) (coeᶠ Et v₁) y₁ ŵa ∙J apJ (m y₁ b' c' (coeᶠ Es u₁)) T̂) ∙J Ŝ)
          → (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂) (pc : c₁ ≡ c₂)
            {u₂ : RCo.Yon Ob H b₂ c₂} {v₂ : RCo.Yon Ob H a₂ b₂} (uᵣ : homR pb pc u₁ u₂) (vᵣ : homR pa pb v₁ v₂)
          → α' ≡ α₀
          → (py : y₁ ≡ y) (ŵa₂ : H y a₂) (ŵb₂ : H y b₂) (ŵc₂ : H y c₂)
            (qa : WO3 {H = H} eA py pa ŵa ŵa₂) (qb : WO3 {H = H} eB py pb ŵb ŵb₂) (qc : WO3 {H = H} eC py pc ŵc ŵc₂)
            (ǔ : u₂ y ŵb₂ ≡ ŵc₂) (v̌ : v₂ y ŵa₂ ≡ ŵb₂)
          → EvHomΩ eB eC Es ŵb ŵc Ŝ pb pc uᵣ py ŵb₂ ŵc₂ qb qc ǔ
          → EvHomΩ eA eB Et ŵa ŵb T̂ pa pb vᵣ py ŵa₂ ŵb₂ qa qb v̌
          → EvHomΩ eA eC Ec ŵa ŵc v̂ pa pc (compR pa pb pc uᵣ vᵣ) py ŵa₂ ŵc₂ qa qc (ap (u₂ y) v̌ ∙ ǔ)
  mLemmaΩ {a₁} {b₁} {c₁} reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ {u₁} {v₁} ŵa ŵb ŵc _ _ _ _ (hᶠ reflᶠ reflᶠ)
          refl refl refl refl refl refl refl _ _ _ refl refl refl refl refl refl refl =
    ∙-unitʳ _ ∙ hh (φ a₁ b₁ c₁ u₁ v₁) y ŵa

  -- mLemmaΩ respects heterogeneous equality of its term-dependent
  -- arguments (K; the two proofs of v̂'s equation agree).
  mLemmaΩ≅ : {a₁ b₁ c₁ a' b' c' a₂ b₂ c₂ y₁ : Ob}
             {eA : a₁ ≡ᶠ a'} {eB : b₁ ≡ᶠ b'} {eC : c₁ ≡ᶠ c'}
             {Es Es' : H b₁ c₁ ≡ᶠ H b' c'} {Et Et' : H a₁ b₁ ≡ᶠ H a' b'} {Ec Ec' : H a₁ c₁ ≡ᶠ H a' c'}
             {u₁ u₁' : H b₁ c₁} {v₁ v₁' : H a₁ b₁} {ŵa : H y₁ a'} {ŵb : H y₁ b'} {ŵc : H y₁ c'}
             {Ŝ : m y₁ b' c' (coeᶠ Es u₁) ŵb ≡ ŵc} {Ŝ' : m y₁ b' c' (coeᶠ Es' u₁') ŵb ≡ ŵc}
             {T̂ : m y₁ a' b' (coeᶠ Et v₁) ŵa ≡ ŵb} {T̂' : m y₁ a' b' (coeᶠ Et' v₁') ŵa ≡ ŵb}
             {α' : I₁.⟦ Assocᴸ ⟧T tt}
             {v̂ : m y₁ a' c' (coeᶠ Ec (m a₁ b₁ c₁ u₁ v₁)) ŵa ≡ ŵc} {v̂' : m y₁ a' c' (coeᶠ Ec' (m a₁ b₁ c₁ u₁' v₁')) ŵa ≡ ŵc}
             {Hh : v̂ ≅ᶠ ((α' a' b' c' (coeᶠ Es u₁) (coeᶠ Et v₁) y₁ ŵa ∙J apJ (m y₁ b' c' (coeᶠ Es u₁)) T̂) ∙J Ŝ)}
             {Hh' : v̂' ≅ᶠ ((α' a' b' c' (coeᶠ Es' u₁') (coeᶠ Et' v₁') y₁ ŵa ∙J apJ (m y₁ b' c' (coeᶠ Es' u₁')) T̂') ∙J Ŝ')}
             {pa : a₁ ≡ a₂} {pb : b₁ ≡ b₂} {pc : c₁ ≡ c₂}
             {u₂ u₂' : RCo.Yon Ob H b₂ c₂} {v₂ v₂' : RCo.Yon Ob H a₂ b₂}
             {uᵣ : homR pb pc u₁ u₂} {uᵣ' : homR pb pc u₁' u₂'} {vᵣ : homR pa pb v₁ v₂} {vᵣ' : homR pa pb v₁' v₂'}
             {αe : α' ≡ α₀}
             {py : y₁ ≡ y} {ŵa₂ : H y a₂} {ŵb₂ : H y b₂} {ŵc₂ : H y c₂}
             {qa : WO3 {H = H} eA py pa ŵa ŵa₂} {qb : WO3 {H = H} eB py pb ŵb ŵb₂} {qc : WO3 {H = H} eC py pc ŵc ŵc₂}
             {ǔ : u₂ y ŵb₂ ≡ ŵc₂} {ǔ' : u₂' y ŵb₂ ≡ ŵc₂} {v̌ : v₂ y ŵa₂ ≡ ŵb₂} {v̌' : v₂' y ŵa₂ ≡ ŵb₂}
             {es : EvHomΩ eB eC Es ŵb ŵc Ŝ pb pc uᵣ py ŵb₂ ŵc₂ qb qc ǔ} {es' : EvHomΩ eB eC Es' ŵb ŵc Ŝ' pb pc uᵣ' py ŵb₂ ŵc₂ qb qc ǔ'}
             {et : EvHomΩ eA eB Et ŵa ŵb T̂ pa pb vᵣ py ŵa₂ ŵb₂ qa qb v̌} {et' : EvHomΩ eA eB Et' ŵa ŵb T̂' pa pb vᵣ' py ŵa₂ ŵb₂ qa qb v̌'}
           → u₁ ≡ᶠ u₁' → v₁ ≡ᶠ v₁' → Ŝ ≅ᶠ Ŝ' → T̂ ≅ᶠ T̂' → v̂ ≅ᶠ v̂' → u₂ ≡ᶠ u₂' → v₂ ≡ᶠ v₂'
           → uᵣ ≅ᶠ uᵣ' → vᵣ ≅ᶠ vᵣ' → ǔ ≅ᶠ ǔ' → v̌ ≅ᶠ v̌' → es ≅ᶠ es' → et ≅ᶠ et'
           → mLemmaΩ eA eB eC Es Et Ec ŵa ŵb ŵc Ŝ T̂ α' v̂ Hh pa pb pc uᵣ vᵣ αe py ŵa₂ ŵb₂ ŵc₂ qa qb qc ǔ v̌ es et
             ≅ᶠ mLemmaΩ eA eB eC Es' Et' Ec' ŵa ŵb ŵc Ŝ' T̂' α' v̂' Hh' pa pb pc uᵣ' vᵣ' αe py ŵa₂ ŵb₂ ŵc₂ qa qb qc ǔ' v̌' es' et'
  mLemmaΩ≅ {eA = reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ}
           {Hh = hᶠ reflᶠ reflᶠ} {Hh' = hᶠ reflᶠ reflᶠ}
           reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) reflᶠ reflᶠ
           (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- mLemmaΩ respects heterogeneous equality of all its arguments, the
  -- objects and worlds included (K; the coercion proofs and v̂'s equation
  -- are matched, not compared).  For ·[], where the two sides live at
  -- different contexts.
  mLemmaΩG≅ : {a₁ b₁ c₁ a' b' c' a₂ b₂ c₂ y₁ a₁* b₁* c₁* a'* b'* c'* a₂* b₂* c₂* y₁* : Ob}
              {eA : a₁ ≡ᶠ a'} {eB : b₁ ≡ᶠ b'} {eC : c₁ ≡ᶠ c'}
              {Es : H b₁ c₁ ≡ᶠ H b' c'} {Et : H a₁ b₁ ≡ᶠ H a' b'} {Ec : H a₁ c₁ ≡ᶠ H a' c'}
              {eA* : a₁* ≡ᶠ a'*} {eB* : b₁* ≡ᶠ b'*} {eC* : c₁* ≡ᶠ c'*}
              {Es* : H b₁* c₁* ≡ᶠ H b'* c'*} {Et* : H a₁* b₁* ≡ᶠ H a'* b'*} {Ec* : H a₁* c₁* ≡ᶠ H a'* c'*}
              {u₁ : H b₁ c₁} {v₁ : H a₁ b₁} {ŵa : H y₁ a'} {ŵb : H y₁ b'} {ŵc : H y₁ c'}
              {u₁* : H b₁* c₁*} {v₁* : H a₁* b₁*} {ŵa* : H y₁* a'*} {ŵb* : H y₁* b'*} {ŵc* : H y₁* c'*}
              {Ŝ : m y₁ b' c' (coeᶠ Es u₁) ŵb ≡ ŵc} {T̂ : m y₁ a' b' (coeᶠ Et v₁) ŵa ≡ ŵb}
              {Ŝ* : m y₁* b'* c'* (coeᶠ Es* u₁*) ŵb* ≡ ŵc*} {T̂* : m y₁* a'* b'* (coeᶠ Et* v₁*) ŵa* ≡ ŵb*}
              {α' α'* : I₁.⟦ Assocᴸ ⟧T tt}
              {v̂ : m y₁ a' c' (coeᶠ Ec (m a₁ b₁ c₁ u₁ v₁)) ŵa ≡ ŵc} {v̂* : m y₁* a'* c'* (coeᶠ Ec* (m a₁* b₁* c₁* u₁* v₁*)) ŵa* ≡ ŵc*}
              {Hh : v̂ ≅ᶠ ((α' a' b' c' (coeᶠ Es u₁) (coeᶠ Et v₁) y₁ ŵa ∙J apJ (m y₁ b' c' (coeᶠ Es u₁)) T̂) ∙J Ŝ)}
              {Hh* : v̂* ≅ᶠ ((α'* a'* b'* c'* (coeᶠ Es* u₁*) (coeᶠ Et* v₁*) y₁* ŵa* ∙J apJ (m y₁* b'* c'* (coeᶠ Es* u₁*)) T̂*) ∙J Ŝ*)}
              {pa : a₁ ≡ a₂} {pb : b₁ ≡ b₂} {pc : c₁ ≡ c₂} {pa* : a₁* ≡ a₂*} {pb* : b₁* ≡ b₂*} {pc* : c₁* ≡ c₂*}
              {u₂ : RCo.Yon Ob H b₂ c₂} {v₂ : RCo.Yon Ob H a₂ b₂} {u₂* : RCo.Yon Ob H b₂* c₂*} {v₂* : RCo.Yon Ob H a₂* b₂*}
              {uᵣ : homR pb pc u₁ u₂} {vᵣ : homR pa pb v₁ v₂} {uᵣ* : homR pb* pc* u₁* u₂*} {vᵣ* : homR pa* pb* v₁* v₂*}
              {αe : α' ≡ α₀} {αe* : α'* ≡ α₀}
              {py : y₁ ≡ y} {ŵa₂ : H y a₂} {ŵb₂ : H y b₂} {ŵc₂ : H y c₂}
              {py* : y₁* ≡ y} {ŵa₂* : H y a₂*} {ŵb₂* : H y b₂*} {ŵc₂* : H y c₂*}
              {qa : WO3 {H = H} eA py pa ŵa ŵa₂} {qb : WO3 {H = H} eB py pb ŵb ŵb₂} {qc : WO3 {H = H} eC py pc ŵc ŵc₂}
              {qa* : WO3 {H = H} eA* py* pa* ŵa* ŵa₂*} {qb* : WO3 {H = H} eB* py* pb* ŵb* ŵb₂*} {qc* : WO3 {H = H} eC* py* pc* ŵc* ŵc₂*}
              {ǔ : u₂ y ŵb₂ ≡ ŵc₂} {v̌ : v₂ y ŵa₂ ≡ ŵb₂} {ǔ* : u₂* y ŵb₂* ≡ ŵc₂*} {v̌* : v₂* y ŵa₂* ≡ ŵb₂*}
              {es : EvHomΩ eB eC Es ŵb ŵc Ŝ pb pc uᵣ py ŵb₂ ŵc₂ qb qc ǔ} {et : EvHomΩ eA eB Et ŵa ŵb T̂ pa pb vᵣ py ŵa₂ ŵb₂ qa qb v̌}
              {es* : EvHomΩ eB* eC* Es* ŵb* ŵc* Ŝ* pb* pc* uᵣ* py* ŵb₂* ŵc₂* qb* qc* ǔ*}
              {et* : EvHomΩ eA* eB* Et* ŵa* ŵb* T̂* pa* pb* vᵣ* py* ŵa₂* ŵb₂* qa* qb* v̌*}
            → a₁ ≡ᶠ a₁* → b₁ ≡ᶠ b₁* → c₁ ≡ᶠ c₁*
            → a₂ ≡ᶠ a₂* → b₂ ≡ᶠ b₂* → c₂ ≡ᶠ c₂* → y₁ ≡ᶠ y₁*
            → u₁ ≅ᶠ u₁* → v₁ ≅ᶠ v₁* → ŵa ≅ᶠ ŵa* → ŵb ≅ᶠ ŵb* → ŵc ≅ᶠ ŵc* → Ŝ ≅ᶠ Ŝ* → T̂ ≅ᶠ T̂* → α' ≡ᶠ α'*
            → pa ≅ᶠ pa* → pb ≅ᶠ pb* → pc ≅ᶠ pc* → u₂ ≅ᶠ u₂* → v₂ ≅ᶠ v₂* → uᵣ ≅ᶠ uᵣ* → vᵣ ≅ᶠ vᵣ*
            → αe ≅ᶠ αe*
            → py ≅ᶠ py* → ŵa₂ ≅ᶠ ŵa₂* → ŵb₂ ≅ᶠ ŵb₂* → ŵc₂ ≅ᶠ ŵc₂* → qa ≅ᶠ qa* → qb ≅ᶠ qb* → qc ≅ᶠ qc*
            → ǔ ≅ᶠ ǔ* → v̌ ≅ᶠ v̌* → es ≅ᶠ es* → et ≅ᶠ et*
            → mLemmaΩ eA eB eC Es Et Ec ŵa ŵb ŵc Ŝ T̂ α' v̂ Hh pa pb pc uᵣ vᵣ αe py ŵa₂ ŵb₂ ŵc₂ qa qb qc ǔ v̌ es et
              ≅ᶠ mLemmaΩ eA* eB* eC* Es* Et* Ec* ŵa* ŵb* ŵc* Ŝ* T̂* α'* v̂* Hh* pa* pb* pc* uᵣ* vᵣ* αe* py* ŵa₂* ŵb₂* ŵc₂* qa* qb* qc* ǔ* v̌* es* et*
  mLemmaΩG≅ {eA = reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ}
            {Hh = hᶠ reflᶠ reflᶠ} {Hh* = hᶠ reflᶠ reflᶠ}
            reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
            (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) reflᶠ
            (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
            (hᶠ reflᶠ reflᶠ)
            (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
            (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- Relational points along an outer equality of their source.
  coeCᴿ : {Γ : Con} {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} → x ≡ᶠ x' → ⟦ Γ ⟧Cᴿ x γ₂ → ⟦ Γ ⟧Cᴿ x' γ₂
  coeCᴿ {Γ} {γ₂ = γ₂} e = coeᶠ (apᶠ (λ z → ⟦ Γ ⟧Cᴿ z γ₂) e)

  -- A relational value along an outer equality of its point's source.
  trRel : {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂}
          (e : x ≡ᶠ x') (E : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T x') {a₁ : I₁.⟦ A ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂}
        → ⟦ A ⟧Tᴿ γᵣ a₁ a₂ → ⟦ A ⟧Tᴿ (coeCᴿ e γᵣ) (coeᶠ E a₁) a₂
  trRel A reflᶠ reflᶠ aᵣ = aᵣ

  -- Coercions along two outer equalities with the same ends agree (K).
  coeIrr : {X Y : Set} (E E' : X ≡ᶠ Y) (x : X) → coeᶠ E x ≡ᶠ coeᶠ E' x
  coeIrr reflᶠ reflᶠ x = reflᶠ

  -- A relational map moved along outer equalities of its points (K).
  ptEq : {Δ Γ : Con} (f₁ : I₁.⟦ Δ ⟧C → I₁.⟦ Γ ⟧C) {γ₂ : I₂.⟦ Δ ⟧C} {γ₂' : I₂.⟦ Γ ⟧C}
         (fᵣ : {x : I₁.⟦ Δ ⟧C} → ⟦ Δ ⟧Cᴿ x γ₂ → ⟦ Γ ⟧Cᴿ (f₁ x) γ₂')
         {x x' : I₁.⟦ Δ ⟧C} {z : I₁.⟦ Γ ⟧C} (e₂ : x ≡ᶠ x') (e₁ : f₁ x' ≡ᶠ z) (e₃ : f₁ x ≡ᶠ z) (y : ⟦ Δ ⟧Cᴿ x γ₂)
       → coeCᴿ e₁ (fᵣ (coeCᴿ e₂ y)) ≡ᶠ coeCᴿ e₃ (fᵣ y)
  ptEq f₁ fᵣ reflᶠ reflᶠ reflᶠ y = reflᶠ

  -- The first component of a coerced object pair (K).
  fstCoe : {Γ : Con} {x₁ x₁' : I₁.⟦ Γ ⟧C} {o₁ o₁' : Ob} {γ₂ : I₂.⟦ Γ ⟧C} {o₂ : Ob}
           (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷o ⟧C} (x₁ , o₁) (x₁' , o₁')) (W₀ : x₁ ≡ᶠ x₁') (p : ⟦ Γ ⟧Cᴿ x₁ γ₂) (q : o₁ ≡ o₂)
         → coeCᴿ {Γ} W₀ p ≡ᶠ fst (coeCᴿ {Γ ▷o} {γ₂ = γ₂ , o₂} W (p , q))
  fstCoe reflᶠ reflᶠ p q = reflᶠ

  fstCoeA : {Γ : Con} (A : Ty Γ) {x₁ x₁' : I₁.⟦ Γ ⟧C} {a₁ : I₁.⟦ A ⟧T x₁} {a₁' : I₁.⟦ A ⟧T x₁'} {γ₂ : I₂.⟦ Γ ⟧C}
            {a₂ : I₂.⟦ A ⟧T γ₂} (W : _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (x₁ , a₁) (x₁' , a₁')) (W₀ : x₁ ≡ᶠ x₁')
            (p : ⟦ Γ ⟧Cᴿ x₁ γ₂) (q : ⟦ A ⟧Tᴿ p a₁ a₂)
          → coeCᴿ {Γ} W₀ p ≡ᶠ fst (coeCᴿ {Γ ▷ A} {γ₂ = γ₂ , a₂} W (p , q))
  fstCoeA A reflᶠ reflᶠ p q = reflᶠ

  -- A relational value along a coercion of its point between equal
  -- points, and a term's two interpretations along a point equality (K).
  trRel≅ : {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂}
           (W : x ≡ᶠ x') (E : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T x') {a₁ : I₁.⟦ A ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂} (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂)
         → aᵣ ≅ᶠ trRel A W E aᵣ
  trRel≅ A reflᶠ reflᶠ aᵣ = hᶠ reflᶠ reflᶠ

  natT₁ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {x x' : I₁.⟦ Γ ⟧C} (W : x ≡ᶠ x') (E : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T x')
        → I₁.⟦ t ⟧t x' ≡ᶠ coeᶠ E (I₁.⟦ t ⟧t x)
  natT₁ t reflᶠ reflᶠ = reflᶠ

  natTᴿ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (E : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T x')
          (y : ⟦ Γ ⟧Cᴿ x γ₂) → ⟦ t ⟧tᴿ (coeCᴿ W y) ≅ᶠ trRel A W E (⟦ t ⟧tᴿ y)
  natTᴿ t reflᶠ reflᶠ y = hᶠ reflᶠ reflᶠ

  -- Relations, and the two interpretations of a term, along an outer
  -- equality of the point (K).
  relCoe : {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂)
           {a₁ : I₁.⟦ A ⟧T x'} {a₁' : I₁.⟦ A ⟧T x} {a₂ a₂' : I₂.⟦ A ⟧T γ₂}
         → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → ⟦ A ⟧Tᴿ (coeCᴿ W γᵣ) a₁ a₂ ≡ᶠ ⟦ A ⟧Tᴿ γᵣ a₁' a₂'
  relCoe A reflᶠ γᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  tm₁Coe : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {x x' : I₁.⟦ Γ ⟧C} (W : x ≡ᶠ x') → I₁.⟦ t ⟧t x' ≅ᶠ I₁.⟦ t ⟧t x
  tm₁Coe t reflᶠ = hᶠ reflᶠ reflᶠ

  tmᴿCoe : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂)
         → ⟦ t ⟧tᴿ (coeCᴿ W γᵣ) ≅ᶠ ⟦ t ⟧tᴿ γᵣ
  tmᴿCoe t reflᶠ γᵣ = hᶠ reflᶠ reflᶠ

  oᴿCoe : {Γ : Con} (o : Obj Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂)
         → ⟦ o ⟧oᴿ (coeCᴿ W γᵣ) ≅ᶠ ⟦ o ⟧oᴿ γᵣ
  oᴿCoe o reflᶠ γᵣ = hᶠ reflᶠ reflᶠ

  -- Syntactically equal objects are interpreted equally.
  oEq : {Γ : Con} {x y : Obj Γ} → x ≡ˢ y → (γ : I₁.⟦ Γ ⟧C) → I₁.⟦ x ⟧o γ ≡ᶠ I₁.⟦ y ⟧o γ
  oEq reflˢ γ = reflᶠ

  -- A hom-term transported along syntactic equalities of its objects.
  substh≅ : {Γ : Con} {a a' b b' : Obj Γ} (p : a ≡ˢ a') (q : b ≡ˢ b') (w : Tm Γ (hom a b)) (γ : I₁.⟦ Γ ⟧C)
          → I₁.⟦ substh p q w ⟧t γ ≅ᶠ I₁.⟦ w ⟧t γ
  substh≅ reflˢ reflˢ w γ = hᶠ reflᶠ reflᶠ

  -- A heterogeneous conversion of terms, interpreted.
  ≅I : {Γ : Con} {A B : Ty Γ} {s : Tm Γ A} {t : Tm Γ B} → s ≅ t → (γ : I₁.⟦ Γ ⟧C) → I₁.⟦ s ⟧t γ ≅ᶠ I₁.⟦ t ⟧t γ
  ≅I {s = s} (e ,≅ p) γ = ≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ e ⟧≈ γ) (I₁.⟦ s ⟧t γ))) (≡→≅ᶠ (hapD I₁.⟦ p ⟧≈t γ))

  -- EvHomΩ respects equality of all its data (K).
  EvHomΩ≅ : {a₁ b₁ a' b' a₂ b₂ y₁ a₁* b₁* a'* b'* a₂* b₂* y₁* : Ob}
            (eA : a₁ ≡ᶠ a') (eB : b₁ ≡ᶠ b') (E : H a₁ b₁ ≡ᶠ H a' b')
            (eA* : a₁* ≡ᶠ a'*) (eB* : b₁* ≡ᶠ b'*) (E* : H a₁* b₁* ≡ᶠ H a'* b'*)
            {u₁ : H a₁ b₁} {ŵa : H y₁ a'} {ŵb : H y₁ b'} {û : m y₁ a' b' (coeᶠ E u₁) ŵa ≡ ŵb}
            {pa : a₁ ≡ a₂} {pb : b₁ ≡ b₂} {u₂ : RCo.Yon Ob H a₂ b₂} {uᵣ : homR pa pb u₁ u₂}
            {py : y₁ ≡ y} {ŵa₂ : H y a₂} {ŵb₂ : H y b₂}
            {qa : WO3 {H = H} eA py pa ŵa ŵa₂} {qb : WO3 {H = H} eB py pb ŵb ŵb₂} {ǔ : u₂ y ŵa₂ ≡ ŵb₂}
            {u₁* : H a₁* b₁*} {ŵa* : H y₁* a'*} {ŵb* : H y₁* b'*} {û* : m y₁* a'* b'* (coeᶠ E* u₁*) ŵa* ≡ ŵb*}
            {pa* : a₁* ≡ a₂*} {pb* : b₁* ≡ b₂*} {u₂* : RCo.Yon Ob H a₂* b₂*} {uᵣ* : homR pa* pb* u₁* u₂*}
            {py* : y₁* ≡ y} {ŵa₂* : H y a₂*} {ŵb₂* : H y b₂*}
            {qa* : WO3 {H = H} eA* py* pa* ŵa* ŵa₂*} {qb* : WO3 {H = H} eB* py* pb* ŵb* ŵb₂*} {ǔ* : u₂* y ŵa₂* ≡ ŵb₂*}
          → a₁ ≡ᶠ a₁* → b₁ ≡ᶠ b₁* → a₂ ≡ᶠ a₂* → b₂ ≡ᶠ b₂* → y₁ ≡ᶠ y₁*
          → u₁ ≅ᶠ u₁* → ŵa ≅ᶠ ŵa* → ŵb ≅ᶠ ŵb* → û ≅ᶠ û* → pa ≅ᶠ pa* → pb ≅ᶠ pb* → u₂ ≅ᶠ u₂* → uᵣ ≅ᶠ uᵣ*
          → py ≅ᶠ py* → ŵa₂ ≅ᶠ ŵa₂* → ŵb₂ ≅ᶠ ŵb₂* → qa ≅ᶠ qa* → qb ≅ᶠ qb* → ǔ ≅ᶠ ǔ*
          → EvHomΩ eA eB E ŵa ŵb û pa pb uᵣ py ŵa₂ ŵb₂ qa qb ǔ ≡ᶠ EvHomΩ eA* eB* E* ŵa* ŵb* û* pa* pb* uᵣ* py* ŵa₂* ŵb₂* qa* qb* ǔ*
  EvHomΩ≅ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ
          (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
          (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  -- A relational pair over a coerced point (K).
  pair≅ᴿ : {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (p : ⟦ Γ ⟧Cᴿ x γ₂)
           {a₁ : I₁.⟦ A ⟧T x'} {a₁' : I₁.⟦ A ⟧T x} {a₂ a₂' : I₂.⟦ A ⟧T γ₂}
           {aᵣ : ⟦ A ⟧Tᴿ (coeCᴿ W p) a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ p a₁' a₂'}
         → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ'
         → _≅ᶠ_ {⟦ Γ ▷ A ⟧Cᴿ (x' , a₁) (γ₂ , a₂)} {⟦ Γ ▷ A ⟧Cᴿ (x , a₁') (γ₂ , a₂')} (coeCᴿ W p , aᵣ) (p , aᵣ')
  pair≅ᴿ A reflᶠ p (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  pairo≅ᴿ : {Γ : Con} {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (γ : ⟦ Γ ⟧Cᴿ x γ₂)
            {o₁ o₁' o₂ o₂' : Ob} {p : o₁ ≡ o₂} {p' : o₁' ≡ o₂'}
          → o₁ ≅ᶠ o₁' → o₂ ≅ᶠ o₂' → p ≅ᶠ p'
          → _≅ᶠ_ {⟦ Γ ▷o ⟧Cᴿ (x' , o₁) (γ₂ , o₂)} {⟦ Γ ▷o ⟧Cᴿ (x , o₁') (γ₂ , o₂')} (coeCᴿ W γ , p) (γ , p')
  pairo≅ᴿ reflᶠ γ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  Hcong : {y y' o o' : Ob} → y ≡ᶠ y' → o ≡ᶠ o' → H y o ≡ᶠ H y' o'
  Hcong reflᶠ reflᶠ = reflᶠ

  trRelΠo≅ : {Γ : Con} (B : Ty (Γ ▷o)) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂}
             (W : x ≡ᶠ x') (E : I₁.⟦ Πo B ⟧T x ≡ᶠ I₁.⟦ Πo B ⟧T x') {f₁ : I₁.⟦ Πo B ⟧T x} {f₂ : I₂.⟦ Πo B ⟧T γ₂}
             (fᵣ : ⟦ Πo B ⟧Tᴿ γᵣ f₁ f₂) {o₁ o₁' o₂ o₂' : Ob} {p : o₁ ≡ o₂} {p' : o₁' ≡ o₂'}
           → o₁ ≅ᶠ o₁' → o₂ ≅ᶠ o₂' → p ≅ᶠ p' → trRel (Πo B) W E fᵣ o₁ o₂ p ≅ᶠ fᵣ o₁' o₂' p'
  trRelΠo≅ B reflᶠ reflᶠ fᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- Projections of a coerced relational pair, and congruences (K).
  fstᴿ≅ : {Γ : Con} {A : Ty Γ} {z z' : I₁.⟦ Γ ▷ A ⟧C} {γ₂ : I₂.⟦ Γ ▷ A ⟧C} (W : z ≡ᶠ z') (γ : ⟦ Γ ▷ A ⟧Cᴿ z γ₂)
        → fst (coeCᴿ {Γ ▷ A} W γ) ≅ᶠ fst γ
  fstᴿ≅ reflᶠ γ = hᶠ reflᶠ reflᶠ

  sndᴿ≅ : {Γ : Con} {A : Ty Γ} {z z' : I₁.⟦ Γ ▷ A ⟧C} {γ₂ : I₂.⟦ Γ ▷ A ⟧C} (W : z ≡ᶠ z') (γ : ⟦ Γ ▷ A ⟧Cᴿ z γ₂)
        → snd (coeCᴿ {Γ ▷ A} W γ) ≅ᶠ snd γ
  sndᴿ≅ reflᶠ γ = hᶠ reflᶠ reflᶠ

  sndoᴿ≅ : {Γ : Con} {z z' : I₁.⟦ Γ ▷o ⟧C} {γ₂ : I₂.⟦ Γ ▷o ⟧C} (W : z ≡ᶠ z') (γ : ⟦ Γ ▷o ⟧Cᴿ z γ₂)
         → snd (coeCᴿ {Γ ▷o} W γ) ≅ᶠ snd γ
  sndoᴿ≅ reflᶠ γ = hᶠ reflᶠ reflᶠ

  relEq≅ : {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ : ⟦ Γ ⟧Cᴿ x γ₂} {γ' : ⟦ Γ ⟧Cᴿ x' γ₂}
           {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A ⟧T x'} {a₂ a₂' : I₂.⟦ A ⟧T γ₂}
         → x ≡ᶠ x' → γ ≅ᶠ γ' → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → ⟦ A ⟧Tᴿ γ a₁ a₂ ≡ᶠ ⟦ A ⟧Tᴿ γ' a₁' a₂'
  relEq≅ A reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  relEq≅₂ : {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ γ₂' : I₂.⟦ Γ ⟧C} {γ : ⟦ Γ ⟧Cᴿ x γ₂} {γ' : ⟦ Γ ⟧Cᴿ x' γ₂'}
            {a₁ : I₁.⟦ A ⟧T x} {a₁' : I₁.⟦ A ⟧T x'} {a₂ : I₂.⟦ A ⟧T γ₂} {a₂' : I₂.⟦ A ⟧T γ₂'}
          → x ≡ᶠ x' → γ₂ ≡ᶠ γ₂' → γ ≅ᶠ γ' → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → ⟦ A ⟧Tᴿ γ a₁ a₂ ≡ᶠ ⟦ A ⟧Tᴿ γ' a₁' a₂'
  relEq≅₂ A reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  pairᴿ≅' : {Γ : Con} (A : Ty Γ) {x : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γ : ⟦ Γ ⟧Cᴿ x γ₂)
            {c₁ c₁' : I₁.⟦ A ⟧T x} {c₂ c₂' : I₂.⟦ A ⟧T γ₂} {cᵣ : ⟦ A ⟧Tᴿ γ c₁ c₂} {cᵣ' : ⟦ A ⟧Tᴿ γ c₁' c₂'}
          → c₁ ≡ᶠ c₁' → c₂ ≡ᶠ c₂' → cᵣ ≅ᶠ cᵣ'
          → _≅ᶠ_ {⟦ Γ ▷ A ⟧Cᴿ (x , c₁) (γ₂ , c₂)} {⟦ Γ ▷ A ⟧Cᴿ (x , c₁') (γ₂ , c₂')} (γ , cᵣ) (γ , cᵣ')
  pairᴿ≅' A γ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  coeCᴿ≅ : {Γ : Con} {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (W : x ≡ᶠ x') (y : ⟦ Γ ⟧Cᴿ x γ₂) → coeCᴿ W y ≅ᶠ y
  coeCᴿ≅ {Γ} {γ₂ = γ₂} W y = coe≅ᶠ (apᶠ (λ z → ⟦ Γ ⟧Cᴿ z γ₂) W) y

  tmᴿ≅ : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γ : ⟦ Γ ⟧Cᴿ x γ₂} {γ' : ⟦ Γ ⟧Cᴿ x' γ₂}
       → x ≡ᶠ x' → γ ≅ᶠ γ' → ⟦ t ⟧tᴿ γ ≅ᶠ ⟦ t ⟧tᴿ γ'
  tmᴿ≅ t reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- A relational function along a point equality, applied (K).
  trRelΠ≅ : {Γ : Con} (A : Ty Γ) (B : Ty (Γ ▷ A)) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂}
            (W : x ≡ᶠ x') (E : I₁.⟦ Π A B ⟧T x ≡ᶠ I₁.⟦ Π A B ⟧T x') {f₁ : I₁.⟦ Π A B ⟧T x} {f₂ : I₂.⟦ Π A B ⟧T γ₂}
            (fᵣ : ⟦ Π A B ⟧Tᴿ γᵣ f₁ f₂) {a₁ : I₁.⟦ A ⟧T x'} {a₁' : I₁.⟦ A ⟧T x} {a₂ a₂' : I₂.⟦ A ⟧T γ₂}
            {aᵣ : ⟦ A ⟧Tᴿ (coeCᴿ W γᵣ) a₁ a₂} {aᵣ' : ⟦ A ⟧Tᴿ γᵣ a₁' a₂'}
          → a₁ ≅ᶠ a₁' → a₂ ≅ᶠ a₂' → aᵣ ≅ᶠ aᵣ' → trRel (Π A B) W E fᵣ a₁ a₂ aᵣ ≅ᶠ fᵣ a₁' a₂' aᵣ'
  trRelΠ≅ A B reflᶠ reflᶠ fᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  opaque
    unfolding lazyᶠ
  -- The translated λ, applied (Interp only;
  -- Evaluation.GenericConstructors.lamG-β, applied).
    lamApp : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} (t : Tm (Γ ▷ A) B) (δ : I₁.⟦ 𝒞C Γ ⟧C)
             (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)) (â : I₁.⟦ 𝒞T A ⟧T (δ , a₁))
           → I₁.⟦ 𝒞t (lam t) ⟧t δ a₁ â ≅ᶠ I₁.⟦ 𝒞t t ⟧t ((δ , a₁) , â)
    lamApp t δ a₁ â = hᶠ reflᶠ reflᶠ
    lamoApp : {Γ : Con} {B : Ty (Γ ▷o)} (t : Tm (Γ ▷o) B) (δ : I₁.⟦ 𝒞C Γ ⟧C)
              (o : Ob) (ô : H (I₁.⟦ 𝒞y Γ ⟧o δ) o)
            → I₁.⟦ 𝒞t (lamo t) ⟧t δ o ô ≅ᶠ I₁.⟦ 𝒞t t ⟧t ((δ , o) , ô)
    lamoApp t δ o ô = hᶠ reflᶠ reflᶠ

  -- The coercion of a value of a substituted type to the translated
  -- substitution's point (the translation's N₀ σ).
  subE : {Δ Γ : Con} (σ : Sub Δ Γ) (A : Ty Γ) (δ : I₁.⟦ 𝒞C Δ ⟧C) (a₁ : I₁.⟦ A [ σ ]T ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ))
       → I₁.⟦ A [ σ ]T ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))
  subE {Δ} σ A δ a₁ = hap I₁.⟦ []≈ {σ = wk {A = A [ σ ]T [ 𝒞p Δ ]T}} (N₀ σ {A = A}) ⟧≈ (δ , a₁)

  -- The relational point of a substitution's evidence, along a conversion.
  ptR : {Δ Γ : Con} {σ τ : Sub Δ Γ} (eq : σ ≈s τ) {δ : I₁.⟦ 𝒞C Δ ⟧C} {γ₂ : I₂.⟦ Δ ⟧C} (γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂)
      → coeCᴿ {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ) ≅ᶠ coeCᴿ {Γ} (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ)
  ptR {Δ} {Γ} {σ} {τ} eq {δ} {γ₂} γᵣ =
    ≅ᶠ-tr (coeCᴿ≅ {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))
          (≅ᶠ-tr (sR≅ {Xᵣ = ⟦ Δ ⟧Cᴿ} {Yᵣ = ⟦ Γ ⟧Cᴿ} I₁.⟦ eq ⟧≈s I₂.⟦ eq ⟧≈s ⟦ eq ⟧≈sᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) γ₂ γᵣ)
                 (≅ᶠ-sym (coeCᴿ≅ {Γ} (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ))))

  -- The relational point of a composite's evidence (EvS's clause at σ ∘ τ).
  ptS : {Γ Δ Θ : Con} (σ : Sub Δ Γ) (τ : Sub Θ Δ) (δ : I₁.⟦ 𝒞C Θ ⟧C) {γ₂ : I₂.⟦ Θ ⟧C} (γᵣ : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S δ) γ₂)
      → coeCᴿ {Γ} (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (I₁.⟦ 𝒞S τ ⟧S δ))) (⟦ σ ⟧Sᴿ (coeCᴿ {Δ} (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ)))
        ≡ᶠ coeCᴿ {Γ} (symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)) (⟦ σ ⟧Sᴿ (⟦ τ ⟧Sᴿ γᵣ))
  ptS {Γ} {Δ} σ τ δ γᵣ = ptEq {Δ} {Γ} I₁.⟦ σ ⟧S (⟦ σ ⟧Sᴿ) (symᶠ (hapS I₁.⟦ nat τ ⟧≈s δ))
                               (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (I₁.⟦ 𝒞S τ ⟧S δ))) (symᶠ (hapS I₁.⟦ nat (σ ∘ τ) ⟧≈s δ)) (⟦ τ ⟧Sᴿ γᵣ)

  -- J: the coercion of the translated identity type at the refl point,
  -- the refl point of the translated based path space, the translated
  -- reflV as that point, and the translated J there (Evaluation.Chaining.JGᵏ,
  -- crossed into I₁'s spelling at a variable point(b)).
  PV : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ₀ : I₁.⟦ 𝒞C Γ ⟧C)
     → I₁.⟦ 𝒞T (IdV A a) ⟧T (((δ₀ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)) , I₁.⟦ 𝒞t a ⟧t δ₀) , refl)
       ≡ᶠ (I₁.⟦ 𝒞t a ⟧t δ₀ ≡ I₁.⟦ 𝒞t a ⟧t δ₀)
  PV {Γ} {A} a δ₀ = EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ₀ (I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)) (I₁.⟦ 𝒞t a ⟧t δ₀) refl

  ptJ : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ₀ : I₁.⟦ 𝒞C Γ ⟧C) → I₁.⟦ 𝒞C (Γ ▷ A ▷ IdV A a) ⟧C
  ptJ {Γ} a δ₀ = (((δ₀ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)) , I₁.⟦ 𝒞t a ⟧t δ₀) , refl) , coeᶠ (symᶠ (PV a δ₀)) refl

  PTsnd : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ₀ : I₁.⟦ 𝒞C Γ ⟧C)
        → snd (I₁.⟦ 𝒞S (reflV a) ⟧S δ₀) ≅ᶠ coeᶠ (symᶠ (PV a δ₀)) refl
  PTsnd a δ₀ = ≅ᶠ-tr (coe≅ᶠ _ refl) (≅ᶠ-sym (coe≅ᶠ (symᶠ (PV a δ₀)) refl))

  PTrefl : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ₀ : I₁.⟦ 𝒞C Γ ⟧C) → I₁.⟦ 𝒞S (reflV a) ⟧S δ₀ ≡ᶠ ptJ a δ₀
  PTrefl {Γ} {A} a δ₀ = pair2≡ ((δ₀ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ₀)) , I₁.⟦ 𝒞t a ⟧t δ₀) (coeIrr _ reflᶠ refl) (PTsnd a δ₀)

  -- Evaluation.Chaining's translated J at a point, over variables and in I₁'s
  -- spelling: applied to the translation of J, it is then compared by its
  -- arguments (crossed at the application, both sides are unfolded).
  JGv : {Γ X : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {D : Ty Γ} {eD : D ≈ C [ reflV a ]T} {d : Tm Γ D}
        {p : Sub X Γ} {T : Ty (X ▷ A [ p ]T)} {â : Tm X (T [ ⟨ a [ p ]t ⟩ ]T)}
        {C' : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T
                  ▷ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T)}
        {natR : (_↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk) ∘ SReflG a p T â ≈s reflV a ∘ p}
        {eN : C [ reflV a ]T [ p ]T ≈ C [ _↑ {A = IdV A a} (p ↑ ∘ wk) ∘ wk ]T [ SReflG a p T â ]T}
        {TD : Ty (X ▷ D [ p ]T)} {ÊD : TD ≈ C' [ SReflG a p T â ↑ ∘ (wk , coe ([]≈ eN) vz) ]T [ cc ([]≈ eD) ]T}
        {d̂ : Tm X (TD [ ⟨ d [ p ]t ⟩ ]T)}
        {U : Ty (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T)}
        (u : Tm (X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T) U)
      → u ≅ᵗ JG C eD d p T â C' natR eN TD ÊD d̂
      → (P : I₁.⟦ X ▷ A [ p ]T ▷ T ▷ IdV A a [ p ↑ ∘ wk ]T ▷ IdVTr.IdVT T (a [ p ]t) â [ cc (EV a p T) ]T ⟧C)
      → I₁.⟦ u ⟧t P
        ≅ᶠ DJ (λ z' → I₁.⟦ T ⟧T (fst (fst (fst (fst P))) , z')) (I₁.⟦ â ⟧t (fst (fst (fst (fst P)))))
              (JGB.Mot H m C eD d p T â C' natR eN TD ÊD d̂ (fst (fst (fst (fst P)))))
              (Chain.JGK.base₀ H m C eD d p T â C' natR eN TD ÊD d̂ (fst (fst (fst (fst P)))))
              (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P)))
              (coeᶠ (EvG.IdVT-β H m T (a [ p ]t) â (fst (fst (fst (fst P)))) (snd (fst (fst (fst P)))) (snd (fst (fst P))) (snd (fst P)))
                    (snd P))
  JGv {C = C} {D} {eD} {d} {p} {T} {â} {C'} {natR} {eN} {TD} {ÊD} {d̂} u e P =
    Chain.JGᵏ H m {C = C} {eD = eD} {d = d} {p = p} {T = T} {â = â} {C' = C'} {natR = natR} {eN = eN} {TD = TD} {ÊD = ÊD} {d̂ = d̂} u e P

  JGat : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
         (P : I₁.⟦ 𝒞C (Γ ▷ A ▷ IdV A a) ⟧C)
       → I₁.⟦ 𝒞t (Jc C eD d) ⟧t P
         ≅ᶠ DJ (λ z' → I₁.⟦ 𝒞T A ⟧T (fst (fst (fst (fst P))) , z')) (I₁.⟦ 𝒞t a ⟧t (fst (fst (fst (fst P)))))
               (JGB.Mot H m C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) (nat (reflV a)) (N₀ (reflV a)) (𝒞T D) (𝒞≈ eD) (𝒞t d) (fst (fst (fst (fst P)))))
               (Chain.JGK.base₀ H m C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) (nat (reflV a)) (N₀ (reflV a)) (𝒞T D) (𝒞≈ eD) (𝒞t d) (fst (fst (fst (fst P)))))
               (snd (fst (fst (fst P)))) (snd (fst P)) (snd (fst (fst P)))
               (coeᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) (fst (fst (fst (fst P)))) (snd (fst (fst (fst P))))
                                 (snd (fst (fst P))) (snd (fst P)))
                     (snd P))
  JGat {Γ} {A} {a} C {D} eD d P =
    JGv {C = C} {eD = eD} {d = d} {p = 𝒞p Γ} {T = 𝒞T A} {â = 𝒞t a} {C' = 𝒞T C} {natR = nat (reflV a)}
        {eN = N₀ (reflV a)} {TD = 𝒞T D} {ÊD = 𝒞≈ eD} {d̂ = 𝒞t d} (𝒞t (Jc C eD d)) reflᵗ P

  JGrefl : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) {D : Ty Γ} (eD : D ≈ C [ reflV a ]T) (d : Tm Γ D)
           (δ₀ : I₁.⟦ 𝒞C Γ ⟧C) → I₁.⟦ 𝒞t (Jc C eD d) ⟧t (ptJ a δ₀) ≅ᶠ I₁.⟦ 𝒞t d ⟧t δ₀
  JGrefl {Γ} {A} {a} C {D} eD d δ₀ =
    ≅ᶠ-tr (JGat C eD d (ptJ a δ₀))
          (≅ᶠ-tr (DJrefl≅ (λ z' → I₁.⟦ 𝒞T A ⟧T (δ₀ , z')) (I₁.⟦ 𝒞t a ⟧t δ₀)
                          (JGB.Mot H m C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) (nat (reflV a)) (N₀ (reflV a)) (𝒞T D) (𝒞≈ eD) (𝒞t d) δ₀) (Chain.JGK.base₀ H m C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) (nat (reflV a)) (N₀ (reflV a)) (𝒞T D) (𝒞≈ eD) (𝒞t d) δ₀) (coeSymK (PV a δ₀) refl))
                 (Chain.JGK.base₀≅ H m C eD d (𝒞p Γ) (𝒞T A) (𝒞t a) (𝒞T C) (nat (reflV a)) (N₀ (reflV a)) (𝒞T D) (𝒞≈ eD) (𝒞t d) δ₀))

  -- The four values of convertible terms agree.
  tv₁ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (p : s ≈t t) (x : I₁.⟦ Γ ⟧C) → I₁.⟦ s ⟧t x ≅ᶠ I₁.⟦ t ⟧t x
  tv₁ p x = ≡→≅ᶠ (hapD I₁.⟦ p ⟧≈t x)
  tv₂ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (p : s ≈t t) (y : I₂.⟦ Γ ⟧C) → I₂.⟦ s ⟧t y ≅ᶠ I₂.⟦ t ⟧t y
  tv₂ p y = ≡→≅ᶠ (hapD I₂.⟦ p ⟧≈t y)
  tvᴿ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (p : s ≈t t) {x : I₁.⟦ Γ ⟧C} {y : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ x y)
      → ⟦ s ⟧tᴿ γᵣ ≅ᶠ ⟦ t ⟧tᴿ γᵣ
  tvᴿ {Γ} {A} p {x} {y} γᵣ = tR≅ {Xᵣ = ⟦ Γ ⟧Cᴿ} {R = λ γ₁ γ₂ γᵣ → ⟦ A ⟧Tᴿ γᵣ} I₁.⟦ p ⟧≈t I₂.⟦ p ⟧≈t ⟦ p ⟧≈tᴿ x y γᵣ
  tv̂ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (p : s ≈t t) (δ : I₁.⟦ 𝒞C Γ ⟧C) → I₁.⟦ 𝒞t s ⟧t δ ≅ᶠ I₁.⟦ 𝒞t t ⟧t δ
  tv̂ {s = s} p δ = ≅ᶠ-tr (≅ᶠ-sym (coe≅ᶠ (hap I₁.⟦ tyeq (𝒞≈t p) ⟧≈ δ) (I₁.⟦ 𝒞t s ⟧t δ))) (≡→≅ᶠ (hapD I₁.⟦ tmeq (𝒞≈t p) ⟧≈t δ))

  -- A translated value along the translation of a type conversion, at the
  -- coordinate the source interpretation of the conversion gives.
  cT : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (δ : I₁.⟦ 𝒞C Γ ⟧C) (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ))
     → I₁.⟦ 𝒞T A ⟧T (δ , a₁) → I₁.⟦ 𝒞T B ⟧T (δ , coeᶠ (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁)
  cT {Γ} {A} {B} eq δ a₁ â =
    coeᶠ (apᶠ (λ z → I₁.⟦ 𝒞T B ⟧T (δ , z))
              (coeIrr (hap I₁.⟦ []≈ {σ = wk {A = A [ 𝒞p Γ ]T}} ([]≈ {σ = 𝒞p Γ} eq) ⟧≈ (δ , a₁))
                      (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁))
         (coeᶠ (hap I₁.⟦ 𝒞≈ eq ⟧≈ (δ , a₁)) â)

  cT≅ : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (δ : I₁.⟦ 𝒞C Γ ⟧C) (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ))
        (â : I₁.⟦ 𝒞T A ⟧T (δ , a₁)) → cT eq δ a₁ â ≅ᶠ â
  cT≅ {Γ} {A} {B} eq δ a₁ â =
    ≅ᶠ-tr (coe≅ᶠ (apᶠ (λ z → I₁.⟦ 𝒞T B ⟧T (δ , z))
                      (coeIrr (hap I₁.⟦ []≈ {σ = wk {A = A [ 𝒞p Γ ]T}} ([]≈ {σ = 𝒞p Γ} eq) ⟧≈ (δ , a₁))
                              (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁))
                 (coeᶠ (hap I₁.⟦ 𝒞≈ eq ⟧≈ (δ , a₁)) â))
          (coe≅ᶠ (hap I₁.⟦ 𝒞≈ eq ⟧≈ (δ , a₁)) â)

  -- The translated type along a type conversion, at the coordinate the
  -- source interpretation of the conversion gives (cT's coercion).
  cTy : {Γ : Con} {A B : Ty Γ} (eq : A ≈ B) (δ : I₁.⟦ 𝒞C Γ ⟧C) (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ))
      → I₁.⟦ 𝒞T A ⟧T (δ , a₁) ≡ᶠ I₁.⟦ 𝒞T B ⟧T (δ , coeᶠ (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁)
  cTy {Γ} {A} {B} eq δ a₁ =
    trᶠ (hap I₁.⟦ 𝒞≈ eq ⟧≈ (δ , a₁))
        (apᶠ (λ z → I₁.⟦ 𝒞T B ⟧T (δ , z))
             (coeIrr (hap I₁.⟦ []≈ {σ = wk {A = A [ 𝒞p Γ ]T}} ([]≈ {σ = 𝒞p Γ} eq) ⟧≈ (δ , a₁))
                     (hap I₁.⟦ eq ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ)) a₁))

  -- The translated image of a point under (wk , coe ([]≈ d) vz), the
  -- substitution of ΠC's codomain (for unlam-ΠC; as ΠCpt's c₁≅ and ĉ≅).
  ρc₁≅ : {Γ : Con} {A A' : Ty Γ} (d : A ≈ A') (δ : I₁.⟦ 𝒞C Γ ⟧C) (y : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)) (z : I₁.⟦ 𝒞T A ⟧T (δ , y))
       → snd (fst (I₁.⟦ 𝒞S (_,_ {A = A'} (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))) ⟧S ((δ , y) , z))) ≅ᶠ y
  ρc₁≅ {Γ} {A} {A'} d δ y z =
    ≅ᶠ-tr (sndEq (hapS I₁.⟦ nat (_,_ {A = A'} (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))) ⟧≈s ((δ , y) , z)))
          (coe≅ᶠ (hap I₁.⟦ []≈ {σ = wk {A = A}} d ⟧≈ (I₁.⟦ 𝒞p Γ ⟧S δ , y)) y)

  ρĉ≅ : {Γ : Con} {A A' : Ty Γ} (d : A ≈ A') (δ : I₁.⟦ 𝒞C Γ ⟧C) (y : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)) (z : I₁.⟦ 𝒞T A ⟧T (δ , y))
      → snd (I₁.⟦ 𝒞S (_,_ {A = A'} (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))) ⟧S ((δ , y) , z)) ≅ᶠ z
  ρĉ≅ {Γ} {A} {A'} d δ y z =
    ≅ᶠ-tr (≅ᶠ-sym (≅ᶠ-tr (EvG.subG-β H m (vz {Γ} {A'}) ρ (𝒞p (Γ ▷ A')) (𝒞p (Γ ▷ A)) (𝒞T (A' [ wk {A = A'} ]T))
                                     (𝒞S ρ) (N₀ ρ {A = A' [ wk {A = A'} ]T}) (nat ρ) (𝒞t (vz {Γ} {A'})) ((δ , y) , z))
                         (EvG.vzG-β H m A' (𝒞p Γ) (𝒞T A') (N₀ (wk {A = A'})) δ
                                    (snd (fst (I₁.⟦ 𝒞S ρ ⟧S ((δ , y) , z)))) (snd (I₁.⟦ 𝒞S ρ ⟧S ((δ , y) , z))))))
    (≅ᶠ-tr (≅I (𝒞≈t (vz[,] {Γ} {Γ ▷ A} {A'} {wk {A = A}} {coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A})})) ((δ , y) , z))
    (≅ᶠ-tr (EvG.coeG-β H m (sym≈ (tr≈ ([∘] {A = A'} {σ = wk {A = A'}} {τ = ρ})
                                          ([≈s] {A = A'} (wk∘, {A = A'} {σ = wk {A = A}} {t = coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A})}))))
                           (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A})) (𝒞p (Γ ▷ A)) (𝒞T (A' [ wk {A = A} ]T))
                           (𝒞T (A' [ wk {A = A'} ]T [ ρ ]T))
                           (𝒞≈ (sym≈ (tr≈ ([∘] {A = A'} {σ = wk {A = A'}} {τ = ρ})
                                           ([≈s] {A = A'} (wk∘, {A = A'} {σ = wk {A = A}} {t = coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A})})))))
                           (𝒞t (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))) ((δ , y) , z))
    (≅ᶠ-tr (EvG.coeG-β H m ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}) (𝒞p (Γ ▷ A)) (𝒞T (A [ wk {A = A} ]T))
                           (𝒞T (A' [ wk {A = A} ]T)) (𝒞≈ ([]≈ {σ = wk {A = A}} d)) (𝒞t (vz {Γ} {A})) ((δ , y) , z))
           (EvG.vzG-β H m A (𝒞p Γ) (𝒞T A) (N₀ (wk {A = A})) δ y z))))
    where
      ρ : Sub (Γ ▷ A) (Γ ▷ A')
      ρ = _,_ {A = A'} (wk {A = A}) (coe ([]≈ {σ = wk {A = A}} d) (vz {Γ} {A}))

  -- The four facts that a coercion's value is its argument (K), named so
  -- that the coercion clause of the fundamental lemma has a spelled reduct.
  -- The components of a relational point over a twice-extended context,
  -- along an outer equality of its source (K).
  fstfstᴿ≡ : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {x x' : I₁.⟦ Γ ▷ A ▷ B ⟧C} {γ₂ : I₂.⟦ Γ ▷ A ▷ B ⟧C} (W : x ≡ᶠ x')
             (W₀ : fst (fst x) ≡ᶠ fst (fst x')) (r : ⟦ Γ ▷ A ▷ B ⟧Cᴿ x γ₂)
           → fst (fst (coeCᴿ {Γ ▷ A ▷ B} W r)) ≡ᶠ coeCᴿ {Γ} W₀ (fst (fst r))
  fstfstᴿ≡ reflᶠ reflᶠ r = reflᶠ

  sndfstᴿ≅ : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {x x' : I₁.⟦ Γ ▷ A ▷ B ⟧C} {γ₂ : I₂.⟦ Γ ▷ A ▷ B ⟧C} (W : x ≡ᶠ x')
             (r : ⟦ Γ ▷ A ▷ B ⟧Cᴿ x γ₂) → snd (fst (coeCᴿ {Γ ▷ A ▷ B} W r)) ≅ᶠ snd (fst r)
  sndfstᴿ≅ reflᶠ r = hᶠ reflᶠ reflᶠ

  -- The image of a point of Δ ▷ A' ▷ IdV A' a' under JN's substitution
  -- ((σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz), componentwise, over
  -- a variable point (JN).
  τz₁ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) (ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C)
      → snd (fst (fst (fst (I₁.⟦ 𝒞S ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ρ₁)))) ≅ᶠ snd (fst (fst (fst ρ₁)))
  τz₁ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρ₁ =
    ≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) [ 𝒞p (Δ ▷ A' ▷ IdV A' a') ]t ⟧t ρ₁))
          (coe≅ᶠ _ (I₁.⟦ vz {Δ} {A'} [ wk {A = IdV A' a'} ]t ⟧t (I₁.⟦ 𝒞p (Δ ▷ A' ▷ IdV A' a') ⟧S ρ₁)))

  τẑ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) (ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C)
     → snd (fst (fst (I₁.⟦ 𝒞S ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ρ₁))) ≅ᶠ snd (fst (fst ρ₁))
  τẑ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρ₁ =
    ≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ 𝒞t (coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) ⟧t ρ₁))
    (≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ 𝒞t (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ⟧t ρ₁))
    (≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ 𝒞t (vz {Δ} {A'}) ⟧t (I₁.⟦ 𝒞S (wk {A = IdV A' a'}) ⟧S ρ₁)))
           (coe≅ᶠ _ (snd (fst (fst ρ₁))))))

  τq₁ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) (ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C)
      → snd (fst (I₁.⟦ 𝒞S ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ρ₁)) ≅ᶠ snd (fst ρ₁)
  τq₁ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρ₁ =
    ≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ coe Y (vz {Δ ▷ A'} {IdV A' a'}) [ 𝒞p (Δ ▷ A' ▷ IdV A' a') ]t ⟧t ρ₁))
          (coe≅ᶠ _ (I₁.⟦ vz {Δ ▷ A'} {IdV A' a'} ⟧t (I₁.⟦ 𝒞p (Δ ▷ A' ▷ IdV A' a') ⟧S ρ₁)))

  τq̂ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) (ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C)
     → snd (I₁.⟦ 𝒞S ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ρ₁) ≅ᶠ snd ρ₁
  τq̂ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρ₁ =
    ≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ 𝒞t (coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧t ρ₁))
    (≅ᶠ-tr (coe≅ᶠ _ (I₁.⟦ 𝒞t (vz {Δ ▷ A'} {IdV A' a'}) ⟧t ρ₁))
           (coe≅ᶠ _ (snd ρ₁)))

  τz₂ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) (ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C)
      → snd (fst (I₂.⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ρ₂)) ≅ᶠ snd (fst ρ₂)
  τz₂ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρ₂ = coe≅ᶠ _ (I₂.⟦ vz {Δ} {A'} [ wk {A = IdV A' a'} ]t ⟧t ρ₂)

  τq₂ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) (ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C)
      → snd (I₂.⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ρ₂) ≅ᶠ snd ρ₂
  τq₂ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρ₂ = coe≅ᶠ _ (I₂.⟦ vz {Δ ▷ A'} {IdV A' a'} ⟧t ρ₂)

  τzᵣ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) {ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C} {ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C} (ρᵣ : ⟦ (Δ ▷ A' ▷ IdV A' a') ⟧Cᴿ (I₁.⟦ 𝒞p (Δ ▷ A' ▷ IdV A' a') ⟧S ρ₁) ρ₂)
      → snd (fst (coeCᴿ (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ρ₁)) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ρᵣ))) ≅ᶠ snd (fst ρᵣ)
  τzᵣ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {ρ₁} ρᵣ =
    ≅ᶠ-tr (sndfstᴿ≅ {Γ} {A} {IdV A a} (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ρ₁)) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ρᵣ))
          (coe≅ᶠ _ (⟦ vz {Δ} {A'} [ wk {A = IdV A' a'} ]t ⟧tᴿ ρᵣ))

  τqᵣ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) {ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C} {ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C} (ρᵣ : ⟦ (Δ ▷ A' ▷ IdV A' a') ⟧Cᴿ (I₁.⟦ 𝒞p (Δ ▷ A' ▷ IdV A' a') ⟧S ρ₁) ρ₂)
      → snd (coeCᴿ (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ρ₁)) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ρᵣ)) ≅ᶠ snd ρᵣ
  τqᵣ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {ρ₁} ρᵣ =
    ≅ᶠ-tr (sndᴿ≅ (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ρ₁)) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ρᵣ)) (coe≅ᶠ _ (⟦ vz {Δ ▷ A'} {IdV A' a'} ⟧tᴿ ρᵣ))

  τγ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T) {ρ₁ : I₁.⟦ 𝒞C (Δ ▷ A' ▷ IdV A' a') ⟧C} {ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C} (ρᵣ : ⟦ (Δ ▷ A' ▷ IdV A' a') ⟧Cᴿ (I₁.⟦ 𝒞p (Δ ▷ A' ▷ IdV A' a') ⟧S ρ₁) ρ₂)
     → fst (fst (coeCᴿ (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ρ₁)) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ρᵣ)))
       ≡ᶠ coeCᴿ (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (fst (fst (fst (fst ρ₁)))))) (⟦ σ ⟧Sᴿ (fst (fst ρᵣ)))
  τγ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {ρ₁} ρᵣ =
    fstfstᴿ≡ {Γ} {A} {IdV A a} (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ρ₁)) (symᶠ (hapS I₁.⟦ nat σ ⟧≈s (fst (fst (fst (fst ρ₁)))))) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ρᵣ)
  -- Relational points of extended contexts from their components (K).
  relTup3≅ : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {X X' : I₁.⟦ Γ ▷ A ▷ B ⟧C} {Y Y' : I₂.⟦ Γ ▷ A ▷ B ⟧C} → X ≡ᶠ X' → Y ≡ᶠ Y'
           → {r : ⟦ Γ ▷ A ▷ B ⟧Cᴿ X Y} {r' : ⟦ Γ ▷ A ▷ B ⟧Cᴿ X' Y'}
           → fst (fst r) ≅ᶠ fst (fst r') → snd (fst r) ≅ᶠ snd (fst r') → snd r ≅ᶠ snd r' → r ≅ᶠ r'
  relTup3≅ reflᶠ reflᶠ {(γ , z) , q} {(.γ , .z) , .q} (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- JN's motive hypothesis, the parts about points: the base points, the
  -- relational point, and the four values, over variables (JN).
  JNEMδ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
          (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
          (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T)
          {δ : I₁.⟦ 𝒞C Δ ⟧C} {y : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y}
          {u₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)} {u₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))} {û : I₁.⟦ 𝒞T A' ⟧T (δ , u₁)} {û' : I₁.⟦ 𝒞T A ⟧T ((I₁.⟦ 𝒞S σ ⟧S δ) , u₁')} {p₁ : I₁.⟦ a' ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ u₁} {p₁' : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)) ≡ u₁'} {p̂ : I₁.⟦ 𝒞t a' ⟧t δ ≡ trJ (λ z → I₁.⟦ 𝒞T A' ⟧T (δ , z)) (symJ p₁) û} {p̂' : I₁.⟦ 𝒞t a ⟧t (I₁.⟦ 𝒞S σ ⟧S δ) ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T ((I₁.⟦ 𝒞S σ ⟧S δ) , z)) (symJ p₁') û'}
        → u₁ ≅ᶠ u₁' → û ≅ᶠ û' → p₁ ≅ᶠ p₁' → p̂ ≅ᶠ p̂'
        → I₁.⟦ 𝒞S ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂) ≡ᶠ ((((I₁.⟦ 𝒞S σ ⟧S δ , u₁') , û') , p₁') , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) (I₁.⟦ 𝒞S σ ⟧S δ) u₁' û' p₁')) p̂')
  JNEMδ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {δ} {y} {γᵣ} {u₁} {u₁'} {û} {û'} {p₁} {p₁'} {p̂} {p̂'} U₁ Û P₁ P̂ =
    pair4≡ (I₁.⟦ 𝒞S σ ⟧S δ) (≅→≡ᶠ (≅ᶠ-tr (τz₁ σ X Y ((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)) U₁)) (≅ᶠ-tr (τẑ σ X Y ((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)) Û) (≅ᶠ-tr (τq₁ σ X Y ((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)) P₁)
           (≅ᶠ-tr (τq̂ σ X Y ((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)) (≅ᶠ-tr (coe≅ᶠ _ p̂) (≅ᶠ-tr P̂ (≅ᶠ-sym (coe≅ᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) (I₁.⟦ 𝒞S σ ⟧S δ) u₁' û' p₁')) p̂')))))

  JNEMy : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
          (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
          (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T)
          {δ : I₁.⟦ 𝒞C Δ ⟧C} {y : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y}
          {u₂ : I₂.⟦ A' ⟧T y} {u₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y)} {p₂ : I₂.⟦ a' ⟧t y ≡ u₂} {p₂' : I₂.⟦ a ⟧t (I₂.⟦ σ ⟧S y) ≡ u₂'}
        → u₂ ≅ᶠ u₂' → p₂ ≅ᶠ p₂'
        → I₂.⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧S ((y , u₂) , p₂) ≡ᶠ ((I₂.⟦ σ ⟧S y , u₂') , p₂')
  JNEMy {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {δ} {y} {γᵣ} {u₂} {u₂'} {p₂} {p₂'} U₂ P₂ =
    pair2≡ (I₂.⟦ σ ⟧S y) (≅→≡ᶠ (≅ᶠ-tr (τz₂ σ X Y ((y , u₂) , p₂)) U₂)) (≅ᶠ-tr (τq₂ σ X Y ((y , u₂) , p₂)) P₂)

  JNEMr : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
          (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
          (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T)
          {δ : I₁.⟦ 𝒞C Δ ⟧C} {y : I₂.⟦ Δ ⟧C} {γᵣ : ⟦ Δ ⟧Cᴿ (I₁.⟦ 𝒞p Δ ⟧S δ) y}
          {u₁ : I₁.⟦ A' ⟧T (I₁.⟦ 𝒞p Δ ⟧S δ)} {u₁' : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ))} {u₂ : I₂.⟦ A' ⟧T y} {u₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y)} {uᵣ : ⟦ A' ⟧Tᴿ γᵣ u₁ u₂} {uᵣ' : ⟦ A ⟧Tᴿ (coeCᴿ (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ)) u₁' u₂'} {û : I₁.⟦ 𝒞T A' ⟧T (δ , u₁)} {û' : I₁.⟦ 𝒞T A ⟧T ((I₁.⟦ 𝒞S σ ⟧S δ) , u₁')} {p₁ : I₁.⟦ a' ⟧t (I₁.⟦ 𝒞p Δ ⟧S δ) ≡ u₁} {p₁' : I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ 𝒞S σ ⟧S δ)) ≡ u₁'} {p₂ : I₂.⟦ a' ⟧t y ≡ u₂} {p₂' : I₂.⟦ a ⟧t (I₂.⟦ σ ⟧S y) ≡ u₂'} {pᵣ : PathOver2 (⟦ A' ⟧Tᴿ γᵣ) p₁ p₂ (⟦ a' ⟧tᴿ γᵣ) uᵣ} {pᵣ' : PathOver2 (⟦ A ⟧Tᴿ (coeCᴿ (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))) p₁' p₂' (⟦ a ⟧tᴿ (coeCᴿ (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ))) uᵣ'} {p̂ : I₁.⟦ 𝒞t a' ⟧t δ ≡ trJ (λ z → I₁.⟦ 𝒞T A' ⟧T (δ , z)) (symJ p₁) û} {p̂' : I₁.⟦ 𝒞t a ⟧t (I₁.⟦ 𝒞S σ ⟧S δ) ≡ trJ (λ z → I₁.⟦ 𝒞T A ⟧T ((I₁.⟦ 𝒞S σ ⟧S δ) , z)) (symJ p₁') û'}
        → u₁ ≅ᶠ u₁' → u₂ ≅ᶠ u₂' → uᵣ ≅ᶠ uᵣ' → û ≅ᶠ û' → p₁ ≅ᶠ p₁' → p₂ ≅ᶠ p₂' → pᵣ ≅ᶠ pᵣ' → p̂ ≅ᶠ p̂'
        → coeCᴿ (symᶠ (hapS I₁.⟦ nat ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧≈s ((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂))) (⟦ ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ⟧Sᴿ ((γᵣ , uᵣ) , pᵣ))
          ≅ᶠ ((coeCᴿ (symᶠ (hapS I₁.⟦ nat σ ⟧≈s δ)) (⟦ σ ⟧Sᴿ γᵣ) , uᵣ') , pᵣ')
  JNEMr {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {δ} {y} {γᵣ} {u₁} {u₁'} {u₂} {u₂'} {uᵣ} {uᵣ'} {û} {û'} {p₁} {p₁'} {p₂} {p₂'} {pᵣ} {pᵣ'} {p̂} {p̂'} U₁ U₂ Uᵣ Û P₁ P₂ Pᵣ P̂ =
    relTup3≅ {Γ} {A} {IdV A a} (apᶠ I₁.⟦ 𝒞p (Γ ▷ A ▷ IdV A a) ⟧S (JNEMδ σ X Y {δ = δ} {y = y} {γᵣ = γᵣ} U₁ Û P₁ P̂)) (JNEMy σ X Y {δ = δ} {y = y} {γᵣ = γᵣ} U₂ P₂)
             (≡→≅ᶠ (τγ σ X Y {((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)} {((y , u₂) , p₂)} ((γᵣ , uᵣ) , pᵣ)))
             (≅ᶠ-tr (τzᵣ σ X Y {((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)} {((y , u₂) , p₂)} ((γᵣ , uᵣ) , pᵣ)) Uᵣ)
             (≅ᶠ-tr (τqᵣ σ X Y {((((δ , u₁) , û) , p₁) , coeᶠ (symᶠ (EvG.IdVT-β H m (𝒞T A') (a' [ 𝒞p Δ ]t) (𝒞t a') δ u₁ û p₁)) p̂)} {((y , u₂) , p₂)} ((γᵣ , uᵣ) , pᵣ)) Pᵣ)

  -- The Ω side: convertible terms, substitutions and objects have equal
  -- lifts, and a coercion's lift is its argument's (K, from
  -- Evaluation.StrictLifts's conversion clauses).
  tvΩ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} (p : s ≈t t) {γ₂ : I₂.⟦ Γ ⟧C} (ω : ΩC Γ γ₂) → Ωt s ω ≅ᶠ Ωt t ω
  tvΩ {Γ} {A} p {γ₂} ω = tΩ≅ {Xω = ΩC Γ} {P = λ γ ω → ΩT A ω} I₂.⟦ p ⟧≈t (Ω≈t p) γ₂ ω

  ptΩ : {Δ Γ : Con} {σ τ : Sub Δ Γ} (eq : σ ≈s τ) {γ₂ : I₂.⟦ Δ ⟧C} (ω : ΩC Δ γ₂) → ΩS σ ω ≅ᶠ ΩS τ ω
  ptΩ {Δ} {Γ} eq {γ₂} ω = sΩ≅ {Xω = ΩC Δ} {Yω = ΩC Γ} I₂.⟦ eq ⟧≈s (Ω≈s eq) γ₂ ω

  oΩ≅ : {Γ Δ : Con} (x : Obj Γ) (σ : Sub Δ Γ) {γ₂ : I₂.⟦ Δ ⟧C} (ω : ΩC Δ γ₂) → Ωo x (ΩS σ ω) ≅ᶠ Ωo (x [ σ ]o) ω
  oΩ≅ {Γ} {Δ} x σ {γ₂} ω =
    ≅ᶠ-tr (≅ᶠ-sym (coeOΩ≅ (H y) {Xω = ΩC Δ} (I₂.oL x σ) (λ δ w → Ωo x (ΩS σ w)) γ₂ ω))
          (≡→≅ᶠ (hapD (hapD (ΩoL x σ) γ₂) ω))

  -- Ω's predicate at equal points (K).
  ΩTEq : {Γ : Con} (B : Ty Γ) {γ γ' : I₂.⟦ Γ ⟧C} {ω : ΩC Γ γ} {ω' : ΩC Γ γ'} {b : I₂.⟦ B ⟧T γ} {b' : I₂.⟦ B ⟧T γ'}
       → γ ≡ᶠ γ' → ω ≅ᶠ ω' → b ≅ᶠ b' → ΩT B ω b ≡ᶠ ΩT B ω' b'
  ΩTEq B reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  -- Lifts of points of twice-extended contexts from their components (K).
  ωTup3≅ : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {X X' : I₂.⟦ Γ ▷ A ▷ B ⟧C} → X ≡ᶠ X'
         → {r : ΩC (Γ ▷ A ▷ B) X} {r' : ΩC (Γ ▷ A ▷ B) X'}
         → fst (fst r) ≅ᶠ fst (fst r') → snd (fst r) ≅ᶠ snd (fst r') → snd r ≅ᶠ snd r' → r ≅ᶠ r'
  ωTup3≅ reflᶠ {(w , a) , q} {(.w , .a) , .q} (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  -- JN's substitution at Ω, componentwise (the Ω analogues of τz₂, τq₂).
  τž : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T)
       {ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C} (ρω : ΩC (Δ ▷ A' ▷ IdV A' a') ρ₂)
     → snd (fst (ΩS ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ρω)) ≅ᶠ snd (fst ρω)
  τž {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρω = coe≅ᶠ _ (Ωt (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ρω)

  τq̌ : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
       (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
       (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T)
       {ρ₂ : I₂.⟦ (Δ ▷ A' ▷ IdV A' a') ⟧C} (ρω : ΩC (Δ ▷ A' ▷ IdV A' a') ρ₂)
     → snd (ΩS ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) ρω) ≅ᶠ snd ρω
  τq̌ {Γ} {Δ} {A} {a} {A'} {a'} σ X Y ρω = coe≅ᶠ _ (Ωt (vz {Δ ▷ A'} {IdV A' a'}) ρω)

  -- JN's motive hypothesis, the Ω parts: the lift of the image point, and
  -- the lift of the J-term there (JN).
  JNEMω : {Γ Δ : Con} {A : Ty Γ} {a : Tm Γ A} {A' : Ty Δ} {a' : Tm Δ A'} (σ : Sub Δ Γ)
          (X : A' [ wk {A = A'} ]T [ wk {A = IdV A' a'} ]T ≈ A [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) ]T)
          (Y : IdV A' a' [ wk {A = IdV A' a'} ]T ≈ IdV A a [ σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t) ]T)
          {y₀ : I₂.⟦ Δ ⟧C} {ω : ΩC Δ y₀}
          {u₂ : I₂.⟦ A' ⟧T y₀} {u₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y₀)} {p₂ : I₂.⟦ a' ⟧t y₀ ≡ u₂} {p₂' : I₂.⟦ a ⟧t (I₂.⟦ σ ⟧S y₀) ≡ u₂'}
          {ǔ : ΩT A' ω u₂} {ǔ' : ΩT A (ΩS σ ω) u₂'}
          {p̌ : ΩT (IdV A' a') {y₀ , u₂} (ω , ǔ) p₂} {p̌' : ΩT (IdV A a) {I₂.⟦ σ ⟧S y₀ , u₂'} (ΩS σ ω , ǔ') p₂'}
        → u₂ ≅ᶠ u₂' → p₂ ≅ᶠ p₂' → ǔ ≅ᶠ ǔ' → p̌ ≅ᶠ p̌'
        → ΩS ((σ ∘ (wk {A = A'} ∘ wk {A = IdV A' a'}) , coe X (vz {Δ} {A'} [ wk {A = IdV A' a'} ]t)) , coe Y (vz {Δ ▷ A'} {IdV A' a'})) {(y₀ , u₂) , p₂} ((ω , ǔ) , p̌)
          ≅ᶠ _,_ {B = λ w → ΩT (IdV A a) {(I₂.⟦ σ ⟧S y₀ , u₂')} w p₂'} (ΩS σ ω , ǔ') p̌'
  JNEMω {Γ} {Δ} {A} {a} {A'} {a'} σ X Y {y₀} {ω} {u₂} {u₂'} {p₂} {p₂'} {ǔ} {ǔ'} {p̌} {p̌'} U₂ P₂ Ǔ P̌ =
    ωTup3≅ {Γ} {A} {IdV A a}
           (pair2≡ (I₂.⟦ σ ⟧S y₀) (≅→≡ᶠ (≅ᶠ-tr (τz₂ σ X Y ((y₀ , u₂) , p₂)) U₂)) (≅ᶠ-tr (τq₂ σ X Y ((y₀ , u₂) , p₂)) P₂))
           (hᶠ reflᶠ reflᶠ) (≅ᶠ-tr (τž σ X Y {(y₀ , u₂) , p₂} ((ω , ǔ) , p̌)) Ǔ) (≅ᶠ-tr (τq̌ σ X Y {(y₀ , u₂) , p₂} ((ω , ǔ) , p̌)) P̌)

  -- The translated variable, at a point of the extended context (K).
  vẑ≅ : {Γ : Con} (A : Ty Γ) (δ : I₁.⟦ 𝒞C Γ ⟧C) (a₁ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)) (â : I₁.⟦ 𝒞T A ⟧T (δ , a₁))
      → I₁.⟦ 𝒞t (vz {Γ} {A}) ⟧t ((δ , a₁) , â) ≅ᶠ â
  vẑ≅ {Γ} A δ a₁ â = EvG.vzG-β H m A (𝒞p Γ) (𝒞T A) (N₀ (wk {A = A})) δ a₁ â

  -- The translated reflV a at a point: the point, its last component's
  -- reading at refl, and that component as refl (for EvS at reflV a).
  rvPt : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C) → I₁.⟦ 𝒞C (Γ ▷ A ▷ IdV A a) ⟧C
  rvPt {Γ} {A} a δ = I₁.⟦ SReflG a (𝒞p Γ) (𝒞T A) (𝒞t a) ⟧S δ

  rvE : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C) → refl ≡ᶠ I₁.⟦ rVG (𝒞p Γ) a (𝒞t a) ⟧t δ
  rvE a δ = symᶠ (coeIrr _ reflᶠ refl)

  rvC : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C)
      → I₁.⟦ 𝒞T (IdV A a) ⟧T (((δ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) , I₁.⟦ 𝒞t a ⟧t δ) , I₁.⟦ rVG (𝒞p Γ) a (𝒞t a) ⟧t δ)
        ≡ᶠ I₁.⟦ 𝒞T (IdV A a) ⟧T (((δ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) , I₁.⟦ 𝒞t a ⟧t δ) , refl)
  rvC {Γ} {A} a δ = apᶠ (λ q → I₁.⟦ 𝒞T (IdV A a) ⟧T (((δ , I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) , I₁.⟦ 𝒞t a ⟧t δ) , q)) (symᶠ (rvE a δ))

  rvQ : {Γ : Con} {A : Ty Γ} (a : Tm Γ A) (δ : I₁.⟦ 𝒞C Γ ⟧C)
      → coeᶠ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ (I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) (I₁.⟦ 𝒞t a ⟧t δ) refl)
             (coeᶠ (rvC a δ) (snd (rvPt a δ))) ≡ᶠ refl
  rvQ {Γ} {A} a δ = coe≅→≡ (EvG.IdVT-β H m (𝒞T A) (a [ 𝒞p Γ ]t) (𝒞t a) δ (I₁.⟦ a ⟧t (I₁.⟦ 𝒞p Γ ⟧S δ)) (I₁.⟦ 𝒞t a ⟧t δ) refl)
                           (≅ᶠ-tr (coe≅ᶠ (rvC a δ) (snd (rvPt a δ))) (coe≅ᶠ _ _))

  -- A term at a substitution T, read at a point equal to T's image: the
  -- relational, Ω and translated values are the term's at that point (K).
  subT₁ : {Ψ Θ : Con} {C : Ty Θ} (t : Tm Θ C) (T : Sub Ψ Θ) (ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C) {δ' : I₁.⟦ 𝒞C Θ ⟧C}
        → I₁.⟦ 𝒞S T ⟧S ρ₁ ≡ᶠ δ' → I₁.⟦ t [ T ]t ⟧t (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ≅ᶠ I₁.⟦ t ⟧t (I₁.⟦ 𝒞p Θ ⟧S δ')
  subT₁ t T ρ₁ reflᶠ = apd≅ I₁.⟦ t ⟧t (symᶠ (hapS I₁.⟦ nat T ⟧≈s ρ₁))

  subT₂ : {Ψ Θ : Con} {C : Ty Θ} (t : Tm Θ C) (T : Sub Ψ Θ) (ρ₂ : I₂.⟦ Ψ ⟧C) {γ₂' : I₂.⟦ Θ ⟧C}
        → I₂.⟦ T ⟧S ρ₂ ≡ᶠ γ₂' → I₂.⟦ t [ T ]t ⟧t ρ₂ ≅ᶠ I₂.⟦ t ⟧t γ₂'
  subT₂ t T ρ₂ reflᶠ = hᶠ reflᶠ reflᶠ

  subTᴿ : {Ψ Θ : Con} {C : Ty Θ} (t : Tm Θ C) (T : Sub Ψ Θ) (ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C) {ρ₂ : I₂.⟦ Ψ ⟧C} (ρᵣ : ⟦ Ψ ⟧Cᴿ (I₁.⟦ 𝒞p Ψ ⟧S ρ₁) ρ₂)
          {δ' : I₁.⟦ 𝒞C Θ ⟧C} {γ₂' : I₂.⟦ Θ ⟧C} {γᵣ' : ⟦ Θ ⟧Cᴿ (I₁.⟦ 𝒞p Θ ⟧S δ') γ₂'}
        → I₁.⟦ 𝒞S T ⟧S ρ₁ ≡ᶠ δ' → I₂.⟦ T ⟧S ρ₂ ≡ᶠ γ₂' → coeCᴿ (symᶠ (hapS I₁.⟦ nat T ⟧≈s ρ₁)) (⟦ T ⟧Sᴿ ρᵣ) ≅ᶠ γᵣ'
        → ⟦ t [ T ]t ⟧tᴿ ρᵣ ≅ᶠ ⟦ t ⟧tᴿ γᵣ'
  subTᴿ t T ρ₁ ρᵣ reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) = ≅ᶠ-sym (tmᴿCoe t (symᶠ (hapS I₁.⟦ nat T ⟧≈s ρ₁)) (⟦ T ⟧Sᴿ ρᵣ))

  subTω : {Ψ Θ : Con} {C : Ty Θ} (t : Tm Θ C) (T : Sub Ψ Θ) {ρ₂ : I₂.⟦ Ψ ⟧C} (ρω : ΩC Ψ ρ₂) {γ₂' : I₂.⟦ Θ ⟧C} {ω' : ΩC Θ γ₂'}
        → I₂.⟦ T ⟧S ρ₂ ≡ᶠ γ₂' → ΩS T ρω ≅ᶠ ω' → Ωt (t [ T ]t) ρω ≅ᶠ Ωt t ω'
  subTω t T ρω reflᶠ (hᶠ reflᶠ reflᶠ) = hᶠ reflᶠ reflᶠ

  subT̂ : {Ψ Θ : Con} {C : Ty Θ} (t : Tm Θ C) (T : Sub Ψ Θ) (ρ₁ : I₁.⟦ 𝒞C Ψ ⟧C) {δ' : I₁.⟦ 𝒞C Θ ⟧C}
       → I₁.⟦ 𝒞S T ⟧S ρ₁ ≡ᶠ δ' → I₁.⟦ 𝒞t (t [ T ]t) ⟧t ρ₁ ≅ᶠ I₁.⟦ 𝒞t t ⟧t δ'
  subT̂ {Ψ} {Θ} {C} t T ρ₁ reflᶠ = EvG.subG-β H m t T (𝒞p Θ) (𝒞p Ψ) (𝒞T C) (𝒞S T) (N₀ T) (nat T) (𝒞t t) ρ₁

  -- JN's hypothesis about the type, at Ω.
  JNfΩ : {Γ Δ : Con} {A : Ty Γ} {A' : Ty Δ} (σ : Sub Δ Γ) (eA : A' ≈ A [ σ ]T) {y₀ : I₂.⟦ Δ ⟧C} (ω : ΩC Δ y₀)
       → (a₂ : I₂.⟦ A' ⟧T y₀) (a₂' : I₂.⟦ A ⟧T (I₂.⟦ σ ⟧S y₀)) → a₂ ≅ᶠ a₂' → ΩT A' ω a₂ ≡ᶠ ΩT A (ΩS σ ω) a₂'
  JNfΩ {Γ} {Δ} {A} σ eA {y₀} ω a₂ a₂' Z₂ =
    trᶠ (hapΩ (Ω≈ eA) y₀ ω a₂) (apᶠ (ΩT A (ΩS σ ω)) (≅→≡ᶠ (≅ᶠ-tr (coe≅ᶠ (hap I₂.⟦ eA ⟧≈ y₀) a₂) Z₂)))
