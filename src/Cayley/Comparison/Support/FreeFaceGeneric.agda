{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The free-face property on free data: at hom, and at an identity type over
-- a type that has it, the lifts of a value form a contractible type.
--
-- This is the generic part, stated without the syntax and in the models' own
-- spellings.
--
-- The pointwise relational cell of level k + 1 is the Cmp-reading (a
-- relational value with the Ω lift of its target) of the translated type 𝒞T
-- B at a point (δ, z): δ is the reading of the canonical substitution κ, and
-- z the reading of the base point u, which is the cell of the cone of t (the
-- label of a face) at the shorter chain.  It occurs once, as the path of the
-- transport tπ in the top identity type.  The free-face property says that Σ
-- over z of that reading is contractible, for every δ.  It follows, by
-- induction on the head of B (Support.FreeFaceProperty), from three facts:
--
--   * homTot   at hom, the lifts of a value form a contractible total
--              space over the value's Cmp-points: the Ω lift of the value
--              occurs once, as the last factor of Ω's lift of a composite
--              (compΩ), and the relational parts are graphs of F;
--   * idTot    at an identity type, if the lifts at the lower type have
--              contractible totals, so do the lifts at the identity type.
--              The readings of the translated identity type at a path
--              (Evaluation.RelationalIdentityType.IdT-βᴿ, and Ω's,
--              Support.FreeFaceProperty.IdT-βΩ) are paths over, to the
--              transport back along the path; Σ over the path's Cmp-point of
--              these is a path space of a contractible total space (TE, by
--              path induction);
--   * cmpSub,  along a coercion of the base point by a weakened
--     cmpHom   conversion (𝒞T of a substituted type, and vhom in the
--              translated hom) contractibility transfers (outer K: the
--              conversions are matched on reflᶠ).
------------------------------------------------------------------------

module Cayley.Comparison.Support.FreeFaceGeneric where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isContr-path)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; reflᶠ ; coeᶠ ; hap ; apᶠ ; trᶠ)
open import Cayley.Correctness.Evaluation.K4Template using (symJ ; trJ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2 ; RelF ; rx ; hap5 ; ΣR ; subR ; trR ; module RelModel)
open import Cayley.Correctness.Evaluation.RelationalGeneric using (symJR ; trJR)
open import Cayley.Correctness.Evaluation.StrictLifts using (PO ; JΩ ; PredF ; px ; hapΩ ; ΣΩ ; subΩ ; trΩ)
import Cayley.Recursion.Step as RCo

------------------------------------------------------------------------
-- Path spaces and fibres.

-- Σ over a path of paths over it is a path space of the total space.
POΣE : {A : Set} (P : A → Set) {a a' : A} (u : P a) (v : P a')
     → Σ (a ≡ a') (λ q → PO P q u v) ≃ _≡_ {A = Σ A P} (a , u) (a' , v)
POΣE P u v =
    (λ { (refl , refl) → refl })
  , qinv→isEquiv (λ { refl → refl , refl }) (λ { (refl , refl) → refl }) (λ { refl → refl })

poContr : {A : Set} (P : A → Set) → isContr (Σ A P) → {a a' : A} (u : P a) (v : P a')
      → isContr (Σ (a ≡ a') (λ q → PO P q u v))
poContr P c {a} {a'} u v = contr-≃ (POΣE P u v) (isContr-path c (a , u) (a' , v))

-- A path over (refl , q) in a relation is a path over q.
PO2reflE : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ b₂ : A₂} (q : a₂ ≡ b₂) (x : R a₁ a₂) (y : R a₁ b₂)
         → PathOver2 R refl q x y ≃ PO (R a₁) q x y
PO2reflE R refl x y = ≃-refl

-- A path over q, as an equation with the transport.
POtrE : {A : Set} (P : A → Set) {a a' : A} (q : a ≡ a') (u : P a) (v : P a') → PO P q u v ≃ (tr P q u ≡ v)
POtrE P refl u v = ≃-refl

-- Left-based singletons.
contrL : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
contrL a = (a , refl) , (λ { (x , refl) → refl })

-- Precomposition and transport, with transparent forward maps.
preE : {A : Set} {x y z : A} (p : x ≡ y) → (y ≡ z) ≃ (x ≡ z)
preE p = (λ q → p ∙ q) , qinv→isEquiv (λ r → sym p ∙ r) (l p) (r' p)
  where
    l : {A : Set} {x y z : A} (p : x ≡ y) (q : y ≡ z) → sym p ∙ (p ∙ q) ≡ q
    l refl q = refl
    r' : {A : Set} {x y z : A} (p : x ≡ y) (r : x ≡ z) → p ∙ (sym p ∙ r) ≡ r
    r' refl r = refl

trE' : {A : Set} (P : A → Set) {a a' : A} (q : a ≡ a') → P a ≃ P a'
trE' P q = (λ u → tr P q u) , qinv→isEquiv (λ u → tr P (sym q) u) (l q) (r' q)
  where
    l : {a a' : _} (q : a ≡ a') (u : P a) → tr P (sym q) (tr P q u) ≡ u
    l refl u = refl
    r' : {a a' : _} (q : a ≡ a') (u : P a') → tr P q (tr P (sym q) u) ≡ u
    r' refl u = refl

-- The fibres of an equivalence are contractible.
fibContr : {A B : Set} (e : A ≃ B) (b : B) → isContr (Σ A (λ a → fst e a ≡ b))
fibContr e b = contr-≃ (Σ-base e (λ b' → b' ≡ b)) (contrL b)

-- A contractible second factor.
×contr : {A : Set} {B C : A → Set} → ((a : A) → isContr (C a)) → Σ A (λ a → B a × C a) ≃ Σ A B
×contr c =
    (λ { (a , b , _) → a , b })
  , qinv→isEquiv (λ { (a , b) → a , b , fst (c a) })
                 (λ { (a , b , x) → ap (λ y → a , b , y) (snd (c a) x) })
                 (λ _ → refl)

-- A singleton in front.
singl2 : {A : Set} {a₀ : A} {G : (a : A) → a₀ ≡ a → Set} → Σ A (λ a → Σ (a₀ ≡ a) (G a)) ≃ G a₀ refl
singl2 = (λ { (_ , refl , g) → g })
       , qinv→isEquiv (λ g → _ , refl , g) (λ { (_ , refl , g) → refl }) (λ _ → refl)

-- Exchanging two Σ's.
swapΣ : {A B : Set} {C : B → Set} {D : A → B → Set}
      → Σ A (λ a → Σ B (λ b → C b × D a b)) ≃ Σ B (λ b → C b × Σ A (λ a → D a b))
swapΣ = (λ { (a , b , c , d) → b , c , a , d })
      , qinv→isEquiv (λ { (b , c , a , d) → a , b , c , d }) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Ω's inverse of a path over, and Ω's transport back along it, as Ω
-- reads IdTr.symπ and IdTr.tπ (their normal forms;
-- Support.FreeFaceProperty.IdT-βΩ).

invΩ : {A₂ : Set} (Pω : A₂ → Set) {s₂ t₂ : A₂} {š : Pω s₂} {ť : Pω t₂} (q : s₂ ≡ t₂)
     → PO Pω q š ť → PO Pω (symJ q) ť š
invΩ Pω {s₂} {š = š} q q̌ = JΩ Pω š (λ w r → w ≡ s₂) (λ w ž r ř p → PO Pω p ž š) {d = refl} refl q q̌

trΩback : {A₂ : Set} (Pω : A₂ → Set) (T₂ : A₂ → Set) (Tω : (a₂ : A₂) → Pω a₂ → T₂ a₂ → Set)
          {s₂ t₂ : A₂} {š : Pω s₂} {ť : Pω t₂} (q : s₂ ≡ t₂) (q̌ : PO Pω q š ť) {T̂₂ : T₂ t₂}
        → Tω t₂ ť T̂₂ → Tω s₂ š (trJ T₂ (symJ q) T̂₂)
trΩback Pω T₂ Tω {ť = ť} q q̌ {T̂₂} T̂ω =
  JΩ Pω ť (λ w r → T₂ w) (λ w ž r ř a → Tω w ž a) {d = T̂₂} T̂ω (symJ q) (invΩ Pω q q̌)

------------------------------------------------------------------------
-- The identity step.

module IdTot {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (Pω : A₂ → Set)
             (T₁ : A₁ → Set) (T₂ : A₂ → Set)
             (Tᵣ : (a₁ : A₁) (a₂ : A₂) → R a₁ a₂ → T₁ a₁ → T₂ a₂ → Set)
             (Tω : (a₂ : A₂) → Pω a₂ → T₂ a₂ → Set) where

  -- The lifts over a source value a₁ and a source lift l₁, with the
  -- Cmp-point of the value: the total space of (FF).
  Tot : (a₁ : A₁) → T₁ a₁ → Set
  Tot a₁ l₁ = Σ (Σ A₂ (λ a₂ → R a₁ a₂ × Pω a₂)) (λ z →
                Σ (T₂ (fst z)) (λ l₂ → Tᵣ a₁ (fst z) (fst (snd z)) l₁ l₂ × Tω (fst z) (snd (snd z)) l₂))

  trΩb : {s₂ t₂ : A₂} {š : Pω s₂} {ť : Pω t₂} (q : s₂ ≡ t₂) (q̌ : PO Pω q š ť) {T̂₂ : T₂ t₂}
       → Tω t₂ ť T̂₂ → Tω s₂ š (trJ T₂ (symJ q) T̂₂)
  trΩb = trΩback Pω T₂ Tω

  -- The total space at an identity type, over a source path p₁ and a
  -- source lift lf₁ (paths over the path's Cmp-point, back along it).
  TotId : {s₁ t₁ : A₁} (p₁ : s₁ ≡ t₁) {s₂ t₂ : A₂} (sᵣ : R s₁ s₂) (tᵣ : R t₁ t₂) (š : Pω s₂) (ť : Pω t₂)
          {Ŝ₁ : T₁ s₁} {T̂₁ : T₁ t₁} {Ŝ₂ : T₂ s₂} {T̂₂ : T₂ t₂}
          (Ŝᵣ : Tᵣ s₁ s₂ sᵣ Ŝ₁ Ŝ₂) (T̂ᵣ : Tᵣ t₁ t₂ tᵣ T̂₁ T̂₂) (Ŝω : Tω s₂ š Ŝ₂) (T̂ω : Tω t₂ ť T̂₂)
          (lf₁ : Ŝ₁ ≡ trJ T₁ (symJ p₁) T̂₁) → Set
  TotId {s₁} {t₁} p₁ {s₂} {t₂} sᵣ tᵣ š ť {Ŝ₁} {T̂₁} {Ŝ₂} {T̂₂} Ŝᵣ T̂ᵣ Ŝω T̂ω lf₁ =
    Σ (Σ (s₂ ≡ t₂) (λ z₂ → PathOver2 R p₁ z₂ sᵣ tᵣ × PO Pω z₂ š ť)) (λ z →
      Σ (Ŝ₂ ≡ trJ T₂ (symJ (fst z)) T̂₂) (λ lf₂ →
          PathOver2 (Tᵣ s₁ s₂ sᵣ) lf₁ lf₂ Ŝᵣ
                    (trJR R T₁ T₂ Tᵣ (symJ p₁) (symJ (fst z)) (symJR R p₁ (fst z) (fst (snd z))) T̂ᵣ)
        × PO (Tω s₂ š) lf₂ Ŝω (trΩb (fst z) (snd (snd z)) T̂ω)))

  -- At refl, it is a path space of Tot.
  TE : {s₁ : A₁} {s₂ t₂ : A₂} (sᵣ : R s₁ s₂) (tᵣ : R s₁ t₂) (š : Pω s₂) (ť : Pω t₂)
       {Ŝ₁ : T₁ s₁} {Ŝ₂ : T₂ s₂} {T̂₂ : T₂ t₂}
       (Ŝᵣ : Tᵣ s₁ s₂ sᵣ Ŝ₁ Ŝ₂) (T̂ᵣ : Tᵣ s₁ t₂ tᵣ Ŝ₁ T̂₂) (Ŝω : Tω s₂ š Ŝ₂) (T̂ω : Tω t₂ ť T̂₂)
     → TotId refl sᵣ tᵣ š ť Ŝᵣ T̂ᵣ Ŝω T̂ω refl
     ≃ _≡_ {A = Tot s₁ Ŝ₁} ((s₂ , sᵣ , š) , Ŝ₂ , Ŝᵣ , Ŝω) ((t₂ , tᵣ , ť) , T̂₂ , T̂ᵣ , T̂ω)
  TE sᵣ tᵣ š ť Ŝᵣ T̂ᵣ Ŝω T̂ω =
      (λ { ((refl , refl , refl) , refl , refl , refl) → refl })
    , qinv→isEquiv (λ { refl → (refl , refl , refl) , refl , refl , refl })
                   (λ { ((refl , refl , refl) , refl , refl , refl) → refl })
                   (λ { refl → refl })

  idTot : ((a₁ : A₁) (l₁ : T₁ a₁) → isContr (Tot a₁ l₁))
        → {s₁ t₁ : A₁} (p₁ : s₁ ≡ t₁) {s₂ t₂ : A₂} (sᵣ : R s₁ s₂) (tᵣ : R t₁ t₂) (š : Pω s₂) (ť : Pω t₂)
          {Ŝ₁ : T₁ s₁} {T̂₁ : T₁ t₁} {Ŝ₂ : T₂ s₂} {T̂₂ : T₂ t₂}
          (Ŝᵣ : Tᵣ s₁ s₂ sᵣ Ŝ₁ Ŝ₂) (T̂ᵣ : Tᵣ t₁ t₂ tᵣ T̂₁ T̂₂) (Ŝω : Tω s₂ š Ŝ₂) (T̂ω : Tω t₂ ť T̂₂)
          (lf₁ : Ŝ₁ ≡ trJ T₁ (symJ p₁) T̂₁)
        → isContr (TotId p₁ sᵣ tᵣ š ť Ŝᵣ T̂ᵣ Ŝω T̂ω lf₁)
  idTot hyp {s₁} refl sᵣ tᵣ š ť {Ŝ₁} Ŝᵣ T̂ᵣ Ŝω T̂ω refl =
    contr-≃ (TE sᵣ tᵣ š ť Ŝᵣ T̂ᵣ Ŝω T̂ω) (isContr-path (hyp s₁ Ŝ₁) _ _)

------------------------------------------------------------------------
-- The hom step, on free data: the lifts of a value v : c → d, at the
-- worlds w : y → c and wd : y → d (with their Ω lifts w̌c, w̌d), over a
-- source lift l₁ : v ⊙ w ≡ wd.

module HomTot {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
              (Q : Ob → ⊤ → Set)
              (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
              (φ : (a b c : Ob) (g : H b c) (f : H a b)
                 → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f)) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ using (homR ; compR)

  private
    n = RCo.famcomp Ob Q

  -- The lift family, as Syntax.RelationalModel and Ω read the translated hom:
  -- a path over the source lift from compR of the value and the world to the
  -- world of the codomain, and Ω's lift of the composite (the world's lift
  -- carried by the value, then the value's lift) against it.
  HomLift : {y₁ c₁ d₁ y₂ c₂ d₂ : Ob} (py : y₁ ≡ y₂) (pc : c₁ ≡ c₂) (pd : d₁ ≡ d₂) (z₁ : H c₁ d₁)
            {wc₁ : H y₁ c₁} {wc₂ : RCo.Fam Ob Q y₂ c₂} (wcᵣ : homR py pc wc₁ wc₂)
            {wd₁ : H y₁ d₁} {wd₂ : RCo.Fam Ob Q y₂ d₂} (wdᵣ : homR py pd wd₁ wd₂)
            (l₁ : m y₁ c₁ d₁ z₁ wc₁ ≡ wd₁)
            {ŵy : Q y₂ tt} {ŵc : Q c₂ tt} {ŵd : Q d₂ tt} (w̌c : wc₂ tt ŵy ≡ ŵc) (w̌d : wd₂ tt ŵy ≡ ŵd)
            (z₂ : RCo.Fam Ob Q c₂ d₂) → homR pc pd z₁ z₂ → (z₂ tt ŵc ≡ ŵd) → Set
  HomLift {y₂ = y₂} {c₂} {d₂} py pc pd z₁ {wc₂ = wc₂} wcᵣ {wd₂ = wd₂} wdᵣ l₁ {ŵy} {ŵc} {ŵd} w̌c w̌d z₂ zᵣ ž =
    Σ (n y₂ c₂ d₂ z₂ wc₂ ≡ wd₂) (λ l₂ →
        PathOver2 (homR py pd) l₁ l₂ (compR py pc pd zᵣ wcᵣ) wdᵣ
      × PO (λ u → u tt ŵy ≡ ŵd) l₂ (ap (z₂ tt) w̌c ∙ ž) w̌d)

  homTot : {y₁ c₁ d₁ y₂ c₂ d₂ : Ob} (py : y₁ ≡ y₂) (pc : c₁ ≡ c₂) (pd : d₁ ≡ d₂) (z₁ : H c₁ d₁)
           {wc₁ : H y₁ c₁} {wc₂ : RCo.Fam Ob Q y₂ c₂} (wcᵣ : homR py pc wc₁ wc₂)
           {wd₁ : H y₁ d₁} {wd₂ : RCo.Fam Ob Q y₂ d₂} (wdᵣ : homR py pd wd₁ wd₂)
           (l₁ : m y₁ c₁ d₁ z₁ wc₁ ≡ wd₁)
           {ŵy : Q y₂ tt} {ŵc : Q c₂ tt} {ŵd : Q d₂ tt} (w̌c : wc₂ tt ŵy ≡ ŵc) (w̌d : wd₂ tt ŵy ≡ ŵd)
         → isContr (Σ (RCo.Fam Ob Q c₂ d₂) (λ z₂ → Σ (homR pc pd z₁ z₂) (λ zᵣ → Σ (z₂ tt ŵc ≡ ŵd) (λ ž →
              HomLift py pc pd z₁ wcᵣ wdᵣ l₁ w̌c w̌d z₂ zᵣ ž))))
  homTot {y₁} {c₁} {d₁} refl refl refl z₁ {wc₁} refl refl refl {ŵy} {ŵc} {ŵd} w̌c w̌d =
    contr-≃ (Σ-fib (λ z₂ → Σ-fib (λ zᵣ → swapΣ)) ● singl2 ● ×contr ž-contr
             ● Σ-fib (λ l₂ → PO2reflE (homR refl refl) l₂ _ refl))
            (poContr (λ v → F y₁ d₁ (m y₁ c₁ d₁ z₁ wc₁) ≡ v) (singl-contr _) _ refl)
    where
      P : RCo.Fam Ob Q y₁ d₁ → Set
      P u = u tt ŵy ≡ ŵd

      -- Σ over Ω's lift ž of the value is a fibre of an equivalence.
      ž-contr : (l₂ : n y₁ c₁ d₁ (F c₁ d₁ z₁) (F y₁ c₁ wc₁) ≡ F y₁ d₁ (m y₁ c₁ d₁ z₁ wc₁))
              → isContr (Σ (F c₁ d₁ z₁ tt ŵc ≡ ŵd) (λ ž → PO P l₂ (ap (F c₁ d₁ z₁ tt) w̌c ∙ ž) w̌d))
      ž-contr l₂ =
        contr-≃ (Σ-fib (λ ž → POtrE P l₂ (ap (F c₁ d₁ z₁ tt) w̌c ∙ ž) w̌d))
                (fibContr (preE (ap (F c₁ d₁ z₁ tt) w̌c) ● trE' P l₂) w̌d)

------------------------------------------------------------------------
-- Coercions of the base point along weakened conversions (outer K).

module _ {X₁ X₂ : Set} {Xᵣ : X₁ → X₂ → Set} {Xω : X₂ → Set} where

  -- 𝒞T of a substituted type: the base point coerced along []≈ e.
  cmpSub : {A₁ B₁ : X₁ → Set} {A₂ B₂ : X₂ → Set} {Aᵣ : RelF Xᵣ A₁ A₂} {Bᵣ : RelF Xᵣ B₁ B₂}
           {Aω : PredF Xω A₂} {Bω : PredF Xω B₂}
           (P₁ : A₁ ≡ᶠ B₁) (P₂ : A₂ ≡ᶠ B₂) (Pᵣ : Aᵣ ≡ᶠ rx P₁ P₂ Bᵣ) (PΩ : Aω ≡ᶠ px P₂ Bω)
           {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (z₁ : A₁ x₁)
           (G : (b₂ : B₂ x₂) → Bᵣ x₁ x₂ xᵣ (coeᶠ (hap (apᶠ (λ K γ → K (fst γ)) P₁) (x₁ , z₁)) z₁) b₂ → Bω x₂ xω b₂ → Set)
         → isContr (Σ (B₂ x₂) (λ b₂ → Σ (Bᵣ x₁ x₂ xᵣ (coeᶠ (hap (apᶠ (λ K γ → K (fst γ)) P₁) (x₁ , z₁)) z₁) b₂) (λ bᵣ →
              Σ (Bω x₂ xω b₂) (λ b̌ → G b₂ bᵣ b̌))))
         → isContr (Σ (A₂ x₂) (λ z₂ → Σ (Aᵣ x₁ x₂ xᵣ z₁ z₂) (λ zᵣ → Σ (Aω x₂ xω z₂) (λ ž →
              G (coeᶠ (hap (apᶠ (λ K γ → K (fst γ)) P₂) (x₂ , z₂)) z₂)
                (coeᶠ (hap5 {Xᵣ = ΣR Xᵣ Aᵣ}
                            (subR {Yᵣ = ΣR Xᵣ Aᵣ} {Xᵣ = Xᵣ} (λ γ → fst γ) (λ γ → fst γ) (λ γ₁ γ₂ γᵣ → fst γᵣ) P₁ P₂ {RA = Aᵣ} {RB = Bᵣ} Pᵣ)
                            (x₁ , z₁) (x₂ , z₂) (xᵣ , zᵣ) z₁ z₂) zᵣ)
                (coeᶠ (hapΩ {Xω = ΣΩ Xω Aω}
                            (subΩ {Yω = ΣΩ Xω Aω} {Xω = Xω} (λ γ → fst γ) (λ γ ω → fst ω) P₂ {PA = Aω} {PB = Bω} PΩ)
                            (x₂ , z₂) (xω , ž) z₂) ž)))))
  cmpSub reflᶠ reflᶠ reflᶠ reflᶠ xᵣ xω z₁ G h = h

  -- The translated hom: the base point coerced along tr≈ ([]≈ e) e',
  -- with e' at wk interpreted by reflᶠ.
  cmpHom : {A₁ B₁ : X₁ → Set} {A₂ B₂ : X₂ → Set} {Aᵣ : RelF Xᵣ A₁ A₂} {Bᵣ : RelF Xᵣ B₁ B₂}
           {Aω : PredF Xω A₂} {Bω : PredF Xω B₂}
           (P₁ : A₁ ≡ᶠ B₁) (P₂ : A₂ ≡ᶠ B₂) (Pᵣ : Aᵣ ≡ᶠ rx P₁ P₂ Bᵣ) (PΩ : Aω ≡ᶠ px P₂ Bω)
           {x₁ : X₁} {x₂ : X₂} (xᵣ : Xᵣ x₁ x₂) (xω : Xω x₂) (z₁ : A₁ x₁)
           (G : (b₂ : B₂ x₂) → Bᵣ x₁ x₂ xᵣ (coeᶠ (hap (trᶠ (apᶠ (λ K γ → K (fst γ)) P₁) reflᶠ) (x₁ , z₁)) z₁) b₂
              → Bω x₂ xω b₂ → Set)
         → isContr (Σ (B₂ x₂) (λ b₂ → Σ (Bᵣ x₁ x₂ xᵣ (coeᶠ (hap (trᶠ (apᶠ (λ K γ → K (fst γ)) P₁) reflᶠ) (x₁ , z₁)) z₁) b₂)
              (λ bᵣ → Σ (Bω x₂ xω b₂) (λ b̌ → G b₂ bᵣ b̌))))
         → isContr (Σ (A₂ x₂) (λ z₂ → Σ (Aᵣ x₁ x₂ xᵣ z₁ z₂) (λ zᵣ → Σ (Aω x₂ xω z₂) (λ ž →
              G (coeᶠ (hap (trᶠ (apᶠ (λ K γ → K (fst γ)) P₂) reflᶠ) (x₂ , z₂)) z₂)
                (coeᶠ (hap5 {Xᵣ = ΣR Xᵣ Aᵣ}
                            (trR {Xᵣ = ΣR Xᵣ Aᵣ} (apᶠ (λ K γ → K (fst γ)) P₁) (apᶠ (λ K γ → K (fst γ)) P₂) reflᶠ reflᶠ
                                 {RA = λ γ₁ γ₂ γᵣ → Aᵣ (fst γ₁) (fst γ₂) (fst γᵣ)} {RB = λ γ₁ γ₂ γᵣ → Bᵣ (fst γ₁) (fst γ₂) (fst γᵣ)}
                                 {RC = λ γ₁ γ₂ γᵣ → Bᵣ (fst γ₁) (fst γ₂) (fst γᵣ)}
                                 (subR {Yᵣ = ΣR Xᵣ Aᵣ} {Xᵣ = Xᵣ} (λ γ → fst γ) (λ γ → fst γ) (λ γ₁ γ₂ γᵣ → fst γᵣ) P₁ P₂ {RA = Aᵣ} {RB = Bᵣ} Pᵣ)
                                 reflᶠ)
                            (x₁ , z₁) (x₂ , z₂) (xᵣ , zᵣ) z₁ z₂) zᵣ)
                (coeᶠ (hapΩ {Xω = ΣΩ Xω Aω}
                            (trΩ {Xω = ΣΩ Xω Aω} (apᶠ (λ K γ → K (fst γ)) P₂) reflᶠ
                                 {PA = λ γ ω → Aω (fst γ) (fst ω)} {PB = λ γ ω → Bω (fst γ) (fst ω)} {PC = λ γ ω → Bω (fst γ) (fst ω)}
                                 (subΩ {Yω = ΣΩ Xω Aω} {Xω = Xω} (λ γ → fst γ) (λ γ ω → fst ω) P₂ {PA = Aω} {PB = Bω} PΩ) reflᶠ)
                            (x₂ , z₂) (xω , ž) z₂) ž)))))
  cmpHom reflᶠ reflᶠ reflᶠ reflᶠ xᵣ xω z₁ G h = h
