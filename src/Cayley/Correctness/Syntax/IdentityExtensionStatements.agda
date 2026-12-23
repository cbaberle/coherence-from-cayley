{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Identity extension: along the identity map of a graph, the relation of
-- every type is a one-to-one correspondence with a reflexive element at
-- every value, and so is its identity type.
--
-- The induction for the correctness theorem uses this, for contexts, as a
-- structure identity principle at every level at once
-- (Evaluation.ExplicitTower).
--
-- At the identity data (Syntax.IdentityExtension.IdExt H m):
--
--   OTO-T A γᵣ       every type's relation is a one-to-one
--                    correspondence, at every relational point (by
--                    recursion on types: no terms, no conversions);
--   CT A γ γᵣ e a    at a point with evidence e, the reflexive elements
--                    of ⟦ A ⟧Tᴿ γᵣ a a (those with evidence, EvTF A)
--                    form a contractible type;
--   rC Γ γ           a reflexive point of every context, with evidence;
--   OTO-C Γ γ        the points related to a given point of a context form
--                    a contractible type.
--
-- The step from there to identity types is the fundamental theorem of
-- identity types (idsys): a relation with contractible fibres on one side
-- and a reflexive element is the identity type.  The one-to-one property
-- gives the contractible fibres; the evidence of Syntax.IdentityExtension
-- gives the reflexive elements.
------------------------------------------------------------------------

module Cayley.Correctness.Syntax.IdentityExtensionStatements where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Correctness.Syntax.IdentityExtensionGeneric
open import Cayley.Correctness.Syntax.IdentityExtension
open import Cayley.Foundations.Prelude using (_≃_ ; _●_ ; qinv→isEquiv ; isContr ; singl-contr ; funext ; inv ; inv-η ; _∙_ ; sym ; ap ; tr ; ∙-invˡ ; _×_)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Σ-base)
open import Cayley.Foundations.Propositions using (isContr-path)

------------------------------------------------------------------------
-- Generic lemmas.

contr-≃ : {A B : Set} → A ≃ B → isContr B → isContr A
contr-≃ e (b , h) = inv e b , λ a → ap (inv e) (h (fst e a)) ∙ inv-η e a

singl-contr' : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
singl-contr' a = (a , refl) , λ { (x , refl) → refl }

-- A Π over a contractible type is its value at any point.
Π-contr-at : {C : Set} {D : C → Set} → isContr C → (c : C) → ((c' : C) → D c') ≃ D c
Π-contr-at {C} {D} (c₀ , h) c =
  (λ f → f c) , qinv→isEquiv from (λ f → funext (λ c' → apdᵢ f (k c'))) (λ d → ap (λ q → tr D q d) (∙-invˡ (h c)))
  where
    k : (c' : C) → c ≡ c'
    k c' = sym (h c) ∙ h c'
    from : D c → (c' : C) → D c'
    from d c' = tr D (k c') d
    apdᵢ : (f : (c' : C) → D c') {x y : C} (p : x ≡ y) → tr D p (f x) ≡ f y
    apdᵢ f refl = refl

-- The same, curried.
contr₂ : {U : Set} {V : U → Set} {D : (u : U) → V u → Set} → isContr (Σ U V) → (u : U) (v : V u)
       → ((u' : U) (v' : V u') → D u' v') ≃ D u v
contr₂ {U} {V} {D} h u v =
  ((λ f i → f (fst i) (snd i)) , qinv→isEquiv (λ g a b → g (a , b)) (λ _ → refl) (λ _ → refl))
  ● Π-contr-at {D = λ i → D (fst i) (snd i)} h (u , v)

Π-swap : {A B : Set} {X : A → B → Set} → ((a : A) (b : B) → X a b) ≃ ((b : B) (a : A) → X a b)
Π-swap = (λ f b a → f a b) , qinv→isEquiv (λ g a b → g b a) (λ _ → refl) (λ _ → refl)

-- Σ over a Π-type, with the predicate pointwise.
ΠΣ : {K : Set} {S : K → Set} (R : (k : K) → S k → Set)
   → Σ ((k : K) → S k) (λ s → (k : K) → R k (s k)) ≃ ((k : K) → Σ (S k) (R k))
ΠΣ R = (λ s k → fst s k , snd s k) , qinv→isEquiv (λ t → (λ k → fst (t k)) , (λ k → snd (t k))) (λ _ → refl) (λ _ → refl)

Π-isContr : {K : Set} {P : K → Set} → ((k : K) → isContr (P k)) → isContr ((k : K) → P k)
Π-isContr c = (λ k → fst (c k)) , λ f → funext (λ k → snd (c k) (f k))

Σ-isContr : {A : Set} {B : A → Set} → isContr A → ((a : A) → isContr (B a)) → isContr (Σ A B)
Σ-isContr {A} {B} (a₀ , h) c = (a₀ , fst (c a₀)) , λ { (a , b) → lem (h a) b }
  where
    lem : {a : A} (p : a₀ ≡ a) (b : B a) → _≡_ {A = Σ A B} (a₀ , fst (c a₀)) (a , b)
    lem refl b = ap (λ v → a₀ , v) (snd (c a₀) b)

-- Exchanging the middle components of a Σ of Σ's.
Σ-swap₂ : {A : Set} {B C : A → Set} {D : (a : A) → B a → C a → Set}
        → Σ (Σ A B) (λ ab → Σ (C (fst ab)) (λ c → D (fst ab) (snd ab) c))
          ≃ Σ (Σ A C) (λ ac → Σ (B (fst ac)) (λ b → D (fst ac) b (snd ac)))
Σ-swap₂ = (λ { ((a , b) , (c , d)) → (a , c) , (b , d) })
        , qinv→isEquiv (λ { ((a , c) , (b , d)) → (a , b) , (c , d) }) (λ _ → refl) (λ _ → refl)

-- The fundamental theorem of identity types: a family over a based
-- point, with an element at the base and a contractible total space, is
-- the identity type.
idsys : {A : Set} {a : A} (R : A → Set) (r : R a) → isContr (Σ A R) → (a' : A) → (a ≡ a') ≃ R a'
idsys {A} {a} R r (c , h) a' = (λ p → tr R p r) , qinv→isEquiv g gf fg
  where
    P : {a'' : A} (x : R a'') → _≡_ {A = Σ A R} (a , r) (a'' , x)
    P x = sym (h (a , r)) ∙ h (_ , x)
    g : R a' → a ≡ a'
    g x = ap fst (P x)
    gf : (p : a ≡ a') → g (tr R p r) ≡ p
    gf refl = ap (ap fst) (∙-invˡ (h (a , r)))
    lift : {a'' : A} {x : R a''} (Q : _≡_ {A = Σ A R} (a , r) (a'' , x)) → tr R (ap fst Q) r ≡ x
    lift refl = refl
    fg : (x : R a') → tr R (g x) r ≡ x
    fg x = lift (P x)

------------------------------------------------------------------------
-- One-to-one correspondences.

isOTO : {A B : Set} (C : A → B → Set) → Set
isOTO {A} {B} C = ((a : A) → isContr (Σ B (C a))) × ((b : B) → isContr (Σ A (λ a → C a b)))

OTO-≡ : {A : Set} → isOTO (λ (a b : A) → a ≡ b)
OTO-≡ = singl-contr , singl-contr'

-- The identity relations of a one-to-one relation are one-to-one.
module _ {A B : Set} (C : A → B → Set) where

  private
    sR : {a : A} {b b' : B} {c : C a b} {c' : C a b'}
       → Σ (b ≡ b') (λ q → PathOver2 C refl q c c') → _≡_ {A = Σ B (C a)} (b , c) (b' , c')
    sR (refl , refl) = refl

    rR : {a : A} {b b' : B} {c : C a b} {c' : C a b'}
       → _≡_ {A = Σ B (C a)} (b , c) (b' , c') → Σ (b ≡ b') (λ q → PathOver2 C refl q c c')
    rR refl = refl , refl

    rsR : {a : A} {b b' : B} {c : C a b} {c' : C a b'} (x : Σ (b ≡ b') (λ q → PathOver2 C refl q c c'))
        → rR (sR x) ≡ x
    rsR (refl , refl) = refl

    srR : {a : A} {b b' : B} {c : C a b} {c' : C a b'} (x : _≡_ {A = Σ B (C a)} (b , c) (b' , c')) → sR (rR x) ≡ x
    srR refl = refl

    sL : {a a' : A} {b : B} {c : C a b} {c' : C a' b}
       → Σ (a ≡ a') (λ p → PathOver2 C p refl c c') → _≡_ {A = Σ A (λ a → C a b)} (a , c) (a' , c')
    sL (refl , refl) = refl

    rL : {a a' : A} {b : B} {c : C a b} {c' : C a' b}
       → _≡_ {A = Σ A (λ a → C a b)} (a , c) (a' , c') → Σ (a ≡ a') (λ p → PathOver2 C p refl c c')
    rL refl = refl , refl

    rsL : {a a' : A} {b : B} {c : C a b} {c' : C a' b} (x : Σ (a ≡ a') (λ p → PathOver2 C p refl c c'))
        → rL (sL x) ≡ x
    rsL (refl , refl) = refl

    srL : {a a' : A} {b : B} {c : C a b} {c' : C a' b} (x : _≡_ {A = Σ A (λ a → C a b)} (a , c) (a' , c')) → sL (rL x) ≡ x
    srL refl = refl

    left : isOTO C → {a a' : A} {b b' : B} (c : C a b) (c' : C a' b') (p : a ≡ a')
         → isContr (Σ (b ≡ b') (λ q → PathOver2 C p q c c'))
    left (l , r) {a} c c' refl = contr-≃ (sR , qinv→isEquiv rR rsR srR) (isContr-path (l a) _ _)

    right : isOTO C → {a a' : A} {b b' : B} (c : C a b) (c' : C a' b') (q : b ≡ b')
          → isContr (Σ (a ≡ a') (λ p → PathOver2 C p q c c'))
    right (l , r) {b = b} c c' refl = contr-≃ (sL , qinv→isEquiv rL rsL srL) (isContr-path (r b) _ _)

  OTO-Id : isOTO C → {a a' : A} {b b' : B} (c : C a b) (c' : C a' b')
         → isOTO (λ (p : a ≡ a') (q : b ≡ b') → PathOver2 C p q c c')
  OTO-Id o c c' = left o c c' , right o c c'

-- Π of one-to-one relations over a one-to-one relation of arguments.
OTO-Π : {A₁ A₂ : Set} {RA : A₁ → A₂ → Set} {B₁ : A₁ → Set} {B₂ : A₂ → Set}
        {RB : (a₁ : A₁) (a₂ : A₂) → RA a₁ a₂ → B₁ a₁ → B₂ a₂ → Set}
      → isOTO RA → ((a₁ : A₁) (a₂ : A₂) (aᵣ : RA a₁ a₂) → isOTO (RB a₁ a₂ aᵣ))
      → isOTO (λ (f₁ : (a : A₁) → B₁ a) (f₂ : (a : A₂) → B₂ a) → (a₁ : A₁) (a₂ : A₂) (aᵣ : RA a₁ a₂) → RB a₁ a₂ aᵣ (f₁ a₁) (f₂ a₂))
OTO-Π {A₁} {A₂} {RA} {B₁} {B₂} {RB} (lA , rA) oB = left , right
  where
    left : (f₁ : (a : A₁) → B₁ a)
         → isContr (Σ ((a : A₂) → B₂ a) (λ f₂ → (a₁ : A₁) (a₂ : A₂) (aᵣ : RA a₁ a₂) → RB a₁ a₂ aᵣ (f₁ a₁) (f₂ a₂)))
    left f₁ = contr-≃ (Σ-fib (λ f₂ → Π-swap ● Π-fib (λ a₂ → contr₂ (rA a₂) (c a₂) (cᵣ a₂))))
                      (contr-≃ (ΠΣ (λ a₂ b₂ → RB (c a₂) a₂ (cᵣ a₂) (f₁ (c a₂)) b₂))
                               (Π-isContr (λ a₂ → fst (oB (c a₂) a₂ (cᵣ a₂)) (f₁ (c a₂)))))
      where
        c : (a₂ : A₂) → A₁
        c a₂ = fst (fst (rA a₂))
        cᵣ : (a₂ : A₂) → RA (c a₂) a₂
        cᵣ a₂ = snd (fst (rA a₂))

    right : (f₂ : (a : A₂) → B₂ a)
          → isContr (Σ ((a : A₁) → B₁ a) (λ f₁ → (a₁ : A₁) (a₂ : A₂) (aᵣ : RA a₁ a₂) → RB a₁ a₂ aᵣ (f₁ a₁) (f₂ a₂)))
    right f₂ = contr-≃ (Σ-fib (λ f₁ → Π-fib (λ a₁ → contr₂ (lA a₁) (d a₁) (dᵣ a₁))))
                       (contr-≃ (ΠΣ (λ a₁ b₁ → RB a₁ (d a₁) (dᵣ a₁) b₁ (f₂ (d a₁))))
                                (Π-isContr (λ a₁ → snd (oB a₁ (d a₁) (dᵣ a₁)) (f₂ (d a₁)))))
      where
        d : (a₁ : A₁) → A₂
        d a₁ = fst (fst (lA a₁))
        dᵣ : (a₁ : A₁) → RA a₁ (d a₁)
        dᵣ a₁ = snd (fst (lA a₁))

------------------------------------------------------------------------
-- Contractible reflexive elements, generically.

-- Identity level: paths over in a predicate whose total spaces are
-- contractible.
CT-Id : {A : Set} (R : A → A → Set) (Q : (a : A) → R a a → Set) → ((a : A) → isContr (Σ (R a a) (Q a)))
      → {s t : A} {sᵣ : R s s} {tᵣ : R t t} (p : s ≡ t) (es : Q s sᵣ) (et : Q t tᵣ)
      → isContr (Σ (PathOver2 R p p sᵣ tᵣ) (λ pᵣ → POE R Q p pᵣ es et))
CT-Id R Q c {s} {sᵣ = sᵣ} {tᵣ} refl es et =
  contr-≃ (to , qinv→isEquiv from fromto tofrom) (isContr-path (c s) (sᵣ , es) (tᵣ , et))
  where
    to : {tᵣ : R s s} {et : Q s tᵣ} → Σ (sᵣ ≡ tᵣ) (λ pᵣ → POE R Q refl pᵣ es et) → _≡_ {A = Σ (R s s) (Q s)} (sᵣ , es) (tᵣ , et)
    to (refl , refl) = refl
    from : {tᵣ : R s s} {et : Q s tᵣ} → _≡_ {A = Σ (R s s) (Q s)} (sᵣ , es) (tᵣ , et) → Σ (sᵣ ≡ tᵣ) (λ pᵣ → POE R Q refl pᵣ es et)
    from refl = refl , refl
    fromto : {tᵣ : R s s} {et : Q s tᵣ} (x : Σ (sᵣ ≡ tᵣ) (λ pᵣ → POE R Q refl pᵣ es et)) → from (to x) ≡ x
    fromto (refl , refl) = refl
    tofrom : {tᵣ : R s s} {et : Q s tᵣ} (x : _≡_ {A = Σ (R s s) (Q s)} (sᵣ , es) (tᵣ , et)) → to (from x) ≡ x
    tofrom refl = refl

-- Π level: reflexive arguments (with evidence) to reflexive results.
CT-Π : {A : Set} {RA : A → A → Set} {EA : (a : A) → RA a a → Set} {B : A → Set}
       {RB : (a₁ a₂ : A) → RA a₁ a₂ → B a₁ → B a₂ → Set}
       {EB : (a : A) (aᵣ : RA a a) → EA a aᵣ → (b : B a) → RB a a aᵣ b b → Set}
     → ((a₁ : A) → isContr (Σ A (RA a₁))) → ((a : A) → isContr (Σ (RA a a) (EA a)))
     → ((a : A) (aᵣ : RA a a) (aₑ : EA a aᵣ) (b : B a) → isContr (Σ (RB a a aᵣ b b) (EB a aᵣ aₑ b)))
     → (f : (a : A) → B a)
     → isContr (Σ ((a₁ a₂ : A) (aᵣ : RA a₁ a₂) → RB a₁ a₂ aᵣ (f a₁) (f a₂))
                  (λ fᵣ → (a : A) (aᵣ : RA a a) (aₑ : EA a aᵣ) → EB a aᵣ aₑ (f a) (fᵣ a a aᵣ)))
CT-Π {A} {RA} {EA} {B} {RB} {EB} lA cA cB f =
  contr-≃ (Σ-fib (λ fᵣ → Π-fib (λ a → contr₂ (cA a) (r a) (ε a))))
          (contr-≃ (Σ-base (Π-fib (λ a₁ → contr₂ (lA a₁) a₁ (r a₁))) (λ g → (a : A) → EB a (r a) (ε a) (f a) (g a)))
                   (contr-≃ (ΠΣ (λ a bᵣ → EB a (r a) (ε a) (f a) bᵣ))
                            (Π-isContr (λ a → cB a (r a) (ε a) (f a)))))
  where
    r : (a : A) → RA a a
    r a = fst (fst (cA a))
    ε : (a : A) → EA a (r a)
    ε a = snd (fst (cA a))

------------------------------------------------------------------------
-- At the identity data.

module IdExtC {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c) where

  open Syntax
  open IdExt H m

  -- hom: the reflexive element is refl.
  CT-hom : {x y : Ob} {pa : x ≡ x} {pb : y ≡ y} {u : H x y} (ea : pa ≡ refl) (eb : pb ≡ refl)
         → isContr (Σ (homR pa pb u u) (HomEv ea eb))
  CT-hom refl refl = singl-contr' refl

  OTO-hom : {x₁ x₂ y₁ y₂ : Ob} (pa : x₁ ≡ x₂) (pb : y₁ ≡ y₂) → isOTO (homR pa pb)
  OTO-hom refl refl = OTO-≡

  -- Every type's relation is a one-to-one correspondence.
  OTO-T : {Γ : Con} (A : Ty Γ) {γ₁ γ₂ : I₁.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) → isOTO (⟦ A ⟧Tᴿ γᵣ)
  OTO-T (hom a b) γᵣ   = OTO-hom (⟦ a ⟧oᴿ γᵣ) (⟦ b ⟧oᴿ γᵣ)
  OTO-T (Id A s t) γᵣ  = OTO-Id (⟦ A ⟧Tᴿ γᵣ) (OTO-T A γᵣ) (⟦ s ⟧tᴿ γᵣ) (⟦ t ⟧tᴿ γᵣ)
  OTO-T (IdV A a) γᵣ   = OTO-Id (⟦ A ⟧Tᴿ (fst γᵣ)) (OTO-T A (fst γᵣ)) (⟦ a ⟧tᴿ (fst γᵣ)) (snd γᵣ)
  OTO-T (Π A B) γᵣ     = OTO-Π (OTO-T A γᵣ) (λ a₁ a₂ aᵣ → OTO-T B (γᵣ , aᵣ))
  OTO-T (Πo B) γᵣ      = OTO-Π OTO-≡ (λ o₁ o₂ p → OTO-T B (γᵣ , p))
  OTO-T (A [ σ ]T) γᵣ  = OTO-T A (⟦ σ ⟧Sᴿ γᵣ)

  -- The reflexive elements with evidence are contractible.
  CT : {Γ : Con} (A : Ty Γ) (γ : I₁.⟦ Γ ⟧C) (γᵣ : ⟦ Γ ⟧Cᴿ γ γ) (e : EvC Γ γ γᵣ) (a : I₁.⟦ A ⟧T γ)
     → isContr (Σ (⟦ A ⟧Tᴿ γᵣ a a) (ape (EvTF A) γ γᵣ e a))
  CT (hom a b) γ γᵣ e u   = CT-hom (EvO a γ γᵣ e) (EvO b γ γᵣ e)
  CT (Id A s t) γ γᵣ e p  = CT-Id (⟦ A ⟧Tᴿ γᵣ) (ape (EvTF A) γ γᵣ e) (CT A γ γᵣ e) p (FL s γ γᵣ e) (FL t γ γᵣ e)
  CT (IdV A a) γ γᵣ e q   =
    CT-Id (⟦ A ⟧Tᴿ (fst γᵣ)) (ape (EvTF A) (fst γ) (fst γᵣ) (fst e)) (CT A (fst γ) (fst γᵣ) (fst e)) q
          (FL a (fst γ) (fst γᵣ) (fst e)) (snd e)
  CT (Π A B) γ γᵣ e f     =
    CT-Π {RB = λ a₁ a₂ aᵣ → ⟦ B ⟧Tᴿ (γᵣ , aᵣ)} {EB = λ a aᵣ aₑ → ape (EvTF B) (γ , a) (γᵣ , aᵣ) (e , aₑ)}
         (fst (OTO-T A γᵣ)) (CT A γ γᵣ e) (λ a aᵣ aₑ → CT B (γ , a) (γᵣ , aᵣ) (e , aₑ)) f
  CT (Πo B) γ γᵣ e f      =
    CT-Π {RA = λ o₁ o₂ → o₁ ≡ o₂} {EA = λ o p → p ≡ refl} {RB = λ o₁ o₂ p → ⟦ B ⟧Tᴿ (γᵣ , p)}
         {EB = λ o p ep → ape (EvTF B) (γ , o) (γᵣ , p) (e , ep)} singl-contr (λ o → singl-contr' refl)
         (λ o p ep → CT B (γ , o) (γᵣ , p) (e , ep)) f
  CT (A [ σ ]T) γ γᵣ e a  = CT A (I₁.⟦ σ ⟧S γ) (⟦ σ ⟧Sᴿ γᵣ) (EvS σ γ γᵣ e) a

  -- Contexts: a reflexive point with evidence, the contractible type of
  -- them, and the contractible fibres of the relation.
  rC : (Γ : Con) (γ : I₁.⟦ Γ ⟧C) → Σ (⟦ Γ ⟧Cᴿ γ γ) (EvC Γ γ)
  rC ε γ       = tt , tt
  rC (Γ ▷ A) γ =
    (fst (rC Γ (fst γ)) , fst (fst (CT A (fst γ) (fst (rC Γ (fst γ))) (snd (rC Γ (fst γ))) (snd γ))))
    , (snd (rC Γ (fst γ)) , snd (fst (CT A (fst γ) (fst (rC Γ (fst γ))) (snd (rC Γ (fst γ))) (snd γ))))
  rC (Γ ▷o) γ  = (fst (rC Γ (fst γ)) , refl) , (snd (rC Γ (fst γ)) , refl)

  OTO-C : (Γ : Con) (γ : I₁.⟦ Γ ⟧C) → isContr (Σ I₁.⟦ Γ ⟧C (⟦ Γ ⟧Cᴿ γ))
  OTO-C ε γ       = (tt , tt) , λ { (tt , tt) → refl }
  OTO-C (Γ ▷ A) γ = contr-≃ Σ-swap₂ (Σ-isContr (OTO-C Γ (fst γ)) (λ x → fst (OTO-T A (snd x)) (snd γ)))
  OTO-C (Γ ▷o) γ  = contr-≃ Σ-swap₂ (Σ-isContr (OTO-C Γ (fst γ)) (λ x → singl-contr (snd γ)))
