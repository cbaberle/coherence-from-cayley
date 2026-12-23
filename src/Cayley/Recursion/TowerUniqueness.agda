{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- There is exactly one canonical tower of every length: the statement Ax∞ is
-- a theorem of homotopy type theory with the parametricity axiom.
--
-- The proof counts dimensions.  The type of top cells over a level-n
-- structure is an (n+1)-fold iterated identity type in the (n+3)-ary
-- operations (the dimension theorem of the paper), and the polymorphic
-- operations on graphs of functions form a contractible type
-- (Recursion.UniformUniverse), so the polymorphic top cells do too.
--
-- For every type of objects and every partial tower (not only the
-- canonical one), the type of top cells over a level-n structure on a
-- graph H is an (n+1)-fold iterated identity type in the type of
-- (n+3)-ary operations on H:
--
--   Inv n st  =  (H : Graph) (s : Str st H)
--                → D (n+1) (Op (n+3) H) (Top st s)
--
-- Base (stage₀): the top cells are homs of compositions along the Yoneda
-- map, hence one identity type in the ternary operations
-- (Collage.HomomorphismPrincipleFunctions).
-- Step: top cells over a Σ-structure are dependent homs over the given hom
-- (Top-Σ in Collage.HomSigma), i.e. sections with fixed ends of a family of
-- (n+1)-fold identity types over the collage, and fixing the ends raises the
-- dimension by one (lift-D in Foundations.IteratedIdentity).  The Yoneda
-- target turns m-ary maps H → Yon H into (m+1)-ary operations on H (curryE).
--
-- Taking the product over all family graphs, the polymorphic oracles at
-- any partial tower form an (n+1)-fold identity type in famComp (n+3),
-- which is contractible by the uniformity of the universe.  Every
-- partial tower therefore has a contractible type of extensions, and
-- Partial' n is contractible for all n.  Nothing about the boundaries of
-- the cells is used.
------------------------------------------------------------------------

module Cayley.Recursion.TowerUniqueness where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Foundations.IteratedIdentity
open import Cayley.Collage.HomomorphismPrincipleFunctions
open import Cayley.Recursion.UniformUniverse using (Fin ; fz ; fs ; inj ; last ; famComp-contr)
open import Cayley.Recursion.Oracles using (Partial'; stageAt'; Oracle')
import Cayley.Recursion.Step as RC
import Cayley.Collage.HomSigma as HS

------------------------------------------------------------------------
-- Functions on Fin.

cons : {k : ℕ} {B : Fin (suc k) → Set ℓ} → B fz → ((j : Fin k) → B (fs j))
     → (i : Fin (suc k)) → B i
cons b φ fz     = b
cons b φ (fs j) = φ j

Fin-split : {k : ℕ} {B : Fin (suc k) → Set ℓ}
          → ((i : Fin (suc k)) → B i) ≃ (B fz × ((j : Fin k) → B (fs j)))
Fin-split {B = B} =
    (λ φ → φ fz , λ j → φ (fs j))
  , qinv→isEquiv (λ { (b , φ) → cons {B = B} b φ })
      (λ φ → funext (λ { fz → refl ; (fs j) → refl }))
      (λ _ → refl)

fin1E : {B : Fin 1 → Set ℓ} → ((i : Fin 1) → B i) ≃ B fz
fin1E {B = B} =
    (λ φ → φ fz)
  , qinv→isEquiv (λ b → λ { fz → b ; (fs ()) })
      (λ φ → funext (λ { fz → refl ; (fs ()) }))
      (λ _ → refl)

pair2 : {A : Set ℓ} → A → A → Fin 2 → A
pair2 a b fz          = a
pair2 a b (fs fz)     = b
pair2 a b (fs (fs ()))

tup2E : {A : Set ℓ} → (A × A) ≃ (Fin 2 → A)
tup2E = (λ { (a , b) → pair2 a b })
      , qinv→isEquiv (λ x → x fz , x (fs fz)) (λ _ → refl)
          (λ x → funext (λ { fz → refl ; (fs fz) → refl ; (fs (fs ())) }))

liftEq : {A B : Set} → A ≃ B → Lift₁ A ≃ Lift₁ B
liftEq e = ≃-sym liftE ● e ● liftE

------------------------------------------------------------------------
-- At a fixed type of objects.

module AtOb (Ob : Set) where

  open RC Ob
  open HS Ob using (HomD; Top-Σ)

  Words : Graph → (k : ℕ) → (Fin (suc k) → Ob) → Set
  Words H k x = (i : Fin k) → H (x (inj i)) (x (fs i))

  -- k-ary maps from H to K, and k-ary operations on H.
  M : ℕ → Graph → Graph → Set
  M k H K = (x : Fin (suc k) → Ob) → Words H k x → K (x fz) (x (last k))

  Op : ℕ → Graph → Set
  Op k H = M k H H

  ----------------------------------------------------------------------
  -- Currying through the Yoneda target.

  curryE : {k : ℕ} {H : Graph} → Op (suc k) H ≃ M k H (Yon H)
  curryE {k} {H} =
      Π-base tupE Dx
    ● C2
    ● Π-fib (λ z → Π-fib (λ x → C3 z x ● C4 z x))
    ● C5
    where
      tupE : (Ob × (Fin (suc k) → Ob)) ≃ (Fin (suc (suc k)) → Ob)
      tupE = ≃-sym (Fin-split {B = λ _ → Ob})

      Dx : (Fin (suc (suc k)) → Ob) → Set
      Dx x' = Words H (suc k) x' → H (x' fz) (x' (last (suc k)))

      cons₀ : Ob → (Fin (suc k) → Ob) → Fin (suc (suc k)) → Ob
      cons₀ z x = cons {B = λ _ → Ob} z x

      G : Ob → (Fin (suc k) → Ob) → Set
      G z x = Words H (suc k) (cons₀ z x) → H z (x (last k))

      C2 : ((zx : Ob × (Fin (suc k) → Ob)) → G (fst zx) (snd zx))
         ≃ ((z : Ob) (x : Fin (suc k) → Ob) → G z x)
      C2 = (λ φ z x → φ (z , x))
         , qinv→isEquiv (λ ψ zx → ψ (fst zx) (snd zx)) (λ _ → refl) (λ _ → refl)

      C3 : (z : Ob) (x : Fin (suc k) → Ob)
         → G z x ≃ ((H z (x fz) × Words H k x) → H z (x (last k)))
      C3 z x = ≃-sym (Π-base (Fin-split {B = λ i → H (cons₀ z x (inj i)) (cons₀ z x (fs i))})
                             (λ _ → H z (x (last k))))

      C4 : (z : Ob) (x : Fin (suc k) → Ob)
         → ((H z (x fz) × Words H k x) → H z (x (last k)))
         ≃ (Words H k x → H z (x fz) → H z (x (last k)))
      C4 z x = (λ φ ws g → φ (g , ws))
             , qinv→isEquiv (λ ψ gw → ψ (snd gw) (fst gw)) (λ _ → refl) (λ _ → refl)

      C5 : ((z : Ob) (x : Fin (suc k) → Ob) → Words H k x → H z (x fz) → H z (x (last k)))
         ≃ M k H (Yon H)
      C5 = (λ φ x ws z g → φ z x ws g)
         , qinv→isEquiv (λ ψ z x ws g → ψ x ws z g) (λ _ → refl) (λ _ → refl)

  -- Binary composition laws are binary operations.
  compE : (G : Graph) → Comp G ≃ Op 2 G
  compE G = ≃-sym (curryE {1} {G} ● m1E)
    where
      m1E : M 1 G (Yon G) ≃ Comp G
      m1E =
          Π-base tup2E (λ x → Words G 1 x → (z : Ob) → G z (x fz) → G z (x (fs fz)))
        ● ( (λ φ a b → φ (a , b))
          , qinv→isEquiv (λ ψ ab → ψ (fst ab) (snd ab)) (λ _ → refl) (λ _ → refl))
        ● Π-fib (λ a → Π-fib (λ b →
            ≃-sym (Π-base (fin1E {B = λ i → G (pair2 a b (inj i)) (pair2 a b (fs i))})
                          (λ _ → (z : Ob) → G z a → G z b))))
        ● ( (λ φ z a b g f → φ a b g z f)
          , qinv→isEquiv (λ ψ a b g z f → ψ z a b g f) (λ _ → refl) (λ _ → refl))

  ----------------------------------------------------------------------
  -- The hom principle for operations of every arity (uses PA).

  module _ (k : ℕ) {H K : Graph} (F : GMap H K) where

    Fw : (x : Fin (suc k) → Ob) → Words H k x → Words K k x
    Fw x ws i = F (x (inj i)) (x (fs i)) (ws i)

    Fl : (x : Fin (suc k) → Ob) → H (x fz) (x (last k)) → K (x fz) (x (last k))
    Fl x = F (x fz) (x (last k))

    E : (x : Fin (suc k) → Ob) → hProp → Set
    E x p = GI (Fw x) p → GI (Fl x) p

    famE : (p : hProp) → Lift₁ (Op k (GIG F p)) ≃ ((x : Fin (suc k) → Ob) → E x p)
    famE p = ≃-sym liftE
           ● Π-fib (λ x → ≃-sym (Π-base (ΠGI (λ i → F (x (inj i)) (x (fs i))) p)
                                        (λ _ → GI (Fl x) p)))

    opSec : (a : Lift₁ (Op k (GIG F ⊤ₚ)) × Lift₁ (Op k (GIG F ⊥ₚ)))
          → D 1 (Lift₁ (M k H K)) (Sec (λ p → Lift₁ (Op k (GIG F p))) a)
    opSec a = Lift₁ (M k H K) , up ≃-refl , lift l , lift r , chain
      where
        α : (x : Fin (suc k) → Ob) → E x ⊤ₚ
        α = fst (famE ⊤ₚ) (fst a)

        β : (x : Fin (suc k) → Ob) → E x ⊥ₚ
        β = fst (famE ⊥ₚ) (snd a)

        l r : M k H K
        l x ws = Fl x (fst (SHPF.end⊤E (Fw x) (Fl x)) (α x) ws)
        r x ws = fst (SHPF.end⊥E (Fw x) (Fl x)) (β x) (Fw x ws)

        chain : Sec (λ p → Lift₁ (Op k (GIG F p))) a ≃ (lift l ≡ lift r)
        chain = Sec-≃ famE a
              ● Sec-Π E α β
              ● Π-fib (λ x → SHPF.SHP-Sec (Fw x) (Fl x) (α x) (β x))
              ● ≃-sym happly₂E
              ● ≃-sym lift-pathE

  ----------------------------------------------------------------------
  -- Homs and dependent homs as sections with fixed ends.

  Hom-Sec : (S : Graph → Set₁) {H K : Graph} (F : GMap H K) (s : S H) (t : S K)
          → Σ (S (GIG F ⊤ₚ) × S (GIG F ⊥ₚ))
              (λ b → Hom S F s t ≃ Sec (λ p → S (GIG F p)) b)
  Hom-Sec S F s t =
    _ , ends-Sec (tr S (GIG-⊤ F)) (tr-isEquiv S (GIG-⊤ F))
                 (tr S (GIG-⊥ F)) (tr-isEquiv S (GIG-⊥ F)) s t

  HomD-Sec : {S : Graph → Set₁} (T : (G : Graph) → S G → Set₁) {H K : Graph} (F : GMap H K)
             {s : S H} {s' : S K} (h : Hom S F s s') (t : T H s) (t' : T K s')
           → Σ (T (GIG F ⊤ₚ) (fst h ⊤ₚ) × T (GIG F ⊥ₚ) (fst h ⊥ₚ))
               (λ b → HomD T F h t t' ≃ Sec (λ p → T (GIG F p) (fst h p)) b)
  HomD-Sec T {H} {K} F h t t' =
    _ , ends-Sec (fst E⊤) (snd E⊤) (fst E⊥) (snd E⊥) t t'
    where
      E⊤ = (trD T (GIG-⊤ F) , trD-isEquiv T (GIG-⊤ F))
         ● (tr (T H) (fst (snd h)) , tr-isEquiv (T H) (fst (snd h)))
      E⊥ = (trD T (GIG-⊥ F) , trD-isEquiv T (GIG-⊥ F))
         ● (tr (T K) (snd (snd h)) , tr-isEquiv (T K) (snd (snd h)))

  ----------------------------------------------------------------------
  -- The invariant.

  Inv : ℕ → Stage → Set₂
  Inv n st = (H : Graph) (s : Str st H)
           → D (suc n) (Lift₁ (Op (suc (suc (suc n))) H)) (Top st s)

  private
    Hom⊤₁-contr : {H K : Graph} (F : GMap H K) → isContr (Hom (λ _ → ⊤₁) F tt₁ tt₁)
    Hom⊤₁-contr F =
      ((λ _ → tt₁) , refl , refl) ,
      λ { (σ , e⊤ , e⊥) → Σ-path refl (×-path (sym (⊤₁-path e⊤)) (sym (⊤₁-path e⊥))) }

  inv₀ : Inv 0 stage₀
  inv₀ H s =
    D-≃l 1 (liftEq (≃-sym (curryE {2} {H}))) (D-≃r 1 e (opSec 2 F _))
    where
      F : GMap H (Yon H)
      F = L (lower s)

      S₀ : Graph → Set₁
      S₀ G = Lift₁ (Comp G)

      e : Top stage₀ s ≃ Sec (λ p → Lift₁ (Op 2 (GIG F p))) _
      e = Σ-contr-fib (λ h → isContr-path (Hom⊤₁-contr F) _ _)
        ● snd (Hom-Sec S₀ F s (lift (famcomp (YonP H))))
        ● Sec-≃ (λ p → liftEq (compE (GIG F p))) _

  inv-step : (n : ℕ) (st : Stage) (c : Oracle st) → Inv n st → Inv (suc n) (step st c)
  inv-step n st c I H (s , t) =
    D-≃l (suc (suc n)) (liftEq (≃-sym (curryE {suc (suc (suc n))} {H})))
      (D-≃r (suc (suc n)) e
        (lift-D (opSec (suc (suc (suc n))) F) (suc n) T (λ p → I (GIG F p) (σ p)) _))
    where
      F : GMap H (Yon H)
      F = L (mul st s)

      k : Hom (Str st) F s (can st Ob (YonP H))
      k = fst t

      σ : (p : hProp) → Str st (GIG F p)
      σ = fst k

      T : hProp → Set₁
      T p = Top st (σ p)

      e : Top (step st c) (s , t) ≃ Sec T _
      e = Top-Σ (λ G → Top st {G}) F {s} {t} {can st Ob (YonP H)} {c Ob (YonP H)} k
        ● snd (HomD-Sec (λ G → Top st {G}) F k t (c Ob (YonP H)))

------------------------------------------------------------------------
-- Every partial tower, at every type of objects, satisfies the invariant.

inv-all : (n : ℕ) (p : Partial' n) (Ob : Set) → AtOb.Inv Ob n (stageAt' n p Ob)
inv-all zero    p       Ob = AtOb.inv₀ Ob
inv-all (suc n) (p , c) Ob = AtOb.inv-step Ob n (stageAt' n p Ob) (c Ob) (inv-all n p Ob)

-- Every partial tower has a contractible type of extensions.
oracle-contr : (n : ℕ) (p : Partial' n) → isContr (Oracle' (stageAt' n p))
oracle-contr n p = D-contr (suc n) ambient (D-Π₁ (suc n) (λ Ob → D-Π₁ (suc n) (λ Ob' →
                     D-Π₁ (suc n) (λ P →
                       inv-all n p Ob (RC.Fam Ob P) (RC.can {Ob} (stageAt' n p Ob) Ob' P)))))
  where
    ambient : isContr ((Ob Ob' : Set) (P : Ob → Ob' → Set)
                       → Lift₁ (AtOb.Op Ob (suc (suc (suc n))) (RC.Fam Ob P)))
    ambient = contr-≃ (Π-fib λ Ob → Π-fib λ Ob' → Π-fib λ P → ≃-sym liftE)
                      (famComp-contr (suc (suc (suc n))))

-- Ax∞.
Ax∞-thm : (n : ℕ) → isContr (Partial' n)
Ax∞-thm zero    = tt₂ , λ _ → refl
Ax∞-thm (suc n) = Σ-contr (Ax∞-thm n) (oracle-contr n)
