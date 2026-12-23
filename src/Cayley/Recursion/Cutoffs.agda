{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Bounds on the hom-types, or on the length of composable words, make the
-- tower of structures stop at a finite level.
--
-- These are the consequences of the dimension theorem in the paper.
--
-- Recursion.TowerUniqueness proves, for every partial tower, that the top
-- cells over level-n structures are (n+1)-fold identity types in the
-- (n+3)-ary operations.  At the canonical tower this is the dimension
-- theorem, dim.  The same argument gives the fibres of restriction of homs
-- along any F : H → K: they are (n+2)-fold identity types in the (n+3)-ary
-- maps from H to K (restrict-fib).  Hence:
--
--   * truncation: if the hom-types of H are r-types (r ≥ 0), the top
--     cells are contractible from level r+1 on, and SC H ≃ S (r+1) H;
--     if those of K are r-types, Fun∞ F s t ≃ Hom (S r) F s_r t_r;
--   * bounded words: if H has no composable words longer than L+2,
--     Fun∞ F s t ≃ Hom (S L) F s_L t_L;
--   * small representatives: each S n H is essentially small.
--
-- The passage to the limit uses a general lemma about towers: a tower
-- whose maps are equivalences from stage N on has its stage N as limit.
------------------------------------------------------------------------

module Cayley.Recursion.Cutoffs where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Foundations.IteratedIdentity
open import Cayley.Recursion.UniformUniverse using (Fin ; fz ; last)
open import Cayley.Recursion.TowerUniqueness
open import Agda.Builtin.Nat using (_+_)
import Cayley.Recursion.Structures as Rec
import Cayley.Collage.HomSigma as HS

------------------------------------------------------------------------
-- Arithmetic.

+-zero : (n : ℕ) → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = ap suc (+-zero n)

+-suc : (m n : ℕ) → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = ap suc (+-suc m n)

-- Addition that moves one unit at a time to the right.
_⊕_ : ℕ → ℕ → ℕ
zero  ⊕ m = m
suc d ⊕ m = d ⊕ suc m

⊕-+ : (d m : ℕ) → d ⊕ m ≡ d + m
⊕-+ zero    m = refl
⊕-+ (suc d) m = ⊕-+ d (suc m) ∙ +-suc d m

------------------------------------------------------------------------
-- Truncation levels.  Lvl 0 is contractible, Lvl 1 is a proposition,
-- Lvl (r+2) is an r-type.

Lvl : ℕ → Set ℓ → Set ℓ
Lvl zero    A = isContr A
Lvl (suc n) A = (x y : A) → Lvl n (x ≡ y)

Lvl-≃ : (n : ℕ) {A : Set ℓ} {B : Set ℓ'} → A ≃ B → Lvl n B → Lvl n A
Lvl-≃ zero    e c   = contr-≃ e c
Lvl-≃ (suc n) e l x y = Lvl-≃ n (apE e) (l (fst e x) (fst e y))

Lvl-suc : (n : ℕ) {A : Set ℓ} → Lvl n A → Lvl (suc n) A
Lvl-suc zero    c x y = isContr-path c x y
Lvl-suc (suc n) l x y = Lvl-suc n (l x y)

Lvl-up : (j : ℕ) {a : ℕ} {A : Set ℓ} → Lvl a A → Lvl (a + j) A
Lvl-up zero    {a} {A} l = tr (λ k → Lvl k A) (sym (+-zero a)) l
Lvl-up (suc j) {a} {A} l = tr (λ k → Lvl k A) (sym (+-suc a j)) (Lvl-suc (a + j) (Lvl-up j l))

Lvl-Π : (n : ℕ) {A : Set ℓ} {B : A → Set ℓ'} → ((a : A) → Lvl n (B a)) → Lvl n ((a : A) → B a)
Lvl-Π zero    c = (λ a → fst (c a)) , λ φ → funext (λ a → snd (c a) (φ a))
Lvl-Π (suc n) l f g = Lvl-≃ n happlyE (Lvl-Π n (λ a → l a (f a) (g a)))

Lvl1→isProp : {A : Set ℓ} → Lvl 1 A → isProp A
Lvl1→isProp l x y = fst (l x y)

-- An iterated identity type in a type of level d+m has level m.
D-Lvl : (d m : ℕ) {A T : Set₁} → D d A T → Lvl (d ⊕ m) A → Lvl m T
D-Lvl zero    m (up e)              l = Lvl-≃ m e l
D-Lvl (suc d) m (B , w , x , y , e) l = Lvl-≃ m e (D-Lvl d (suc m) w l x y)

D-Lvl+ : (d m : ℕ) {A T : Set₁} → D d A T → Lvl (d + m) A → Lvl m T
D-Lvl+ d m {A} w l = D-Lvl d m w (tr (λ k → Lvl k A) (sym (⊕-+ d m)) l)

------------------------------------------------------------------------
-- Maps with contractible fibres are equivalences.

contr-fib→isEquiv : {A : Set ℓ} {B : Set ℓ'} (f : A → B)
                  → ((b : B) → isContr (fib f b)) → isEquiv f
contr-fib→isEquiv f c =
  qinv→isEquiv (λ b → fst (fst (c b)))
    (λ a → ap fst (snd (c (f a)) (a , refl)))
    (λ b → snd (fst (c b)))

tr₂-isEquiv : {A : Set ℓ} {B : Set ℓ'} (P : A → B → Set ℓ'')
              {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b') → isEquiv (tr₂ P p q)
tr₂-isEquiv P refl refl = qinv→isEquiv id (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Towers and their limits.

Lim : (X : ℕ → Set ℓ) → ((n : ℕ) → X (suc n) → X n) → Set ℓ
Lim X f = Σ ((n : ℕ) → X n) (λ x → (n : ℕ) → f n (x (suc n)) ≡ x n)

consℕ : {B : ℕ → Set ℓ} → B 0 → ((n : ℕ) → B (suc n)) → (n : ℕ) → B n
consℕ b φ zero    = b
consℕ b φ (suc n) = φ n

ℕ-split : {B : ℕ → Set ℓ} → ((n : ℕ) → B n) ≃ (B 0 × ((n : ℕ) → B (suc n)))
ℕ-split {B = B} =
    (λ φ → φ 0 , λ n → φ (suc n))
  , qinv→isEquiv (λ { (b , φ) → consℕ {B = B} b φ })
      (λ φ → funext (λ { zero → refl ; (suc n) → refl }))
      (λ _ → refl)

-- Dropping the first stage.
shiftE : (X : ℕ → Set ℓ) (f : (n : ℕ) → X (suc n) → X n)
       → Lim X f ≃ Lim (λ n → X (suc n)) (λ n → f (suc n))
shiftE X f =
    ≃-sym (Σ-base (≃-sym (ℕ-split {B = X})) R)
  ● Σ-fib (λ x0x' → ℕ-split {B = λ n → f n (cX x0x' (suc n)) ≡ cX x0x' n})
  ● ( (λ { ((x0 , x') , p , q) → x' , x0 , p , q })
    , qinv→isEquiv (λ { (x' , x0 , p , q) → (x0 , x') , p , q }) (λ _ → refl) (λ _ → refl))
  ● Σ-fib (λ x' → Σ-singl-r {P = λ _ → (n : ℕ) → f (suc n) (x' (suc n)) ≡ x' n}
                            (f 0 (x' 0)))
  where
    R : ((n : ℕ) → X n) → Set _
    R x = (n : ℕ) → f n (x (suc n)) ≡ x n

    cX : X 0 × ((n : ℕ) → X (suc n)) → (n : ℕ) → X n
    cX (x0 , x') = consℕ {B = X} x0 x'

-- A constant tower with identity maps has its stage as limit.
module _ {A : Set ℓ} where

  private
    chain : (y : ℕ → A) (a : A) → y 0 ≡ a → ((n : ℕ) → y (suc n) ≡ y n)
          → (n : ℕ) → y n ≡ a
    chain y a p q zero    = p
    chain y a p q (suc n) = q n ∙ chain y a p q n

    cancel₁ : {x y z : A} (u : x ≡ z) (v : y ≡ z) → (u ∙ sym v) ∙ v ≡ u
    cancel₁ u refl = ap (λ w → w ∙ refl) (∙-unitʳ u) ∙ ∙-unitʳ u

    cancel₂ : {x y z : A} (u : x ≡ y) (v : y ≡ z) → (u ∙ v) ∙ sym v ≡ u
    cancel₂ u refl = ap (λ w → w ∙ refl) (∙-unitʳ u) ∙ ∙-unitʳ u

    chainE : (y : ℕ → A) (a : A)
           → ((y 0 ≡ a) × ((n : ℕ) → y (suc n) ≡ y n)) ≃ ((n : ℕ) → y n ≡ a)
    chainE y a =
        (λ { (p , q) → chain y a p q })
      , qinv→isEquiv (λ e → e 0 , λ n → e (suc n) ∙ sym (e n))
          (λ { (p , q) → ap (λ q' → p , q') (funext (λ n → cancel₂ (q n) (chain y a p q n))) })
          (λ e → funext (back e))
      where
        back : (e : (n : ℕ) → y n ≡ a) (n : ℕ)
             → chain y a (e 0) (λ n → e (suc n) ∙ sym (e n)) n ≡ e n
        back e zero    = refl
        back e (suc n) = ap (λ w → (e (suc n) ∙ sym (e n)) ∙ w) (back e n)
                       ∙ cancel₁ (e (suc n)) (e n)

    T : A → Set ℓ
    T a = Σ (ℕ → A) (λ y → (y 0 ≡ a) × ((n : ℕ) → y (suc n) ≡ y n))

    T-contr : (a : A) → isContr (T a)
    T-contr a =
      contr-≃ (Σ-fib (λ y → chainE y a ● ≃-sym happlyE ● symE))
              (singl-contr (λ _ → a))

  constE : Lim (λ _ → A) (λ _ x → x) ≃ A
  constE =
      ≃-sym ( ( (λ { (a , y , p , q) → y , a , p , q })
              , qinv→isEquiv (λ { (y , a , p , q) → a , y , p , q }) (λ _ → refl) (λ _ → refl))
            ● Σ-fib (λ y → Σ-singl-r {P = λ _ → (n : ℕ) → y (suc n) ≡ y n} (y 0)))
    ● Σ-contr-fib T-contr

-- A tower whose maps are all equivalences has its first stage as limit.
allE : (X : ℕ → Set ℓ) (f : (n : ℕ) → X (suc n) → X n)
     → ((n : ℕ) → isEquiv (f n)) → Lim X f ≃ X 0
allE X f i =
    Σ-fib (λ x → Π-fib (λ n → apE (g n)))
  ● Σ-base (Π-fib g) (λ y → (n : ℕ) → y (suc n) ≡ y n)
  ● constE
  where
    g : (n : ℕ) → X n ≃ X 0
    g zero    = ≃-refl
    g (suc n) = (f n , i n) ● g n

-- A tower whose maps are equivalences from stage N on has stage N as limit.
stable : (N : ℕ) (X : ℕ → Set ℓ) (f : (n : ℕ) → X (suc n) → X n)
       → ((n : ℕ) → isEquiv (f (N + n))) → Lim X f ≃ X N
stable zero    X f i = allE X f i
stable (suc N) X f i = shiftE X f ● stable N (λ n → X (suc n)) (λ n → f (suc n)) i

------------------------------------------------------------------------
-- Small representatives.

small : Set₁ → Set₁
small T = Σ Set (λ T₀ → T ≃ Lift₁ T₀)

D-small : (d : ℕ) {A T : Set₁} → D d A T → small A → small T
D-small zero    (up e)              (A₀ , eA) = A₀ , e ● eA
D-small (suc d) (B , w , x , y , e) sA =
    (lower (fst eB x) ≡ lower (fst eB y))
  , e ● apE eB ● lift-pathE ● liftE
  where
    eB : B ≃ Lift₁ (fst (D-small d w sA))
    eB = snd (D-small d w sA)

------------------------------------------------------------------------
-- At a fixed type of objects.

module Cor (Ob : Set) where

  open Rec Ob
  open AtOb Ob using (Words; M; Op; opSec; HomD-Sec; Inv)
  open HS Ob using (Top-Σ)

  -- The dimension theorem, at the canonical tower.
  dim : (n : ℕ) {H : Graph} (s : S n H)
      → D (suc n) (Lift₁ (Op (suc (suc (suc n))) H)) (Top (Stage∞ n) s)
  dim n {H} s = inv-all n (canon n) Ob H s

  -- Fibres of restriction along any graph map.
  restrict-fib : (n : ℕ) (st : Stage) → Inv n st
               → {H K : Graph} (F : GMap H K)
                 {s : Str st H} {t : Top st s} {s' : Str st K} {t' : Top st s'}
                 (k : Hom (Str st) F s s')
               → D (suc (suc n)) (Lift₁ (M (suc (suc (suc n))) H K))
                   (Σ (Hom (λ G → Σ (Str st G) (Top st)) F (s , t) (s' , t'))
                      (λ h' → restrict fst h' ≡ k))
  restrict-fib n st I {H} {K} F {s} {t} {s'} {t'} k =
    D-≃r (suc (suc n)) e
      (lift-D (opSec (suc (suc (suc n))) F) (suc n) T (λ p → I (GIG F p) (fst k p)) _)
    where
      T : hProp → Set₁
      T p = Top st (fst k p)

      e : Σ (Hom (λ G → Σ (Str st G) (Top st)) F (s , t) (s' , t'))
            (λ h' → restrict fst h' ≡ k)
        ≃ Sec T _
      e = Top-Σ (λ G → Top st {G}) F {s} {t} {s'} {t'} k
        ● snd (HomD-Sec (λ G → Top st {G}) F k t t')

  -- At the canonical tower.
  resfib : (n : ℕ) {H K : Graph} (F : GMap H K)
           {s : S (suc n) H} {t : S (suc n) K} (k : Hom (S n) F (fst s) (fst t))
         → D (suc (suc n)) (Lift₁ (M (suc (suc (suc n))) H K))
             (fib (restrict {S = S (suc n)} {S' = S n} fst {F = F} {s = s} {t = t}) k)
  resfib n F {s} {t} k =
    restrict-fib n (Stage∞ n) (inv-all n (canon n) Ob) F {fst s} {snd s} {fst t} {snd t} k

  ----------------------------------------------------------------------
  -- Truncation.

  HomLvl : ℕ → Graph → Set
  HomLvl l H = (a b : Ob) → Lvl l (H a b)

  M-Lvl : (l k : ℕ) {H K : Graph} → HomLvl l K → Lvl l (Lift₁ (M k H K))
  M-Lvl l k hK =
    Lvl-≃ l (≃-sym liftE) (Lvl-Π l (λ x → Lvl-Π l (λ ws → hK (x fz) (x (last k)))))

  -- If the hom-types of H are r-types, the top cells are contractible
  -- from level r+1 on, and form a proposition at level r.
  Top-contr : (r : ℕ) {H : Graph} → HomLvl (suc (suc r)) H
            → (j : ℕ) (s : S (suc r + j) H) → isContr (Top (Stage∞ (suc r + j)) s)
  Top-contr r {H} hH j s =
    D-Lvl+ (suc (suc r + j)) 0 (dim (suc r + j) s)
      (tr (λ k → Lvl k (Lift₁ (Op (suc (suc (suc (suc r + j)))) H)))
          (sym (+-zero (suc (suc r + j))))
          (Lvl-up j {suc (suc r)} {Lift₁ (Op (suc (suc (suc (suc r + j)))) H)}
                  (M-Lvl (suc (suc r)) (suc (suc (suc (suc r + j)))) {H} {H} hH)))

  Top-prop : (r : ℕ) {H : Graph} → HomLvl (suc (suc r)) H
           → (s : S r H) → isProp (Top (Stage∞ r) s)
  Top-prop r {H} hH s =
    Lvl1→isProp (D-Lvl+ (suc r) 1 (dim r s)
      (tr (λ k → Lvl k (Lift₁ (Op (suc (suc (suc r))) H)))
          (sym (ap suc (+-suc r 0 ∙ ap suc (+-zero r))))
          (M-Lvl (suc (suc r)) (suc (suc (suc r))) {H} {H} hH)))

  -- So ∞-structures on such a graph are structures of level r+1.
  SC-trunc : (r : ℕ) {H : Graph} → HomLvl (suc (suc r)) H → SC H ≃ S (suc r) H
  SC-trunc r {H} hH =
    stable (suc r) (λ n → S n H) (λ n → fst)
      (λ j → snd (Σ-contr-fib (Top-contr r hH j)))

  -- Restriction along F is an equivalence where its fibres are contractible.
  res-equiv : (n : ℕ) {H K : Graph} (F : GMap H K) {s : S (suc n) H} {t : S (suc n) K}
            → Lvl (suc (suc n)) (Lift₁ (M (suc (suc (suc n))) H K))
            → isEquiv (restrict {S = S (suc n)} {S' = S n} fst {F = F} {s = s} {t = t})
  res-equiv n {H} {K} F l =
    contr-fib→isEquiv _ (λ k → D-Lvl+ (suc (suc n)) 0 (resfib n F k)
                                   (tr (λ m → Lvl m (Lift₁ (M (suc (suc (suc n))) H K)))
                                       (sym (+-zero (suc (suc n)))) l))

  -- The tower of ∞-functor data, and its maps.
  FunMap : {H K : Graph} (F : GMap H K) (s : SC H) (t : SC K) (n : ℕ)
         → Hom (S (suc n)) F (fst s (suc n)) (fst t (suc n)) → Hom (S n) F (fst s n) (fst t n)
  FunMap F (s , cs) (t , ct) n h = tr₂ (Hom (S n) F) (cs n) (ct n) (restrict fst h)

  Fun∞-stable : {H K : Graph} (F : GMap H K) (s : SC H) (t : SC K) (N : ℕ)
              → ((j : ℕ) → Lvl (suc (suc (N + j))) (Lift₁ (M (suc (suc (suc (N + j)))) H K)))
              → Fun∞ F s t ≃ Hom (S N) F (fst s N) (fst t N)
  Fun∞-stable {H} {K} F (s , cs) (t , ct) N c =
    stable N (λ n → Hom (S n) F (s n) (t n)) (FunMap F (s , cs) (t , ct))
      (λ j → snd ( (restrict fst , res-equiv (N + j) F (c j))
                 ● (tr₂ (Hom (S (N + j)) F) (cs (N + j)) (ct (N + j))
                   , tr₂-isEquiv (Hom (S (N + j)) F) (cs (N + j)) (ct (N + j)))))

  -- If the hom-types of K are r-types, ∞-functor data into K are
  -- determined at level r.
  Fun∞-trunc : (r : ℕ) {H K : Graph} (F : GMap H K) (s : SC H) (t : SC K)
             → HomLvl (suc (suc r)) K → Fun∞ F s t ≃ Hom (S r) F (fst s r) (fst t r)
  Fun∞-trunc r {H} {K} F s t hK =
    Fun∞-stable F s t r (λ j →
      Lvl-up j {suc (suc r)} {Lift₁ (M (suc (suc (suc (r + j)))) H K)}
             (M-Lvl (suc (suc r)) (suc (suc (suc (r + j)))) {H} {K} hK))

  ----------------------------------------------------------------------
  -- Bounded words.

  -- H has no composable words of length greater than L.
  NoLong : ℕ → Graph → Set
  NoLong L H = (j : ℕ) (x : Fin (suc (suc (L + j))) → Ob) → Words H (suc (L + j)) x → ⊥

  M-empty : (k : ℕ) {H K : Graph} → ((x : Fin (suc k) → Ob) → Words H k x → ⊥)
          → isContr (Lift₁ (M k H K))
  M-empty k e =
    contr-≃ (≃-sym liftE)
      ((λ x ws → ⊥-elim (e x ws)) , λ φ → funext λ x → funext λ ws → ⊥-elim (e x ws))

  -- If H has no words longer than L+2, ∞-functor data out of H are
  -- determined at level L.
  Fun∞-words : (L : ℕ) {H K : Graph} (F : GMap H K) (s : SC H) (t : SC K)
             → NoLong (suc (suc L)) H → Fun∞ F s t ≃ Hom (S L) F (fst s L) (fst t L)
  Fun∞-words L {H} {K} F s t nl =
    Fun∞-stable F s t L (λ j →
      Lvl-up (suc (suc (L + j))) {0} {Lift₁ (M (suc (suc (suc (L + j)))) H K)}
             (M-empty (suc (suc (suc (L + j)))) {H} {K} (nl j)))

  ----------------------------------------------------------------------
  -- Small representatives.

  S-small : (n : ℕ) (H : Graph) → small (S n H)
  S-small zero    H = Comp H , ≃-refl
  S-small (suc n) H =
      Σ A₀ (λ a → T₀ (lift a))
    , ≃-sym (Σ-base (≃-sym eA) (Top (Stage∞ n)))
    ● Σ-fib (λ a → snd (D-small (suc n) (dim n (inv eA a))
                         (Op (suc (suc (suc n))) H , ≃-refl)))
    ● ( (λ { (a , t) → lift (lower a , lower t) })
      , qinv→isEquiv (λ { (lift (a , t)) → lift a , lift t }) (λ _ → refl) (λ _ → refl))
    where
      A₀ : Set
      A₀ = fst (S-small n H)

      eA : S n H ≃ Lift₁ A₀
      eA = snd (S-small n H)

      T₀ : Lift₁ A₀ → Set
      T₀ a = fst (D-small (suc n) (dim n (inv eA a)) (Op (suc (suc (suc n))) H , ≃-refl))
