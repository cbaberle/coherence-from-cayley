{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every cell type, the evaluation relation is a one-to-one correspondence
-- between relational cells and families of translated cells.
--
-- The proof peels off the word of the cell type one letter at a time, and
-- ends at the body, which is an identity tower (Evaluation.IdentityTowers).
--
--   * RFam r: the parameters of Fam in Evaluation.IdentityTowers, as a
--     record, a family of evidence rooted at r (over the worlds (y , w) of
--     r, whose Ω world is w); CorrR G A is Fam.CorrA.  BFam: a family over
--     the base worlds y alone; CorrB F A is Corr of
--     Evaluation.Correspondences over y, with EA and Qx of
--     Evaluation.IdentityTowers.
--   * Step: the layer Πo (Π (hom oz (oso r)) X).  stepFam G x₁ h₁ is the
--     family rooted at the new object x₁: the relational object is refl,
--     the strict letter is L m h₁ along ⟦ r ⟧oᴿ (hcan), the old root's
--     world is the strict letter at the new root's Ω world ŵx (iOld), with
--     Ω lift refl along ωr (ȟc), the translated world of x₁ is ŵx along
--     EvW (woPt), and the translated letter with its evidence is the
--     canonical point of the hom relation (evHomPt, through EvO r).  The
--     source point is matched through E on reflᶠ in pointwise lemmas
--     (stepE, stepEv, stepVal).
--     stepLayer: the correspondence at X for every (x₁ , h₁) gives it at
--     the layer.  The relational side, the translated side and the
--     relation are each carried along equivalences whose forward maps are
--     evaluations at these canonical points (Π-singl, Π-contr-at, contr₂),
--     so that the contracted relation is the next family's on the nose:
--       - per world (perI, perIB): the relational object and letter, the
--         translated world and the letter's translated value (one-to-one
--         with its Ω lift, evHomOTO);
--       - over the worlds: the old root's world with the letter's Ω lift
--         (outerSingl, along ωr), and on the translated side with the
--         letter's translated value (OTO-Σcontr);
--     then isOTO-Π over (x₁ , h₁) and OTO-back.
--   * Base: the layer ΠW zero X, from a base family to the family rooted
--     at a (baseFam), contracting per world the relational objects and
--     letters, the translated worlds of a b c, (ŵc , ǧ), (ŵb , f̌), and the
--     translated letters (perY, perYB).
--   * AllW n F P: P at every rooted family of a word of length n, by
--     recursion on n (ΠW (suc n) X = ΠW n (Πo (Π hom X))); evalW threads
--     the layers through it, and evalCell starts from CorrTw in
--     Evaluation.IdentityTowers at the body.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.CellTypes where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (module Omega)
open import Cayley.Correctness.Evaluation.EvaluationRelation
open import Cayley.Correctness.Translation.Words
open import Cayley.Foundations.Prelude using (_≃_ ; ≃-sym ; _●_ ; isEquiv ; qinv→isEquiv ; isContr ; singl-contr
                                 ; funext ; _∙_ ; sym ; ap ; apd ; tr ; ∙-invˡ)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; Σ-contr-fib ; Π-fib ; Π-base)
open import Cayley.Correctness.Evaluation.Correspondences using (isOTO ; Corr ; QΠ ; contr-≃ ; uncurryE)
open import Cayley.Correctness.Evaluation.IdentityTowers using (≡ᶠ→≃ ; EA ; Qx ; module Fam)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
import Cayley.Recursion.Step as RCo

------------------------------------------------------------------------
-- Generic lemmas.

-- Left-based singletons are contractible.
singl-contr' : {A : Set} (a : A) → isContr (Σ A (λ x → x ≡ a))
singl-contr' a = (a , refl) , λ { (x , refl) → refl }

-- A Π over a based path space is its value at the base point.
Π-singl : {A : Set} {a : A} {P : (x : A) → a ≡ x → Set} → ((x : A) (p : a ≡ x) → P x p) ≃ P a refl
Π-singl {a = a} {P} =
  (λ k → k a refl) , qinv→isEquiv (λ u x p → J' u p) (λ k → funext (λ x → funext (λ p → back k p))) (λ _ → refl)
  where
    J' : P a refl → {x : _} (p : a ≡ x) → P x p
    J' u refl = u
    back : (k : (x : _) (p : a ≡ x) → P x p) {x : _} (p : a ≡ x) → J' (k a refl) p ≡ k x p
    back k refl = refl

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
contr₂ h u v = uncurryE ● Π-contr-at h (u , v)

-- Exchanging two independent binders.
Π-swap : {A B : Set} {C : A → B → Set} → ((a : A) (b : B) → C a b) ≃ ((b : B) (a : A) → C a b)
Π-swap = (λ k b a → k a b) , qinv→isEquiv (λ k a b → k b a) (λ _ → refl) (λ _ → refl)

-- Currying, from the uncurried side.
curryE : {A : Set} {B : A → Set} {Ψ : Σ A B → Set} → ((i : Σ A B) → Ψ i) ≃ ((a : A) (b : B a) → Ψ (a , b))
curryE = (λ k a b → k (a , b)) , qinv→isEquiv (λ k i → k (fst i) (snd i)) (λ _ → refl) (λ _ → refl)

-- Moving a base world and its fibre inward, past a new object, its
-- letter and its Ω world.
perm1 : {Y : Set} {Wt : Y → Set} {X₁ : Set} {A₂ : X₁ → Set} {A₃ : Y → X₁ → Set}
        {Z : (y : Y) → Wt y → (x₁ : X₁) → A₂ x₁ → A₃ y x₁ → Set}
        {Ψ : (y : Y) (w : Wt y) (x₁ : X₁) (h₁ : A₂ x₁) (ô₂ : A₃ y x₁) → Z y w x₁ h₁ ô₂ → Set}
      → ((y : Y) (w : Wt y) (x₁ : X₁) (h₁ : A₂ x₁) (ô₂ : A₃ y x₁) (z : Z y w x₁ h₁ ô₂) → Ψ y w x₁ h₁ ô₂ z)
        ≃ ((x₁ : X₁) (h₁ : A₂ x₁) (y : Y) (ô₂ : A₃ y x₁) (w : Wt y) (z : Z y w x₁ h₁ ô₂) → Ψ y w x₁ h₁ ô₂ z)
perm1 = (λ k x₁ h₁ y ô₂ w z → k y w x₁ h₁ ô₂ z) , qinv→isEquiv (λ k y w x₁ h₁ ô₂ z → k x₁ h₁ y ô₂ w z) (λ _ → refl) (λ _ → refl)

-- Products of contractible types.
Π-isContr : {K : Set} {P : K → Set} → ((k : K) → isContr (P k)) → isContr ((k : K) → P k)
Π-isContr c = (λ k → fst (c k)) , λ f → funext (λ k → snd (c k) (f k))

-- One-to-one relations are closed under products.
isOTO-Π : {K : Set} {A B : K → Set} {C : (k : K) → A k → B k → Set}
        → ((k : K) → isOTO (C k)) → isOTO (λ (f : (k : K) → A k) (g : (k : K) → B k) → (k : K) → C k (f k) (g k))
isOTO-Π {K} {A} {B} {C} o =
    (λ f → contr-≃ (ΠΣ (λ k b → C k (f k) b)) (Π-isContr (λ k → fst (o k) (f k))))
  , (λ g → contr-≃ (ΠΣ (λ k a → C k a (g k))) (Π-isContr (λ k → snd (o k) (g k))))
  where
    ΠΣ : {S : K → Set} (R : (k : K) → S k → Set) → Σ ((k : K) → S k) (λ s → (k : K) → R k (s k)) ≃ ((k : K) → Σ (S k) (R k))
    ΠΣ R = (λ s k → fst s k , snd s k) , qinv→isEquiv (λ t → (λ k → fst (t k)) , (λ k → snd (t k))) (λ _ → refl) (λ _ → refl)

-- One-to-one relations along equivalences of both sides.
OTO-back : {A A' B B' : Set} {C : A → B → Set} {C' : A' → B' → Set} → isOTO C'
         → (eA : A ≃ A') (eB : B ≃ B') → ((a : A) (b : B) → C a b ≃ C' (fst eA a) (fst eB b)) → isOTO C
OTO-back {A} {A'} {B} {B'} {C} {C'} (l , r) eA eB eC = l' , r'
  where
    l' : (a : A) → isContr (Σ B (C a))
    l' a = contr-≃ (Σ-fib (eC a) ● Σ-base eB (C' (fst eA a))) (l (fst eA a))
    r' : (b : B) → isContr (Σ A (λ a → C a b))
    r' b = contr-≃ (Σ-fib (λ a → eC a b) ● Σ-base eA (λ a' → C' a' (fst eB b))) (r (fst eB b))

-- A Σ whose fibres are one-to-one with those of a contractible Σ.
OTO-Σcontr : {W : Set} {Ȟ Ĥ : W → Set} (C : (w : W) → Ȟ w → Ĥ w → Set)
           → ((w : W) → isOTO (C w)) → isContr (Σ W Ȟ) → isContr (Σ W Ĥ)
OTO-Σcontr {W} {Ȟ} {Ĥ} C o c =
  contr-≃ (Σ-fib (λ w → ≃-sym (Σ-contr-fib (λ ĥ → snd (o w) ĥ)) ● sw w ● Σ-contr-fib (λ ȟ → fst (o w) ȟ))) c
  where
    sw : (w : W) → Σ (Ĥ w) (λ ĥ → Σ (Ȟ w) (λ ȟ → C w ȟ ĥ)) ≃ Σ (Ȟ w) (λ ȟ → Σ (Ĥ w) (λ ĥ → C w ȟ ĥ))
    sw w = (λ t → fst (snd t) , fst t , snd (snd t)) , qinv→isEquiv (λ t → fst (snd t) , fst t , snd (snd t)) (λ _ → refl) (λ _ → refl)

-- Based singletons along an outer equation of the base.
outerSingl : {W : Set} (v : W) (Ψ : W → W) (eq : (w : W) → Ψ w ≡ᶠ w) → isContr (Σ W (λ w → v ≡ Ψ w))
outerSingl v Ψ eq = contr-≃ (Σ-fib (λ w → ≡ᶠ→≃ (apᶠ (λ z → v ≡ z) (eq w)))) (singl-contr v)

outerPt : {W : Set} (v : W) (Ψ : W → W) (eq : (w : W) → Ψ w ≡ᶠ w) → v ≡ Ψ v
outerPt v Ψ eq = coeᶠ (apᶠ (λ z → v ≡ z) (symᶠ (eq v))) refl

------------------------------------------------------------------------

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → RCo.L Ob m a c (m a b c g f)
              ≡ RCo.famcomp Ob (RCo.YonP Ob H) a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f)) where

  open RelModel {Ob} H (RCo.Yon Ob H) m (RCo.famcomp Ob (RCo.YonP Ob H)) (RCo.L Ob m) φ

  ----------------------------------------------------------------------
  -- Families of evidence.

  -- Rooted at r: Evaluation.IdentityTowers.Fam's parameters.
  record RFam {Γ : Con} (r : Obj Γ) : SSet where
    constructor rfam
    field
      x  : I₁.⟦ Γ ⟧C
      γ₂ : I₂.⟦ Γ ⟧C
      γᵣ : ⟦ Γ ⟧Cᴿ x γ₂
      δ  : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂)) → I₁.⟦ 𝒞C Γ ⟧C
      E  : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → I₁.⟦ 𝒞p Γ ⟧S (δ i) ≡ᶠ x
      ω  : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → Omega.ΩC H (fst i) Γ γ₂
      e  : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂)))
         → EvC H m φ (fst i) Γ (δ i) γ₂ (coeCᴿ H m φ (fst i) (symᶠ (E i)) γᵣ) (ω i)
      ωr : (i : Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))) → Omega.Ωo H (fst i) r (ω i) ≡ᶠ snd i

  CorrR : {Γ : Con} {r : Obj Γ} → RFam r → Ty Γ → Set
  CorrR {Γ} {r} G A = Fam.CorrA H m φ r x γ₂ γᵣ δ E ω e ωr A
    where open RFam G

  -- Over the base worlds alone.
  record BFam (Γ : Con) : SSet where
    constructor bfam
    field
      x  : I₁.⟦ Γ ⟧C
      γ₂ : I₂.⟦ Γ ⟧C
      γᵣ : ⟦ Γ ⟧Cᴿ x γ₂
      δ  : Ob → I₁.⟦ 𝒞C Γ ⟧C
      E  : (y : Ob) → I₁.⟦ 𝒞p Γ ⟧S (δ y) ≡ᶠ x
      ω  : (y : Ob) → Omega.ΩC H y Γ γ₂
      e  : (y : Ob) → EvC H m φ y Γ (δ y) γ₂ (coeCᴿ H m φ y (symᶠ (E y)) γᵣ) (ω y)

  CorrB : {Γ : Con} → BFam Γ → Ty Γ → Set
  CorrB {Γ} F A = Corr {I = Ob} (⟦ A ⟧Tᴿ γᵣ) (λ y → Omega.ΩT H y A (ω y))
                       (λ y a₁ → I₁.⟦ 𝒞T A ⟧T (δ y , coeᶠ (EA H m φ y A (E y)) a₁))
                       (λ y → Qx H m φ y A (E y) (e y))
    where open BFam F

  ----------------------------------------------------------------------
  -- The pieces that are contracted.

  -- A source world agreeing with an Ω world.
  woPt : {Y y o : Ob} (py : Y ≡ y) (ô₂ : H y o) → Σ (H Y o) (λ ô₁ → WO {H = H} py refl ô₁ ô₂)
  woPt refl ô₂ = ô₂ , refl

  woContr : {Y y o : Ob} (py : Y ≡ y) (ô₂ : H y o) → isContr (Σ (H Y o) (λ ô₁ → WO {H = H} py refl ô₁ ô₂))
  woContr refl ô₂ = singl-contr' ô₂

  woE : {Y y o : Ob} (py : Y ≡ y) → H y o ≃ H Y o
  woE py = (λ ô₂ → fst (woPt py ô₂)) , woEq py
    where
      woEq : {Y y o : Ob} (py : Y ≡ y) → isEquiv {A = H y o} (λ ô₂ → fst (woPt py ô₂))
      woEq refl = qinv→isEquiv (λ z → z) (λ _ → refl) (λ _ → refl)

  -- The canonical strict letter over a relational object path.
  hcan : {o R₁ R₂ : Ob} (pr : R₁ ≡ R₂) (h₁ : H o R₁) → Σ (RCo.Yon Ob H o R₂) (homR refl pr h₁)
  hcan refl h₁ = RCo.L Ob m _ _ h₁ , refl

  hcanContr : {o R₁ R₂ : Ob} (pr : R₁ ≡ R₂) (h₁ : H o R₁) → isContr (Σ (RCo.Yon Ob H o R₂) (homR refl pr h₁))
  hcanContr refl h₁ = singl-contr (RCo.L Ob m _ _ h₁)

  -- The evaluation relation at hom is one-to-one between Ω lifts and
  -- translated values, with a canonical translated value at each lift.
  evHomPt : (y : Ob) {a₁ b₁ a' b' a₂ b₂ y₁ : Ob} (eA : a₁ ≡ᶠ a') (eB : b₁ ≡ᶠ b') (Eh : H a₁ b₁ ≡ᶠ H a' b')
            {u₁ : H a₁ b₁} (ŵa : H y₁ a') (ŵb : H y₁ b') (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂)
            {u₂ : RCo.Yon Ob H a₂ b₂} (uᵣ : homR pa pb u₁ u₂) (py : y₁ ≡ y) (ŵa₂ : H y a₂) (ŵb₂ : H y b₂)
            (qa : WO3 {H = H} eA py pa ŵa ŵa₂) (qb : WO3 {H = H} eB py pb ŵb ŵb₂) (ǔ : u₂ y ŵa₂ ≡ ŵb₂)
          → Σ (m y₁ a' b' (coeᶠ Eh u₁) ŵa ≡ ŵb) (λ û → EvHomΩ H m φ y eA eB Eh ŵa ŵb û pa pb uᵣ py ŵa₂ ŵb₂ qa qb ǔ)
  evHomPt y reflᶠ reflᶠ reflᶠ ŵa ŵb refl refl refl refl _ _ refl refl ǔ = ǔ , refl

  evHomOTO : (y : Ob) {a₁ b₁ a' b' a₂ b₂ y₁ : Ob} (eA : a₁ ≡ᶠ a') (eB : b₁ ≡ᶠ b') (Eh : H a₁ b₁ ≡ᶠ H a' b')
             {u₁ : H a₁ b₁} (ŵa : H y₁ a') (ŵb : H y₁ b') (pa : a₁ ≡ a₂) (pb : b₁ ≡ b₂)
             {u₂ : RCo.Yon Ob H a₂ b₂} (uᵣ : homR pa pb u₁ u₂) (py : y₁ ≡ y) (ŵa₂ : H y a₂) (ŵb₂ : H y b₂)
             (qa : WO3 {H = H} eA py pa ŵa ŵa₂) (qb : WO3 {H = H} eB py pb ŵb ŵb₂)
           → isOTO (λ (ǔ : u₂ y ŵa₂ ≡ ŵb₂) (û : m y₁ a' b' (coeᶠ Eh u₁) ŵa ≡ ŵb)
                      → EvHomΩ H m φ y eA eB Eh ŵa ŵb û pa pb uᵣ py ŵa₂ ŵb₂ qa qb ǔ)
  evHomOTO y reflᶠ reflᶠ reflᶠ ŵa ŵb refl refl refl refl _ _ refl refl = (λ ǔ → singl-contr ǔ) , (λ û → singl-contr' û)

  ----------------------------------------------------------------------
  -- The step layer: Πo (Π (hom oz (oso r)) X), a new object x₁ and a
  -- letter h₁ : x₁ → r.

  module Step {Γ : Con} (r : Obj Γ) where

    Γ⁺ : Con
    Γ⁺ = Γ ▷o ▷ hom oz (oso r)

    -- The canonical strict letter and its relation.
    h₂c : {x : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂) {x₁ : Ob} (h₁ : H x₁ (I₁.⟦ r ⟧o x))
        → RCo.Yon Ob H x₁ (I₂.⟦ r ⟧o γ₂)
    h₂c γᵣ h₁ = fst (hcan (⟦ r ⟧oᴿ γᵣ) h₁)

    hᵣc : {x : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂) {x₁ : Ob} (h₁ : H x₁ (I₁.⟦ r ⟧o x))
        → homR refl (⟦ r ⟧oᴿ γᵣ) h₁ (h₂c γᵣ h₁)
    hᵣc γᵣ h₁ = snd (hcan (⟦ r ⟧oᴿ γᵣ) h₁)

    -- The new relational point.
    γᵣ⁺ : {x : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂) {x₁ : Ob} (h₁ : H x₁ (I₁.⟦ r ⟧o x))
        → ⟦ Γ⁺ ⟧Cᴿ ((x , x₁) , h₁) ((γ₂ , x₁) , h₂c γᵣ h₁)
    γᵣ⁺ γᵣ h₁ = (γᵣ , refl) , hᵣc γᵣ h₁

    -- The source letter, read at the translated point's projection.
    hE : (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) (x₁ : Ob)
       → H x₁ (I₁.⟦ r ⟧o x) ≡ᶠ H x₁ (I₁.⟦ r ⟧o (I₁.⟦ 𝒞p Γ ⟧S δ))
    hE δ E x₁ = apᶠ (λ z → H x₁ (I₁.⟦ r ⟧o z)) (symᶠ E)

    -- The translated letter's type.
    Ĥ : (δ : I₁.⟦ 𝒞C Γ ⟧C) (x₁ : Ob) (ô : H (I₁.⟦ 𝒞y Γ ⟧o δ) x₁) (a₁ : H x₁ (I₁.⟦ r ⟧o (I₁.⟦ 𝒞p Γ ⟧S δ))) → Set
    Ĥ δ x₁ ô a₁ = I₁.⟦ 𝒞T (hom oz (oso r)) ⟧T (((δ , x₁) , ô) , a₁)

    -- The translated world of the new object.
    ôc : (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : Omega.ΩC H y Γ γ₂}
         (e : EvC H m φ y Γ δ γ₂ γᵣ ω) {x₁ : Ob} (ô₂ : H y x₁) → H (I₁.⟦ 𝒞y Γ ⟧o δ) x₁
    ôc y δ {γ₂} {γᵣ} {ω} e ô₂ = fst (woPt (EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e) ô₂)

    module _ (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} where

      -- The evidence relation at the new letter, with the source point
      -- along E.
      stepEvHom : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
                  (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
                → h₂c γᵣ h₁ y ô₂ ≡ Omega.Ωo H y r ω → Ĥ δ x₁ (ôc y δ e ô₂) (coeᶠ (hE δ E x₁) h₁) → Set
      stepEvHom reflᶠ {γ₂} {γᵣ} {ω} e x₁ h₁ ô₂ ȟ ĥ =
        EvT H m φ y (hom oz (oso r)) {(δ , x₁) , ôc y δ e ô₂} {γ₂ , x₁} {γᵣ , refl} {ω , ô₂}
            (e , snd (woPt (EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e) ô₂)) {h₁} {h₂c γᵣ h₁} (hᵣc γᵣ h₁) ȟ ĥ

      stepPt : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
               (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
               (ȟ : h₂c γᵣ h₁ y ô₂ ≡ Omega.Ωo H y r ω)
             → Σ (Ĥ δ x₁ (ôc y δ e ô₂) (coeᶠ (hE δ E x₁) h₁)) (stepEvHom E e x₁ h₁ ô₂ ȟ)
      stepPt reflᶠ {γ₂} {γᵣ} {ω} e x₁ h₁ ô₂ ȟ =
        evHomPt y _ _ _ _ _ refl (⟦ r ⟧oᴿ γᵣ) (hᵣc γᵣ h₁) (EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e) ô₂ (Omega.Ωo H y r ω) _ _ ȟ

      stepEvOTO : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
                  (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
                → isOTO (stepEvHom E e x₁ h₁ ô₂)
      stepEvOTO reflᶠ {γ₂} {γᵣ} {ω} e x₁ h₁ ô₂ =
        evHomOTO y _ _ _ _ _ refl (⟦ r ⟧oᴿ γᵣ) (hᵣc γᵣ h₁) (EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e) ô₂ (Omega.Ωo H y r ω) _ _

      -- The new source point's projection.
      stepE : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x))
            → _≡ᶠ_ {A = I₁.⟦ Γ⁺ ⟧C} ((I₁.⟦ 𝒞p Γ ⟧S δ , x₁) , coeᶠ (hE δ E x₁) h₁) ((x , x₁) , h₁)
      stepE reflᶠ x₁ h₁ = reflᶠ

      -- The new translated point and its evidence.
      stepδ : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
              (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
            → Ĥ δ x₁ (ôc y δ e ô₂) (coeᶠ (hE δ E x₁) h₁) → I₁.⟦ 𝒞C Γ⁺ ⟧C
      stepδ E e x₁ h₁ ô₂ ĥ = (((δ , x₁) , ôc y δ e ô₂) , coeᶠ (hE δ E x₁) h₁) , ĥ

      stepEv : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
               (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
               (ȟ : h₂c γᵣ h₁ y ô₂ ≡ Omega.Ωo H y r ω) (ĥ : Ĥ δ x₁ (ôc y δ e ô₂) (coeᶠ (hE δ E x₁) h₁))
             → stepEvHom E e x₁ h₁ ô₂ ȟ ĥ
             → EvC H m φ y Γ⁺ (stepδ E e x₁ h₁ ô₂ ĥ) ((γ₂ , x₁) , h₂c γᵣ h₁)
                   (coeCᴿ H m φ y {Γ⁺} (symᶠ (stepE E x₁ h₁)) (γᵣ⁺ γᵣ h₁)) ((ω , ô₂) , ȟ)
      stepEv reflᶠ {γ₂} {γᵣ} {ω} e x₁ h₁ ô₂ ȟ ĥ ev = (e , snd (woPt (EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e) ô₂)) , ev

      -- At the canonical translated letter over an Ω lift.
      stepδ' : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
               (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
             → h₂c γᵣ h₁ y ô₂ ≡ Omega.Ωo H y r ω → I₁.⟦ 𝒞C Γ⁺ ⟧C
      stepδ' E e x₁ h₁ ô₂ ȟ = stepδ E e x₁ h₁ ô₂ (fst (stepPt E e x₁ h₁ ô₂ ȟ))

      stepEv' : (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
                (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁)
                (ȟ : h₂c γᵣ h₁ y ô₂ ≡ Omega.Ωo H y r ω)
              → EvC H m φ y Γ⁺ (stepδ' E e x₁ h₁ ô₂ ȟ) ((γ₂ , x₁) , h₂c γᵣ h₁)
                    (coeCᴿ H m φ y {Γ⁺} (symᶠ (stepE E x₁ h₁)) (γᵣ⁺ γᵣ h₁)) ((ω , ô₂) , ȟ)
      stepEv' E e x₁ h₁ ô₂ ȟ = stepEv E e x₁ h₁ ô₂ ȟ (fst (stepPt E e x₁ h₁ ô₂ ȟ)) (snd (stepPt E e x₁ h₁ ô₂ ȟ))

    -- The value at the new letter, read along the two outer equations.
    valEq : (X : Ty Γ⁺) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
            (f₁ : I₁.⟦ Πo (Π (hom oz (oso r)) X) ⟧T x) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x))
          → _≡ᶠ_ {A = I₁.⟦ X ⟧T ((I₁.⟦ 𝒞p Γ ⟧S δ , x₁) , coeᶠ (hE δ E x₁) h₁)}
                 (coeᶠ (EA H m φ y (Πo (Π (hom oz (oso r)) X)) {δ} E) f₁ x₁ (coeᶠ (hE δ E x₁) h₁))
                 (coeᶠ (apᶠ I₁.⟦ X ⟧T (symᶠ (stepE y δ E x₁ h₁))) (f₁ x₁ h₁))
    valEq X y δ reflᶠ f₁ x₁ h₁ = reflᶠ

    stepVal : (X : Ty Γ⁺) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
              (f₁ : I₁.⟦ Πo (Π (hom oz (oso r)) X) ⟧T x) (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x))
              (ô : H (I₁.⟦ 𝒞y Γ ⟧o δ) x₁) (ĥ : Ĥ δ x₁ ô (coeᶠ (hE δ E x₁) h₁))
            → I₁.⟦ 𝒞T X ⟧T (((((δ , x₁) , ô) , coeᶠ (hE δ E x₁) h₁) , ĥ)
                            , coeᶠ (EA H m φ y (Πo (Π (hom oz (oso r)) X)) {δ} E) f₁ x₁ (coeᶠ (hE δ E x₁) h₁))
              ≡ᶠ I₁.⟦ 𝒞T X ⟧T (((((δ , x₁) , ô) , coeᶠ (hE δ E x₁) h₁) , ĥ)
                               , coeᶠ (apᶠ I₁.⟦ X ⟧T (symᶠ (stepE y δ E x₁ h₁))) (f₁ x₁ h₁))
    stepVal X y δ E f₁ x₁ h₁ ô ĥ =
      apᶠ (λ z → I₁.⟦ 𝒞T X ⟧T (((((δ , x₁) , ô) , coeᶠ (hE δ E x₁) h₁) , ĥ) , z)) (valEq X y δ E f₁ x₁ h₁)

    -- The step's evaluation relation at one world, its relational object
    -- and letter, the translated world of the new object and the new
    -- letter's translated value contracted; the new object, its letter,
    -- its Ω world and the letter's Ω lift remain.
    perI : (X : Ty Γ⁺) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
           {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
           (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
           (f₁ : I₁.⟦ Πo (Π (hom oz (oso r)) X) ⟧T x) (f₂ : I₂.⟦ Πo (Π (hom oz (oso r)) X) ⟧T γ₂)
           (fᵣ : ⟦ Πo (Π (hom oz (oso r)) X) ⟧Tᴿ γᵣ f₁ f₂) (f̌ : Omega.ΩT H y (Πo (Π (hom oz (oso r)) X)) ω f₂)
           (f̂ : I₁.⟦ 𝒞T (Πo (Π (hom oz (oso r)) X)) ⟧T (δ , coeᶠ (EA H m φ y (Πo (Π (hom oz (oso r)) X)) E) f₁))
         → Qx H m φ y (Πo (Π (hom oz (oso r)) X)) E e f₁ f₂ fᵣ f̌ f̂
           ≃ ((x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁) (ȟ : h₂c γᵣ h₁ y ô₂ ≡ Omega.Ωo H y r ω)
              → Qx H m φ y X {stepδ' y δ E e x₁ h₁ ô₂ ȟ} (stepE y δ E x₁ h₁) {(γ₂ , x₁) , h₂c γᵣ h₁} {γᵣ⁺ γᵣ h₁}
                   {(ω , ô₂) , ȟ} (stepEv' y δ E e x₁ h₁ ô₂ ȟ)
                   (f₁ x₁ h₁) (f₂ x₁ (h₂c γᵣ h₁)) (fᵣ x₁ x₁ refl h₁ (h₂c γᵣ h₁) (hᵣc γᵣ h₁)) (f̌ x₁ ô₂ (h₂c γᵣ h₁) ȟ)
                   (coeᶠ (stepVal X y δ E f₁ x₁ h₁ (ôc y δ e ô₂) (fst (stepPt y δ E e x₁ h₁ ô₂ ȟ)))
                         (f̂ x₁ (ôc y δ e ô₂) (coeᶠ (hE δ E x₁) h₁) (fst (stepPt y δ E e x₁ h₁ ô₂ ȟ)))))
    perI X y δ reflᶠ {γ₂} {γᵣ} {ω} e f₁ f₂ fᵣ f̌ f̂ =
        Π-fib (λ o₁ → Π-singl)
      ● Π-fib (λ o₁ → Π-swap)
      ● Π-fib (λ o₁ → Π-fib (λ ô₂ → contr₂ (woContr pw ô₂) (ôc y δ e ô₂) (snd (woPt pw ô₂))))
      ● Π-fib (λ o₁ → Π-fib (λ ô₂ → Π-fib (λ a₁ → contr₂ (hcanContr (⟦ r ⟧oᴿ γᵣ) a₁) (h₂c γᵣ a₁) (hᵣc γᵣ a₁))))
      ● Π-fib (λ o₁ → Π-fib (λ ô₂ → Π-fib (λ a₁ → Π-fib (λ ǎ →
          contr₂ (fst (stepEvOTO y δ reflᶠ e o₁ a₁ ô₂) ǎ) (fst (stepPt y δ reflᶠ e o₁ a₁ ô₂ ǎ))
                 (snd (stepPt y δ reflᶠ e o₁ a₁ ô₂ ǎ))))))
      ● Π-fib (λ o₁ → Π-swap)
      where
        pw : I₁.⟦ 𝒞y Γ ⟧o δ ≡ y
        pw = EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e

    -- The translated side at one world: the translated world of the new
    -- object read from its Ω world, the letter from the source.
    perIB : (X : Ty Γ⁺) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
            {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
            (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (f₁ : I₁.⟦ Πo (Π (hom oz (oso r)) X) ⟧T x)
          → I₁.⟦ 𝒞T (Πo (Π (hom oz (oso r)) X)) ⟧T (δ , coeᶠ (EA H m φ y (Πo (Π (hom oz (oso r)) X)) E) f₁)
            ≃ ((x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (ô₂ : H y x₁) (ĥ : Ĥ δ x₁ (ôc y δ e ô₂) (coeᶠ (hE δ E x₁) h₁))
               → I₁.⟦ 𝒞T X ⟧T (stepδ y δ E e x₁ h₁ ô₂ ĥ , coeᶠ (apᶠ I₁.⟦ X ⟧T (symᶠ (stepE y δ E x₁ h₁))) (f₁ x₁ h₁)))
    perIB X y δ E {γ₂} {γᵣ} {ω} e f₁ =
        Π-fib (λ o → Π-base (woE (EvW H m φ y {Γ} {δ} {γ₂} {coeCᴿ H m φ y (symᶠ E) γᵣ} {ω} e)) _)
      ● Π-fib (λ o → Π-fib (λ ô₂ → Π-base (≡ᶠ→≃ (hE δ E o)) _))
      ● Π-fib (λ o → Π-fib (λ ô₂ → Π-fib (λ h₁ → Π-fib (λ ĥ → ≡ᶠ→≃ (stepVal X y δ E f₁ o h₁ (ôc y δ e ô₂) ĥ)))))
      ● Π-fib (λ o → Π-swap)

    ----------------------------------------------------------------------
    -- The family rooted at the new object.

    module _ (G : RFam r) where
      open RFam G

      iOld : {x₁ : Ob} (h₁ : H x₁ (I₁.⟦ r ⟧o x)) → Σ Ob (λ y → H y x₁) → Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))
      iOld h₁ i' = fst i' , h₂c γᵣ h₁ (fst i') (snd i')

      ȟc : {x₁ : Ob} (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (i' : Σ Ob (λ y → H y x₁))
         → h₂c γᵣ h₁ (fst i') (snd i') ≡ Omega.Ωo H (fst i') r (ω (iOld h₁ i'))
      ȟc h₁ i' = outerPt (h₂c γᵣ h₁ (fst i') (snd i')) (λ w → Omega.Ωo H (fst i') r (ω (fst i' , w))) (λ w → ωr (fst i' , w))

      stepFam : (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) → RFam {Γ⁺} (os oz)
      stepFam x₁ h₁ =
        rfam ((x , x₁) , h₁) ((γ₂ , x₁) , h₂c γᵣ h₁) (γᵣ⁺ γᵣ h₁)
             (λ i' → stepδ' (fst i') (δ (iOld h₁ i')) (E (iOld h₁ i')) (e (iOld h₁ i')) x₁ h₁ (snd i') (ȟc h₁ i'))
             (λ i' → stepE (fst i') (δ (iOld h₁ i')) (E (iOld h₁ i')) x₁ h₁)
             (λ i' → (ω (iOld h₁ i') , snd i') , ȟc h₁ i')
             (λ i' → stepEv' (fst i') (δ (iOld h₁ i')) (E (iOld h₁ i')) (e (iOld h₁ i')) x₁ h₁ (snd i') (ȟc h₁ i'))
             (λ i' → reflᶠ)

      -- The step layer.
      stepLayer : (X : Ty Γ⁺) → ((x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) → CorrR (stepFam x₁ h₁) X)
                → CorrR G (Πo (Π (hom oz (oso r)) X))
      stepLayer X hyp f₁ f₂ f̌ =
        OTO-back (isOTO-Π (λ x₁ → isOTO-Π (λ h₁ →
                    hyp x₁ h₁ (f₁ x₁ h₁) (f₂ x₁ (h₂c γᵣ h₁)) (λ i' → f̌ (iOld h₁ i') x₁ (snd i') (h₂c γᵣ h₁) (ȟc h₁ i')))))
                 eA eB eC
        where
          I : Set
          I = Σ Ob (λ y → H y (I₂.⟦ r ⟧o γ₂))

          eA : ⟦ Πo (Π (hom oz (oso r)) X) ⟧Tᴿ γᵣ f₁ f₂
               ≃ ((x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) → ⟦ X ⟧Tᴿ (γᵣ⁺ γᵣ h₁) (f₁ x₁ h₁) (f₂ x₁ (h₂c γᵣ h₁)))
          eA = Π-fib (λ o₁ → Π-singl)
             ● Π-fib (λ o₁ → Π-fib (λ a₁ → contr₂ (hcanContr (⟦ r ⟧oᴿ γᵣ) a₁) (h₂c γᵣ a₁) (hᵣc γᵣ a₁)))

          -- The old root's world and the new letter's translated value.
          ĥContr : (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (y : Ob) (ô₂ : H y x₁)
                 → isContr (Σ (H y (I₂.⟦ r ⟧o γ₂))
                              (λ w → Ĥ (δ (y , w)) x₁ (ôc y (δ (y , w)) (e (y , w)) ô₂) (coeᶠ (hE (δ (y , w)) (E (y , w)) x₁) h₁)))
          ĥContr x₁ h₁ y ô₂ =
            OTO-Σcontr (λ w → stepEvHom y (δ (y , w)) (E (y , w)) (e (y , w)) x₁ h₁ ô₂)
                       (λ w → stepEvOTO y (δ (y , w)) (E (y , w)) (e (y , w)) x₁ h₁ ô₂)
                       (outerSingl (h₂c γᵣ h₁ y ô₂) (λ w → Omega.Ωo H y r (ω (y , w))) (λ w → ωr (y , w)))

          eB : ((i : I) → I₁.⟦ 𝒞T (Πo (Π (hom oz (oso r)) X)) ⟧T
                            (δ i , coeᶠ (EA H m φ (fst i) (Πo (Π (hom oz (oso r)) X)) (E i)) f₁))
               ≃ ((x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x)) (i' : Σ Ob (λ y → H y x₁))
                  → I₁.⟦ 𝒞T X ⟧T (RFam.δ (stepFam x₁ h₁) i'
                                  , coeᶠ (EA H m φ (fst i') X (RFam.E (stepFam x₁ h₁) i')) (f₁ x₁ h₁)))
          eB = Π-fib (λ i → perIB X (fst i) (δ i) (E i) (e i) f₁)
             ● curryE
             ● perm1
             ● Π-fib (λ x₁ → Π-fib (λ h₁ → Π-fib (λ y → Π-fib (λ ô₂ →
                 contr₂ (ĥContr x₁ h₁ y ô₂) (h₂c γᵣ h₁ y ô₂)
                        (fst (stepPt y (δ (iOld h₁ (y , ô₂))) (E (iOld h₁ (y , ô₂))) (e (iOld h₁ (y , ô₂)))
                                     x₁ h₁ ô₂ (ȟc h₁ (y , ô₂))))))))
             ● Π-fib (λ x₁ → Π-fib (λ h₁ → uncurryE))

          eC : (fᵣ : ⟦ Πo (Π (hom oz (oso r)) X) ⟧Tᴿ γᵣ f₁ f₂)
               (f̂ : (i : I) → I₁.⟦ 𝒞T (Πo (Π (hom oz (oso r)) X)) ⟧T
                                (δ i , coeᶠ (EA H m φ (fst i) (Πo (Π (hom oz (oso r)) X)) (E i)) f₁))
             → ((i : I) → Qx H m φ (fst i) (Πo (Π (hom oz (oso r)) X)) (E i) (e i) f₁ f₂ fᵣ (f̌ i) (f̂ i))
               ≃ ((x₁ : Ob) (h₁ : H x₁ (I₁.⟦ r ⟧o x))
                  → QΠ (λ i' → Qx H m φ (fst i') X (RFam.E (stepFam x₁ h₁) i') (RFam.e (stepFam x₁ h₁) i'))
                       {f₁ x₁ h₁} {f₂ x₁ (h₂c γᵣ h₁)} (λ i' → f̌ (iOld h₁ i') x₁ (snd i') (h₂c γᵣ h₁) (ȟc h₁ i'))
                       (fst eA fᵣ x₁ h₁) (fst eB f̂ x₁ h₁))
          eC fᵣ f̂ =
              Π-fib (λ i → perI X (fst i) (δ i) (E i) (e i) f₁ f₂ fᵣ (f̌ i) (f̂ i))
            ● curryE
            ● perm1
            ● Π-fib (λ x₁ → Π-fib (λ h₁ → Π-fib (λ y → Π-fib (λ ô₂ →
                contr₂ (outerSingl (h₂c γᵣ h₁ y ô₂) (λ w → Omega.Ωo H y r (ω (y , w))) (λ w → ωr (y , w)))
                       (h₂c γᵣ h₁ y ô₂) (ȟc h₁ (y , ô₂))))))
            ● Π-fib (λ x₁ → Π-fib (λ h₁ → uncurryE))

  ----------------------------------------------------------------------
  -- The base layer: ΠW zero X, objects a b c and letters g : b → c,
  -- f : a → b.

  module Base {Γ : Con} where

    Γ₀ : Con
    Γ₀ = Γ ▷W zero

    -- The canonical points over a base world agreement pw.
    module _ {Y y : Ob} (pw : Y ≡ y) where

      ŵ₁ : {o : Ob} → H y o → H Y o
      ŵ₁ ŵ₂ = fst (woPt pw ŵ₂)

      ĝPt : {b c : Ob} (g : H b c) (ŵb₂ : H y b)
          → Σ (m Y b c g (ŵ₁ ŵb₂) ≡ ŵ₁ (m y b c g ŵb₂))
              (λ û → EvHomΩ H m φ y reflᶠ reflᶠ reflᶠ (ŵ₁ ŵb₂) (ŵ₁ (m y b c g ŵb₂)) û refl refl {RCo.L Ob m b c g} refl
                            pw ŵb₂ (m y b c g ŵb₂) (snd (woPt pw ŵb₂)) (snd (woPt pw (m y b c g ŵb₂))) refl)
      ĝPt g ŵb₂ = evHomPt y reflᶠ reflᶠ reflᶠ _ _ refl refl refl pw ŵb₂ _ _ _ refl

    -- Base worlds.
    ŵb₂c : (y : Ob) {a b : Ob} (f : H a b) (ŵa₂ : H y a) → H y b
    ŵb₂c y {a} {b} f ŵa₂ = m y a b f ŵa₂

    ŵc₂c : (y : Ob) {a b c : Ob} (g : H b c) (f : H a b) (ŵa₂ : H y a) → H y c
    ŵc₂c y {a} {b} {c} g f ŵa₂ = m y b c g (ŵb₂c y f ŵa₂)

    -- The new points.
    x₀ : (x : I₁.⟦ Γ ⟧C) (a b c : Ob) (g : H b c) (f : H a b) → I₁.⟦ Γ₀ ⟧C
    x₀ x a b c g f = ((((x , a) , b) , c) , g) , f

    γ₂₀ : (γ₂ : I₂.⟦ Γ ⟧C) (a b c : Ob) (g : H b c) (f : H a b) → I₂.⟦ Γ₀ ⟧C
    γ₂₀ γ₂ a b c g f = ((((γ₂ , a) , b) , c) , RCo.L Ob m b c g) , RCo.L Ob m a b f

    γᵣ₀ : {x : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂) (a b c : Ob) (g : H b c) (f : H a b)
        → ⟦ Γ₀ ⟧Cᴿ (x₀ x a b c g f) (γ₂₀ γ₂ a b c g f)
    γᵣ₀ γᵣ a b c g f = ((((γᵣ , refl) , refl) , refl) , refl) , refl

    ω₀ : (y : Ob) {γ₂ : I₂.⟦ Γ ⟧C} (ω : Omega.ΩC H y Γ γ₂) (a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a)
       → Omega.ΩC H y Γ₀ (γ₂₀ γ₂ a b c g f)
    ω₀ y ω a b c g f ŵa₂ = ((((ω , ŵa₂) , ŵb₂c y f ŵa₂) , ŵc₂c y g f ŵa₂) , refl) , refl

    -- The base world agreement of a piece of evidence.
    pwOf : {y : Ob} {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : Omega.ΩC H y Γ γ₂}
         → EvC H m φ y Γ δ γ₂ γᵣ ω → I₁.⟦ 𝒞y Γ ⟧o δ ≡ y
    pwOf {y} {δ} {γ₂} {γᵣ} {ω} e = EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e

    baseδ : (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) (pw : I₁.⟦ 𝒞y Γ ⟧o δ ≡ y) (a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a)
          → I₁.⟦ 𝒞C Γ₀ ⟧C
    baseδ y δ pw a b c g f ŵa₂ =
      (((((((((δ , a) , ŵ₁ pw ŵa₂) , b) , ŵ₁ pw (ŵb₂c y f ŵa₂)) , c) , ŵ₁ pw (ŵc₂c y g f ŵa₂)) , g)
         , fst (ĝPt pw g (ŵb₂c y f ŵa₂))) , f) , fst (ĝPt pw f ŵa₂)

    baseEq : (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x) (a b c : Ob) (g : H b c) (f : H a b)
          → x₀ (I₁.⟦ 𝒞p Γ ⟧S δ) a b c g f ≡ᶠ x₀ x a b c g f
    baseEq δ reflᶠ a b c g f = reflᶠ

    baseEv : (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
             {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
             (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω) (a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a)
           → EvC H m φ y Γ₀ (baseδ y δ (pwOf e) a b c g f ŵa₂)
                 (γ₂₀ γ₂ a b c g f) (coeCᴿ H m φ y {Γ₀} (symᶠ (baseEq δ E a b c g f)) (γᵣ₀ γᵣ a b c g f))
                 (ω₀ y ω a b c g f ŵa₂)
    baseEv y δ reflᶠ {γ₂} {γᵣ} {ω} e a b c g f ŵa₂ =
      ((((e , snd (woPt pw ŵa₂)) , snd (woPt pw (ŵb₂c y f ŵa₂))) , snd (woPt pw (ŵc₂c y g f ŵa₂)))
         , snd (ĝPt pw g (ŵb₂c y f ŵa₂))) , snd (ĝPt pw f ŵa₂)
      where
        pw : I₁.⟦ 𝒞y Γ ⟧o δ ≡ y
        pw = EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e

    -- The value at the word, read along the two outer equations.
    baseValEq : (X : Ty Γ₀) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
                (f₁ : I₁.⟦ ΠW zero X ⟧T x) (a b c : Ob) (g : H b c) (f : H a b)
              → _≡ᶠ_ {A = I₁.⟦ X ⟧T (x₀ (I₁.⟦ 𝒞p Γ ⟧S δ) a b c g f)}
                     (coeᶠ (EA H m φ y (ΠW zero X) {δ} E) f₁ a b c g f)
                     (coeᶠ (apᶠ I₁.⟦ X ⟧T (symᶠ (baseEq δ E a b c g f))) (f₁ a b c g f))
    baseValEq X y δ reflᶠ f₁ a b c g f = reflᶠ

    baseVal : (X : Ty Γ₀) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
              (pw : I₁.⟦ 𝒞y Γ ⟧o δ ≡ y) (f₁ : I₁.⟦ ΠW zero X ⟧T x) (a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a)
            → I₁.⟦ 𝒞T X ⟧T (baseδ y δ pw a b c g f ŵa₂ , coeᶠ (EA H m φ y (ΠW zero X) {δ} E) f₁ a b c g f)
              ≡ᶠ I₁.⟦ 𝒞T X ⟧T (baseδ y δ pw a b c g f ŵa₂ , coeᶠ (apᶠ I₁.⟦ X ⟧T (symᶠ (baseEq δ E a b c g f))) (f₁ a b c g f))
    baseVal X y δ E pw f₁ a b c g f ŵa₂ =
      apᶠ (λ z → I₁.⟦ 𝒞T X ⟧T (baseδ y δ pw a b c g f ŵa₂ , z)) (baseValEq X y δ E f₁ a b c g f)

    -- Reordering the translated binders.
    permB : {Y y : Ob} (pw : Y ≡ y)
            {Ψ : (a : Ob) (ŵa₂ : H y a) (b : Ob) (ŵb₁ : H Y b) (c : Ob) (ŵc₁ : H Y c) (g : H b c) (ĝ : m Y b c g ŵb₁ ≡ ŵc₁)
                 (f : H a b) (f̂ : m Y a b f (ŵ₁ pw ŵa₂) ≡ ŵb₁) → Set}
          → ((a : Ob) (ŵa₂ : H y a) (b : Ob) (ŵb₁ : H Y b) (c : Ob) (ŵc₁ : H Y c) (g : H b c) (ĝ : m Y b c g ŵb₁ ≡ ŵc₁)
             (f : H a b) (f̂ : m Y a b f (ŵ₁ pw ŵa₂) ≡ ŵb₁) → Ψ a ŵa₂ b ŵb₁ c ŵc₁ g ĝ f f̂)
            ≃ ((a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a) (ŵb₁ : H Y b) (f̂ : m Y a b f (ŵ₁ pw ŵa₂) ≡ ŵb₁)
               (ŵc₁ : H Y c) (ĝ : m Y b c g ŵb₁ ≡ ŵc₁) → Ψ a ŵa₂ b ŵb₁ c ŵc₁ g ĝ f f̂)
    permB pw = (λ k a b c g f ŵa₂ ŵb₁ f̂ ŵc₁ ĝ → k a ŵa₂ b ŵb₁ c ŵc₁ g ĝ f f̂)
             , qinv→isEquiv (λ k a ŵa₂ b ŵb₁ c ŵc₁ g ĝ f f̂ → k a b c g f ŵa₂ ŵb₁ f̂ ŵc₁ ĝ) (λ _ → refl) (λ _ → refl)

    -- Moving the base world inward, past the word.
    permY : {Ψ : (y a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a) → Set}
          → ((y a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a) → Ψ y a b c g f ŵa₂)
            ≃ ((a b c : Ob) (g : H b c) (f : H a b) (y : Ob) (ŵa₂ : H y a) → Ψ y a b c g f ŵa₂)
    permY = (λ k a b c g f y ŵa₂ → k y a b c g f ŵa₂)
          , qinv→isEquiv (λ k y a b c g f ŵa₂ → k a b c g f y ŵa₂) (λ _ → refl) (λ _ → refl)

    -- The translated side at one world.
    perYB : (X : Ty Γ₀) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
            (pw : I₁.⟦ 𝒞y Γ ⟧o δ ≡ y) (f₁ : I₁.⟦ ΠW zero X ⟧T x)
          → I₁.⟦ 𝒞T (ΠW zero X) ⟧T (δ , coeᶠ (EA H m φ y (ΠW zero X) E) f₁)
            ≃ ((a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a)
               → I₁.⟦ 𝒞T X ⟧T (baseδ y δ pw a b c g f ŵa₂ , coeᶠ (apᶠ I₁.⟦ X ⟧T (symᶠ (baseEq δ E a b c g f))) (f₁ a b c g f)))
    perYB X y δ E pw f₁ =
        Π-fib (λ a → Π-base (woE pw) _)
      ● permB pw
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ ŵa₂ →
          contr₂ (singl-contr (m Y a b f (ŵ₁ pw ŵa₂))) (ŵ₁ pw (ŵb₂c y f ŵa₂)) (fst (ĝPt pw f ŵa₂))))))))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ ŵa₂ →
          contr₂ (singl-contr (m Y b c g (ŵ₁ pw (ŵb₂c y f ŵa₂))))
                 (ŵ₁ pw (ŵc₂c y g f ŵa₂)) (fst (ĝPt pw g (ŵb₂c y f ŵa₂)))))))))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-fib (λ ŵa₂ →
          ≡ᶠ→≃ (baseVal X y δ E pw f₁ a b c g f ŵa₂)))))))
      where
        Y : Ob
        Y = I₁.⟦ 𝒞y Γ ⟧o δ

    -- The base's evaluation relation at one world: the relational
    -- objects and letters, the translated worlds, the Ω worlds of b and c
    -- and the translated letters contracted; the word and the Ω world of
    -- a remain.
    perY : (X : Ty Γ₀) (y : Ob) (δ : I₁.⟦ 𝒞C Γ ⟧C) {x : I₁.⟦ Γ ⟧C} (E : I₁.⟦ 𝒞p Γ ⟧S δ ≡ᶠ x)
           {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂} {ω : Omega.ΩC H y Γ γ₂}
           (e : EvC H m φ y Γ δ γ₂ (coeCᴿ H m φ y (symᶠ E) γᵣ) ω)
           (f₁ : I₁.⟦ ΠW zero X ⟧T x) (f₂ : I₂.⟦ ΠW zero X ⟧T γ₂) (fᵣ : ⟦ ΠW zero X ⟧Tᴿ γᵣ f₁ f₂)
           (f̌ : Omega.ΩT H y (ΠW zero X) ω f₂) (f̂ : I₁.⟦ 𝒞T (ΠW zero X) ⟧T (δ , coeᶠ (EA H m φ y (ΠW zero X) E) f₁))
         → Qx H m φ y (ΠW zero X) E e f₁ f₂ fᵣ f̌ f̂
           ≃ ((a b c : Ob) (g : H b c) (f : H a b) (ŵa₂ : H y a)
              → Qx H m φ y X {baseδ y δ (pwOf e) a b c g f ŵa₂} (baseEq δ E a b c g f) {γ₂₀ γ₂ a b c g f}
                   {γᵣ₀ γᵣ a b c g f} {ω₀ y ω a b c g f ŵa₂} (baseEv y δ E e a b c g f ŵa₂)
                   (f₁ a b c g f) (f₂ a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f))
                   (fᵣ a a refl b b refl c c refl g (RCo.L Ob m b c g) refl f (RCo.L Ob m a b f) refl)
                   (f̌ a ŵa₂ b (ŵb₂c y f ŵa₂) c (ŵc₂c y g f ŵa₂) (RCo.L Ob m b c g) refl (RCo.L Ob m a b f) refl)
                   (coeᶠ (baseVal X y δ E (pwOf e) f₁ a b c g f ŵa₂)
                         (f̂ a (ŵ₁ (pwOf e) ŵa₂) b (ŵ₁ (pwOf e) (ŵb₂c y f ŵa₂)) c (ŵ₁ (pwOf e) (ŵc₂c y g f ŵa₂))
                            g (fst (ĝPt (pwOf e) g (ŵb₂c y f ŵa₂))) f (fst (ĝPt (pwOf e) f ŵa₂)))))
    perY X y δ reflᶠ {γ₂} {γᵣ} {ω} e f₁ f₂ fᵣ f̌ f̂ =
        Π-fib (λ a → Π-singl)
      ● Π-fib (λ a → Π-swap)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → contr₂ (woContr pw ŵa₂) (ŵ₁ pw ŵa₂) (snd (woPt pw ŵa₂))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-singl)))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-swap)))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ →
          contr₂ (woContr pw ŵb₂) (ŵ₁ pw ŵb₂) (snd (woPt pw ŵb₂))))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-singl)))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-swap)))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-fib (λ ŵc₂ →
          contr₂ (woContr pw ŵc₂) (ŵ₁ pw ŵc₂) (snd (woPt pw ŵc₂))))))))
      -- (g₂ , gᵣ)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-fib (λ ŵc₂ → Π-fib (λ g → Π-singl)))))))
      -- (ŵc₂ , ǧ)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-swap)))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-fib (λ g → Π-singl))))))
      -- (ĝ , eg)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-fib (λ g →
          contr₂ (ĝContr g ŵb₂) (fst (ĝPt pw g ŵb₂)) (snd (ĝPt pw g ŵb₂))))))))
      -- (f₂ , fᵣ)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ ŵb₂ → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-singl)))))))
      -- (ŵb₂ , f̌)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-swap)))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ c → Π-swap))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-swap)))))
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-singl))))))
      -- (f̂ , ef)
      ● Π-fib (λ a → Π-fib (λ ŵa₂ → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f →
          contr₂ (ĝContr f ŵa₂) (fst (ĝPt pw f ŵa₂)) (snd (ĝPt pw f ŵa₂))))))))
      -- ŵa₂ to the end
      ● Π-fib (λ a → Π-swap)
      ● Π-fib (λ a → Π-fib (λ b → Π-swap))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-swap)))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-swap))))
      where
        pw : I₁.⟦ 𝒞y Γ ⟧o δ ≡ y
        pw = EvW H m φ y {Γ} {δ} {γ₂} {γᵣ} {ω} e
        ĝContr : {b c : Ob} (g : H b c) (ŵb₂ : H y b)
               → isContr (Σ (m (I₁.⟦ 𝒞y Γ ⟧o δ) b c g (ŵ₁ pw ŵb₂) ≡ ŵ₁ pw (m y b c g ŵb₂))
                            (λ û → EvHomΩ H m φ y reflᶠ reflᶠ reflᶠ (ŵ₁ pw ŵb₂) (ŵ₁ pw (m y b c g ŵb₂)) û refl refl
                                          {RCo.L Ob m b c g} refl pw ŵb₂ (m y b c g ŵb₂)
                                          (snd (woPt pw ŵb₂)) (snd (woPt pw (m y b c g ŵb₂))) refl))
        ĝContr g ŵb₂ = fst (evHomOTO y reflᶠ reflᶠ reflᶠ _ _ refl refl refl pw ŵb₂ _ _ _) refl

    ----------------------------------------------------------------------
    -- The family rooted at the word's first object.

    module _ (F : BFam Γ) where
      open BFam F

      baseFam : (a b c : Ob) (g : H b c) (f : H a b) → RFam {Γ₀} (fstW zero)
      baseFam a b c g f =
        rfam (x₀ x a b c g f) (γ₂₀ γ₂ a b c g f) (γᵣ₀ γᵣ a b c g f)
             (λ i' → baseδ (fst i') (δ (fst i')) (pwOf (e (fst i'))) a b c g f (snd i'))
             (λ i' → baseEq (δ (fst i')) (E (fst i')) a b c g f)
             (λ i' → ω₀ (fst i') (ω (fst i')) a b c g f (snd i'))
             (λ i' → baseEv (fst i') (δ (fst i')) (E (fst i')) (e (fst i')) a b c g f (snd i'))
             (λ i' → reflᶠ)

      -- The base layer.
      baseLayer : (X : Ty Γ₀) → ((a b c : Ob) (g : H b c) (f : H a b) → CorrR (baseFam a b c g f) X) → CorrB F (ΠW zero X)
      baseLayer X hyp f₁ f₂ f̌ =
        OTO-back (isOTO-Π (λ a → isOTO-Π (λ b → isOTO-Π (λ c → isOTO-Π (λ g → isOTO-Π (λ f →
                    hyp a b c g f (f₁ a b c g f) (f₂ a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f))
                        (λ i' → f̌ (fst i') a (snd i') b (ŵb₂c (fst i') f (snd i')) c (ŵc₂c (fst i') g f (snd i'))
                                   (RCo.L Ob m b c g) refl (RCo.L Ob m a b f) refl)))))))
                 eA eB eC
        where
          eA : ⟦ ΠW zero X ⟧Tᴿ γᵣ f₁ f₂
               ≃ ((a b c : Ob) (g : H b c) (f : H a b)
                  → ⟦ X ⟧Tᴿ (γᵣ₀ γᵣ a b c g f) (f₁ a b c g f) (f₂ a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f)))
          eA = Π-fib (λ a → Π-singl)
             ● Π-fib (λ a → Π-fib (λ b → Π-singl))
             ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-singl)))
             ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-singl))))
             ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → Π-singl)))))

          eB : ((y : Ob) → I₁.⟦ 𝒞T (ΠW zero X) ⟧T (δ y , coeᶠ (EA H m φ y (ΠW zero X) (E y)) f₁))
               ≃ ((a b c : Ob) (g : H b c) (f : H a b) (i' : Σ Ob (λ y → H y a))
                  → I₁.⟦ 𝒞T X ⟧T (RFam.δ (baseFam a b c g f) i'
                                  , coeᶠ (EA H m φ (fst i') X (RFam.E (baseFam a b c g f) i')) (f₁ a b c g f)))
          eB = Π-fib (λ y → perYB X y (δ y) (E y) (pwOf (e y)) f₁)
             ● permY
             ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → uncurryE)))))

          eC : (fᵣ : ⟦ ΠW zero X ⟧Tᴿ γᵣ f₁ f₂)
               (f̂ : (y : Ob) → I₁.⟦ 𝒞T (ΠW zero X) ⟧T (δ y , coeᶠ (EA H m φ y (ΠW zero X) (E y)) f₁))
             → ((y : Ob) → Qx H m φ y (ΠW zero X) (E y) (e y) f₁ f₂ fᵣ (f̌ y) (f̂ y))
               ≃ ((a b c : Ob) (g : H b c) (f : H a b)
                  → QΠ (λ i' → Qx H m φ (fst i') X (RFam.E (baseFam a b c g f) i') (RFam.e (baseFam a b c g f) i'))
                       {f₁ a b c g f} {f₂ a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f)}
                       (λ i' → f̌ (fst i') a (snd i') b (ŵb₂c (fst i') f (snd i')) c (ŵc₂c (fst i') g f (snd i'))
                                  (RCo.L Ob m b c g) refl (RCo.L Ob m a b f) refl)
                       (fst eA fᵣ a b c g f) (fst eB f̂ a b c g f))
          eC fᵣ f̂ =
              Π-fib (λ y → perY X y (δ y) (E y) (e y) f₁ f₂ fᵣ (f̌ y) (f̂ y))
            ● permY
            ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → uncurryE)))))

  ----------------------------------------------------------------------
  -- The induction on the word length: plumbing only.

  -- At the body: every identity tower over hom out of the root.
  CorrTwR : {Γ : Con} {r : Obj Γ} (G : RFam r) {A : Ty Γ} → Tw r A → CorrR G A
  CorrTwR {Γ} {r} G tw = Fam.CorrTw H m φ r x γ₂ γᵣ δ E ω e ωr tw
    where open RFam G

  -- P at every rooted family of a word of length n.
  AllW : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) (P : RFam {Γ ▷W n} (fstW n) → Set) → Set
  AllW zero    F P = (a b c : Ob) (g : H b c) (f : H a b) → P (Base.baseFam F a b c g f)
  AllW (suc n) F P = AllW n F (λ G → (x₁ : Ob) (h₁ : H x₁ (I₁.⟦ fstW n ⟧o (RFam.x G))) → P (Step.stepFam (fstW n) G x₁ h₁))

  AllW-map : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) {P Q : RFam {Γ ▷W n} (fstW n) → Set}
           → ((G : RFam {Γ ▷W n} (fstW n)) → P G → Q G) → AllW n F P → AllW n F Q
  AllW-map zero    F k h a b c g f = k _ (h a b c g f)
  AllW-map (suc n) F k h = AllW-map n F (λ G hG x₁ h₁ → k _ (hG x₁ h₁)) h

  AllW-intro : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) {P : RFam {Γ ▷W n} (fstW n) → Set}
             → ((G : RFam {Γ ▷W n} (fstW n)) → P G) → AllW n F P
  AllW-intro zero    F k a b c g f = k _
  AllW-intro (suc n) F k = AllW-intro n F (λ G x₁ h₁ → k _)

  -- Through the layers of the word.
  evalW : (n : ℕᵉ) {Γ : Con} (F : BFam Γ) (X : Ty (Γ ▷W n)) → AllW n F (λ G → CorrR G X) → CorrB F (ΠW n X)
  evalW zero    F X h = Base.baseLayer F X h
  evalW (suc n) F X h =
    evalW n F (Πo (Π (hom oz (oso (fstW n))) X)) (AllW-map n F (λ G hG → Step.stepLayer (fstW n) G X hG) h)

  -- Evaluation at a cell type is a one-to-one correspondence over the
  -- base worlds.
  evalCell : (n : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W n)) → Tw (fstW n) B → (F : BFam Γ) → CorrB F (ΠW n B)
  evalCell n B tw F = evalW n F B (AllW-intro n F (λ G → CorrTwR G tw))
