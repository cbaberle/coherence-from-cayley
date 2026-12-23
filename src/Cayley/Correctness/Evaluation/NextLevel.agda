{-# OPTIONS --two-level --without-K --lossy-unification --termination-depth=2 #-}

------------------------------------------------------------------------
-- The evaluation lemma, one level at a time: a relational cell of the Cayley
-- map into the strict target is the same as a cell of the next level.
--
-- It is the second half of the paper's induction for correctness at every
-- level.  At level 3 it says that the multiplihedron J₄ evaluates to K₅.
-- The proof puts three facts together:
--
--   * evaluation at a cell type ΠW m B is a one-to-one correspondence over
--     the base worlds y, between relational values and families of
--     translated values (evalCell in Evaluation.CellTypes);
--   * such families are, by restriction to the canonical points ⟦ κ ⟧, the
--     values of the next cell type K' (restrict in Evaluation.Restriction);
--   * the family of J-extensions ⟦ ĉ ⟧ of a next cell a₁' restricts to a₁'
--     (JβR).  This is a hypothesis of next, and jβAt proves it at every
--     level, from Evaluation.JBetaRestricted.
--
-- LFam L is the data at a level L: source data (γ₁ , a₁) of Ξ, a strict
-- point γ₂ with a relational point γᵣ over (γ₁ , γ₂), and for every base
-- world y an Ω lift ω y and evidence e y at the translated point
-- ⟦ θ ⟧ ((γ₁ , a₁) , y) (along any outer equation E y of its source).
--
--   * C4 G c₂ č : ⟦ ΠW m B ⟧ᴿ γᵣ a₁ c₂ ≃ ⟦ K' ⟧ (γ₁ , a₁), for any strict
--     cell c₂ with Ω lifts č, is the evaluation lemma: the first fact
--     followed by the second.
--   * next G c₂ č jβ a₁' : LFam (Next.next L), with the relational cell
--     ρ := C4⁻¹ a₁'.  Its evidence at y is e y with the evaluation
--     relation at ρ and ⟦ ĉ ⟧: the family related to ρ is that of ĉ, up to
--     outer K on the coercions of a₁.
--   * twNext, bodyTw: the body of the next cell type is again an identity
--     tower over hom (Tw in Translation.CellShapes), so every body of the
--     tower is one.
--
-- Everything is generic in the level; the coercions of a₁ along nθ, ns, and
-- the family's E are compared by outer K only (coe-irrᶠ, and matching on
-- reflᶠ).
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.NextLevel where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Syntax.RelationalModel
open import Cayley.Correctness.Evaluation.StrictLifts using (module Omega)
open import Cayley.Correctness.Evaluation.EvaluationRelation using (EvC ; EvT ; coeCᴿ ; trRel)
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; shape)
open import Cayley.Correctness.Evaluation.Correspondences using (isOTO ; QΠ)
open import Cayley.Correctness.Evaluation.IdentityTowers using (≡ᶠ→≃ ; EA ; Qx)
open import Cayley.Correctness.Evaluation.CellTypes using (BFam ; bfam ; evalCell)
open import Cayley.Correctness.Evaluation.Restriction using (module Sem)
open import Cayley.Correctness.Evaluation.JBetaRestricted using (module AtL)
open import Cayley.Foundations.Prelude using (_≃_ ; _●_ ; inv ; inv-η ; inv-ε ; qinv→isEquiv ; _∙_ ; sym ; ap ; happly)
open import Cayley.Foundations.Equivalences using (Π-fib)
import Cayley.Recursion.Step as RCo

------------------------------------------------------------------------
-- Generic lemmas.

-- A one-to-one relation is the graph of an equivalence.
module OTO {A B : Set} {C : A → B → Set} (o : isOTO C) where

  to : A → B
  to a = fst (fst (fst o a))

  toC : (a : A) → C a (to a)
  toC a = snd (fst (fst o a))

  from : B → A
  from b = fst (fst (snd o b))

  to-uniq : (a : A) (b : B) → C a b → to a ≡ b
  to-uniq a b c = ap fst (snd (fst o a) (b , c))

  from-uniq : (a : A) (b : B) → C a b → from b ≡ a
  from-uniq a b c = ap fst (snd (snd o b) (a , c))

  equiv : A ≃ B
  equiv = to , qinv→isEquiv from (λ a → from-uniq a (to a) (toC a)) (λ b → to-uniq (from b) b (snd (fst (snd o b))))

≡ᶠ→≡ : {A : Set} {x y : A} → x ≡ᶠ y → x ≡ y
≡ᶠ→≡ reflᶠ = refl

coe-sym-coeᶠ : {A B : Set} (P : A ≡ᶠ B) (x : A) → coeᶠ (symᶠ P) (coeᶠ P x) ≡ᶠ x
coe-sym-coeᶠ reflᶠ x = reflᶠ

------------------------------------------------------------------------
-- The shape of the bodies (Translation.CellShapes.Tw), up the tower.

-- The shape is inherited by the next body.
twNext : (L : Lvl) {r₀ : Obj (Lvl.Γ L ▷W Lvl.m L)} → Tw r₀ (Lvl.B L) → Tw (fstW (suc (Lvl.m L))) (Next.B' L)
twNext L tw = shape tw (Next.κ L) (fstW (suc (Lvl.m L))) (SC.Canon.ylκ (Lvl.θ L) (Lvl.yl L) (Lvl.m L)) (Next.u L)

tw₃ : Tw (fstW (suc zero)) bodyα
tw₃ = twId (twHom AssocWord.x₇ AssocWord.c₇ reflˢ) _ _

bodyTw : (n : ℕᵉ) → Tw (fstW (Lvl.m (tower n))) (Lvl.B (tower n))
bodyTw zero    = tw₃
bodyTw (suc n) = twNext (tower n) (bodyTw n)

------------------------------------------------------------------------

module _ {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
         (φ : (a b c : Ob) (g : H b c) (f : H a b)
            → RCo.L Ob m a c (m a b c g f)
              ≡ RCo.famcomp Ob (RCo.YonP Ob H) a b c (RCo.L Ob m b c g) (RCo.L Ob m a b f)) where

  open RelModel {Ob} H (RCo.Yon Ob H) m (RCo.famcomp Ob (RCo.YonP Ob H)) (RCo.L Ob m) φ

  ----------------------------------------------------------------------
  -- Relational points of an extended context along a paired equation.

  pairE : {Γ : Con} (A : Ty Γ) {x u : I₁.⟦ Γ ⟧C} (E : u ≡ᶠ x) (Q : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T u) (a : I₁.⟦ A ⟧T x)
        → _≡ᶠ_ {A = I₁.⟦ Γ ▷ A ⟧C} (u , coeᶠ Q a) (x , a)
  pairE A reflᶠ reflᶠ a = reflᶠ

  coeCᴿ▷ : (y : Ob) {Γ : Con} (A : Ty Γ) {x u : I₁.⟦ Γ ⟧C} (E : u ≡ᶠ x) (Q : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T u)
           {a : I₁.⟦ A ⟧T x} {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂} (γᵣ : ⟦ Γ ⟧Cᴿ x γ₂) (aᵣ : ⟦ A ⟧Tᴿ γᵣ a a₂)
         → _≡ᶠ_ {A = ⟦ Γ ▷ A ⟧Cᴿ (u , coeᶠ Q a) (γ₂ , a₂)}
                (coeCᴿ H m φ y {Γ ▷ A} (symᶠ (pairE A E Q a)) (γᵣ , aᵣ))
                (coeCᴿ H m φ y (symᶠ E) γᵣ , trRel H m φ y A (symᶠ E) Q aᵣ)
  coeCᴿ▷ y A reflᶠ reflᶠ γᵣ aᵣ = reflᶠ

  -- A relational value read along two coercions of its source value.
  trRel-irr : (y : Ob) {Γ : Con} (A : Ty Γ) {x x' : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ x γ₂}
              (e : x ≡ᶠ x') (Q₁ Q₂ : I₁.⟦ A ⟧T x ≡ᶠ I₁.⟦ A ⟧T x') {a₁ : I₁.⟦ A ⟧T x} {a₂ : I₂.⟦ A ⟧T γ₂}
              (aᵣ : ⟦ A ⟧Tᴿ γᵣ a₁ a₂)
            → trRel H m φ y A e Q₂ aᵣ
              ≡ᶠ coeᶠ (apᶠ (λ v → ⟦ A ⟧Tᴿ (coeCᴿ H m φ y e γᵣ) v a₂) (coe-irrᶠ Q₁ Q₂ a₁)) (trRel H m φ y A e Q₁ aᵣ)
  trRel-irr y A reflᶠ reflᶠ reflᶠ aᵣ = reflᶠ

  -- The evaluation relation along an outer equation of the source value.
  EvT-move : (y : Ob) {Γ : Con} (A : Ty Γ) {δ : I₁.⟦ 𝒞C Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C}
             {γᵣ : ⟦ Γ ⟧Cᴿ (I₁.⟦ 𝒞p Γ ⟧S δ) γ₂} {ω : Omega.ΩC H y Γ γ₂} (e : EvC H m φ y Γ δ γ₂ γᵣ ω)
             {v₁ v₂ : I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S δ)} (pv : v₁ ≡ᶠ v₂) {a₂ : I₂.⟦ A ⟧T γ₂} {ǎ : Omega.ΩT H y A ω a₂}
             {r₁ : ⟦ A ⟧Tᴿ γᵣ v₁ a₂} {r₂ : ⟦ A ⟧Tᴿ γᵣ v₂ a₂}
             {â₁ : I₁.⟦ 𝒞T A ⟧T (δ , v₁)} {â₂ : I₁.⟦ 𝒞T A ⟧T (δ , v₂)}
           → r₂ ≡ᶠ coeᶠ (apᶠ (λ v → ⟦ A ⟧Tᴿ γᵣ v a₂) pv) r₁
           → coeᶠ (apᶠ (λ v → I₁.⟦ 𝒞T A ⟧T (δ , v)) pv) â₁ ≡ â₂
           → EvT H m φ y A e r₁ ǎ â₁ → EvT H m φ y A e r₂ ǎ â₂
  EvT-move y A e reflᶠ reflᶠ refl t = t

  ----------------------------------------------------------------------
  -- The data at a level.

  record LFam (L : Lvl) : SSet where
    constructor lfam
    open Lvl L using (Γ ; B ; θ) renaming (m to mL)
    field
      γ₁ : I₁.⟦ Γ ⟧C
      a₁ : I₁.⟦ ΠW mL B ⟧T γ₁
      γ₂ : I₂.⟦ Γ ⟧C
      γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂
      E  : (y : Ob) → I₁.⟦ 𝒞p Γ ⟧S (I₁.⟦ θ ⟧S ((γ₁ , a₁) , y)) ≡ᶠ γ₁
      ω  : (y : Ob) → Omega.ΩC H y Γ γ₂
      e  : (y : Ob) → EvC H m φ y Γ (I₁.⟦ θ ⟧S ((γ₁ , a₁) , y)) γ₂ (coeCᴿ H m φ y (symᶠ (E y)) γᵣ) (ω y)

  module AtLevel (L : Lvl) where

    open Lvl L using (Γ ; B ; θ ; yl ; nθ) renaming (m to mL)
    module N = Next L
    open Sem.AtLevel H m L using (restrict)

    A : Ty Γ
    A = ΠW mL B

    -- The translated points, and restrict's domain at y.
    δθ : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) → Ob → I₁.⟦ 𝒞C Γ ⟧C
    δθ γ₁ a₁ y = I₁.⟦ θ ⟧S ((γ₁ , a₁) , y)

    Qθ : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) (y : Ob) → I₁.⟦ A ⟧T γ₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (δθ γ₁ a₁ y))
    Qθ γ₁ a₁ y = hap I₁.⟦ []sq (sym≈s nθ) ⟧≈ ((γ₁ , a₁) , y)

    Dy : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) → Ob → Set
    Dy γ₁ a₁ y = I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , coeᶠ (Qθ γ₁ a₁ y) a₁)

    -- The J-extension of a next cell, at y, and moved into Dy.
    QF : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) (a₁' : I₁.⟦ N.K' ⟧T (γ₁ , a₁)) (y : Ob)
       → I₁.⟦ A ⟧T γ₁ ≡ᶠ I₁.⟦ A ⟧T (I₁.⟦ 𝒞p Γ ⟧S (δθ γ₁ a₁ y))
    QF γ₁ a₁ a₁' y = hap I₁.⟦ []sq (sym≈s N.ns) ⟧≈ (((γ₁ , a₁) , a₁') , y)

    ĉv : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) (a₁' : I₁.⟦ N.K' ⟧T (γ₁ , a₁)) (y : Ob)
       → I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , coeᶠ (QF γ₁ a₁ a₁' y) a₁)
    ĉv γ₁ a₁ a₁' y = I₁.⟦ N.ĉ ⟧t (((γ₁ , a₁) , a₁') , y)

    FD : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) (a₁' : I₁.⟦ N.K' ⟧T (γ₁ , a₁)) (y : Ob)
       → I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , coeᶠ (QF γ₁ a₁ a₁' y) a₁) ≡ᶠ Dy γ₁ a₁ y
    FD γ₁ a₁ a₁' y = apᶠ (λ v → I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , v)) (coe-irrᶠ (QF γ₁ a₁ a₁' y) (Qθ γ₁ a₁ y) a₁)

    ĉD : (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) (a₁' : I₁.⟦ N.K' ⟧T (γ₁ , a₁)) (y : Ob) → Dy γ₁ a₁ y
    ĉD γ₁ a₁ a₁' y = coeᶠ (FD γ₁ a₁ a₁' y) (ĉv γ₁ a₁ a₁' y)

    -- The computation rule of the J-extension, at the canonical points.
    JβR : Set
    JβR = (γ₁ : I₁.⟦ Γ ⟧C) (a₁ : I₁.⟦ A ⟧T γ₁) (a₁' : I₁.⟦ N.K' ⟧T (γ₁ , a₁))
        → fst (restrict (γ₁ , a₁)) (ĉD γ₁ a₁ a₁') ≡ a₁'

    ------------------------------------------------------------------
    -- The evaluation lemma, and the next level's data.

    toB : LFam L → BFam H m φ Γ
    toB G = bfam γ₁ γ₂ γᵣ (δθ γ₁ a₁) E ω e
      where open LFam G

    module _ (twB : Tw (fstW mL) B) (G : LFam L) (c₂ : I₂.⟦ A ⟧T (LFam.γ₂ G))
             (č : (y : Ob) → Omega.ΩT H y A (LFam.ω G y) c₂) where

      open LFam G

      T : Ob → Set
      T y = I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , coeᶠ (EA H m φ y A (E y)) a₁)

      o : isOTO (QΠ (λ y → Qx H m φ y A (E y) (e y)) {a₁} č)
      o = evalCell H m φ mL B twB (toB G) a₁ c₂ č

      module O = OTO o

      TD : (y : Ob) → T y ≡ᶠ Dy γ₁ a₁ y
      TD y = apᶠ (λ v → I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , v)) (coe-irrᶠ (EA H m φ y A (E y)) (Qθ γ₁ a₁ y) a₁)

      ΠTD : ((y : Ob) → T y) ≃ ((y : Ob) → Dy γ₁ a₁ y)
      ΠTD = Π-fib (λ y → ≡ᶠ→≃ (TD y))

      C4 : ⟦ A ⟧Tᴿ γᵣ a₁ c₂ ≃ I₁.⟦ N.K' ⟧T (γ₁ , a₁)
      C4 = O.equiv ● ΠTD ● restrict (γ₁ , a₁)

      module _ (jβ : JβR) (a₁' : I₁.⟦ N.K' ⟧T (γ₁ , a₁)) where

        ρ : ⟦ A ⟧Tᴿ γᵣ a₁ c₂
        ρ = inv C4 a₁'

        -- The family related to ρ by (i) is ĉ's.
        eqD : fst ΠTD (O.to ρ) ≡ ĉD γ₁ a₁ a₁'
        eqD = sym (inv-η R (fst ΠTD (O.to ρ))) ∙ ap (inv R) (inv-ε C4 a₁' ∙ sym (jβ γ₁ a₁ a₁')) ∙ inv-η R (ĉD γ₁ a₁ a₁')
          where R = restrict (γ₁ , a₁)

        P' : Ob → I₁.⟦ N.Ξ' ▷o ⟧C
        P' y = ((γ₁ , a₁) , a₁') , y

        pv : (y : Ob) → coeᶠ (EA H m φ y A (E y)) a₁ ≡ᶠ coeᶠ (QF γ₁ a₁ a₁' y) a₁
        pv y = coe-irrᶠ (EA H m φ y A (E y)) (QF γ₁ a₁ a₁' y) a₁

        âEq : (y : Ob) → coeᶠ (apᶠ (λ v → I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , v)) (pv y)) (O.to ρ y) ≡ ĉv γ₁ a₁ a₁' y
        âEq y =
          ≡ᶠ→≡ (trᶠ (coe-irrᶠ (apᶠ (λ v → I₁.⟦ 𝒞T A ⟧T (δθ γ₁ a₁ y , v)) (pv y))
                               (trᶠ (TD y) (symᶠ (FD γ₁ a₁ a₁' y))) (O.to ρ y))
                    (symᶠ (coe-trᶠ (TD y) (symᶠ (FD γ₁ a₁ a₁' y)) (O.to ρ y))))
          ∙ ap (coeᶠ (symᶠ (FD γ₁ a₁ a₁' y))) (happly eqD y)
          ∙ ≡ᶠ→≡ (coe-sym-coeᶠ (FD γ₁ a₁ a₁' y) (ĉv γ₁ a₁ a₁' y))

        -- The evaluation relation at ρ and the J-extension.
        q' : (y : Ob) → EvT H m φ y A (e y) (trRel H m φ y A (symᶠ (E y)) (QF γ₁ a₁ a₁' y) ρ) (č y) (ĉv γ₁ a₁ a₁' y)
        q' y = EvT-move y A (e y) (pv y)
                        (trRel-irr y A (symᶠ (E y)) (EA H m φ y A (E y)) (QF γ₁ a₁ a₁' y) ρ)
                        (âEq y) (O.toC ρ y)

        E' : (y : Ob) → I₁.⟦ 𝒞p N.Ξ ⟧S (I₁.⟦ N.θ' ⟧S (P' y)) ≡ᶠ (γ₁ , a₁)
        E' y = pairE A (E y) (QF γ₁ a₁ a₁' y) a₁

        e' : (y : Ob) → EvC H m φ y N.Ξ (I₁.⟦ N.θ' ⟧S (P' y)) (γ₂ , c₂)
                            (coeCᴿ H m φ y {N.Ξ} (symᶠ (E' y)) (γᵣ , ρ)) (ω y , č y)
        e' y = coeᶠ (apᶠ (λ Z → EvC H m φ y N.Ξ (I₁.⟦ N.θ' ⟧S (P' y)) (γ₂ , c₂) Z (ω y , č y))
                         (symᶠ (coeCᴿ▷ y A (E y) (QF γ₁ a₁ a₁' y) γᵣ ρ)))
                    (e y , q' y)

        next : LFam N.next
        next = lfam (γ₁ , a₁) a₁' (γ₂ , c₂) (γᵣ , ρ) E' (λ y → ω y , č y) e'

  ----------------------------------------------------------------------
  -- (Jβ) at every level (Evaluation.JBetaRestricted), discharging the
  -- hypothesis: the data and the evaluation lemma at every level of the
  -- tower, given the per-level inputs.

  jβAt : (n : ℕᵉ) → AtLevel.JβR (tower n)
  jβAt n = AtL.JβR H m (tower n)
