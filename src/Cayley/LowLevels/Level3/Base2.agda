{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The explicit base at level 2: an equivalence from functoriality witnesses
-- with hexagon fillers to homomorphisms of level-1 structures, whose two
-- ends are given by explicit relational data.
--
-- It refines Level3.Base1, as Level3.Base0 refines Level2.Base.  The proof
-- at level 3 needs the forward map of the base in explicit form, ends
-- included:
--
--   Θ₁ˣ : RHom₁ F m n α α' ≃ Hom E₁ F (lift m , lift α) (lift n , lift α')
--   fst Θ₁ˣ (φ , h) = ( normal-form sections
--                     , inv SIPE₁ (refl⁵ , hx⊤ h)
--                     , inv SIPE₁ (refl⁵ , hx⊥ h) )
--
-- with hx⊤ h = sym (∙-unitʳ _ ∙ (apProj β ∙ ap toC PEα ∙ t_h)), where t_h is
-- the datum of the hexagon h at ⊤ (E5 in Level2.CoreLemma), and likewise at
-- ⊥.  So the level-2 relational ends of Θ₁ˣ (φ , h) are read off by inv-ε of
-- SIPE₁, and are in the form the level-3 projections expect
-- (Level3.EndProjections).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Base2 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃ ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob
open import Cayley.LowLevels.Level3.Base0 Ob
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.IdentityPrinciple2 Ob using (SIPE₁)
open import Cayley.LowLevels.Level3.EndProjections Ob using (module Top ; module Bot)
open import Cayley.LowLevels.Level3.CollageAssociators Ob using (Ξᵒ ; βᵒ ; PEαᵒ)

------------------------------------------------------------------------
-- Pointwise equivalences with explicit inverses.

-- (w ≡ z) ≃ (u ≡ z), by precomposition with a two-step path.
Aeq : {A : Set ℓ} {u v w z : A} (a : u ≡ v) (b : v ≡ w) → (w ≡ z) ≃ (u ≡ z)
Aeq a b = (λ t → a ∙ b ∙ t) , qinv→isEquiv (λ E → sym (a ∙ b) ∙ E) (η a b) (ε a b)
  where
    η : {A : Set ℓ} {u v w z : A} (a : u ≡ v) (b : v ≡ w) (t : w ≡ z) → sym (a ∙ b) ∙ (a ∙ b ∙ t) ≡ t
    η refl refl t = refl
    ε : {A : Set ℓ} {u v w z : A} (a : u ≡ v) (b : v ≡ w) (E : u ≡ z) → a ∙ b ∙ (sym (a ∙ b) ∙ E) ≡ E
    ε refl refl E = refl

-- (b ≡ c) ≃ (c ≡ b ∙ refl): the unit form of a hexagon along a strict map.
unitE : {A : Set ℓ} {x y : A} {b c : x ≡ y} → (b ≡ c) ≃ (c ≡ b ∙ refl)
unitE {b = b} = (λ E → sym (∙-unitʳ b ∙ E)) , qinv→isEquiv (λ hx → sym (∙-unitʳ b) ∙ sym hx) (η b) (ε b)
  where
    η : {A : Set ℓ} {x y : A} (b' : x ≡ y) {c : x ≡ y} (E : b' ≡ c)
      → sym (∙-unitʳ b') ∙ sym (sym (∙-unitʳ b' ∙ E)) ≡ E
    η refl refl = refl
    ε : {A : Set ℓ} {x y : A} (b' : x ≡ y) {c : x ≡ y} (hx : c ≡ b' ∙ refl)
      → sym (∙-unitʳ b' ∙ (sym (∙-unitʳ b') ∙ sym hx)) ≡ hx
    ε refl refl = refl

-- The fibre over the level-1 part of an explicit base: associator
-- sections with hexagons along the two projections.
module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) (α : Assoc m) (α' : Assoc n) where

  Fib₁ : Σ ((p : hProp) → S₀ (GIG F p)) (RelEnds F m n) → Set₁
  Fib₁ (σ₀ , ψ⊤ , ψ⊥) =
    Σ ((p : hProp) → AssocFam (GIG F p) (σ₀ p))
      (λ τ → Hex' (fE (Eᵀ F)) (lower (σ₀ ⊤ₚ)) m ψ⊤ (lower (τ ⊤ₚ)) α
           × Hex' (fE (Eᴮ F)) (lower (σ₀ ⊥ₚ)) n ψ⊥ (lower (τ ⊥ₚ)) α')

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
         (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n) where

  private
    n' = nφ F m n φ
    σ = sec F n'

    to : {a b : Ob} → GI (F a b) ⊤ₚ → H a b
    to {a} {b} = fst (GI-⊤ (F a b))

    bt : {a b : Ob} → GI (F a b) ⊥ₚ → K a b
    bt {a} {b} = fst (GI-⊥ (F a b))

  open Sides F n'

  ----------------------------------------------------------------------
  -- Level2.CoreLemma.E5 with opaque leaves.  The pointwise solution (Pt) and the
  -- reindexing to canonical points (Reidx) are made opaque, with their
  -- forward maps recorded; so the normal data of a hexagon has its
  -- codomain part c'₀ judgmentally, while its fibre part never unfolds.

  private
    tot : {X Y' : Set} (f : X → Y') → X ≃ Σ Y' (fib f)
    tot f = (λ x → f x , x , refl)
          , qinv→isEquiv (λ z → fst (snd z)) (λ _ → refl) (λ { (y , x , refl) → refl })

    Dg : (a b d x : Ob) → Σ (K b d) (fib (F b d)) → Set
    Dg a b d x zg = (zf : Σ (K a b) (fib (F a b))) (zh : Σ (K x a) (fib (F x a)))
                  → Hx F m n φ α α' (a , b , d , x , fst zg , fst zf , fst zh) (snd zg , snd zf , snd zh)

  abstract
    Ptᵒ : (y : Y₃ F) (e : Φ₃ F y)
        → Σ (D' y (c'₀ F m n φ α α' y) e) (T F m n φ α α' (c'₀ F m n φ α α') y e) ≃ Hx F m n φ α α' y e
    Ptᵒ = Pt F m n φ α α'

    Ptᵒ-fst : (y : Y₃ F) (e : Φ₃ F y) (w : Σ (D' y (c'₀ F m n φ α α' y) e) (T F m n φ α α' (c'₀ F m n φ α α') y e))
            → fst (Ptᵒ y e) w ≡ fst (Pt F m n φ α α' y e) w
    Ptᵒ-fst y e w = refl

    Reidxᵒ : ((y : Y₃ F) (e : Φ₃ F y) → Hx F m n φ α α' y e) ≃ Hex' F m n φ α α'
    Reidxᵒ =
        ( (λ k a b d x zg zf zh → k (a , b , d , x , fst zg , fst zf , fst zh) (snd zg , snd zf , snd zh))
        , qinv→isEquiv (λ k → λ { (a , b , d , x , yg , yf , yh) (eg , ef , eh) →
                                    k a b d x (yg , eg) (yf , ef) (yh , eh) })
                       (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x →
            Π-base (tot (F b d)) (Dg a b d x)
          ● Π-fib (λ g →
              Π-base (tot (F a b))
                     (λ zf → (zh : Σ (K x a) (fib (F x a)))
                           → Hx F m n φ α α' (a , b , d , x , F b d g , fst zf , fst zh) ((g , refl) , snd zf , snd zh))
            ● Π-fib (λ f →
                Π-base (tot (F x a))
                       (λ zh → Hx F m n φ α α' (a , b , d , x , F b d g , F a b f , fst zh) ((g , refl) , (f , refl) , snd zh))))))))

    Reidxᵒ-fst : (k : (y : Y₃ F) (e : Φ₃ F y) → Hx F m n φ α α' y e)
               → fst Reidxᵒ k
               ≡ (λ a b d x g f h → k (a , b , d , x , F b d g , F a b f , F x a h) ((g , refl) , (f , refl) , (h , refl)))
    Reidxᵒ-fst k = refl

  E5ᵒ : Σ (N' F m n φ α α') (λ ν → TopY F m n φ α α' (fst ν) (snd ν) × (fst ν ≡ c'₀ F m n φ α α'))
      ≃ Hex' F m n φ α α'
  E5ᵒ =
      ( (λ { ((c' , d') , t , q) → c' , q , d' , t })
      , qinv→isEquiv (λ { (c' , q , d' , t) → (c' , d') , t , q }) (λ _ → refl) (λ _ → refl))
    ● Σ-singl-l {P = λ c' → Σ ((y : Y₃ F) (e : Φ₃ F y) → D' y (c' y) e) (TopY F m n φ α α' c')}
                (c'₀ F m n φ α α')
    ● ( (λ { (d' , t) y e → d' y e , t y e })
      , qinv→isEquiv (λ k → (λ y e → fst (k y e)) , (λ y e → snd (k y e))) (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ y → Π-fib (λ e → Ptᵒ y e))
    ● Reidxᵒ

  ----------------------------------------------------------------------
  -- The ⊤-end condition from the ⊤-data, explicitly.

  G⊤ : (ν : N' F m n φ α α')
     → TopY F m n φ α α' (fst ν) (snd ν) ≃ Top⊤ F m n φ α α' (βᵒ F m n φ α α' ν ⊤ₚ)
  G⊤ ν =
      ( (λ t a b d g f x h → t (a , b , d , x , fst g , fst f , fst h) (snd g tt , snd f tt , snd h tt))
      , qinv→isEquiv
          (λ k → λ { (a , b , d , x , yg , yf , yh) (eg , ef , eh) →
                       k a b d (yg , λ _ → eg) (yf , λ _ → ef) x (yh , λ _ → eh) })
          (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        Aeq (Top.apProj (F x d) (βᵒ F m n φ α α' ν ⊤ₚ a b d g f x h))
            (ap (Top.toC (F x d))
                (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f x h)))))))))

  G⊥ : (ν : N' F m n φ α α')
     → (fst ν ≡ c'₀ F m n φ α α') ≃ Bot⊥ F m n φ α α' (βᵒ F m n φ α α' ν ⊥ₚ)
  G⊥ ν =
      happlyE
    ● ( (λ r a b d yg yf x yh → r (a , b , d , x , yg , yf , yh))
      , qinv→isEquiv (λ { k (a , b , d , x , yg , yf , yh) → k a b d yg yf x yh })
                     (λ _ → refl) (λ _ → refl))
    ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d →
          Π-base (GI-⊥ (F b d))
                 (λ yg → (yf : K a b) (x : Ob) (yh : K x a)
                       → fst ν (a , b , d , x , yg , yf , yh) ≡ α' a b d yg yf x yh)
        ● Π-fib (λ g →
            Π-base (GI-⊥ (F a b))
                   (λ yf → (x : Ob) (yh : K x a)
                         → fst ν (a , b , d , x , fst g , yf , yh) ≡ α' a b d (fst g) yf x yh)
          ● Π-fib (λ f → Π-fib (λ x →
              Π-base (GI-⊥ (F x a))
                     (λ yh → fst ν (a , b , d , x , fst g , fst f , yh) ≡ α' a b d (fst g) (fst f) x yh)
            ● Π-fib (λ h →
                Aeq (Bot.apProj (F x d) (βᵒ F m n φ α α' ν ⊥ₚ a b d g f x h))
                    (ap (Bot.btC (F x d))
                        (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f x h)))))))))

  -- The hexagons along the projections, in unit form.
  Fl⊤ : (β : Assoc (lower (σ ⊤ₚ)))
      → Top⊤ F m n φ α α' β ≃ Hex' (fE (Eᵀ F)) (lower (σ ⊤ₚ)) m (λ a b c g f → refl) β α
  Fl⊤ β =
      Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        unitE {b = ap to (β a b d g f x h)})))))))
    ● ( (λ k a b d x g f h → k a b d g f x h)
      , qinv→isEquiv (λ k a b d g f x h → k a b d x g f h) (λ _ → refl) (λ _ → refl))

  Fl⊥ : (β : Assoc (lower (σ ⊥ₚ)))
      → Bot⊥ F m n φ α α' β ≃ Hex' (fE (Eᴮ F)) (lower (σ ⊥ₚ)) n (λ a b c g f → refl) β α'
  Fl⊥ β =
      Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ g → Π-fib (λ f → Π-fib (λ x → Π-fib (λ h →
        unitE {b = ap bt (β a b d g f x h)})))))))
    ● ( (λ k a b d x g f h → k a b d g f x h)
      , qinv→isEquiv (λ k a b d g f x h → k a b d x g f h) (λ _ → refl) (λ _ → refl))

  E3ᵒ : Σ ((p : hProp) → AssocFam (GIG F p) (σ p))
          (λ τ → Top⊤ F m n φ α α' (lower (τ ⊤ₚ)) × Bot⊥ F m n φ α α' (lower (τ ⊥ₚ)))
      ≃ Σ (N' F m n φ α α') (λ ν → Top⊤ F m n φ α α' (βᵒ F m n φ α α' ν ⊤ₚ) × Bot⊥ F m n φ α α' (βᵒ F m n φ α α' ν ⊥ₚ))
  E3ᵒ = ≃-sym (Σ-base (Ξᵒ F m n φ α α')
                      (λ τ → Top⊤ F m n φ α α' (lower (τ ⊤ₚ)) × Bot⊥ F m n φ α α' (lower (τ ⊥ₚ))))

  ----------------------------------------------------------------------
  -- The level-2 core, explicit direction, with explicit ends.

  Core'ˣ : Hex' F m n φ α α' ≃ Fib₁ F m n α α' (sec F n' , (λ a b c g f → refl) , (λ a b c g f → refl))
  Core'ˣ = ≃-sym
    ( Σ-fib (λ τ → ×-equiv (≃-sym (Fl⊤ (lower (τ ⊤ₚ)))) (≃-sym (Fl⊥ (lower (τ ⊥ₚ)))))
    ● E3ᵒ
    ● Σ-fib (λ ν → ×-equiv (≃-sym (G⊤ ν)) (≃-sym (G⊥ ν)))
    ● E5ᵒ )

  -- The normal data of the associator section of a hexagon, its ⊤-data,
  -- and the two relational ends, explicitly.
  νx : Hex' F m n φ α α' → N' F m n φ α α'
  νx h = fst (inv E5ᵒ h)

  tx : (h : Hex' F m n φ α α') → TopY F m n φ α α' (fst (νx h)) (snd (νx h))
  tx h = fst (snd (inv E5ᵒ h))

  hx⊤ : (h : Hex' F m n φ α α')
      → Hex' (fE (Eᵀ F)) (lower (σ ⊤ₚ)) m (λ a b c g f → refl) (βᵒ F m n φ α α' (νx h) ⊤ₚ) α
  hx⊤ h = fst (Fl⊤ (βᵒ F m n φ α α' (νx h) ⊤ₚ)) (fst (G⊤ (νx h)) (tx h))

  hx⊥ : (h : Hex' F m n φ α α')
      → Hex' (fE (Eᴮ F)) (lower (σ ⊥ₚ)) n (λ a b c g f → refl) (βᵒ F m n φ α α' (νx h) ⊥ₚ) α'
  hx⊥ h = fst (Fl⊥ (βᵒ F m n φ α α' (νx h) ⊥ₚ)) (fst (G⊥ (νx h)) refl)

  Core'ˣ-β : (h : Hex' F m n φ α α')
           → fst Core'ˣ h ≡ (fst (Ξᵒ F m n φ α α') (νx h) , hx⊤ h , hx⊥ h)
  Core'ˣ-β h = refl

  -- The same equivalence, with the explicit forward map as its syntactic
  -- forward map (so that downstream conversion never unfolds the chain).
  Core'ˣˣ : Hex' F m n φ α α' ≃ Fib₁ F m n α α' (sec F n' , (λ a b c g f → refl) , (λ a b c g f → refl))
  Core'ˣˣ = (λ h → fst (Ξᵒ F m n φ α α') (νx h) , hx⊤ h , hx⊥ h) , snd Core'ˣ

------------------------------------------------------------------------
-- The explicit base at level 2.

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K) (α : Assoc m) (α' : Assoc n) where

  private
    RE : ((p : hProp) → E₁ (GIG F p)) → Set
    RE σ₁ = RHom₁ (fE (Eᵀ F)) (lower (fst (σ₁ ⊤ₚ))) m (lower (snd (σ₁ ⊤ₚ))) α
          × RHom₁ (fE (Eᴮ F)) (lower (fst (σ₁ ⊥ₚ))) n (lower (snd (σ₁ ⊥ₚ))) α'

    Θ₀'' : isFunctor F m n ≃ Σ ((p : hProp) → S₀ (GIG F p)) (RelEnds F m n)
    Θ₀'' = (λ φ → sec F (nφ F m n φ) , (λ a b c g f → refl) , (λ a b c g f → refl)) , snd (Θ₀' F m n)

    Λ₁ : RHom₁ F m n α α' ≃ Σ (Σ ((p : hProp) → S₀ (GIG F p)) (RelEnds F m n)) (Fib₁ F m n α α')
    Λ₁ = Σ-fib (λ φ → Core'ˣˣ F m n φ α α')
       ● Σ-base Θ₀'' (Fib₁ F m n α α')

    Rearr : Σ (Σ ((p : hProp) → S₀ (GIG F p)) (RelEnds F m n)) (Fib₁ F m n α α')
          ≃ Σ ((p : hProp) → E₁ (GIG F p)) RE
    Rearr =
        (λ { ((σ₀ , ψ⊤ , ψ⊥) , τ , h⊤ , h⊥) → (λ p → σ₀ p , τ p) , (ψ⊤ , h⊤) , (ψ⊥ , h⊥) })
      , qinv→isEquiv
          (λ { (σ₁ , (ψ⊤ , h⊤) , (ψ⊥ , h⊥)) →
                 ((λ p → fst (σ₁ p)) , ψ⊤ , ψ⊥) , (λ p → snd (σ₁ p)) , h⊤ , h⊥ })
          (λ _ → refl) (λ _ → refl)

    Dc : Hom E₁ F (lift m , lift α) (lift n , lift α') ≃ Σ ((p : hProp) → E₁ (GIG F p)) RE
    Dc = Σ-fib (λ σ₁ →
           ×-equiv (SIPE₁ (Eᵀ F) (lower (fst (σ₁ ⊤ₚ))) (lower (snd (σ₁ ⊤ₚ))) (lift m , lift α))
                   (SIPE₁ (Eᴮ F) (lower (fst (σ₁ ⊥ₚ))) (lower (snd (σ₁ ⊥ₚ))) (lift n , lift α')))

  Θ₁ˣ : RHom₁ F m n α α' ≃ Hom E₁ F (lift m , lift α) (lift n , lift α')
  Θ₁ˣ = Λ₁ ● Rearr ● ≃-sym Dc

  -- The forward map: normal-form sections, and ends inv SIPE₁ of the
  -- explicit relational ends.
  Θ₁ˣ-β : (φ : isFunctor F m n) (h : Hex' F m n φ α α')
        → fst Θ₁ˣ (φ , h)
        ≡ ( (λ p → sec F (nφ F m n φ) p , fst (Ξᵒ F m n φ α α') (νx F m n φ α α' h) p)
          , inv (SIPE₁ (Eᵀ F) (lower (sec F (nφ F m n φ) ⊤ₚ))
                       (lower (fst (Ξᵒ F m n φ α α') (νx F m n φ α α' h) ⊤ₚ)) (lift m , lift α))
                ((λ a b c g f → refl) , hx⊤ F m n φ α α' h)
          , inv (SIPE₁ (Eᴮ F) (lower (sec F (nφ F m n φ) ⊥ₚ))
                       (lower (fst (Ξᵒ F m n φ α α') (νx F m n φ α α' h) ⊥ₚ)) (lift n , lift α'))
                ((λ a b c g f → refl) , hx⊥ F m n φ α α' h) )
  Θ₁ˣ-β φ h = refl
