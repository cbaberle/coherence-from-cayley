{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under the parametricity axiom, sections of a glue type over all
-- propositions have a normal form: a function on the codomain, and data on
-- the fibres.
--
-- This is the general form of the structure-homomorphism principle.  The
-- coherence cells of the recursion are iterated identity types between
-- composites of operations, and each of them is a glue type at the collage
-- once the cells below it are in normal form, so that the principle applies
-- again one dimension up.
--
-- Fix a type Y of "codomain data" and a family Φ over Y of "fibres"
-- (for the collage of f : X → Y, Φ = fib f; for several arguments,
-- products of such).  A partial element over y is u : ⟨p⟩ → Φ y.  Given
-- small families C over Y and D over C, the *glue type*
--
--     Gl p y u  :≡  Σ (c : C y). Π (π : ⟨p⟩). D y c (u π)
--
-- has a codomain part c, which is small and does not depend on p, and a
-- fibre part, which only exists to the extent that p holds.  Collages are
-- glue types (C = Y, D y c _ = fib f c, no arguments), and identity types of
-- glue types are glue types (GlueId, below).  So, once its earlier
-- components are in normal form, every component of every level of the
-- Cayley recursion is a glue type at the collage.
--
-- GlueE: under PA, sections of a glue type over all partial elements are
-- equivalent to *normal data*: a codomain function c, and fibre data d
-- defined only on total elements.  Its forward map is, definitionally,
-- the normal-form reconstruction rec, so data depending on a section can
-- be carried along by Σ-base without transport.
--
-- HomE≃Rel: sections with prescribed ⊤- and ⊥-ends are equivalent to the
-- relational condition  Π (w : Σ Y Φ). t (fst w) ≡ fst (s w).
--
-- SHP-id and SHP-bin are the instances with zero and two arguments.
------------------------------------------------------------------------

module Cayley.Collage.Glue where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.ConeContraction
open import Cayley.Collage.HomomorphismPrinciple using (pointed-hProp-contr)

module GlueSHP {Y : Set} (Φ : Y → Set) (C : Y → Set) (D : (y : Y) → C y → Φ y → Set) where

  Gl : (p : hProp) (y : Y) → (⟨ p ⟩ → Φ y) → Set
  Gl p y u = Σ (C y) (λ c → (π : ⟨ p ⟩) → D y c (u π))

  -- The glue fibre at p, and sections over the cylinder of partial
  -- elements.
  Fib : hProp → Set
  Fib p = (y : Y) (u : ⟨ p ⟩ → Φ y) → Gl p y u

  Sec : Set₁
  Sec = (p : hProp) → Fib p

  -- Normal data.
  N : Set
  N = Σ ((y : Y) → C y) (λ c → (y : Y) (e : Φ y) → D y (c y) e)

  rec : N → Sec
  rec (c , d) p y u = c y , λ π → d y (u π)

  -- The two ends.  The ⊤-end is indexed by total elements, the ⊥-end by
  -- codomain data alone.
  End⊤ : Set
  End⊤ = (w : Σ Y Φ) → Σ (C (fst w)) (λ c → D (fst w) c (snd w))

  End⊥ : Set
  End⊥ = (y : Y) → C y

  -- The fibres at the two ends are the two ends.
  E⊤ : Fib ⊤ₚ ≃ End⊤
  E⊤ = (λ g w → fst (g (fst w) (λ _ → snd w)) , snd (g (fst w) (λ _ → snd w)) tt)
     , qinv→isEquiv (λ s y u → fst (s (y , u tt)) , λ _ → snd (s (y , u tt)))
                    (λ _ → refl) (λ _ → refl)

  E⊥ : Fib ⊥ₚ ≃ End⊥
  E⊥ = (λ g y → fst (g y ⊥-elim))
     , qinv→isEquiv (λ t y u → t y , λ ())
         (λ g → funext λ y → funext λ u →
            Σ-path (ap (λ v → fst (g y v)) (funext (λ ())))
                   (funext (λ ())))
         (λ _ → refl)

  ev⊤ : Sec → End⊤
  ev⊤ σ = fst E⊤ (σ ⊤ₚ)

  ev⊥ : Sec → End⊥
  ev⊥ σ = fst E⊥ (σ ⊥ₚ)

  private
    -- Fibre parts over an arbitrary codomain part.
    FP : ((p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → C y) → Set₁
    FP ν = (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) (π : ⟨ p ⟩) → D y (ν p y u) (u π)

    -- PA, via the cone lemma: codomain parts are constant.
    coneE' : ((y : Y) → C y) ≃ ((p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → C y)
    coneE' = (λ c p y u → c y)
           , qinv→isEquiv (λ ν y → ν ⊥ₚ y ⊥-elim) (λ _ → refl)
               (λ ν → funext λ p → funext λ y → funext λ u →
                  cone (λ p' u' (_ : ⟨ p' ⟩ → ⊤) → ν p' y u') p u (λ _ → tt))

    -- Fibre data on total elements, as functions out of ⊤.
    Sa : (c : (y : Y) → C y)
       → ((y : Y) (e : Φ y) → D y (c y) e) ≃ ((y : Y) (u : ⊤ → Φ y) → D y (c y) (u tt))
    Sa c = (λ d y u → d y (u tt))
         , qinv→isEquiv (λ d' y e → d' y (λ _ → e)) (λ _ → refl) (λ _ → refl)

    -- Inhabited propositions are contractible, so fibre data at ⊤ extends
    -- uniquely to all p that hold.
    Sb : (c : (y : Y) → C y)
       → ((y : Y) (u : ⊤ → Φ y) → D y (c y) (u tt))
       ≃ ((pw : Σ hProp ⟨_⟩) (y : Y) (u : ⟨ fst pw ⟩ → Φ y) → D y (c y) (u (snd pw)))
    Sb c = fwd , qinv→isEquiv bwd (λ _ → refl) fwd-bwd
      where
        Tgt = (pw : Σ hProp ⟨_⟩) (y : Y) (u : ⟨ fst pw ⟩ → Φ y) → D y (c y) (u (snd pw))

        fwd : ((y : Y) (u : ⊤ → Φ y) → D y (c y) (u tt)) → Tgt
        fwd d' pw y u = d' y (λ _ → u (snd pw))

        bwd : Tgt → (y : Y) (u : ⊤ → Φ y) → D y (c y) (u tt)
        bwd φ y u = φ (⊤ₚ , tt) y u

        lem : (φ : Tgt) (z : Σ hProp ⟨_⟩) → (⊤ₚ , tt) ≡ z
            → (y : Y) (u : ⟨ fst z ⟩ → Φ y) → φ (⊤ₚ , tt) y (λ _ → u (snd z)) ≡ φ z y u
        lem φ _ refl y u = refl

        fwd-bwd : (φ : Tgt) → fwd (bwd φ) ≡ φ
        fwd-bwd φ = funext λ z → funext λ y → funext λ u →
          lem φ z (isContr→isProp pointed-hProp-contr (⊤ₚ , tt) z) y u

    Sc : (c : (y : Y) → C y)
       → ((pw : Σ hProp ⟨_⟩) (y : Y) (u : ⟨ fst pw ⟩ → Φ y) → D y (c y) (u (snd pw)))
       ≃ FP (λ p y u → c y)
    Sc c = (λ φ p y u π → φ (p , π) y u)
         , qinv→isEquiv (λ ψ pw y u → ψ (fst pw) y u (snd pw)) (λ _ → refl) (λ _ → refl)

    AC : Σ ((p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → C y) FP ≃ Sec
    AC = (λ { (ν , φ) p y u → ν p y u , φ p y u })
       , qinv→isEquiv (λ σ → (λ p y u → fst (σ p y u)) , (λ p y u → snd (σ p y u)))
                      (λ _ → refl) (λ _ → refl)

  GlueE : N ≃ Sec
  GlueE = Σ-fib (λ c → Sa c ● Sb c ● Sc c) ● Σ-base coneE' FP ● AC

  -- The forward map is the reconstruction, definitionally.
  GlueE-β : (n : N) → fst GlueE n ≡ rec n
  GlueE-β n = refl

  ----------------------------------------------------------------------
  -- Sections with prescribed ends.

  private
    -- Σ (b : B c₀). (c₀ , b) ≡ w  is the type of paths c₀ ≡ fst w.
    tr-singl : {C' : Set} (B' : C' → Set) {c₀ c₁ : C'} (q : c₀ ≡ c₁) (w₂ : B' c₁)
             → isContr (Σ (B' c₀) (λ b → tr B' q b ≡ w₂))
    tr-singl B' refl w₂ = (w₂ , refl) , λ { (b , refl) → refl }

    pt : {C' : Set} {B' : C' → Set} (c₀ : C') (w : Σ C' B')
       → Σ (B' c₀) (λ b → _≡_ {A = Σ C' B'} (c₀ , b) w) ≃ (c₀ ≡ fst w)
    pt {B' = B'} c₀ w =
        Σ-fib (λ b → Σ≡E)
      ● ( (λ { (b , q , r) → q , b , r })
        , qinv→isEquiv (λ { (q , b , r) → b , q , r }) (λ _ → refl) (λ _ → refl))
      ● Σ-contr-fib (λ q → tr-singl B' q (snd w))

  module _ (s : End⊤) (t : End⊥) where

    HomE : Set₁
    HomE = Σ Sec (λ σ → (ev⊤ σ ≡ s) × (ev⊥ σ ≡ t))

    Rel : Set
    Rel = (w : Σ Y Φ) → t (fst w) ≡ fst (s w)

    private
      B : Sec → Set
      B σ = (ev⊤ σ ≡ s) × (ev⊥ σ ≡ t)

      D' : (c : (y : Y) → C y) → Set
      D' c = (w : Σ Y Φ) → D (fst w) (c (fst w)) (snd w)

      H1 : HomE ≃ Σ N (λ n → B (rec n))
      H1 = ≃-sym (Σ-base GlueE B)

      H2 : Σ N (λ n → B (rec n))
         ≃ Σ ((y : Y) → C y) (λ c → (c ≡ t)
             × Σ ((y : Y) (e : Φ y) → D y (c y) e)
                 (λ d → (λ (w : Σ Y Φ) → c (fst w) , d (fst w) (snd w)) ≡ s))
      H2 = (λ { ((c , d) , q⊤ , q⊥) → c , q⊥ , d , q⊤ })
         , qinv→isEquiv (λ { (c , q⊥ , d , q⊤) → (c , d) , q⊤ , q⊥ })
                        (λ _ → refl) (λ _ → refl)

      H3 = Σ-singl-l {P = λ c → Σ ((y : Y) (e : Φ y) → D y (c y) e)
                                  (λ d → (λ (w : Σ Y Φ) → c (fst w) , d (fst w) (snd w)) ≡ s)} t

      H4 : Σ ((y : Y) (e : Φ y) → D y (t y) e)
             (λ d → (λ (w : Σ Y Φ) → t (fst w) , d (fst w) (snd w)) ≡ s)
         ≃ Σ (D' t) (λ d → (λ (w : Σ Y Φ) → t (fst w) , d w) ≡ s)
      H4 = Σ-base ( (λ d w → d (fst w) (snd w))
                  , qinv→isEquiv (λ d y e → d (y , e)) (λ _ → refl) (λ _ → refl))
                  (λ d → (λ (w : Σ Y Φ) → t (fst w) , d w) ≡ s)

      H5 : Σ (D' t) (λ d → (λ (w : Σ Y Φ) → t (fst w) , d w) ≡ s)
         ≃ ((w : Σ Y Φ) → Σ (D (fst w) (t (fst w)) (snd w))
                             (λ b → _≡_ {A = Σ (C (fst w)) (λ c → D (fst w) c (snd w))}
                                       (t (fst w) , b) (s w)))
      H5 = Σ-fib (λ d → happlyE)
         ● ( (λ { (d , h) w → d w , h w })
           , qinv→isEquiv (λ k → (λ w → fst (k w)) , (λ w → snd (k w)))
                          (λ _ → refl) (λ _ → refl))

    HomE≃Rel : HomE ≃ Rel
    HomE≃Rel = H1 ● H2 ● H3 ● H4 ● H5 ● Π-fib (λ w → pt (t (fst w)) (s w))

------------------------------------------------------------------------
-- Identity types of glue types are glue types.
--
-- Between two normal-form sections rec nL and rec nR, a path at a point
-- of the cylinder is a path of codomain parts together with, to the
-- extent that p holds, a path of fibre parts over it.  So sections of the
-- identity type are sections of the glue type with
--
--   C' y      = cL y ≡ cR y
--   D' y q e  = tr q (dL y e) ≡ dR y e
--
-- and GlueSHP applies again, one level up.  Iterating gives every
-- iterated identity type in a carrier, i.e. every coherence cell.

tr-Π-dom : {A : Set ℓ} {I : Set ℓ'} (B : A → I → Set ℓ'') {a a' : A} (q : a ≡ a')
           (φ : (i : I) → B a i)
         → tr (λ x → (i : I) → B x i) q φ ≡ (λ i → tr (λ x → B x i) q (φ i))
tr-Π-dom B refl φ = refl

module GlueId {Y : Set} (Φ : Y → Set) (C : Y → Set) (D : (y : Y) → C y → Φ y → Set)
              (nL nR : GlueSHP.N Φ C D) where

  open GlueSHP Φ C D using (rec)

  private
    cL = fst nL
    dL = snd nL
    cR = fst nR
    dR = snd nR

  C' : Y → Set
  C' y = cL y ≡ cR y

  D' : (y : Y) → C' y → Φ y → Set
  D' y q e = tr (λ c → D y c e) q (dL y e) ≡ dR y e

  -- Pointwise, the identity type is the glue type.
  pathE : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y)
        → (rec nL p y u ≡ rec nR p y u) ≃ GlueSHP.Gl Φ C' D' p y u
  pathE p y u =
      Σ≡E
    ● Σ-fib (λ q → pre∙ (sym (tr-Π-dom (λ c π → D y c (u π)) q (λ π → dL y (u π))))
                 ● happlyE)

  SecId : Set₁
  SecId = (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → rec nL p y u ≡ rec nR p y u

  SecIdE : SecId ≃ GlueSHP.Sec Φ C' D'
  SecIdE = Π-fib (λ p → Π-fib (λ y → Π-fib (λ u → pathE p y u)))

  -- Sections of the identity type, in normal form.
  IdE : GlueSHP.N Φ C' D' ≃ SecId
  IdE = GlueSHP.GlueE Φ C' D' ● ≃-sym SecIdE
