{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A general lemma for equivalences built level by level: the counit at level
-- i + 1 projects to the counit at level i.
--
-- The equivalences are those that peel a telescope of cells
-- (Assembly.Peeling.Peel.E), here with every type a variable;
-- TopParts.PeelingCoherence states the result for them.
--
--   ε'ᵒ        an opaque copy of ε' (with ε'ᵒ-β), for statements other
--              modules compare: see below;
--   Sq.sqCoh   a square of equivalences e₁ over e₀ along projections
--              pA, pB, with homotopies n (forward maps) and m (inverse
--              maps): if η of e₁ projects to η of e₀ (Hypη), so does
--              ε'.  By transport from the image of fst e₁, where ε' is
--              ap (fst e₁) η (the triangle identity τ), and J;
--   Comp       Peel.E (suc i)'s five factors (stb, Σ-fib, Σ-base E₀,
--              reassoc, the inverse of Σ-base sts), spelled as Peel
--              spells them: Hypη for their composite E₁, one factor at a
--              time (stepB, stepF, stepS, stepR, each by path induction,
--              and ηT by equivalence induction on sts, where Σ-base
--              ≃-refl's data reduce to refl; ηB … ηS restate the others at
--              η of factor ● rest), coh by Sq.sqCoh, and cohᵒ:
--
--                ap pB (ε'ᵒ E₁ μ)
--                  ≡ nat (inv E₁ μ) ∙ ap (fst E₀) (m μ) ∙ ε'ᵒ E₀ (pB μ),
--              pB μ = (fst (fst S (fst μ)) , fst (snd μ)); nat and m are
--              refl when stb and sts are ≃-refl.
--
-- Univalence is used for ηT only.  The proof of Hypη for the composite (hη)
-- is staged so that no comparison reduces η of a composite: otherwise it
-- takes minutes and many GB to check.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.CounitCoherence where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; τ ; ap-∘ ; Σ-fib ; Σ-base ; trE ; ×-equiv)
open import Cayley.Comparison.Assembly.Peeling using (reassoc)

------------------------------------------------------------------------
-- Generic lemmas.

-- Equivalence induction, with the domain free.
≃-indL : {Y : Set} (Q : (X : Set) → X ≃ Y → Set) → Q Y ≃-refl → (X : Set) (e : X ≃ Y) → Q X e
≃-indL {Y} Q q X e = tr (Q X) (ua-β e) (Jp X (ua e))
  where
    Jp : (X' : Set) (p : X' ≡ Y) → Q X' (idtoeqv p)
    Jp _ refl = q

abstract
  ap-fst-pair : {A : Set} {B : A → Set} {x : A} {b b' : B x} (q : b ≡ b')
              → ap fst (ap (λ v → _,_ {B = B} x v) q) ≡ refl
  ap-fst-pair refl = refl

  ap-fst-Σp : {A : Set} {B : A → Set} {u v : Σ A B} (p : fst u ≡ fst v) (q : tr B p (snd u) ≡ snd v)
            → ap fst (Σ-path {B = B} {u = u} {v = v} p q) ≡ p
  ap-fst-Σp {u = a , b} {v = .a , .b} refl refl = refl

  ap-refl-path : {A B : Set} (f : A → B) {x : A} (q : x ≡ x) → refl ≡ q → refl ≡ ap f q
  ap-refl-path f q refl = refl

------------------------------------------------------------------------
-- An opaque copy of ε'.  Statements meant for other modules use it: a
-- comparison of ε' e b with ε' e' b' (different spellings of the same
-- composite, or of its codomain) reduces both to weak head normal form,
-- which for Peel.E (suc i) is past 10 GB; ε'ᵒ compares by its arguments.

abstract
  ε'ᵒ : {A B : Set} (e : A ≃ B) (b : B) → fst e (inv e b) ≡ b
  ε'ᵒ e b = ε' e b

  ε'ᵒ-β : {A B : Set} (e : A ≃ B) (b : B) → ε'ᵒ e b ≡ ε' e b
  ε'ᵒ-β e b = refl

------------------------------------------------------------------------
-- The square lemma.

module Sq {A₁ B₁ A₀ B₀ : Set} (e₁ : A₁ ≃ B₁) (e₀ : A₀ ≃ B₀) (pA : A₁ → A₀) (pB : B₁ → B₀)
          (n : (a : A₁) → pB (fst e₁ a) ≡ fst e₀ (pA a))
          (m : (b : B₁) → pA (inv e₁ b) ≡ inv e₀ (pB b)) where

  Hypη : Set
  Hypη = (a : A₁) → ap pA (inv-η e₁ a) ≡ m (fst e₁ a) ∙ ap (inv e₀) (n a) ∙ inv-η e₀ (pA a)

  abstract
    L00 : {x y : A₀} (M : x ≡ y) (η' : y ≡ x) → refl ≡ M ∙ η' → refl ≡ ap (fst e₀) M ∙ ap (fst e₀) η'
    L00 refl η' H = ap-refl-path (fst e₀) η' H

    L0 : {c : B₀} {x : A₀} (q : c ≡ fst e₀ x) (M : x ≡ inv e₀ c)
       → refl ≡ M ∙ ap (inv e₀) q ∙ inv-η e₀ x → refl ≡ q ∙ ap (fst e₀) M ∙ ε' e₀ c
    L0 {x = x} refl M H = L00 M (inv-η e₀ x) H ∙ ap (λ z → ap (fst e₀) M ∙ z) (τ e₀ x)

    Lem : {a' a : A₁} (P : a' ≡ a) (M : pA a' ≡ inv e₀ (pB (fst e₁ a)))
        → ap pA P ≡ M ∙ ap (inv e₀) (n a) ∙ inv-η e₀ (pA a)
        → ap pB (ap (fst e₁) P) ≡ n a' ∙ ap (fst e₀) M ∙ ε' e₀ (pB (fst e₁ a))
    Lem {a = a} refl M H = L0 (n a) M H

    sqCoh : Hypη → (b : B₁) → ap pB (ε' e₁ b) ≡ n (inv e₁ b) ∙ ap (fst e₀) (m b) ∙ ε' e₀ (pB b)
    sqCoh hη b = tr S (ε' e₁ b) (atF (inv e₁ b))
      where
        S : B₁ → Set
        S b' = ap pB (ε' e₁ b') ≡ n (inv e₁ b') ∙ ap (fst e₀) (m b') ∙ ε' e₀ (pB b')

        atF : (a : A₁) → S (fst e₁ a)
        atF a = ap (ap pB) (sym (τ e₁ a)) ∙ Lem (inv-η e₁ a) (m (fst e₁ a)) (hη a)

------------------------------------------------------------------------
-- The factors of Peel.E (suc i), one at a time.

-- The second component's first projection, moved back along a path of
-- small points.
LnatG : {S₀ : Set} {As₀ T₀ : S₀ → Set} (U : (la : Σ S₀ As₀) → T₀ (fst la) → Set)
        {la' la : Σ S₀ As₀} (q : la' ≡ la) (b : Σ (T₀ (fst la)) (U la))
      → _≡_ {A = Σ S₀ T₀} (fst la' , fst (tr (λ l → Σ (T₀ (fst l)) (U l)) (sym q) b)) (fst la , fst b)
LnatG U refl b = refl

abstract
  -- stb.
  stepB : {X Y Z : Set} (e : X ≃ Y) (g : Y → Z) (x : X) {z : Y} (p : z ≡ fst e x)
        → ap (λ x' → g (fst e x')) (ap (inv e) p ∙ inv-η e x) ≡ ap g (ε' e z) ∙ ap g p
  stepB e g x refl = ap-∘ (fst e) g (inv-η e x) ∙ ap (ap g) (τ e x) ∙ sym (∙-unitʳ (ap g (ε' e (fst e x))))

  -- Σ-fib.
  stepF : {A : Set} {B C : A → Set} (Φ : (x : A) → B x ≃ C x) (w : Σ A B) {u : Σ A C} (P : u ≡ fst (Σ-fib Φ) w)
        → ap fst (ap (inv (Σ-fib Φ)) P ∙ inv-η (Σ-fib Φ) w) ≡ ap fst P
  stepF Φ w refl = ap-fst-pair (inv-η (Φ (fst w)) (snd w))

  -- Σ-base.
  stepS : {A A' : Set} (e : A ≃ A') (C : A' → Set) (u : Σ A (λ a → C (fst e a))) {v : Σ A' C}
          (P : v ≡ fst (Σ-base e C) u)
        → ap fst (ap (inv (Σ-base e C)) P ∙ inv-η (Σ-base e C) u) ≡ ap (inv e) (ap fst P) ∙ inv-η e (fst u)
  stepS e C u refl = ap-fst-Σp (inv-η e (fst u)) _

  -- reassoc.
  stepR : {A : Set} {T As : A → Set} {Tp : (a : A) → T a → Set}
          {y y' : Σ (Σ A As) (λ la → Σ (T (fst la)) (Tp (fst la)))} (Q : y' ≡ y)
        → ap fst (ap (inv (reassoc {A} {T} {As} {Tp})) Q ∙ refl) ≡ ap (λ z → fst (fst z) , fst (snd z)) Q
  stepR refl = refl

------------------------------------------------------------------------
-- The steps again, each at η of (factor ● rest) with the rest abstract,
-- for the proof of hη below: consecutive steps then meet at one term,
-- the rest as E₁ spells it, and no comparison reduces η of a composite.

private
  ηB : {X Y Z W : Set} (e : X ≃ Y) (e' : Y ≃ W) (g : Y → Z) (x : X)
     → ap (λ x' → g (fst e x')) (inv-η (e ● e') x)
       ≡ ap g (ε' e (inv e' (fst e' (fst e x)))) ∙ ap g (inv-η e' (fst e x))
  ηB e e' g x = stepB e g x (inv-η e' (fst e x))

  ηF : {A W : Set} {B C : A → Set} (Φ : (x : A) → B x ≃ C x) (e' : Σ A C ≃ W) (w : Σ A B)
     → ap fst (inv-η (Σ-fib Φ ● e') w) ≡ ap fst (inv-η e' (fst (Σ-fib Φ) w))
  ηF Φ e' w = stepF Φ w (inv-η e' (fst (Σ-fib Φ) w))

  ηS : {A A' W : Set} (e : A ≃ A') (C : A' → Set) (e' : Σ A' C ≃ W) (u : Σ A (λ a → C (fst e a)))
     → ap fst (inv-η (Σ-base e C ● e') u)
       ≡ ap (inv e) (ap fst (inv-η e' (fst (Σ-base e C) u))) ∙ inv-η e (fst u)
  ηS e C e' u = stepS e C u (inv-η e' (fst (Σ-base e C) u))

  -- reassoc's fibre Tp as a family Tp' over pairs, so that the domain is
  -- spelled Σ (Σ A T) (λ μ → Tp' μ × As (fst μ)), as Σ-base's codomain.
  ηR : {A W : Set} {T As : A → Set} {Tp' : Σ A T → Set}
       (e' : Σ (Σ A As) (λ la → Σ (T (fst la)) (λ t → Tp' (fst la , t))) ≃ W)
       (y' : Σ (Σ A T) (λ μ → Tp' μ × As (fst μ)))
     → ap fst (inv-η (_●_ {A = Σ (Σ A T) (λ μ → Tp' μ × As (fst μ))}
                          (reassoc {A} {T} {As} {λ a t → Tp' (a , t)}) e') y')
       ≡ ap (λ z → fst (fst z) , fst (snd z)) (inv-η e' (fst (reassoc {A} {T} {As} {λ a t → Tp' (a , t)}) y'))
  ηR e' y' = stepR (inv-η e' (fst reassoc y'))

  ηT : {S₀ S₁ : Set} {As₀ T₀ : S₀ → Set} (U : (la : Σ S₀ As₀) → T₀ (fst la) → Set) (S : S₁ ≃ Σ S₀ As₀)
       (y : Σ (Σ S₀ As₀) (λ la → Σ (T₀ (fst la)) (U la)))
     → ap (λ z → fst (fst z) , fst (snd z)) (inv-η (≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (U la)))) y)
       ≡ LnatG U (ε' S (fst y)) (snd y)
  ηT {S₀} {S₁} {As₀} {T₀} U S y =
    ≃-indL (λ X e → (y : Σ (Σ S₀ As₀) (λ la → Σ (T₀ (fst la)) (U la)))
                  → ap (λ z → fst (fst z) , fst (snd z)) (inv-η (≃-sym (Σ-base e (λ la → Σ (T₀ (fst la)) (U la)))) y)
                    ≡ LnatG U (ε' e (fst y)) (snd y))
           (λ y → refl) S₁ S y

  -- Moving the codomain of a composite along a path of types.
  trw : {X Z W W' : Set} (h : X → Z) (w : W' ≡ W) (e : X ≃ W') (a : X)
      → h (inv (tr (λ V → X ≃ V) w e) (fst (tr (λ V → X ≃ V) w e) a)) ≡ h (inv e (fst e a))
  trw h refl e a = refl

  whiskL : {A : Set} {x y z : A} {p : x ≡ y} {q q' : y ≡ z} → q ≡ q' → p ∙ q ≡ p ∙ q'
  whiskL refl = refl

  whiskR : {A B : Set} (h : A → B) {x y : A} {z : B} {p p' : x ≡ y} {r : h y ≡ z}
         → p ≡ p' → ap h p ∙ r ≡ ap h p' ∙ r
  whiskR h refl = refl

------------------------------------------------------------------------
-- The composite of the five factors, spelled as Peel.E (suc i) spells
-- it (with Top i gb, spl i gb, r, E i … h, stb i gb, sts i gs for Top',
-- sp, r', E₀, s, S), so that the two elaborate to the same term: the
-- fibre of the Σ-fib factor is then Top' ((inv E₀ ∘ f) π), as the type
-- of inv-η makes it.  Any other spelling of the composite makes the
-- comparison with Peel.E (suc i) unfold its η and ε (past 20 GB).

module Comp {P₁ P₀ S₀ S₁ : Set} {Ab : P₀ → Set} {T₀ : S₀ → Set} {As₀ : S₀ → Set}
            (s : P₁ ≃ Σ P₀ Ab) (E₀ : P₀ ≃ Σ S₀ T₀)
            (Top' Rest' : P₀ → Set) (sp : (π : P₀) → Ab π ≃ (Top' π × Rest' π))
            (r' : (π : P₀) → Rest' π ≃ As₀ (fst (fst E₀ π)))
            (S : S₁ ≃ Σ S₀ As₀) where

  E₁ : P₁ ≃ Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ))))
  E₁ =
      s
    ● Σ-fib (λ π → sp π
                 ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π))
    ● Σ-base E₀
             (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))
    ● reassoc
    ● ≃-sym (Σ-base S
               (λ la → Σ (T₀ (fst la))
                         (λ τ → Top' (inv E₀ (fst la , τ)))))

  -- The factors, named, for the proof.
  Φ : (π : P₀) → Ab π ≃ (Top' (inv E₀ (fst E₀ π)) × As₀ (fst (fst E₀ π)))
  Φ π = sp π ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π)

  R₃ : Σ (Σ S₀ T₀) (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))
     ≃ Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ))))
  R₃ = reassoc ● ≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ)))))

  R₂ : Σ P₀ (λ π → Top' (inv E₀ (fst E₀ π)) × As₀ (fst (fst E₀ π)))
     ≃ Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ))))
  R₂ = Σ-base E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ)) ● R₃

  R₁ : Σ P₀ Ab ≃ Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ))))
  R₁ = Σ-fib Φ ● R₂

  -- The projections.
  pA : P₁ → P₀
  pA π = fst (fst s π)

  pB : Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ)))) → Σ S₀ T₀
  pB μ = fst (fst S (fst μ)) , fst (snd μ)

  -- Forward maps commute with them up to ε' of sts, inverse maps up to
  -- ε' of stb; both are refl when sts and stb are ≃-refl.
  natS : (y : Σ (Σ S₀ As₀) (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ)))))
       → pB (fst (≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ)))))) y)
         ≡ (fst (fst y) , fst (snd y))
  natS y = LnatG (λ la τ → Top' (inv E₀ (fst la , τ))) (ε' S (fst y)) (snd y)

  nat : (π : P₁) → pB (fst E₁ π) ≡ fst E₀ (pA π)
  nat π = natS (fst reassoc (fst (Σ-base E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))) (fst (Σ-fib Φ) (fst s π))))

  m : (μ : Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ)))))
    → pA (inv E₁ μ) ≡ inv E₀ (pB μ)
  m μ = ap fst (ε' s (inv R₁ μ))

  -- hη, staged.  Each step is its own definition, with an inferred type
  -- in which the factors are restated inline as E₁ spells them (the
  -- explicit implicit arguments make each restatement elaborate as E₁'s
  -- body does; a name for a factor would not unfold to E₁'s inline term
  -- without reducing η).  A restated composite compares with E₁ by one
  -- unfolding of _●_, but only once it is stored: compared inside the
  -- definition that elaborates it, it reduces η and ε of the composite
  -- (past 25 GB).  So the first step takes E₁ ≡ s ● X as an argument,
  -- applied in a later definition, and the steps meet in hη
  -- syntactically.
  private
    L1 : {W W' : Set} (E : P₁ ≃ W) (e' : Σ P₀ Ab ≃ W') (w : W' ≡ W)
         (q : E ≡ tr (λ V → P₁ ≃ V) w (s ● e')) (a : P₁)
       → ap pA (inv-η E a)
         ≡ (ap (λ E'' → pA (inv E'' (fst E'' a))) q
            ∙ (trw pA w (s ● e') a ∙ ap fst (ε' s (inv e' (fst e' (fst s a))))))
           ∙ ap fst (inv-η e' (fst s a))
    L1 E e' refl refl a = ηB s e' fst a

    ηs1ᵃ : _
    ηs1ᵃ =
      L1 E₁
        (Σ-fib {B = Ab} (λ π → sp π ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π))
         ● (Σ-base E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))
            ● (_●_ {A = Σ (Σ S₀ T₀) (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))}
                   {B = Σ (Σ S₀ As₀) (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ))))}
                   (reassoc {S₀} {T₀} {As₀} {λ a τ → Top' (inv E₀ (a , τ))})
                   (≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ)))))))))
        refl

    ηs1 : _
    ηs1 = ηs1ᵃ refl

    ηs2 : _
    ηs2 = λ (π : P₁) →
      ηF {B = Ab} (λ π → sp π ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π))
        (Σ-base E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))
         ● (_●_ {A = Σ (Σ S₀ T₀) (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))}
                {B = Σ (Σ S₀ As₀) (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ))))}
                (reassoc {S₀} {T₀} {As₀} {λ a τ → Top' (inv E₀ (a , τ))})
                (≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ))))))))
        (fst s π)

    ηs3 : _
    ηs3 = λ (π : P₁) →
      ηS E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))
        (_●_ {A = Σ (Σ S₀ T₀) (λ μ → Top' (inv E₀ μ) × As₀ (fst μ))}
             {B = Σ (Σ S₀ As₀) (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ))))}
             (reassoc {S₀} {T₀} {As₀} {λ a τ → Top' (inv E₀ (a , τ))})
             (≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ)))))))
        (fst (Σ-fib {B = Ab} (λ π → sp π ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π))) (fst s π))

    ηs4 : _
    ηs4 = λ (π : P₁) →
      ηR {T = T₀} {As = As₀} {Tp' = λ μ → Top' (inv E₀ μ)}
        (≃-sym (Σ-base S (λ la → Σ (T₀ (fst la)) (λ τ → Top' (inv E₀ (fst la , τ))))))
        (fst (Σ-base E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ)))
             (fst (Σ-fib {B = Ab} (λ π → sp π ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π))) (fst s π)))

    ηs5 : _
    ηs5 = λ (π : P₁) →
      ηT (λ la τ → Top' (inv E₀ (fst la , τ))) S
        (fst (reassoc {S₀} {T₀} {As₀} {λ a τ → Top' (inv E₀ (a , τ))})
             (fst (Σ-base E₀ (λ μ → Top' (inv E₀ μ) × As₀ (fst μ)))
                  (fst (Σ-fib {B = Ab} (λ π → sp π ● ×-equiv (trE Top' (sym (inv-η E₀ π))) (r' π))) (fst s π))))

  abstract
    hη : Sq.Hypη E₁ E₀ pA pB nat m
    hη π = ηs1 π ∙ whiskL (ηs2 π ∙ (ηs3 π ∙ whiskR (inv E₀) (ηs4 π ∙ ηs5 π)))

    coh : (μ : Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ)))))
        → ap pB (ε' E₁ μ) ≡ nat (inv E₁ μ) ∙ ap (fst E₀) (m μ) ∙ ε' E₀ (pB μ)
    coh = Sq.sqCoh E₁ E₀ pA pB nat m hη

  -- The same, with ε'ᵒ on both sides (for other modules).
  abstract
    cohᵒ : (μ : Σ S₁ (λ λ'' → Σ (T₀ (fst (fst S λ''))) (λ τ → Top' (inv E₀ (fst (fst S λ'') , τ)))))
         → ap pB (ε'ᵒ E₁ μ) ≡ nat (inv E₁ μ) ∙ ap (fst E₀) (m μ) ∙ ε'ᵒ E₀ (pB μ)
    cohᵒ μ = ap (ap pB) (ε'ᵒ-β E₁ μ)
           ∙ coh μ
           ∙ ap (λ z → nat (inv E₁ μ) ∙ ap (fst E₀) (m μ) ∙ z) (sym (ε'ᵒ-β E₀ (pB μ)))
