{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Evidence that a value at the collage is the normal form of a glue value,
-- for arbitrary relations, and its behaviour at identity types and at
-- Π-types.
--
-- This is the part of the argument that does not mention the syntax.
--
-- At a point of a context, the normal-form evidence of a type
-- (NormalForms.Main) is an instance of NFg: over a collage carrier Ap, a
-- target carrier A₂, and source carriers A₁ π (π : P, the proposition), with
-- relations R⊤ π, Rᵣ π, R⊥ and a triangle predicate N π,
--
--   NFg ap a₂ v = Σ (a⊥ : R⊥ ap a₂).
--                   (π : P) → Σ (a⊤ : R⊤ π ap a₁). N π … a⊤ aᵣ a⊥
--
-- where v π = (a₁ , aᵣ) is the partial source data of the glue value
-- (a₂ , v).  This module proves, for such data:
--
--   NFg-Id     the decomposed identity evidence (paths over in each
--              relation, and PON in the triangle at each π) is equivalent to
--              a path over, in NFg, along the glue path glPath
--              (NormalForms.Statement) of the target path and the partial
--              paths over.  No J under π: the partial paths are contracted
--              with the whole π-indexed family at once (contr-ind).
--   glPath-≃   glPath is an equivalence onto the paths of glue values.
--   OTO-pw, OTO-pre, OTO-post, OTO-graph: one-to-one correspondences
--              along pointwise equivalences and equivalences of either
--              side; the graph of two equivalences into one type.
--   rcancel, tri-η: the triangle of object paths (NFC-▷o).
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.GlueEvidence where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Σ-base ; happlyE ; Σ≡E ; Π-contr)
open import Cayley.Correctness.Syntax.Base using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2 ; RelF ; rx)
open import Cayley.Correctness.NormalForms.Types using (TB ; PON ; NFF ; apn ; exN)
open import Cayley.Correctness.Syntax.IdentityExtensionStatements using (isOTO ; OTO-≡ ; contr-≃ ; Π-isContr ; Σ-isContr)
open import Cayley.Correctness.NormalForms.Statement using (glPath)

------------------------------------------------------------------------
-- Equivalences.

qeq : {A B : Set} (f : A → B) (g : B → A) → ((a : A) → g (f a) ≡ a) → ((b : B) → f (g b) ≡ b) → A ≃ B
qeq f g η ε = f , qinv→isEquiv g η ε

-- Induction on a contractible type.
contr-ind : {T : Set} (c : isContr T) (S : T → Set) → S (fst c) → (t : T) → S t
contr-ind (c , h) S s t = tr S (h t) s

------------------------------------------------------------------------
-- One-to-one correspondences.

OTO-pw : {A B : Set} {C C' : A → B → Set} → ((a : A) (b : B) → C' a b ≃ C a b) → isOTO C → isOTO C'
OTO-pw e (l , r) = (λ a → contr-≃ (Σ-fib (λ b → e a b)) (l a)) , (λ b → contr-≃ (Σ-fib (λ a → e a b)) (r b))

OTO-pre : {A A' B : Set} {C : A → B → Set} (f : A' ≃ A) → isOTO C → isOTO (λ a' b → C (fst f a') b)
OTO-pre {C = C} f (l , r) = (λ a' → l (fst f a')) , (λ b → contr-≃ (Σ-base f (λ a → C a b)) (r b))

OTO-post : {A B B' : Set} {C : A → B → Set} (g : B' ≃ B) → isOTO C → isOTO (λ a b' → C a (fst g b'))
OTO-post {C = C} g (l , r) = (λ a → contr-≃ (Σ-base g (C a)) (l a)) , (λ b' → r (fst g b'))

OTO-graph : {A B D : Set} (f : A ≃ D) (g : B ≃ D) → isOTO (λ a b → fst f a ≡ fst g b)
OTO-graph f g = OTO-pre f (OTO-post g OTO-≡)

------------------------------------------------------------------------
-- The triangle of object paths.

rcancel : {X : Set} {a b c : X} (q : a ≡ c) (r : b ≡ c) → q ≡ (q ∙ sym r) ∙ r
rcancel refl refl = refl

tri-η : {X : Set} {a b c : X} (q⊤ : a ≡ b) (qᵣ : b ≡ c) (q : a ≡ c) (qₙ : q ≡ q⊤ ∙ qᵣ)
      → _≡_ {A = Σ (a ≡ b) (λ x → q ≡ x ∙ qᵣ)} (q ∙ sym qᵣ , rcancel q qᵣ) (q⊤ , qₙ)
tri-η refl refl .refl refl = refl

------------------------------------------------------------------------
-- The glue evidence over local data.

NFg : {P Ap A₂ : Set} {A₁ : P → Set}
      (R⊤ : (π : P) → Ap → A₁ π → Set) (Rᵣ : (π : P) → A₁ π → A₂ → Set) (R⊥ : Ap → A₂ → Set)
      (N : (π : P) → TB (R⊤ π) (Rᵣ π) R⊥)
    → Ap → (a₂ : A₂) → ((π : P) → Σ (A₁ π) (λ a₁ → Rᵣ π a₁ a₂)) → Set
NFg R⊤ Rᵣ R⊥ N ap a₂ v =
  Σ (R⊥ ap a₂) (λ a⊥ → (π : _) → Σ (R⊤ π ap (fst (v π))) (λ a⊤ → N π ap (fst (v π)) a₂ a⊤ (snd (v π)) a⊥))

module Local {P Ap A₂ : Set} {A₁ : P → Set}
             (R⊤ : (π : P) → Ap → A₁ π → Set) (Rᵣ : (π : P) → A₁ π → A₂ → Set) (R⊥ : Ap → A₂ → Set)
             (N : (π : P) → TB (R⊤ π) (Rᵣ π) R⊥) where

  -- Glue values, and the evidence as a relation to them.
  Gl : Set
  Gl = Σ A₂ (λ a₂ → (π : P) → Σ (A₁ π) (λ a₁ → Rᵣ π a₁ a₂))

  𝒩 : Ap → Gl → Set
  𝒩 ap g = NFg R⊤ Rᵣ R⊥ N ap (fst g) (snd g)

  ----------------------------------------------------------------------
  -- Identity level.

  -- The decomposed evidence of a path (the model's Id and IdV clauses).
  IdEv : {sp tp : Ap} {s₂ t₂ : A₂} {s₁ t₁ : (π : P) → A₁ π}
         {sᵣ : (π : P) → Rᵣ π (s₁ π) s₂} {tᵣ : (π : P) → Rᵣ π (t₁ π) t₂}
         (s⊥ : R⊥ sp s₂) (t⊥ : R⊥ tp t₂) (s⊤ : (π : P) → R⊤ π sp (s₁ π)) (t⊤ : (π : P) → R⊤ π tp (t₁ π))
         (sₙ : (π : P) → N π sp (s₁ π) s₂ (s⊤ π) (sᵣ π) s⊥) (tₙ : (π : P) → N π tp (t₁ π) t₂ (t⊤ π) (tᵣ π) t⊥)
         (qp : sp ≡ tp) (q₂ : s₂ ≡ t₂)
       → ((π : P) → Σ (s₁ π ≡ t₁ π) (λ q₁ → PathOver2 (Rᵣ π) q₁ q₂ (sᵣ π) (tᵣ π))) → Set
  IdEv s⊥ t⊥ s⊤ t⊤ sₙ tₙ qp q₂ w =
    Σ (PathOver2 R⊥ qp q₂ s⊥ t⊥)
      (λ q⊥ → (π : P) → Σ (PathOver2 (R⊤ π) qp (fst (w π)) (s⊤ π) (t⊤ π))
                           (λ q⊤ → PON (R⊤ π) (Rᵣ π) R⊥ (N π) qp (fst (w π)) q₂ q⊤ (snd (w π)) q⊥ (sₙ π) (tₙ π)))

  module IdAt {sp : Ap} {s₂ : A₂} {s₁ : (π : P) → A₁ π} {sᵣ : (π : P) → Rᵣ π (s₁ π) s₂}
              (s⊥ : R⊥ sp s₂) (s⊤ : (π : P) → R⊤ π sp (s₁ π)) (sₙ : (π : P) → N π sp (s₁ π) s₂ (s⊤ π) (sᵣ π) s⊥) where

    g₀ : Gl
    g₀ = s₂ , λ π → s₁ π , sᵣ π

    S : 𝒩 sp g₀
    S = s⊥ , λ π → s⊤ π , sₙ π

    B : R⊥ sp s₂ → Set
    B a⊥ = (π : P) → Σ (R⊤ π sp (s₁ π)) (λ a⊤ → N π sp (s₁ π) s₂ a⊤ (sᵣ π) a⊥)

    -- At refl, the glue path is refl (up to a path).
    κ : funext {B = λ π → Σ (A₁ π) (λ a₁ → Rᵣ π a₁ s₂)} (λ (π : P) → refl {x = (s₁ π , sᵣ π)}) ≡ refl
    κ = inv-η (happly , funext-isEquiv) refl

    glκ : glPath Rᵣ {a₂ = s₂} refl {xa = s₁} {xb = s₁} {ra = sᵣ} {rb = sᵣ} (λ π → refl , refl) ≡ refl
    glκ = ap (ap (λ f → s₂ , f)) κ

    POtr : {T : 𝒩 sp g₀} {q q' : g₀ ≡ g₀} → q ≡ q' → PathOver2 𝒩 refl q S T ≃ PathOver2 𝒩 refl q' S T
    POtr refl = ≃-refl

    L' : (π : P) {t⊤π : R⊤ π sp (s₁ π)} (q⊤ : s⊤ π ≡ t⊤π) (tₙπ : N π sp (s₁ π) s₂ t⊤π (sᵣ π) s⊥)
       → (tr (λ a⊤ → N π sp (s₁ π) s₂ a⊤ (sᵣ π) s⊥) q⊤ (sₙ π) ≡ tₙπ)
         ≃ PON (R⊤ π) (Rᵣ π) R⊥ (N π) refl refl refl q⊤ refl refl (sₙ π) tₙπ
    L' π refl tₙπ = ≃-refl

    L : {t⊥ : R⊥ sp s₂} (q⊥ : s⊥ ≡ t⊥) (t⊤ : (π : P) → R⊤ π sp (s₁ π))
        (tₙ : (π : P) → N π sp (s₁ π) s₂ (t⊤ π) (sᵣ π) t⊥)
      → (tr B q⊥ (λ π → s⊤ π , sₙ π) ≡ (λ π → t⊤ π , tₙ π))
        ≃ ((π : P) → Σ (s⊤ π ≡ t⊤ π) (λ q⊤ → PON (R⊤ π) (Rᵣ π) R⊥ (N π) refl refl refl q⊤ refl q⊥ (sₙ π) (tₙ π)))
    L refl t⊤ tₙ = happlyE ● Π-fib (λ π → Σ≡E ● Σ-fib (λ q⊤ → L' π q⊤ (tₙ π)))

    base : (t⊤ : (π : P) → R⊤ π sp (s₁ π)) (t⊥ : R⊥ sp s₂) (tₙ : (π : P) → N π sp (s₁ π) s₂ (t⊤ π) (sᵣ π) t⊥)
         → IdEv {sᵣ = sᵣ} {tᵣ = sᵣ} s⊥ t⊥ s⊤ t⊤ sₙ tₙ refl refl (λ π → refl , refl)
           ≃ PathOver2 𝒩 refl (glPath Rᵣ {a₂ = s₂} refl {xa = s₁} {xb = s₁} {ra = sᵣ} {rb = sᵣ} (λ π → refl , refl))
                       S (t⊥ , λ π → t⊤ π , tₙ π)
    base t⊤ t⊥ tₙ = ≃-sym (POtr glκ ● Σ≡E ● Σ-fib (λ q⊥ → L q⊥ t⊤ tₙ))

    -- The partial target data with their partial paths, as one
    -- contractible π-indexed family.
    WT : Set
    WT = (π : P) → Σ (A₁ π) (λ t₁ → Σ (Rᵣ π t₁ s₂) (λ tᵣ → Σ (s₁ π ≡ t₁) (λ q₁ → PathOver2 (Rᵣ π) q₁ refl (sᵣ π) tᵣ)))

    WT-contr : isContr WT
    WT-contr = Π-isContr (λ π → (s₁ π , sᵣ π , refl , refl) , λ { (_ , _ , refl , refl) → refl })

    Stmt : WT → Set
    Stmt W = (t⊤ : (π : P) → R⊤ π sp (fst (W π))) (t⊥ : R⊥ sp s₂)
             (tₙ : (π : P) → N π sp (fst (W π)) s₂ (t⊤ π) (fst (snd (W π))) t⊥)
           → IdEv {t₁ = λ π → fst (W π)} {sᵣ = sᵣ} {tᵣ = λ π → fst (snd (W π))} s⊥ t⊥ s⊤ t⊤ sₙ tₙ refl refl
                  (λ π → snd (snd (W π)))
             ≃ PathOver2 𝒩 refl (glPath Rᵣ {a₂ = s₂} refl {xa = s₁} {xb = λ π → fst (W π)} {ra = sᵣ} {rb = λ π → fst (snd (W π))}
                                         (λ π → snd (snd (W π))))
                         S (t⊥ , λ π → t⊤ π , tₙ π)

  -- The identity evidence is a path over along the glue path.
  NFg-Id : {sp tp : Ap} {s₂ t₂ : A₂} {s₁ t₁ : (π : P) → A₁ π}
           {sᵣ : (π : P) → Rᵣ π (s₁ π) s₂} {tᵣ : (π : P) → Rᵣ π (t₁ π) t₂}
           (s⊥ : R⊥ sp s₂) (t⊥ : R⊥ tp t₂) (s⊤ : (π : P) → R⊤ π sp (s₁ π)) (t⊤ : (π : P) → R⊤ π tp (t₁ π))
           (sₙ : (π : P) → N π sp (s₁ π) s₂ (s⊤ π) (sᵣ π) s⊥) (tₙ : (π : P) → N π tp (t₁ π) t₂ (t⊤ π) (tᵣ π) t⊥)
           (qp : sp ≡ tp) (q₂ : s₂ ≡ t₂)
           (w : (π : P) → Σ (s₁ π ≡ t₁ π) (λ q₁ → PathOver2 (Rᵣ π) q₁ q₂ (sᵣ π) (tᵣ π)))
         → IdEv s⊥ t⊥ s⊤ t⊤ sₙ tₙ qp q₂ w
           ≃ PathOver2 𝒩 qp (glPath Rᵣ q₂ w) (s⊥ , λ π → s⊤ π , sₙ π) (t⊥ , λ π → t⊤ π , tₙ π)
  NFg-Id {t₁ = t₁} {tᵣ = tᵣ} s⊥ t⊥ s⊤ t⊤ sₙ tₙ refl refl w =
    contr-ind WT-contr Stmt base (λ π → t₁ π , tᵣ π , w π) t⊤ t⊥ tₙ
    where open IdAt s⊥ s⊤ sₙ

  ----------------------------------------------------------------------
  -- Glue paths.

  -- The decomposed paths of glue values.
  GlPath : Gl → Gl → Set
  GlPath g g' = Σ (fst g ≡ fst g') (λ q₂ → (π : P) → Σ (fst (snd g π) ≡ fst (snd g' π))
                                                        (λ q₁ → PathOver2 (Rᵣ π) q₁ q₂ (snd (snd g π)) (snd (snd g' π))))

  glP : (g g' : Gl) → GlPath g g' → g ≡ g'
  glP g g' (q₂ , w) = glPath Rᵣ q₂ w

  glP⁻ : {g g' : Gl} → g ≡ g' → GlPath g g'
  glP⁻ refl = refl , λ π → refl , refl

  module GlAt (g : Gl) where

    -- The decomposed paths out of g form a contractible type.
    WG : Set
    WG = Σ A₂ (λ t₂ → Σ (fst g ≡ t₂) (λ q₂ → (π : P) → Σ (A₁ π) (λ t₁ → Σ (Rᵣ π t₁ t₂) (λ tᵣ →
           Σ (fst (snd g π) ≡ t₁) (λ q₁ → PathOver2 (Rᵣ π) q₁ q₂ (snd (snd g π)) tᵣ)))))

    WG-contr : isContr WG
    WG-contr = contr-≃ e (Σ-isC (singl-contr (fst g)))
      where
        F : Σ A₂ (λ t₂ → fst g ≡ t₂) → Set
        F z = (π : P) → Σ (A₁ π) (λ t₁ → Σ (Rᵣ π t₁ (fst z)) (λ tᵣ →
                Σ (fst (snd g π) ≡ t₁) (λ q₁ → PathOver2 (Rᵣ π) q₁ (snd z) (snd (snd g π)) tᵣ)))
        e : WG ≃ Σ (Σ A₂ (λ t₂ → fst g ≡ t₂)) F
        e = qeq (λ { (t₂ , q₂ , h) → (t₂ , q₂) , h }) (λ { ((t₂ , q₂) , h) → t₂ , q₂ , h }) (λ _ → refl) (λ _ → refl)
        Fc : (z : Σ A₂ (λ t₂ → fst g ≡ t₂)) → isContr (F z)
        Fc (_ , refl) = Π-isContr (λ π → (fst (snd g π) , snd (snd g π) , refl , refl) , λ { (_ , _ , refl , refl) → refl })
        Σ-isC : isContr (Σ A₂ (λ t₂ → fst g ≡ t₂)) → isContr (Σ (Σ A₂ (λ t₂ → fst g ≡ t₂)) F)
        Σ-isC (c , h) = (c , fst (Fc c)) , λ { (z , f) → lem (h z) f }
          where
            lem : {z : Σ A₂ (λ t₂ → fst g ≡ t₂)} (p : c ≡ z) (f : F z) → _≡_ {A = Σ _ F} (c , fst (Fc c)) (z , f)
            lem refl f = ap (λ v → c , v) (snd (Fc c) f)

    -- glP after glP⁻ on the decomposed paths, as a statement over WG.
    StmtG : WG → Set
    StmtG (t₂ , q₂ , h) = glP⁻ (glPath Rᵣ q₂ (λ π → snd (snd (h π))))
                          ≡ (q₂ , λ π → snd (snd (h π)))

    glκg : glPath Rᵣ {a₂ = fst g} refl {xa = λ π → fst (snd g π)} {xb = λ π → fst (snd g π)}
                  {ra = λ π → snd (snd g π)} {rb = λ π → snd (snd g π)} (λ π → refl , refl) ≡ refl
    glκg = ap (ap (λ f → fst g , f)) (inv-η (happly , funext-isEquiv) refl)

    baseG : StmtG (fst WG-contr)
    baseG = ap glP⁻ glκg

  glPath-≃ : (g g' : Gl) → GlPath g g' ≃ (g ≡ g')
  glPath-≃ g g' = glP g g' , qinv→isEquiv glP⁻ η ε
    where
      open GlAt g
      η : (z : GlPath g g') → glP⁻ (glP g g' z) ≡ z
      η (q₂ , w) = contr-ind WG-contr StmtG baseG (fst g' , q₂ , λ π → fst (snd g' π) , snd (snd g' π) , w π)
      ε : (p : g ≡ g') → glP g g' (glP⁻ p) ≡ p
      ε refl = glκg

------------------------------------------------------------------------
-- Two-sided transport as an equivalence.

tr₂E : {A B : Set} (Q : A → B → Set) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → Q a b ≃ Q a' b'
tr₂E Q refl refl = ≃-refl

------------------------------------------------------------------------
-- Right-contractibility of the evidence at Π, over a domain whose
-- evidence is left-contractible layer by layer (D1: the target
-- relation, D2: the source relation at each π, D3: the target-to-source
-- relation with the triangle, given the rest).  The codomain's evidence
-- is right-contractible at every extended point (GB).  The proof groups
-- the data by the collage argument ap, and contracts each layer's
-- domain at its centre (Π-contr); no judgmental centres are needed.

module _ {P Ap A₂ : Set} {A₁ : P → Set}
         {R⊤ : (π : P) → Ap → A₁ π → Set} {Rᵣ : (π : P) → A₁ π → A₂ → Set} {R⊥ : Ap → A₂ → Set}
         {N : (π : P) → TB (R⊤ π) (Rᵣ π) R⊥} where

  GoodΠ : (D1 : (ap : Ap) → isContr (Σ A₂ (R⊥ ap)))
          (D2 : (π : P) (ap : Ap) → isContr (Σ (A₁ π) (R⊤ π ap)))
          (D3 : (π : P) (ap : Ap) (a₁ : A₁ π) (a₂ : A₂) (a⊤ : R⊤ π ap a₁) (a⊥ : R⊥ ap a₂)
              → isContr (Σ (Rᵣ π a₁ a₂) (λ aᵣ → N π ap a₁ a₂ a⊤ aᵣ a⊥)))
          {Bp : Ap → Set} {B₁ : (π : P) → A₁ π → Set} {B₂ : A₂ → Set}
          (S⊤ : (π : P) (ap : Ap) (a₁ : A₁ π) → R⊤ π ap a₁ → Bp ap → B₁ π a₁ → Set)
          (Sᵣ : (π : P) (a₁ : A₁ π) (a₂ : A₂) → Rᵣ π a₁ a₂ → B₁ π a₁ → B₂ a₂ → Set)
          (S⊥ : (ap : Ap) (a₂ : A₂) → R⊥ ap a₂ → Bp ap → B₂ a₂ → Set)
          (NB : (π : P) (ap : Ap) (a₁ : A₁ π) (a₂ : A₂) (a⊤ : R⊤ π ap a₁) (aᵣ : Rᵣ π a₁ a₂) (a⊥ : R⊥ ap a₂)
              → N π ap a₁ a₂ a⊤ aᵣ a⊥ → (bp : Bp ap) (b₁ : B₁ π a₁) (b₂ : B₂ a₂)
              → S⊤ π ap a₁ a⊤ bp b₁ → Sᵣ π a₁ a₂ aᵣ b₁ b₂ → S⊥ ap a₂ a⊥ bp b₂ → Set)
          (GB : (ap : Ap) (a₂ : A₂) (a⊥ : R⊥ ap a₂)
                (va : (π : P) → Σ (A₁ π) (λ a₁ → Σ (R⊤ π ap a₁) (λ a⊤ → Σ (Rᵣ π a₁ a₂) (λ aᵣ → N π ap a₁ a₂ a⊤ aᵣ a⊥))))
                (b₂ : B₂ a₂)
                (vb : (π : P) → Σ (B₁ π (fst (va π))) (λ b₁ → Sᵣ π (fst (va π)) a₂ (fst (snd (snd (va π)))) b₁ b₂))
              → isContr (Σ (Bp ap) (λ bp → Σ (S⊥ ap a₂ a⊥ bp b₂) (λ b⊥ → (π : P) →
                  Σ (S⊤ π ap (fst (va π)) (fst (snd (va π))) bp (fst (vb π)))
                    (λ b⊤ → NB π ap (fst (va π)) a₂ (fst (snd (va π))) (fst (snd (snd (va π)))) a⊥ (snd (snd (snd (va π))))
                               bp (fst (vb π)) b₂ b⊤ (snd (vb π)) b⊥)))))
          (f₂ : (a₂ : A₂) → B₂ a₂) (f₁ : (π : P) (a₁ : A₁ π) → B₁ π a₁)
          (fᵣ : (π : P) (a₁ : A₁ π) (a₂ : A₂) (aᵣ : Rᵣ π a₁ a₂) → Sᵣ π a₁ a₂ aᵣ (f₁ π a₁) (f₂ a₂))
        → isContr (Σ ((ap : Ap) → Bp ap) (λ fp →
            Σ ((ap : Ap) (a₂ : A₂) (a⊥ : R⊥ ap a₂) → S⊥ ap a₂ a⊥ (fp ap) (f₂ a₂)) (λ f⊥ → (π : P) →
              Σ ((ap : Ap) (a₁ : A₁ π) (a⊤ : R⊤ π ap a₁) → S⊤ π ap a₁ a⊤ (fp ap) (f₁ π a₁)) (λ f⊤ →
                (ap : Ap) (a₁ : A₁ π) (a₂ : A₂) (a⊤ : R⊤ π ap a₁) (aᵣ : Rᵣ π a₁ a₂) (a⊥ : R⊥ ap a₂)
                (aₙ : N π ap a₁ a₂ a⊤ aᵣ a⊥)
                → NB π ap a₁ a₂ a⊤ aᵣ a⊥ aₙ (fp ap) (f₁ π a₁) (f₂ a₂) (f⊤ ap a₁ a⊤) (fᵣ π a₁ a₂ aᵣ) (f⊥ ap a₂ a⊥)))))
  GoodΠ D1 D2 D3 {Bp} {B₁} {B₂} S⊤ Sᵣ S⊥ NB GB f₂ f₁ fᵣ =
    contr-≃ (qeq (λ { (fp , f⊥ , h) ap → fp ap , f⊥ ap , λ π → fst (h π) ap , snd (h π) ap })
                 (λ k → (λ ap → fst (k ap)) , (λ ap → fst (snd (k ap)))
                        , λ π → (λ ap → fst (snd (snd (k ap)) π)) , (λ ap → snd (snd (snd (k ap)) π)))
                 (λ _ → refl) (λ _ → refl))
            (Π-isContr U)
    where
      -- The data at one collage argument.
      Uₜ : Ap → Set
      Uₜ ap = Σ (Bp ap) (λ bp → Σ ((a₂ : A₂) (a⊥ : R⊥ ap a₂) → S⊥ ap a₂ a⊥ bp (f₂ a₂)) (λ g⊥ → (π : P) →
                Σ ((a₁ : A₁ π) (a⊤ : R⊤ π ap a₁) → S⊤ π ap a₁ a⊤ bp (f₁ π a₁)) (λ g⊤ →
                  (a₁ : A₁ π) (a₂ : A₂) (a⊤ : R⊤ π ap a₁) (aᵣ : Rᵣ π a₁ a₂) (a⊥ : R⊥ ap a₂)
                  (aₙ : N π ap a₁ a₂ a⊤ aᵣ a⊥)
                  → NB π ap a₁ a₂ a⊤ aᵣ a⊥ aₙ bp (f₁ π a₁) (f₂ a₂) (g⊤ a₁ a⊤) (fᵣ π a₁ a₂ aᵣ) (g⊥ a₂ a⊥))))

      module _ (ap : Ap) where
        Z : Set
        Z = Σ A₂ (R⊥ ap)
        Y : P → Set
        Y π = Σ (A₁ π) (R⊤ π ap)
        X : (π : P) → Y π → Z → Set
        X π y z = Σ (Rᵣ π (fst y) (fst z)) (λ aᵣ → N π ap (fst y) (fst z) (snd y) aᵣ (snd z))
        T3 : P → Set
        T3 π = Σ (Y π) (λ y → Σ Z (X π y))
        T3c : (π : P) → isContr (T3 π)
        T3c π = Σ-isContr (D2 π ap) (λ y → Σ-isContr (D1 ap) (λ z → D3 π ap (fst y) (fst z) (snd y) (snd z)))
        D⊥ : Bp ap → Z → Set
        D⊥ bp z = S⊥ ap (fst z) (snd z) bp (f₂ (fst z))
        D⊤ : (π : P) → Bp ap → Y π → Set
        D⊤ π bp y = S⊤ π ap (fst y) (snd y) bp (f₁ π (fst y))
        E : (π : P) (bp : Bp ap) (t : T3 π) → D⊤ π bp (fst t) → D⊥ bp (fst (snd t)) → Set
        E π bp t b⊤ b⊥ = NB π ap (fst (fst t)) (fst (fst (snd t))) (snd (fst t)) (fst (snd (snd t))) (snd (fst (snd t)))
                            (snd (snd (snd t))) bp (f₁ π (fst (fst t))) (f₂ (fst (fst (snd t)))) b⊤
                            (fᵣ π (fst (fst t)) (fst (fst (snd t))) (fst (snd (snd t)))) b⊥

        -- Curried to uncurried.
        U₁ₜ : Set
        U₁ₜ = Σ (Bp ap) (λ bp → Σ ((z : Z) → D⊥ bp z) (λ g⊥ → (π : P) →
                Σ ((y : Y π) → D⊤ π bp y) (λ g⊤ → (t : T3 π) → E π bp t (g⊤ (fst t)) (g⊥ (fst (snd t))))))
        c1 : Uₜ ap ≃ U₁ₜ
        c1 = qeq (λ { (bp , g⊥ , h) → bp , (λ z → g⊥ (fst z) (snd z))
                                     , λ π → (λ y → fst (h π) (fst y) (snd y))
                                           , λ t → snd (h π) (fst (fst t)) (fst (fst (snd t))) (snd (fst t)) (fst (snd (snd t)))
                                                             (snd (fst (snd t))) (snd (snd (snd t))) })
                 (λ { (bp , g⊥ , h) → bp , (λ a₂ a⊥ → g⊥ (a₂ , a⊥))
                                     , λ π → (λ a₁ a⊤ → fst (h π) (a₁ , a⊤))
                                           , λ a₁ a₂ a⊤ aᵣ a⊥ aₙ → snd (h π) ((a₁ , a⊤) , (a₂ , a⊥) , (aᵣ , aₙ)) })
                 (λ _ → refl) (λ _ → refl)

        -- Contract the target layer.
        z₀ : Z
        z₀ = fst (D1 ap)
        from⊥ : (bp : Bp ap) → D⊥ bp z₀ → (z : Z) → D⊥ bp z
        from⊥ bp = inv (Π-contr {D = D⊥ bp} (D1 ap))
        U₂ₜ : Set
        U₂ₜ = Σ (Bp ap) (λ bp → Σ (D⊥ bp z₀) (λ d⊥ → (π : P) →
                Σ ((y : Y π) → D⊤ π bp y) (λ g⊤ → (t : T3 π) → E π bp t (g⊤ (fst t)) (from⊥ bp d⊥ (fst (snd t))))))
        c2 : U₁ₜ ≃ U₂ₜ
        c2 = Σ-fib (λ bp → ≃-sym (Σ-base (≃-sym (Π-contr {D = D⊥ bp} (D1 ap)))
                                         (λ g⊥ → (π : P) → Σ ((y : Y π) → D⊤ π bp y)
                                                   (λ g⊤ → (t : T3 π) → E π bp t (g⊤ (fst t)) (g⊥ (fst (snd t)))))))

        -- Contract the source layers.
        y₀ : (π : P) → Y π
        y₀ π = fst (D2 π ap)
        from⊤ : (π : P) (bp : Bp ap) → D⊤ π bp (y₀ π) → (y : Y π) → D⊤ π bp y
        from⊤ π bp = inv (Π-contr {D = D⊤ π bp} (D2 π ap))
        U₃ₜ : Set
        U₃ₜ = Σ (Bp ap) (λ bp → Σ (D⊥ bp z₀) (λ d⊥ → (π : P) →
                Σ (D⊤ π bp (y₀ π)) (λ d⊤ → (t : T3 π) → E π bp t (from⊤ π bp d⊤ (fst t)) (from⊥ bp d⊥ (fst (snd t))))))
        c3 : U₂ₜ ≃ U₃ₜ
        c3 = Σ-fib (λ bp → Σ-fib (λ d⊥ → Π-fib (λ π →
               ≃-sym (Σ-base (≃-sym (Π-contr {D = D⊤ π bp} (D2 π ap)))
                             (λ g⊤ → (t : T3 π) → E π bp t (g⊤ (fst t)) (from⊥ bp d⊥ (fst (snd t))))))))

        -- Contract the arguments of the triangle, then move the
        -- transported centres back.
        t₀ : (π : P) → T3 π
        t₀ π = fst (T3c π)
        U₄ₜ : Set
        U₄ₜ = Σ (Bp ap) (λ bp → Σ (D⊥ bp z₀) (λ d⊥ → (π : P) →
                Σ (D⊤ π bp (y₀ π)) (λ d⊤ → E π bp (t₀ π) d⊤ d⊥)))
        c4 : U₃ₜ ≃ U₄ₜ
        c4 = Σ-fib (λ bp → Σ-fib (λ d⊥ → Π-fib (λ π → Σ-fib (λ d⊤ →
               Π-contr {D = λ t → E π bp t (from⊤ π bp d⊤ (fst t)) (from⊥ bp d⊥ (fst (snd t)))} (T3c π)
               ● tr₂E (E π bp (t₀ π)) (inv-ε (Π-contr {D = D⊤ π bp} (D2 π ap)) d⊤)
                                      (inv-ε (Π-contr {D = D⊥ bp} (D1 ap)) d⊥)))))

        U : isContr (Uₜ ap)
        U = contr-≃ (c1 ● c2 ● c3 ● c4)
                    (GB ap (fst z₀) (snd z₀)
                        (λ π → fst (y₀ π) , snd (y₀ π) , fst (snd (snd (t₀ π))) , snd (snd (snd (t₀ π))))
                        (f₂ (fst z₀))
                        (λ π → f₁ π (fst (y₀ π)) , fᵣ π (fst (y₀ π)) (fst z₀) (fst (snd (snd (t₀ π))))))

------------------------------------------------------------------------
-- One-to-one correspondences along a type conversion: the six
-- interpretations' outer equalities, the π-independent ones matched
-- outside, the source relation's and the triangle's at each π inside
-- (they are π-indexed families of outer equalities, so they are matched
-- pointwise, under the inner Π over π; no funextᶠ).

module _ {P : Set} {Γp Γ₁ Γ₂ : Set} {Γ⊤ : P → Γp → Γ₁ → Set} {Γᵣ : Γ₁ → Γ₂ → Set} {Γ⊥ : Γp → Γ₂ → Set}
         {Γₙ : (π : P) → TB (Γ⊤ π) Γᵣ Γ⊥} where

  private
    piece : {Fp : Γp → Set} {F₁ : Γ₁ → Set} {F₂ : Γ₂ → Set} {π : P}
            {R⊤ R⊤' : RelF (Γ⊤ π) Fp F₁} {Rᵣ : RelF Γᵣ F₁ F₂} {R⊥ : RelF Γ⊥ Fp F₂}
            {N : NFF (Γ⊤ π) Γᵣ Γ⊥ (Γₙ π) R⊤ (rx reflᶠ reflᶠ Rᵣ) (rx reflᶠ reflᶠ R⊥)}
            {N' : NFF (Γ⊤ π) Γᵣ Γ⊥ (Γₙ π) R⊤' Rᵣ R⊥}
            (E⊤ : R⊤ ≡ᶠ rx reflᶠ reflᶠ R⊤') (Eₙ : N ≡ᶠ exN reflᶠ reflᶠ reflᶠ E⊤ reflᶠ reflᶠ N')
            (γp : Γp) (γ₁ : Γ₁) (γ₂ : Γ₂) (γ⊤ : Γ⊤ π γp γ₁) (γᵣ : Γᵣ γ₁ γ₂) (γ⊥ : Γ⊥ γp γ₂) (γₙ : Γₙ π γp γ₁ γ₂ γ⊤ γᵣ γ⊥)
            (ap : Fp γp) (a₁ : F₁ γ₁) (a₂ : F₂ γ₂) (aᵣ : Rᵣ γ₁ γ₂ γᵣ a₁ a₂) (a⊥ : R⊥ γp γ₂ γ⊥ ap a₂)
          → Σ (R⊤' γp γ₁ γ⊤ ap a₁) (λ a⊤ → apn N' γp γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ ap a₁ a₂ a⊤ aᵣ a⊥)
            ≃ Σ (R⊤ γp γ₁ γ⊤ ap a₁) (λ a⊤ → apn N γp γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ ap a₁ a₂ a⊤ aᵣ a⊥)
    piece reflᶠ reflᶠ γp γ₁ γ₂ γ⊤ γᵣ γ⊥ γₙ ap a₁ a₂ aᵣ a⊥ = ≃-refl

  otoConv : {Fp Fp' : Γp → Set} {F₁ F₁' : Γ₁ → Set} {F₂ F₂' : Γ₂ → Set}
            {R⊤ : (π : P) → RelF (Γ⊤ π) Fp F₁} {R⊤' : (π : P) → RelF (Γ⊤ π) Fp' F₁'}
            {Rᵣ : RelF Γᵣ F₁ F₂} {Rᵣ' : RelF Γᵣ F₁' F₂'} {R⊥ : RelF Γ⊥ Fp F₂} {R⊥' : RelF Γ⊥ Fp' F₂'}
            {N : (π : P) → NFF (Γ⊤ π) Γᵣ Γ⊥ (Γₙ π) (R⊤ π) Rᵣ R⊥} {N' : (π : P) → NFF (Γ⊤ π) Γᵣ Γ⊥ (Γₙ π) (R⊤' π) Rᵣ' R⊥'}
            (Ep : Fp ≡ᶠ Fp') (E₁ : F₁ ≡ᶠ F₁') (E₂ : F₂ ≡ᶠ F₂')
            (Eᵣ : Rᵣ ≡ᶠ rx E₁ E₂ Rᵣ') (E⊥ : R⊥ ≡ᶠ rx Ep E₂ R⊥')
            (E⊤ : (π : P) → R⊤ π ≡ᶠ rx Ep E₁ (R⊤' π))
            (Eₙ : (π : P) → N π ≡ᶠ exN Ep E₁ E₂ (E⊤ π) Eᵣ E⊥ (N' π))
            {γp : Γp} {γ₂ : Γ₂} {u : P → Σ Γ₁ (λ γ₁ → Γᵣ γ₁ γ₂)} (e : NFg Γ⊤ (λ _ → Γᵣ) Γ⊥ Γₙ γp γ₂ u)
          → isOTO (λ ap (g : Σ (F₂ γ₂) (λ a₂ → (π : P) → Σ (F₁ (fst (u π))) (λ a₁ → Rᵣ (fst (u π)) γ₂ (snd (u π)) a₁ a₂)))
                     → NFg (λ π → R⊤ π γp (fst (u π)) (fst (snd e π))) (λ π → Rᵣ (fst (u π)) γ₂ (snd (u π)))
                           (R⊥ γp γ₂ (fst e))
                           (λ π → apn (N π) γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                           ap (fst g) (snd g))
          → isOTO (λ ap (g : Σ (F₂' γ₂) (λ a₂ → (π : P) → Σ (F₁' (fst (u π))) (λ a₁ → Rᵣ' (fst (u π)) γ₂ (snd (u π)) a₁ a₂)))
                     → NFg (λ π → R⊤' π γp (fst (u π)) (fst (snd e π))) (λ π → Rᵣ' (fst (u π)) γ₂ (snd (u π)))
                           (R⊥' γp γ₂ (fst e))
                           (λ π → apn (N' π) γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                           ap (fst g) (snd g))
  otoConv {R⊤ = R⊤} {R⊤'} {Rᵣ' = Rᵣ'} {R⊥' = R⊥'} {N} {N'} reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ E⊤ Eₙ {γp} {γ₂} {u} e o =
    OTO-pw (λ ap g → Σ-fib (λ a⊥ → Π-fib (λ π →
                       piece {R⊤ = R⊤ π} {R⊤' = R⊤' π} {Rᵣ = Rᵣ'} {R⊥ = R⊥'} {N = N π} {N' = N' π} (E⊤ π) (Eₙ π) γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π))
                             ap (fst (snd g π)) (fst g) (snd (snd g π)) a⊥)))
           o
