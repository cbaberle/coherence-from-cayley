{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Mac Lane's K₅ is the Cayley translation of the pentagon, face by face.
--
-- The Cayley translation sends the pentagonator π to the next cell, and
-- each edge of ∂K₄ to a lateral face of K₅, by one of three clauses:
--
--   * a cell at a composite argument goes to the J-extension of the next
--     cell along the lift of that argument (singleton contraction);
--   * ap along a context containing m goes to the naturality square of
--     the associator, pasted on the world-shifted translation (natPaste,
--     apSq);
--   * path composition goes to pasting.
--
-- In Level3.MacLaneK5, the faces Ŝ1, Ŝ3 and Ŝ5 are already literally these
-- clauses (whSq₂ is defined by J on the whisker, natPaste and apSq by J on
-- the edge).  Ŝ2 and Ŝ4 are written there as explicit conjugations (the
-- naturality square nat2 and the rearrangements rear3, rear5).  Here we
-- define the J-extensions ext₃ and ext₂ of the pentagonator, at a lifted
-- third and second argument, by induction on the lift alone.  Their types at
-- the actual lifts are the types of Ŝ2 and Ŝ4 *definitionally*: the
-- hemispheres of K₄ at lifted arguments are, at those lifts, literally the
-- vertical paths V2 … V5.  We then prove that they agree with Ŝ2 and Ŝ4, by
-- induction on the lift, so that the translated cell type K5T is K5,
-- facewise.  The naturality square nat2 is not put in: it is what the
-- J-extension along the lift α(h,k,l) produces.
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.K5FromK4 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Level2.Base Ob using (ap₂)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste)
open import Cayley.LowLevels.Level3.MacLaneK5 Ob
open import Cayley.LowLevels.Level3.MultiplihedronValues Ob using (conjSq-∙)

------------------------------------------------------------------------
-- Two generic coherences, by induction on a free path.

private
  G1 : {A B : Set} (f : A → B) {x y : A} (u : x ≡ y) → sym (ap f u) ∙ sym (ap f (sym u)) ≡ refl
  G1 f refl = refl

  -- The rearrangement ap-∙ f e refl, after the right unit law for ap f e,
  -- is the right unit law under ap f.
  G2 : {A B : Set} (F : A → B) {u : B} {x y : A} (p' : u ≡ F x) (e : x ≡ y)
     → sym (ap (λ V → p' ∙ V) (∙-unitʳ (ap F e))) ∙ ap (λ V → p' ∙ V) (sym (ap-∙ F e refl))
     ≡ ap (λ X → p' ∙ ap F X) (sym (∙-unitʳ e))
  G2 F p' refl = refl

module _ {H : Graph} (m : Comp H) (α : Assoc m) (π : Pent m α) where

  ----------------------------------------------------------------------
  -- The J-extension at a lifted third argument (the face over α(g,f,hk)).

  module X3 (a b d z y : Ob) (g : H b d) (f : H a b) (t : H z a) (l : H y z) where

    gf = m a b d g f

    F' : H z d → H y d
    F' u = m y z d u l

    A' = α a b d g f z t
    p  = α z a d gf t y l
    q  = α a b d g f y (m y z a t l)
    p' = α z b d g (m z a b f t) y l
    α' = α z a b f t y l

    -- The two hemispheres of K₄ at (g, f, t) and world l, with the third
    -- argument lifted along r (letters g, f; composite t).
    LH : {ν : H y a} → m y z a t l ≡ ν → m y z d (m z a d gf t) l ≡ m y b d g (m y a b f ν)
    LH {ν} r = p ∙ (ap (m y a d gf) r ∙ α a b d g f y ν)

    RH : {ν : H y a} → m y z a t l ≡ ν → m y z d (m z b d g (m z a b f t)) l ≡ m y b d g (m y a b f ν)
    RH r = p' ∙ ap (m y b d g) (α' ∙ ap (m y a b f) r)

    pq : (p ∙ q) ∙ refl ≡ ap F' A' ∙ (p' ∙ ap (m y b d g) α')
    pq = psq m α π a b d z y g f t l

    R₃ : p' ∙ ap (m y b d g) α' ≡ p' ∙ ap (m y b d g) (α' ∙ refl)
    R₃ = ap (λ X → p' ∙ ap (m y b d g) X) (sym (∙-unitʳ α'))

    cj : (c : p ∙ q ≡ p ∙ q) (c' : p' ∙ ap (m y b d g) α' ≡ p' ∙ ap (m y b d g) (α' ∙ refl))
       → (p ∙ q) ∙ refl ≡ ap F' A' ∙ (p' ∙ ap (m y b d g) (α' ∙ refl))
    cj c c' = conjSq F' {Va = p ∙ q} {Va' = p ∙ q} {Vb = p' ∙ ap (m y b d g) α'}
                     {Vb' = p' ∙ ap (m y b d g) (α' ∙ refl)} {A = A'} {B = refl} c c' pq

    -- The Cayley translation of α(g,f,t) at world l, at the lift r of t.
    ext₃ : {ν : H y a} (r : m y z a t l ≡ ν) → LH r ∙ refl ≡ ap F' A' ∙ RH r
    ext₃ refl = cj refl R₃

    -- Ŝ2 of Level3.MacLaneK5, generalised from the lift α(h,k,l) to any lift r.
    nat2g : {ν : H y a} (r : m y z a t l ≡ ν)
          → LH r ≡ p ∙ (q ∙ ap (λ v → m y b d g (m y a b f v)) r)
    nat2g r = ap (λ V → p ∙ V) (sym (nat-htpy (α a b d g f y) r))

    rear3g : {ν : H y a} (r : m y z a t l ≡ ν)
           → p' ∙ (ap (m y b d g) α' ∙ ap (λ v → m y b d g (m y a b f v)) r) ≡ RH r
    rear3g r = ap (λ V → p' ∙ V)
                  ( ap (λ V → ap (m y b d g) α' ∙ V) (ap-∘ (m y a b f) (m y b d g) r)
                  ∙ sym (ap-∙ (m y b d g) α' (ap (m y a b f) r)))

    S2g : {ν : H y a} (r : m y z a t l ≡ ν) → LH r ∙ refl ≡ ap F' A' ∙ RH r
    S2g r = conjSq F' {A = A'} {B = refl} (sym (nat2g r)) (rear3g r)
                   (whSq₂ F' {p = p} {q = q} {p' = p'} {q' = ap (m y b d g) α'} {A = A'}
                          (ap (λ v → m y b d g (m y a b f v)) r) pq)

    E2 : {ν : H y a} (r : m y z a t l ≡ ν) → ext₃ r ≡ S2g r
    E2 refl =
        sym (ap₂ cj (G1 (λ V → p ∙ V) (∙-unitʳ q)) (G2 (m y b d g) p' α'))
      ∙ conjSq-∙ F' {A = A'} {B = refl}
                 (sym (ap (λ V → p ∙ V) (∙-unitʳ q))) (sym (nat2g refl))
                 (sym (ap (λ V → p' ∙ V) (∙-unitʳ (ap (m y b d g) α')))) (rear3g refl) pq

  ----------------------------------------------------------------------
  -- The J-extension at a lifted second argument (the face over α(g,fh,k)).

  module X2 (x b d z y : Ob) (g : H b d) (t : H x b) (k : H z x) (l : H y z) where

    kl = m y z x k l

    F' : H z d → H y d
    F' u = m y z d u l

    A'  = α x b d g t z k
    p   = α z x d (m x b d g t) k y l
    q   = α x b d g t y kl
    p'  = α z b d g (m z x b t k) y l
    α'' = α z x b t k y l

    LH : {ν : H y b} → m y x b t kl ≡ ν → m y z d (m z x d (m x b d g t) k) l ≡ m y b d g ν
    LH r = p ∙ (q ∙ ap (m y b d g) r)

    RH : {ν : H y b} → m y x b t kl ≡ ν → m y z d (m z b d g (m z x b t k)) l ≡ m y b d g ν
    RH r = p' ∙ ap (m y b d g) (α'' ∙ r)

    pq : (p ∙ q) ∙ refl ≡ ap F' A' ∙ (p' ∙ ap (m y b d g) α'')
    pq = psq m α π x b d z y g t k l

    c₁ : p ∙ q ≡ p ∙ (q ∙ refl)
    c₁ = sym (ap (λ V → p ∙ V) (∙-unitʳ q))

    R₂ : p' ∙ ap (m y b d g) α'' ≡ p' ∙ ap (m y b d g) (α'' ∙ refl)
    R₂ = ap (λ X → p' ∙ ap (m y b d g) X) (sym (∙-unitʳ α''))

    cj : (c : p ∙ q ≡ p ∙ (q ∙ refl)) (c' : p' ∙ ap (m y b d g) α'' ≡ p' ∙ ap (m y b d g) (α'' ∙ refl))
       → (p ∙ (q ∙ refl)) ∙ refl ≡ ap F' A' ∙ (p' ∙ ap (m y b d g) (α'' ∙ refl))
    cj c c' = conjSq F' {Va = p ∙ q} {Va' = p ∙ (q ∙ refl)} {Vb = p' ∙ ap (m y b d g) α''}
                     {Vb' = p' ∙ ap (m y b d g) (α'' ∙ refl)} {A = A'} {B = refl} c c' pq

    -- The Cayley translation of α(g,t,k) at world l, at the lift r of t
    -- (at world kl).
    ext₂ : {ν : H y b} (r : m y x b t kl ≡ ν) → LH r ∙ refl ≡ ap F' A' ∙ RH r
    ext₂ refl = cj c₁ R₂

    -- Ŝ4 of Level3.MacLaneK5, generalised from the lift α(f,h,kl) to any lift r.
    rear5g : {ν : H y b} (r : m y x b t kl ≡ ν)
           → p' ∙ (ap (m y b d g) α'' ∙ ap (m y b d g) r) ≡ RH r
    rear5g r = ap (λ V → p' ∙ V) (sym (ap-∙ (m y b d g) α'' r))

    S4g : {ν : H y b} (r : m y x b t kl ≡ ν) → LH r ∙ refl ≡ ap F' A' ∙ RH r
    S4g r = conjSq F' {A = A'} {B = refl} refl (rear5g r)
                   (whSq₂ F' {p = p} {q = q} {p' = p'} {q' = ap (m y b d g) α''} {A = A'}
                          (ap (m y b d g) r) pq)

    E4 : {ν : H y b} (r : m y x b t kl ≡ ν) → ext₂ r ≡ S4g r
    E4 refl =
        sym (ap₂ cj (∙-unitʳ c₁) (G2 (m y b d g) p' α''))
      ∙ conjSq-∙ F' {A = A'} {B = refl}
                 c₁ refl (sym (ap (λ V → p' ∙ V) (∙-unitʳ (ap (m y b d g) α'')))) (rear5g refl) pq

  ----------------------------------------------------------------------
  -- K₅ as the Cayley translation of K₄ at π.

  module K5T-Args (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
                  (y : Ob) (l : H y z) where

    open K5Args m α π a b d x g f h z k y l

    -- The translated faces over α(g,f,hk) and α(g,fh,k): J-extensions
    -- along the lifts α(h,k,l) of hk and α(f,h,kl) of fh.  Their types are
    -- those of Ŝ2 and Ŝ4, definitionally.
    Ŝ2T : V2 ∙ refl ≡ ap Fe A2 ∙ V3
    Ŝ2T = X3.ext₃ a b d z y g f hk l (α z x a h k y l)

    Ŝ4T : V4 ∙ refl ≡ ap Fe A4 ∙ V5
    Ŝ4T = X2.ext₂ x b d z y g fh k l (α x a b f h y kl)

    Ŝ2T≡Ŝ2 : Ŝ2T ≡ Ŝ2
    Ŝ2T≡Ŝ2 = X3.E2 a b d z y g f hk l (α z x a h k y l)

    Ŝ4T≡Ŝ4 : Ŝ4T ≡ Ŝ4
    Ŝ4T≡Ŝ4 = X2.E4 x b d z y g fh k l (α x a b f h y kl)

    -- The two hemispheres, with any faces in the two places.
    Body : V2 ∙ refl ≡ ap Fe A2 ∙ V3 → V4 ∙ refl ≡ ap Fe A4 ∙ V5 → Set
    Body S2 S4 =
        paste Fe {Φa = V1} {Φb = V2} {Φc = V3} {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} Ŝ1 S2
        ∙ ap (λ P → ap Fe P ∙ V3) (π a b d x g f h z k)
      ≡ paste Fe {Φa = V1} {Φb = V4} {Φc = V3}
              {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
              Ŝ3
              (paste Fe {Φa = V4} {Φb = V5} {Φc = V3}
                     {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} S4 Ŝ5)

    body≃ : Body Ŝ2T Ŝ4T ≃ Body Ŝ2 Ŝ4
    body≃ = idtoeqv (ap₂ Body Ŝ2T≡Ŝ2 Ŝ4T≡Ŝ4)

  -- The Cayley translation of K₄ at π: its faces are the clauses of the
  -- translation.
  K5T : Set
  K5T = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) (y : Ob) (l : H y z)
      → let open K5T-Args a b d x g f h z k y l in Body Ŝ2T Ŝ4T

  -- … and it is Mac Lane's K₅ as written in Level3.MacLaneK5.
  K5T≃K5 : K5T ≃ K5 m α π
  K5T≃K5 = Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
           Π-fib λ z → Π-fib λ k → Π-fib λ y → Π-fib λ l → K5T-Args.body≃ a b d x g f h z k y l
