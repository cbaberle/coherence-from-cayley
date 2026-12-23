{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The multiplihedron J₄: the condition that a map between compositions with
-- associators and pentagonators respects the pentagonators.
--
-- Along the identity map it is the identity type of pentagonators.
--
-- For F : H → K with relational level-2 data (φ , hx) from (m , α) to
-- (n , α'), and pentagonators π on H and π' on K, J₄ says that the image
-- of π under F, and π' at the images, agree modulo the two pastings CL
-- and CR of the hexagons hx along the sides of the pentagon:
--
--   J₄ = ∀ args. CL ∙ ap (λ P → ap F P ∙ ΦV3) (π args)
--              ≡ ap (λ Q → ΦV1 ∙ Q) (π' (F args)) ∙ CR
--
-- The hexagons enter at the composite vertices of the pentagon by transport
-- along the functoriality witnesses of composites (trJ), or whiskered by an
-- outer argument (whR).  These are the naturality faces of J₄.
--
-- Identity extension (J₄-id): along the identity, over the identity level-2
-- datum (refl, unit cells), J₄ is the identity type of pentagonators.  This
-- is what the structure identity principle at this level needs
-- (Level3.IdentityPrinciple2).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.Multiplihedron (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.Base Ob using (ap₂ ; post∙)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (U)

------------------------------------------------------------------------
-- Generic path algebra.

∙-assoc : {A : Set ℓ} {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : z ≡ w)
        → (p ∙ q) ∙ r ≡ p ∙ (q ∙ r)
∙-assoc refl q r = refl

-- Horizontal pasting of squares  Φa ∙ B ≡ ap F A ∙ Φb.
paste : {X Y : Set} (F' : X → Y) {xa xb xc : X} {ya yb yc : Y}
        {Φa : F' xa ≡ ya} {Φb : F' xb ≡ yb} {Φc : F' xc ≡ yc}
        {A₁ : xa ≡ xb} {A₂ : xb ≡ xc} {B₁ : ya ≡ yb} {B₂ : yb ≡ yc}
      → Φa ∙ B₁ ≡ ap F' A₁ ∙ Φb → Φb ∙ B₂ ≡ ap F' A₂ ∙ Φc
      → Φa ∙ (B₁ ∙ B₂) ≡ ap F' (A₁ ∙ A₂) ∙ Φc
paste F' {Φa = Φa} {Φb} {Φc} {A₁} {A₂} {B₁} {B₂} S₁ S₂ =
    sym (∙-assoc Φa B₁ B₂)
  ∙ ap (λ X → X ∙ B₂) S₁
  ∙ ∙-assoc (ap F' A₁) Φb B₂
  ∙ ap (λ X → ap F' A₁ ∙ X) S₂
  ∙ sym (∙-assoc (ap F' A₁) (ap F' A₂) Φc)
  ∙ ap (λ X → X ∙ Φc) (sym (ap-∙ F' A₁ A₂))

-- Whiskering a square by a fixed outer argument, on the right and on the
-- left, using the functoriality witness at that argument.
whR : {X Y X' Y' : Set} (F₀ : X → Y) (F₁ : X' → Y')
      (mk : X → X') (nk : Y → Y') (φk : (u : X) → F₁ (mk u) ≡ nk (F₀ u))
      {V V' : X} {Y₁ Y₂ : Y} (W₁ : F₀ V ≡ Y₁) (B : Y₁ ≡ Y₂) (A : V ≡ V') (W₂ : F₀ V' ≡ Y₂)
    → W₁ ∙ B ≡ ap F₀ A ∙ W₂
    → (φk V ∙ ap nk W₁) ∙ ap nk B ≡ ap F₁ (ap mk A) ∙ (φk V' ∙ ap nk W₂)
whR F₀ F₁ mk nk φk W₁ B refl W₂ sq =
    ∙-assoc (φk _) (ap nk W₁) (ap nk B)
  ∙ ap (λ X → φk _ ∙ X) (sym (ap-∙ nk W₁ B) ∙ ap (ap nk) sq)

-- ap₂ with one argument fixed is ap.
ap₂-r : {A : Set ℓ} {B : Set ℓ'} {E : Set ℓ''} (g : A → B → E) {a a' : A} {b : B} (P : a ≡ a')
      → ap₂ g P (refl {x = b}) ≡ ap (λ u → g u b) P
ap₂-r g refl = refl

ap₂-l : {A : Set ℓ} {B : Set ℓ'} {E : Set ℓ''} (g : A → B → E) {a : A} {b b' : B} (Q : b ≡ b')
      → ap₂ g (refl {x = a}) Q ≡ ap (g a) Q
ap₂-l g refl = refl

-- Unit-law bookkeeping for squares along the identity.
private
  ap-id-λ : {A : Set ℓ} {x y : A} (p : x ≡ y) → ap (λ z → z) p ≡ p
  ap-id-λ refl = refl

------------------------------------------------------------------------
-- The relational cell J₄.

module _ {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
         (φ : isFunctor F m n) (α : Assoc m) (α' : Assoc n)
         (hx : Hex' F m n φ α α') where

  module Args (a b d x z : Ob) (g : H b d) (f : H a b) (h : H x a) (k : H z x) where

    -- Source composites.
    gf = m a b d g f
    hk = m z x a h k
    fh = m x a b f h

    Fg = F b d g
    Ff = F a b f
    Fh = F x a h
    Fk = F z x k

    -- Functoriality witnesses of the composites (as in the normal-form
    -- fibre parts).
    Φgf   = φ a b d g f ∙ ap₂ (n a b d) refl refl
    Φgf-h = φ x a d gf h ∙ ap₂ (n x a d) Φgf refl
    ΦV1   = φ z x d (m x a d gf h) k ∙ ap₂ (n z x d) Φgf-h refl
    Φhk   = φ z x a h k ∙ ap₂ (n z x a) refl refl
    ΦV2   = φ z a d gf hk ∙ ap₂ (n z a d) Φgf Φhk
    Φf-hk = φ z a b f hk ∙ ap₂ (n z a b) refl Φhk
    ΦV3   = φ z b d g (m z a b f hk) ∙ ap₂ (n z b d) refl Φf-hk
    Φfh   = φ x a b f h ∙ ap₂ (n x a b) refl refl
    Φg-fh = φ x b d g fh ∙ ap₂ (n x b d) refl Φfh
    ΦV4   = φ z x d (m x b d g fh) k ∙ ap₂ (n z x d) Φg-fh refl
    Φfh-k = φ z x b fh k ∙ ap₂ (n z x b) Φfh refl
    ΦV5   = φ z b d g (m z x b fh k) ∙ ap₂ (n z b d) refl Φfh-k

    -- Edges of the two pentagons.
    A1 = α x a d gf h z k
    A2 = α a b d g f z hk
    A3 = α a b d g f x h
    A4 = α x b d g fh z k
    A5 = α x a b f h z k

    B1 = α' x a d (n a b d Fg Ff) Fh z Fk
    B2 = α' a b d Fg Ff z (n z x a Fh Fk)
    B3 = α' a b d Fg Ff x Fh
    B4 = α' x b d Fg (n x a b Ff Fh) z Fk
    B5 = α' x a b Ff Fh z Fk

    -- The five squares.
    J1 : {u : K a d} (P : F a d gf ≡ u)
       → (φ z x d (m x a d gf h) k ∙ ap₂ (n z x d) (φ x a d gf h ∙ ap₂ (n x a d) refl refl) refl)
           ∙ α' x a d (F a d gf) Fh z Fk
         ≡ ap (F z d) A1 ∙ (φ z a d gf hk ∙ ap₂ (n z a d) refl Φhk)
       → (φ z x d (m x a d gf h) k ∙ ap₂ (n z x d) (φ x a d gf h ∙ ap₂ (n x a d) P refl) refl)
           ∙ α' x a d u Fh z Fk
         ≡ ap (F z d) A1 ∙ (φ z a d gf hk ∙ ap₂ (n z a d) P Φhk)
    J1 refl t = t

    S1 : ΦV1 ∙ B1 ≡ ap (F z d) A1 ∙ ΦV2
    S1 = J1 Φgf (hx x a d z gf h k)

    J2 : {w : K z a} (Q : F z a hk ≡ w)
       → (φ z a d gf hk ∙ ap₂ (n z a d) Φgf refl) ∙ α' a b d Fg Ff z (F z a hk)
         ≡ ap (F z d) A2 ∙ (φ z b d g (m z a b f hk)
                            ∙ ap₂ (n z b d) refl (φ z a b f hk ∙ ap₂ (n z a b) refl refl))
       → (φ z a d gf hk ∙ ap₂ (n z a d) Φgf Q) ∙ α' a b d Fg Ff z w
         ≡ ap (F z d) A2 ∙ (φ z b d g (m z a b f hk)
                            ∙ ap₂ (n z b d) refl (φ z a b f hk ∙ ap₂ (n z a b) refl Q))
    J2 refl t = t

    S2 : ΦV2 ∙ B2 ≡ ap (F z d) A2 ∙ ΦV3
    S2 = J2 Φhk (hx a b d z g f hk)

    J4' : {v : K x b} (R : F x b fh ≡ v)
        → (φ z x d (m x b d g fh) k ∙ ap₂ (n z x d) (φ x b d g fh ∙ ap₂ (n x b d) refl refl) refl)
            ∙ α' x b d Fg (F x b fh) z Fk
          ≡ ap (F z d) A4 ∙ (φ z b d g (m z x b fh k)
                             ∙ ap₂ (n z b d) refl (φ z x b fh k ∙ ap₂ (n z x b) refl refl))
        → (φ z x d (m x b d g fh) k ∙ ap₂ (n z x d) (φ x b d g fh ∙ ap₂ (n x b d) refl R) refl)
            ∙ α' x b d Fg v z Fk
          ≡ ap (F z d) A4 ∙ (φ z b d g (m z x b fh k)
                             ∙ ap₂ (n z b d) refl (φ z x b fh k ∙ ap₂ (n z x b) R refl))
    J4' refl t = t

    S4 : ΦV4 ∙ B4 ≡ ap (F z d) A4 ∙ ΦV5
    S4 = J4' Φfh (hx x b d z g fh k)

    S3 : ΦV1 ∙ ap (λ u → n z x d u Fk) B3 ≡ ap (F z d) (ap (λ u → m z x d u k) A3) ∙ ΦV4
    S3 =
        ap (λ X → (φ z x d (m x a d gf h) k ∙ X) ∙ ap (λ u → n z x d u Fk) B3)
           (ap₂-r (n z x d) Φgf-h)
      ∙ whR (F x d) (F z d) (λ u → m z x d u k) (λ v → n z x d v Fk) (λ u → φ z x d u k)
            Φgf-h B3 A3 Φg-fh (hx a b d x g f h)
      ∙ ap (λ X → ap (F z d) (ap (λ u → m z x d u k) A3) ∙ (φ z x d (m x b d g fh) k ∙ X))
           (sym (ap₂-r (n z x d) Φg-fh))

    S5 : ΦV5 ∙ ap (n z b d Fg) B5 ≡ ap (F z d) (ap (m z b d g) A5) ∙ ΦV3
    S5 =
        ap (λ X → (φ z b d g (m z x b fh k) ∙ X) ∙ ap (n z b d Fg) B5)
           (ap₂-l (n z b d) Φfh-k)
      ∙ whR (F z b) (F z d) (m z b d g) (n z b d Fg) (λ u → φ z b d g u)
            Φfh-k B5 A5 Φf-hk (hx x a b z f h k)
      ∙ ap (λ X → ap (F z d) (ap (m z b d g) A5) ∙ (φ z b d g (m z a b f hk) ∙ X))
           (sym (ap₂-l (n z b d) Φf-hk))

    -- The pastings along the two sides of the pentagon.  Opaque, with
    -- their unfoldings recorded (CL-β, CR-β): so that comparing two
    -- instances of J₄ compares the arguments of the pastings rather than
    -- normalising them.
    abstract
      CL : ΦV1 ∙ (B1 ∙ B2) ≡ ap (F z d) (A1 ∙ A2) ∙ ΦV3
      CL = paste (F z d) {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3} {A₁ = A1} {A₂ = A2} {B₁ = B1} {B₂ = B2} S1 S2

      CL-β : CL ≡ paste (F z d) {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3} {A₁ = A1} {A₂ = A2} {B₁ = B1} {B₂ = B2} S1 S2
      CL-β = refl

      CR : ΦV1 ∙ (ap (λ u → n z x d u Fk) B3 ∙ (B4 ∙ ap (n z b d Fg) B5))
         ≡ ap (F z d) (ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)) ∙ ΦV3
      CR = paste (F z d) {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3}
                 {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5}
                 {B₁ = ap (λ u → n z x d u Fk) B3} {B₂ = B4 ∙ ap (n z b d Fg) B5}
                 S3
                 (paste (F z d) {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3}
                        {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = B4} {B₂ = ap (n z b d Fg) B5} S4 S5)

      CR-β : CR ≡ paste (F z d) {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3}
                 {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5}
                 {B₁ = ap (λ u → n z x d u Fk) B3} {B₂ = B4 ∙ ap (n z b d Fg) B5}
                 S3
                 (paste (F z d) {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3}
                        {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = B4} {B₂ = ap (n z b d Fg) B5} S4 S5)
      CR-β = refl

  -- The relational cell.
  J₄ : Pent m α → Pent n α' → Set
  J₄ π π' = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
          → let open Args a b d x z g f h k in
            CL ∙ ap (λ P → ap (F z d) P ∙ ΦV3) (π a b d x g f h z k)
          ≡ ap (λ Q → ΦV1 ∙ Q) (π' a b d x Fg Ff Fh z Fk) ∙ CR

------------------------------------------------------------------------
-- Identity extension.

private
  -- Pasting unit cells gives the unit cell of the composite.
  pasteU : {X : Set} {x y w : X} (A₁ : x ≡ y) (A₂ : y ≡ w)
         → paste (λ z → z) {Φa = refl} {Φb = refl} {Φc = refl} {A₁ = A₁} {A₂ = A₂} {B₁ = A₁} {B₂ = A₂}
                 (sym (U A₁)) (sym (U A₂))
         ≡ sym (U (A₁ ∙ A₂))
  pasteU refl refl = refl

  -- A whiskered unit cell is the unit cell of the whiskered path.
  whRU : {X X' : Set} (mk : X → X') {V V' : X} (A : V ≡ V')
       → whR (λ z → z) (λ z → z) mk mk (λ _ → refl) refl A A refl (sym (U A)) ∙ refl
       ≡ sym (U (ap mk A))
  whRU mk refl = refl

  natU : {X : Set} {x y : X} {P Q : x ≡ y} (Θ : P ≡ Q)
       → sym (U P) ∙ ap (λ P' → ap (λ z → z) P' ∙ refl) Θ ≡ Θ ∙ sym (U Q)
  natU {P = P} refl = ∙-unitʳ (sym (U P))

  -- Pointwise identity extension.
  idext : {X : Set} {x y : X} {P Q : x ≡ y} (Θ Θ' : P ≡ Q)
          (cl : P ≡ ap (λ z → z) P ∙ refl) (cr : Q ≡ ap (λ z → z) Q ∙ refl)
        → cl ≡ sym (U P) → cr ≡ sym (U Q)
        → (Θ ≡ Θ') ≃ (cl ∙ ap (λ P' → ap (λ z → z) P' ∙ refl) Θ ≡ ap (λ Q' → Q') Θ' ∙ cr)
  idext {P = P} {Q} Θ Θ' cl cr ecl ecr =
      apE (post∙ᵉ (sym (U Q)))
    ● pre∙ (ap (λ c → c ∙ ap (λ P' → ap (λ z → z) P' ∙ refl) Θ) ecl ∙ natU Θ)
    ● post∙ ( ap (λ t → t ∙ sym (U Q)) (sym (ap-id-λ Θ'))
            ∙ ap (λ c → ap (λ Q' → Q') Θ' ∙ c) (sym ecr))
    where
      post∙ᵉ : {A : Set} {a b c : A} (r : b ≡ c) → (a ≡ b) ≃ (a ≡ c)
      post∙ᵉ r = (λ e → e ∙ r) , qinv→isEquiv (λ e → e ∙ sym r) (l₁ r) (l₂ r)
        where
          l₁ : {A : Set} {a b c : A} (r : b ≡ c) (e : a ≡ b) → (e ∙ r) ∙ sym r ≡ e
          l₁ refl e = ∙-unitʳ (e ∙ refl) ∙ ∙-unitʳ e
          l₂ : {A : Set} {a b c : A} (r : b ≡ c) (e : a ≡ c) → (e ∙ sym r) ∙ r ≡ e
          l₂ refl e = ∙-unitʳ (e ∙ refl) ∙ ∙-unitʳ e

PentPathE : {G : Graph} {m : Comp G} {α : Assoc m} {π π' : Pent m α}
          → (π ≡ π') ≃ ((a b d x : Ob) (g : G b d) (f : G a b) (h : G x a) (z : Ob) (k : G z x)
                         → π a b d x g f h z k ≡ π' a b d x g f h z k)
PentPathE =
  happlyE ● Π-fib (λ a → happlyE ● Π-fib (λ b → happlyE ● Π-fib (λ d → happlyE ● Π-fib (λ x →
  happlyE ● Π-fib (λ g → happlyE ● Π-fib (λ f → happlyE ● Π-fib (λ h → happlyE ● Π-fib (λ z →
  happlyE))))))))

-- Identity extension for J₄.
J₄-id : {G : Graph} (m : Comp G) (α : Assoc m) (π π' : Pent m α)
      → (π ≡ π')
      ≃ J₄ (λ a b z → z) m m (λ a b c g f → refl) α α
           (λ a b d x g f h → sym (U (α a b d g f x h))) π π'
J₄-id {G} m α π π' =
    PentPathE {G = G} {m = m} {α = α} {π = π} {π' = π'}
  ● Π-fib (λ a → Π-fib (λ b → Π-fib (λ d → Π-fib (λ x → Π-fib (λ g → Π-fib (λ f → Π-fib (λ h →
    Π-fib (λ z → Π-fib (λ k → pt a b d x g f h z k)))))))))
  where
    pt : (a b d x : Ob) (g : G b d) (f : G a b) (h : G x a) (z : Ob) (k : G z x)
       → _
    pt a b d x g f h z k =
      let open Args (λ a b z → z) m m (λ a b c g f → refl) α α
                    (λ a b d x g f h → sym (U (α a b d g f x h))) a b d x z g f h k in
      idext (π a b d x g f h z k) (π' a b d x g f h z k) CL CR
            (CL-β ∙ pasteU A1 A2)
            ( CR-β
            ∙ ap₂ (λ s₁ s₂ → paste (λ z → z) {Φa = refl} {Φb = refl} {Φc = refl}
                                   {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5}
                                   {B₁ = ap (λ u → m z x d u k) A3} {B₂ = A4 ∙ ap (m z b d g) A5} s₁ s₂)
                  (whRU (λ u → m z x d u k) A3)
                  ( ap (λ s → paste (λ z → z) {Φa = refl} {Φb = refl} {Φc = refl}
                                    {A₁ = A4} {A₂ = ap (m z b d g) A5}
                                    {B₁ = A4} {B₂ = ap (m z b d g) A5} (sym (U A4)) s)
                       (whRU (m z b d g) A5)
                  ∙ pasteU A4 (ap (m z b d g) A5))
            ∙ pasteU (ap (λ u → m z x d u k) A3) (A4 ∙ ap (m z b d g) A5))
