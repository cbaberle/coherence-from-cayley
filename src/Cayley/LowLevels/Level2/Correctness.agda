{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Correctness at level 2: a structure of level 2 on a graph is a composition
-- law with an associator and a filler of Mac Lane's pentagon.
--
-- This is the paper's theorem for level 2.  At the Cayley map, whose target
-- is strictly associative, one edge of the hexagon of Level2.CoreLemma is
-- trivial.  Evaluated at one more arrow, the hexagon is then the pentagon.
--
-- The core lemma CoreA3 computes dependent homs of associators over the
-- explicit hom ΘInv φ.  Using ΘInv (rather than SHP-comp) to identify
-- level-1 top cells with associators throughout, level-2 structures on a
-- graph H are composition laws with an associator and a pentagonator:
--
--   S 2 H  ≃  Σ (m : Comp H). Σ (α : Assoc m). Pent m α
--
-- where Pent m α is Mac Lane's pentagon, filled.
------------------------------------------------------------------------

module Cayley.LowLevels.Level2.Correctness (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob
open import Cayley.LowLevels.Level1 Ob using (S₀ ; isFunctor ; Assoc ; Top₀E)
open import Cayley.LowLevels.Level2.Explicit Ob using (Top₀Fam ; AssocFam ; refl-assoc ; oracle-unique)
open import Cayley.LowLevels.Level2.Base Ob
open import Cayley.LowLevels.Level2.CoreLemma Ob
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1ᵘ
import Cayley.LowLevels.Level2.CoreLemma as A3Mᵘ

------------------------------------------------------------------------
-- Functoriality of the Cayley map is associativity, pointwise.

module _ {H : Graph} (m : Comp H) where

  private
    fc = famcomp (YonP H)

  hA : isFunctor (L m) m fc → Assoc m
  hA φ a b c g f x h = happly (happly (φ a b c g f) x) h

  hAE : isFunctor (L m) m fc ≃ Assoc m
  hAE = Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → happly₂E)))))

  hAE-β : (φ : isFunctor (L m) m fc) → fst hAE φ ≡ hA φ
  hAE-β φ = refl

  -- Mac Lane's pentagon, filled:
  --   ((gf)h)k → (gf)(hk) → g(f(hk))  =  ((gf)h)k → (g(fh))k → g((fh)k) → g(f(hk))
  Pent : Assoc m → Set
  Pent α = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
         → α x a d (m a b d g f) h z k ∙ α a b d g f z (m z x a h k)
         ≡ ap (λ u → m z x d u k) (α a b d g f x h)
           ∙ α x b d g (m x a b f h) z k
           ∙ ap (m z b d g) (α x a b f h z k)

------------------------------------------------------------------------
-- The opaque copies ΘI and CoreI of the explicit base equivalence and
-- the core lemma are in Level2.CoreLemma (so that the explicit level-0
-- oracle below can be stated for every type of objects).

-- The core lemma for an arbitrary hom of composition laws.
CoreAssoc' : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
             (k : Hom S₀ F (lift m) (lift n)) (α : Assoc m) (α' : Assoc n)
           → HomD AssocFam F k (lift α) (lift α') ≃ Hex' F m n (inv (ΘI F m n) k) α α'
CoreAssoc' F m n k α α' =
    trE (λ k' → HomD AssocFam F k' (lift α) (lift α')) (sym (inv-ε (ΘI F m n) k))
  ● CoreI F m n (inv (ΘI F m n) k) α α'

------------------------------------------------------------------------
-- Level-1 top cells as functoriality witnesses and as associators.

Φ' : {G : Graph} (m : Comp G) → isFunctor (L m) m (famcomp (YonP G)) ≃ Top₀Fam G (lift m)
Φ' {G} m = ΘI (L m) m (famcomp (YonP G)) ● ≃-sym (Top₀E m)

AE : {G : Graph} (u : S₀ G) → Top₀Fam G u ≃ AssocFam G u
AE {G} u =
    Top₀E (lower u)
  ● ≃-sym (ΘI (L (lower u)) (lower u) (famcomp (YonP G)))
  ● hAE (lower u)
  ● liftE

-- Generic zig-zag: going in by P ● Q⁻¹ and out by Q ● P⁻¹ ● R is R.
zig : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} {D : Set ℓ'''}
      (P : A ≃ B) (Q : C ≃ B) (R : A ≃ D) (a : A)
    → fst (Q ● ≃-sym P ● R) (fst (P ● ≃-sym Q) a) ≡ fst R a
zig P Q R a = ap (fst R) (ap (inv P) (inv-ε Q (fst P a)) ∙ inv-η P a)

AE-Φ' : {G : Graph} (m : Comp G) (φ : isFunctor (L m) m (famcomp (YonP G)))
      → fst (AE (lift m)) (fst (Φ' m) φ) ≡ lift (hA m φ)
AE-Φ' {G} m φ = zig (ΘI (L m) m (famcomp (YonP G))) (Top₀E m) (hAE m ● liftE) φ

-- An explicit level-0 oracle: on family graphs the Cayley map is
-- strictly functorial.
oracle₀' : Oracle stage₀
oracle₀' Ob' P = fst (Φ' (famcomp P)) (λ a b c g f → refl)

-- The same oracle for every type of objects X (spelled with the original
-- names, at X).  Form (B) of Ax∞ identifies the canonical level-1 oracle
-- with this one; at X = Ob it is oracle₀' judgmentally.
oracle₀ᴵ : Oracle' stage₀'
oracle₀ᴵ X Ob' P =
  fst (  A3Mᵘ.ΘI X (RC.L X (RC.famcomp X P)) (RC.famcomp X P) (RC.famcomp X (RC.YonP X (RC.Fam X P)))
       ● ≃-sym (L1ᵘ.Top₀E X (RC.famcomp X P)))
      (λ a b c g f → refl)

canonical' : (H : Graph)
           → fst (AE {Yon H} (lift (famcomp (YonP H)))) (ext 0 (canon 0) Ob (YonP H))
           ≡ lift (refl-assoc H)
canonical' H =
    ap (fst (AE {Yon H} (lift (famcomp (YonP H)))))
       (happly (happly (happly (oracle-unique (ext' 0 (canon' 0)) oracle₀ᴵ) Ob) Ob) (YonP H))
  ∙ AE-Φ' (famcomp (YonP H)) (λ a b c g f → refl)

------------------------------------------------------------------------
-- The hexagon for the Cayley map, evaluated pointwise, is the pentagon.

private
  cong∙ : {A : Set ℓ} {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c}
        → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
  cong∙ refl refl = refl

module _ {A : Set} {B : A → Set} {C : (a : A) → B a → Set} where

  H2 : {F G : (a : A) (b : B a) → C a b} → F ≡ G → (a : A) (b : B a) → F a b ≡ G a b
  H2 p a b = happly (happly p a) b

  H2-∙ : {F G K : (a : A) (b : B a) → C a b} (p : F ≡ G) (q : G ≡ K) (a : A) (b : B a)
       → H2 (p ∙ q) a b ≡ H2 p a b ∙ H2 q a b
  H2-∙ refl q a b = refl

  H2-ap : {X : Set} (Lf : X → (a : A) (b : B a) → C a b) {u v : X} (p : u ≡ v) (a : A) (b : B a)
        → H2 (ap Lf p) a b ≡ ap (λ w → Lf w a b) p
  H2-ap Lf refl a b = refl

  -- Paths between paths of binary functions are pointwise.
  PathPathE : {F G : (a : A) (b : B a) → C a b} {P₁ P₂ : F ≡ G}
            → (P₁ ≡ P₂) ≃ ((a : A) (b : B a) → H2 P₁ a b ≡ H2 P₂ a b)
  PathPathE = apE happlyE ● happlyE ● Π-fib (λ a → apE happlyE ● happlyE)

module _ {H : Graph} where

  private
    fc = famcomp (YonP H)

  ap₂-fcL : {X Y W : Ob} {Φ₁ Φ₂ : Yon H Y W} (Q : Φ₁ ≡ Φ₂) (Ψ : Yon H X Y) (z : Ob) (k : H z X)
          → H2 (ap₂ (fc X Y W) Q (refl {x = Ψ})) z k ≡ H2 Q z (Ψ z k)
  ap₂-fcL refl Ψ z k = refl

  ap₂-fcR : {X Y W : Ob} (Φ : Yon H Y W) {Ψ₁ Ψ₂ : Yon H X Y} (R : Ψ₁ ≡ Ψ₂) (z : Ob) (k : H z X)
          → H2 (ap₂ (fc X Y W) (refl {x = Φ}) R) z k ≡ ap (Φ z) (H2 R z k)
  ap₂-fcR Φ refl z k = refl

  module _ (m : Comp H) (φ : isFunctor (L m) m fc) where

    private
      cl : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
         → H2 ((φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ ap₂ (fc a b d) (refl {x = L m b d g}) (refl {x = L m a b f})) (refl {x = L m x a h}))
               ∙ refl) z k
         ≡ hA m φ x a d (m a b d g f) h z k ∙ hA m φ a b d g f z (m z x a h k)
      cl a b d x g f h z k =
          ap (λ P → H2 P z k)
             (∙-unitʳ (φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})))
        ∙ H2-∙ (φ x a d (m a b d g f) h) (ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})) z k
        ∙ cong∙ {p = H2 (φ x a d (m a b d g f) h) z k} refl
                ( ap₂-fcL (φ a b d g f ∙ refl) (L m x a h) z k
                ∙ ap (λ P → H2 P z (m z x a h k)) (∙-unitʳ (φ a b d g f)))

      cr : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
         → H2 (ap (L m x d) (hA m φ a b d g f x h)
               ∙ (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ ap₂ (fc x a b) (refl {x = L m a b f}) (refl {x = L m x a h}))))
              z k
         ≡ ap (λ u → m z x d u k) (hA m φ a b d g f x h)
           ∙ hA m φ x b d g (m x a b f h) z k
           ∙ ap (m z b d g) (hA m φ x a b f h z k)
      cr a b d x g f h z k =
          H2-∙ (ap (L m x d) (hA m φ a b d g f x h))
               (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k
        ∙ cong∙ (H2-ap (L m x d) (hA m φ a b d g f x h) z k)
                ( H2-∙ (φ x b d g (m x a b f h)) (ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k
                ∙ cong∙ {p = H2 (φ x b d g (m x a b f h)) z k} refl
                        ( ap₂-fcR (L m b d g) (φ x a b f h ∙ refl) z k
                        ∙ ap (ap (m z b d g)) (ap (λ P → H2 P z k) (∙-unitʳ (φ x a b f h)))))

    HexPent : Hex' (L m) m fc φ (hA m φ) (refl-assoc H) ≃ Pent m (hA m φ)
    HexPent =
      Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
          PathPathE
        ● Π-fib (λ z → Π-fib (λ k →
            pre∙ (sym (cl a b d x g f h z k)) ● post∙ (cr a b d x g f h z k)))

    -- The canonical rewrites of the two vertical sides of a hexagon,
    -- evaluated (public, unlike cl and cr).
    HP-ca : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
          → H2 (φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ ap₂ (fc a b d) (refl {x = L m b d g}) (refl {x = L m a b f})) (refl {x = L m x a h})) z k
          ≡ hA m φ x a d (m a b d g f) h z k ∙ hA m φ a b d g f z (m z x a h k)
    HP-ca a b d x g f h z k =
        H2-∙ (φ x a d (m a b d g f) h) (ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})) z k
      ∙ ap (λ V → H2 (φ x a d (m a b d g f) h) z k ∙ V)
           ( ap₂-fcL (φ a b d g f ∙ refl) (L m x a h) z k
           ∙ ap (λ P → H2 P z (m z x a h k)) (∙-unitʳ (φ a b d g f)))

    HP-cb : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
          → H2 (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ ap₂ (fc x a b) (refl {x = L m a b f}) (refl {x = L m x a h}))) z k
          ≡ hA m φ x b d g (m x a b f h) z k ∙ ap (m z b d g) (hA m φ x a b f h z k)
    HP-cb a b d x g f h z k =
        H2-∙ (φ x b d g (m x a b f h)) (ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k
      ∙ ap (λ V → H2 (φ x b d g (m x a b f h)) z k ∙ V)
           ( ap₂-fcR (L m b d g) (φ x a b f h ∙ refl) z k
           ∙ ap (ap (m z b d g)) (ap (λ P → H2 P z k) (∙-unitʳ (φ x a b f h))))

    private
      cong∙-l : {A : Set ℓ} {a b c : A} {p : a ≡ b} {q q' : b ≡ c} (e : q ≡ q')
              → cong∙ {p = p} refl e ≡ ap (λ V → p ∙ V) e
      cong∙-l refl = refl

      cong∙-split : {A : Set ℓ} {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c} (d : p ≡ p') (e : q ≡ q')
                  → cong∙ d e ≡ ap (λ Z → Z ∙ q) d ∙ ap (λ V → p' ∙ V) e
      cong∙-split refl refl = refl

      post∙-β' : {A : Set ℓ} {x y z : A} (r : y ≡ z) (e : x ≡ y) → fst (post∙ r) e ≡ e ∙ r
      post∙-β' refl e = sym (∙-unitʳ e)

    -- The pentagon of a hexagon is the hexagon evaluated, conjugated by the
    -- canonical rewrites of its sides.
    HexPent-ev : (hx : Hex' (L m) m fc φ (hA m φ) (refl-assoc H))
                 (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
               → fst HexPent hx a b d x g f h z k
               ≡ ( sym ( ap (λ P → H2 P z k)
                            (∙-unitʳ (φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})))
                       ∙ HP-ca a b d x g f h z k)
                   ∙ fst PathPathE (hx a b d x g f h) z k)
                 ∙ ( H2-∙ (ap (L m x d) (hA m φ a b d g f x h))
                          (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k
                   ∙ ( ap (λ Z → Z ∙ H2 (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k)
                          (H2-ap (L m x d) (hA m φ a b d g f x h) z k)
                     ∙ ap (λ V → ap (λ u → m z x d u k) (hA m φ a b d g f x h) ∙ V) (HP-cb a b d x g f h z k)))
    HexPent-ev hx a b d x g f h z k =
        post∙-β' (cr a b d x g f h z k) (fst (pre∙ (sym (cl a b d x g f h z k))) (fst PathPathE (hx a b d x g f h) z k))
      ∙ ap (λ E → E ∙ cr a b d x g f h z k) (pre∙-β (sym (cl a b d x g f h z k)) (fst PathPathE (hx a b d x g f h) z k))
      ∙ cong∙ (ap (λ c → sym c ∙ fst PathPathE (hx a b d x g f h) z k)
                  (ap (λ W → ap (λ P → H2 P z k)
                                (∙-unitʳ (φ x a d (m a b d g f) h ∙ ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})))
                             ∙ (H2-∙ (φ x a d (m a b d g f) h) (ap₂ (fc x a d) (φ a b d g f ∙ refl) (refl {x = L m x a h})) z k
                                ∙ W))
                      (cong∙-l ( ap₂-fcL (φ a b d g f ∙ refl) (L m x a h) z k
                               ∙ ap (λ P → H2 P z (m z x a h k)) (∙-unitʳ (φ a b d g f))))))
              (ap (λ W → H2-∙ (ap (L m x d) (hA m φ a b d g f x h))
                                (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k
                         ∙ W)
                  ( cong∙-split (H2-ap (L m x d) (hA m φ a b d g f x h) z k) _
                  ∙ ap (λ T → ap (λ Z → Z ∙ H2 (φ x b d g (m x a b f h) ∙ ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k)
                                 (H2-ap (L m x d) (hA m φ a b d g f x h) z k)
                              ∙ ap (λ V → ap (λ u → L m x d u z k) (hA m φ a b d g f x h) ∙ V) T)
                       (ap (λ W' → H2-∙ (φ x b d g (m x a b f h)) (ap₂ (fc x b d) (refl {x = L m b d g}) (φ x a b f h ∙ refl)) z k
                                   ∙ W')
                           (cong∙-l ( ap₂-fcR (L m b d g) (φ x a b f h ∙ refl) z k
                                    ∙ ap (ap (m z b d g)) (ap (λ P → H2 P z k) (∙-unitʳ (φ x a b f h))))))))

------------------------------------------------------------------------
-- Correctness at level 2.

module _ {H : Graph} where

  private
    fcH : Comp (Yon H)
    fcH = famcomp (YonP H)

    c₀ : Oracle stage₀
    c₀ = ext 0 (canon 0)

    -- The fibre over a level-1 structure, as a dependent hom of level-1
    -- top cells.
    B : (u : S₀ H) → Top₀Fam H u → Set₁
    B u t = HomD Top₀Fam (L (lower u)) (fst t) t (c₀ Ob (YonP H))

    step1 : S 2 H ≃ Σ (S 1 H) (λ s → B (fst s) (snd s))
    step1 = Σ-fib (λ s →
      Top-Σ Top₀Fam (L (lower (fst s))) {s = fst s} {t = snd s}
            {s' = lift fcH} {t' = c₀ Ob (YonP H)} (fst (snd s)))

    step2 : Σ (S 1 H) (λ s → B (fst s) (snd s))
          ≃ Σ (Comp H) (λ m → Σ (Top₀Fam H (lift m)) (B (lift m)))
    step2 =
        ( (λ { ((u , t) , w) → u , t , w })
        , qinv→isEquiv (λ { (u , t , w) → (u , t) , w }) (λ _ → refl) (λ _ → refl))
      ● ≃-sym (Σ-base liftE (λ u → Σ (Top₀Fam H u) (B u)))

    step3 : (m : Comp H)
          → Σ (Top₀Fam H (lift m)) (B (lift m))
          ≃ Σ (isFunctor (L m) m fcH) (λ φ → Pent m (hA m φ))
    step3 m =
        ≃-sym (Σ-base (Φ' m) (B (lift m)))
      ● Σ-fib (λ φ →
            HomD-fib {S = S₀} {T = Top₀Fam} {T' = AssocFam} AE (L m)
                     {s = lift m} {s' = lift fcH}
                     (fst (ΘI (L m) m fcH) φ) (fst (Φ' m) φ) (c₀ Ob (YonP H))
          ● HomD-ends AssocFam (L m) (fst (ΘI (L m) m fcH) φ) (AE-Φ' m φ) (canonical' H)
          ● CoreI (L m) m fcH φ (hA m φ) (refl-assoc H)
          ● HexPent m φ)

  -- Level-2 structures are composition laws with an associator and a
  -- filler for Mac Lane's pentagon.
  S₂≃Pent : S 2 H ≃ Σ (Comp H) (λ m → Σ (Assoc m) (Pent m))
  S₂≃Pent = step1 ● step2 ● Σ-fib (λ m → step3 m ● Σ-base (hAE m) (Pent m))
