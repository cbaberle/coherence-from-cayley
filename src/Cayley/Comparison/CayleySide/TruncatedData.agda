{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The level-0 data of a truncated semi-simplicial type, written out, and
-- their decomposition by top degree: lower data, a type, and a map to cones.
--
-- Objects of the truncated semi-simplex category of degrees 0..N are
-- Fin (suc N), with fzero the top degree N and fsuc i the object i of
-- degree ≤ N-1 (deg).  So the full subcategory on the lower degrees is
-- the truncation at N-1, judgmentally.  Homs are face inclusions as
-- thinnings: Hm N a b = Th (suc (deg b)) (suc (deg a)) × (deg b < deg a)
-- (a map X a → X b for each face b of a), composed by cmpH.
--
-- Data N: the level-0 data of a functor from the truncated semi-simplex
-- category into the family category, written out: types Xs (a nested
-- tuple), face maps, and one equation per composable pair.
--
-- tower : Σ (L : Data N). Σ (X : Set). (X → Cone L)  ≃  Data (suc N)
--
-- where Cone L is the type of cones over the boundary of the new top
-- simplex in L: an element for each of its faces, and one equation per
-- face of a face.  Its forward map assembles by cases, so it computes.
------------------------------------------------------------------------

module Cayley.Comparison.CayleySide.TruncatedData where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Foundations.IteratedIdentity using (Σ-contr)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; z<s ; s<s ; <-trans ; Fin ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings

------------------------------------------------------------------------
-- Objects and degrees.

Ob : ℕ → Set
Ob N = Fin (suc N)

deg : (N : ℕ) → Ob N → ℕ
deg N       fzero    = N
deg zero    (fsuc ())
deg (suc N) (fsuc i) = deg N i

<-irrefl : {n : ℕ} → n < n → ⊥
<-irrefl (s<s p) = <-irrefl p

n<sn : (n : ℕ) → n < suc n
n<sn zero    = z<s
n<sn (suc n) = s<s (n<sn n)

<-suc : {m n : ℕ} → m < n → m < suc n
<-suc z<s     = z<s
<-suc (s<s p) = s<s (<-suc p)

deg-bound : (N : ℕ) (a : Ob N) → deg N a < suc N
deg-bound N       fzero    = n<sn N
deg-bound zero    (fsuc ())
deg-bound (suc N) (fsuc i) = <-suc (deg-bound N i)

------------------------------------------------------------------------
-- Homs.

Hm : (N : ℕ) → Ob N → Ob N → Set
Hm N a b = Th (suc (deg N b)) (suc (deg N a)) × (deg N b < deg N a)

cmpH : {N : ℕ} {a b c : Ob N} → Hm N b c → Hm N a b → Hm N a c
cmpH (s , p) (t , q) = t ⊙ s , <-trans p q

Hm-top : (N : ℕ) → Hm N fzero fzero → ⊥
Hm-top N (_ , p) = <-irrefl p

Hm-up : (N : ℕ) (a : Ob N) → Hm (suc N) (fsuc a) fzero → ⊥
Hm-up N a (_ , p) = <-irrefl (<-trans p (deg-bound N a))

------------------------------------------------------------------------
-- Families of types, as nested tuples (top degree first).

Fam : ℕ → Set₁
Fam zero    = Set
Fam (suc N) = Set × Fam N

lookup : {N : ℕ} → Fam N → Ob N → Set
lookup {zero}  X         fzero    = X
lookup {zero}  X         (fsuc ())
lookup {suc N} (Xt , Xl) fzero    = Xt
lookup {suc N} (Xt , Xl) (fsuc i) = lookup Xl i

------------------------------------------------------------------------
-- Level-0 data.

ThForm : (N : ℕ) → Fam N → Set
ThForm N Xs = (a b : Ob N) → Hm N a b → lookup Xs a → lookup Xs b

Fn : (N : ℕ) {Xs : Fam N} → ThForm N Xs → Set
Fn N {Xs} F = (a b c : Ob N) (g : Hm N b c) (f : Hm N a b) (x : lookup Xs a)
            → F a c (cmpH {N} {a} {b} {c} g f) x ≡ F b c g (F a b f x)

Data : ℕ → Set₁
Data N = Σ (Fam N) (λ Xs → Σ (ThForm N Xs) (Fn N))

------------------------------------------------------------------------
-- Cones over the boundary of a new top simplex.

-- Faces of the new top simplex lying in the object b.
Up : (N : ℕ) → Ob N → Set
Up N b = Hm (suc N) fzero (fsuc b)

module _ {N : ℕ} (Xs : Fam N) (G : ThForm N Xs) where

  ConeMaps : Set
  ConeMaps = (b : Ob N) → Up N b → lookup Xs b

  ConeLaw : ConeMaps → Set
  ConeLaw c = (b b' : Ob N) (g : Hm N b b') (f : Up N b)
            → c b' (cmpH {suc N} {fzero} {fsuc b} {fsuc b'} g f) ≡ G b b' g (c b f)

  Cone : Set
  Cone = Σ ConeMaps ConeLaw

ConeOf : {N : ℕ} → Data N → Set
ConeOf (Xs , G , Ψ) = Cone Xs G

------------------------------------------------------------------------
-- The top-degree decomposition.

module _ {N : ℕ} {Xt : Set} {Xl : Fam N} where

  private
    Xs : Fam (suc N)
    Xs = Xt , Xl

  CMaps : Set
  CMaps = (b : Ob N) → Up N b → Xt → lookup Xl b

  CLaw : CMaps → ThForm N Xl → Set
  CLaw C G = (b b' : Ob N) (g : Hm N b b') (f : Up N b) (x : Xt)
           → C b' (cmpH {suc N} {fzero} {fsuc b} {fsuc b'} g f) x ≡ G b b' g (C b f x)

  assembleF : CMaps × ThForm N Xl → ThForm (suc N) Xs
  assembleF (C , G) fzero    fzero    h = ⊥-elim (Hm-top (suc N) h)
  assembleF (C , G) fzero    (fsuc b) h = C b h
  assembleF (C , G) (fsuc a) fzero    h = ⊥-elim (Hm-up N a h)
  assembleF (C , G) (fsuc a) (fsuc b) h = G a b h

  restrictF : ThForm (suc N) Xs → CMaps × ThForm N Xl
  restrictF F = (λ b h → F fzero (fsuc b) h) , (λ a b h → F (fsuc a) (fsuc b) h)

  assembleF-equiv : (CMaps × ThForm N Xl) ≃ ThForm (suc N) Xs
  assembleF-equiv =
    assembleF , qinv→isEquiv restrictF (λ _ → refl)
      (λ F → funext (λ a → funext (λ b → funext (lem F a b))))
    where
      lem : (F : ThForm (suc N) Xs) (a b : Ob (suc N)) (h : Hm (suc N) a b)
          → assembleF (restrictF F) a b h ≡ F a b h
      lem F fzero    fzero    h = ⊥-elim (Hm-top (suc N) h)
      lem F fzero    (fsuc b) h = refl
      lem F (fsuc a) fzero    h = ⊥-elim (Hm-up N a h)
      lem F (fsuc a) (fsuc b) h = refl

  module _ (C : CMaps) (G : ThForm N Xl) where

    private
      F : ThForm (suc N) Xs
      F = assembleF (C , G)

    assembleΦ : CLaw C G × Fn N G → Fn (suc N) F
    assembleΦ (Λ , Ψ) fzero    fzero    c        g f x = ⊥-elim (Hm-top (suc N) f)
    assembleΦ (Λ , Ψ) fzero    (fsuc b) fzero    g f x = ⊥-elim (Hm-up N b g)
    assembleΦ (Λ , Ψ) fzero    (fsuc b) (fsuc c) g f x = Λ b c g f x
    assembleΦ (Λ , Ψ) (fsuc a) fzero    c        g f x = ⊥-elim (Hm-up N a f)
    assembleΦ (Λ , Ψ) (fsuc a) (fsuc b) fzero    g f x = ⊥-elim (Hm-up N b g)
    assembleΦ (Λ , Ψ) (fsuc a) (fsuc b) (fsuc c) g f x = Ψ a b c g f x

    restrictΦ : Fn (suc N) F → CLaw C G × Fn N G
    restrictΦ φ = (λ b c g f x → φ fzero (fsuc b) (fsuc c) g f x)
                , (λ a b c g f x → φ (fsuc a) (fsuc b) (fsuc c) g f x)

    assembleΦ-equiv : (CLaw C G × Fn N G) ≃ Fn (suc N) F
    assembleΦ-equiv =
      assembleΦ , qinv→isEquiv restrictΦ (λ _ → refl)
        (λ φ → funext (λ a → funext (λ b → funext (λ c → funext (λ g → funext (λ f →
                 funext (lem φ a b c g f)))))))
      where
        lem : (φ : Fn (suc N) F) (a b c : Ob (suc N)) (g : Hm (suc N) b c) (f : Hm (suc N) a b)
              (x : lookup Xs a) → assembleΦ (restrictΦ φ) a b c g f x ≡ φ a b c g f x
        lem φ fzero    fzero    c        g f x = ⊥-elim (Hm-top (suc N) f)
        lem φ fzero    (fsuc b) fzero    g f x = ⊥-elim (Hm-up N b g)
        lem φ fzero    (fsuc b) (fsuc c) g f x = refl
        lem φ (fsuc a) fzero    c        g f x = ⊥-elim (Hm-up N a f)
        lem φ (fsuc a) (fsuc b) fzero    g f x = ⊥-elim (Hm-up N b g)
        lem φ (fsuc a) (fsuc b) (fsuc c) g f x = refl

  -- Level-0 data with these types, split into the cone part and the rest.
  split-equiv : Σ (CMaps × ThForm N Xl) (λ CG → CLaw (fst CG) (snd CG) × Fn N (snd CG))
              ≃ Σ (ThForm (suc N) Xs) (Fn (suc N))
  split-equiv =
      Σ-fib (λ CG → assembleΦ-equiv (fst CG) (snd CG))
    ● Σ-base assembleF-equiv (Fn (suc N))

tower : (N : ℕ) → Σ (Data N) (λ L → Σ Set (λ X → X → ConeOf L)) ≃ Data (suc N)
tower N =
    reorder
  ● Σ-fib (λ Xs → split-equiv {N} {fst Xs} {snd Xs})
  where
    reorder : Σ (Data N) (λ L → Σ Set (λ X → X → ConeOf L))
            ≃ Σ (Fam (suc N)) (λ Xs →
                Σ (CMaps {N} {fst Xs} {snd Xs} × ThForm N (snd Xs))
                  (λ CG → CLaw {N} {fst Xs} {snd Xs} (fst CG) (snd CG) × Fn N (snd CG)))
    reorder =
        (λ { ((Xl , G , Ψ) , Xt , k) →
               (Xt , Xl) , ((λ b f x → fst (k x) b f) , G) , ((λ b b' g f x → snd (k x) b b' g f) , Ψ) })
      , qinv→isEquiv
          (λ { ((Xt , Xl) , (C , G) , (Λ , Ψ)) →
                 (Xl , G , Ψ) , Xt , (λ x → (λ b f → C b f x) , (λ b b' g f → Λ b b' g f x)) })
          (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Degree zero: a type, and nothing else.

module _ (X : Set) where

  private
    F₀ : ThForm zero X
    F₀ fzero fzero h = ⊥-elim (Hm-top zero h)
    F₀ fzero (fsuc ()) h
    F₀ (fsuc ()) b h

    Ψ₀ : (F : ThForm zero X) → Fn zero F
    Ψ₀ F fzero fzero c g f x = ⊥-elim (Hm-top zero f)
    Ψ₀ F fzero (fsuc ()) c g f x
    Ψ₀ F (fsuc ()) b c g f x

  data0-contr : isContr (Σ (ThForm zero X) (Fn zero))
  data0-contr =
    Σ-contr
      (F₀ , λ F → funext (λ a → funext (λ b → funext (lemF F a b))))
      (λ F → Ψ₀ F , λ Ψ → funext (λ a → funext (λ b → funext (λ c → funext (λ g → funext (λ f →
               funext (lemΨ F Ψ a b c g f)))))))
    where
      lemF : (F : ThForm zero X) (a b : Ob zero) (h : Hm zero a b) → F₀ a b h ≡ F a b h
      lemF F fzero fzero h = ⊥-elim (Hm-top zero h)
      lemF F fzero (fsuc ()) h
      lemF F (fsuc ()) b h

      lemΨ : (F : ThForm zero X) (Ψ : Fn zero F) (a b c : Ob zero) (g : Hm zero b c) (f : Hm zero a b)
             (x : lookup {zero} X a) → Ψ₀ F a b c g f x ≡ Ψ a b c g f x
      lemΨ F Ψ fzero fzero c g f x = ⊥-elim (Hm-top zero f)
      lemΨ F Ψ fzero (fsuc ()) c g f x
      lemΨ F Ψ (fsuc ()) b c g f x

base : Set ≃ Data zero
base = ≃-sym (Σ-contr-fib data0-contr)
