{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Mac Lane's associahedron K₅ as a type: the fillers of a 3-cell whose
-- boundary has six pentagons and three naturality squares.
--
-- For a composition law m with an associator α and a pentagonator π,
-- and five composable arrows
--
--   l : y → z,  k : z → x,  h : x → a,  f : a → b,  g : b → d,
--
-- the associahedron K₅ is a 3-cell whose boundary consists of six pentagons
-- and three naturality squares.  We present it as J₄ presents the
-- multiplihedron, with the strict target collapsed: the top face is the
-- pentagon π(g,f,h,k) whiskered by l, and the five lateral faces Ŝ1 … Ŝ5 sit
-- over its five edges, from the vertical paths V1 … V5 (from each vertex of
-- the top pentagon, composed with l, down to g(f(h(kl)))).
--
--   Ŝ1  over α(gf,h,k)·l    the pentagon π(gf,h,k,l),
--                           whiskered by α(g,f,h(kl))
--   Ŝ2  over α(g,f,hk)·l    the naturality square of α(g,f,-)
--                           along α(h,k,l),
--                           then the pentagon π(g,f,hk,l)
--   Ŝ3  over α(g,f,h)·k·l   the naturality square of α(-,k,l)
--                           along α(g,f,h),
--                           then the pentagon π(g,f,h,kl)
--   Ŝ4  over α(g,fh,k)·l    the pentagon π(g,fh,k,l)
--   Ŝ5  over (g·α(f,h,k))·l the naturality square of α(g,-,l)
--                           along α(f,h,k),
--                           then the pentagon π(f,h,k,l), whiskered by g
--
-- K₅ says that the two ways round agree:
--
--   paste Ŝ1 Ŝ2 ∙ (π(g,f,h,k)·l)  ≡  paste Ŝ3 (paste Ŝ4 Ŝ5).
--
-- The square algebra (conjSq, whSq₂, natPaste, apSq) is generic.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.MacLaneK5 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (Assoc)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste)

------------------------------------------------------------------------
-- Square algebra.  A square is  Va ∙ B ≡ ap F' A ∙ Vb  (as in
--                               Level3.Multiplihedron).

module _ {X : Set} {Y : Set} (F' : X → Y) where

  -- Rewriting the two vertical sides.
  conjSq : {xa xb : X} {ya yb : Y} {Va Va' : F' xa ≡ ya} {Vb Vb' : F' xb ≡ yb}
           {A : xa ≡ xb} {B : ya ≡ yb}
         → Va ≡ Va' → Vb ≡ Vb' → Va ∙ B ≡ ap F' A ∙ Vb → Va' ∙ B ≡ ap F' A ∙ Vb'
  conjSq {A = A} {B} ca cb S = ap (λ V → V ∙ B) (sym ca) ∙ S ∙ ap (λ V → ap F' A ∙ V) cb

  -- Whiskering the two vertical sides (composites of two paths) by a path
  -- out of the bottom corner, below a trivial bottom edge; by induction on
  -- the whiskering path.
  whSq₂ : {xa xb : X} {y₀ y₀' y y' : Y} {p : F' xa ≡ y₀} {q : y₀ ≡ y} {p' : F' xb ≡ y₀'} {q' : y₀' ≡ y}
          {A : xa ≡ xb} (w : y ≡ y')
        → (p ∙ q) ∙ refl ≡ ap F' A ∙ (p' ∙ q') → (p ∙ (q ∙ w)) ∙ refl ≡ ap F' A ∙ (p' ∙ (q' ∙ w))
  whSq₂ {p = p} {q} {p'} {q'} {A} refl S =
    conjSq {A = A} {B = refl} (sym (ap (λ V → p ∙ V) (∙-unitʳ q))) (sym (ap (λ V → p' ∙ V) (∙-unitʳ q'))) S

-- A naturality square pasted on top of a square: for N : Fe ∘ mk ~ G,
-- a square over A for G gives a square over A for Fe ∘ mk.
module _ {X Z Y : Set} (Fe : Z → Y) (mk : X → Z) (G : X → Y) (N : (u : X) → Fe (mk u) ≡ G u) where

  natPaste : {u u' : X} {y : Y} {Va : G u ≡ y} {Vb : G u' ≡ y} (A : u ≡ u')
           → Va ∙ refl ≡ ap G A ∙ Vb → (N u ∙ Va) ∙ refl ≡ ap Fe (ap mk A) ∙ (N u' ∙ Vb)
  natPaste {u} {Va = Va} refl S = ∙-unitʳ (N u ∙ Va) ∙ ap (λ V → N u ∙ V) (sym (∙-unitʳ Va) ∙ S)

-- The image of a square under a function.
module _ {X W Y : Set} (F' : X → W) (g : W → Y) where

  apSq : {x x' : X} {w : W} {Va : F' x ≡ w} {Vb : F' x' ≡ w} (A : x ≡ x')
       → Va ∙ refl ≡ ap F' A ∙ Vb → ap g Va ∙ refl ≡ ap (λ u → g (F' u)) A ∙ ap g Vb
  apSq {Va = Va} refl S = ∙-unitʳ (ap g Va) ∙ ap (ap g) (sym (∙-unitʳ Va) ∙ S)

------------------------------------------------------------------------
-- K₅.

module _ {H : Graph} (m : Comp H) (α : Assoc m) (π : Pent m α) where

  -- The pentagon as a square over its first edge.
  psq : (a b d x z : Ob) (g : H b d) (f : H a b) (h : H x a) (k : H z x)
      → (α x a d (m a b d g f) h z k ∙ α a b d g f z (m z x a h k)) ∙ refl
      ≡ ap (λ u → m z x d u k) (α a b d g f x h)
        ∙ (α x b d g (m x a b f h) z k ∙ ap (m z b d g) (α x a b f h z k))
  psq a b d x z g f h k =
    ∙-unitʳ (α x a d (m a b d g f) h z k ∙ α a b d g f z (m z x a h k)) ∙ π a b d x g f h z k

  module K5Args (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
                (y : Ob) (l : H y z) where

    gf  = m a b d g f
    fh  = m x a b f h
    hk  = m z x a h k
    kl  = m y z x k l
    U   = m x a d gf h
    U'  = m x b d g fh
    hkl = m y x a h kl

    -- Composing with l.
    Fe : H z d → H y d
    Fe w = m y z d w l

    -- The edges of the top pentagon π(g,f,h,k).
    A1 = α x a d gf h z k
    A2 = α a b d g f z hk
    A3 = α a b d g f x h
    A4 = α x b d g fh z k
    A5 = α x a b f h z k

    -- The vertical paths, from the vertices of the top pentagon (composed
    -- with l) to g(f(h(kl))).
    V1 = α z x d U k y l ∙ (α x a d gf h y kl ∙ α a b d g f y hkl)
    V2 = α z a d gf hk y l ∙ (ap (m y a d gf) (α z x a h k y l) ∙ α a b d g f y hkl)
    V3 = α z b d g (m z a b f hk) y l ∙ ap (m y b d g) (α z a b f hk y l ∙ ap (m y a b f) (α z x a h k y l))
    V4 = α z x d U' k y l ∙ (α x b d g fh y kl ∙ ap (m y b d g) (α x a b f h y kl))
    V5 = α z b d g (m z x b fh k) y l ∙ ap (m y b d g) (α z x b fh k y l ∙ α x a b f h y kl)

    -- The lateral faces.
    Ŝ1 : V1 ∙ refl ≡ ap Fe A1 ∙ V2
    Ŝ1 = whSq₂ Fe {p = α z x d U k y l} {q = α x a d gf h y kl}
               {p' = α z a d gf hk y l} {q' = ap (m y a d gf) (α z x a h k y l)} {A = A1}
               (α a b d g f y hkl) (psq x a d z y gf h k l)

    -- (the naturality square of α(g,f,-) along α(h,k,l), and the
    --  rearrangement of g·(α(f,hk,l) ∙ f·α(h,k,l)))
    nat2 : V2 ≡ α z a d gf hk y l
                ∙ (α a b d g f y (m y z a hk l) ∙ ap (λ v → m y b d g (m y a b f v)) (α z x a h k y l))
    nat2 = ap (λ V → α z a d gf hk y l ∙ V)
              (sym (nat-htpy (α a b d g f y) (α z x a h k y l)))

    rear3 : α z b d g (m z a b f hk) y l
            ∙ (ap (m y b d g) (α z a b f hk y l) ∙ ap (λ v → m y b d g (m y a b f v)) (α z x a h k y l))
          ≡ V3
    rear3 = ap (λ V → α z b d g (m z a b f hk) y l ∙ V)
               ( ap (λ V → ap (m y b d g) (α z a b f hk y l) ∙ V)
                    (ap-∘ (m y a b f) (m y b d g) (α z x a h k y l))
               ∙ sym (ap-∙ (m y b d g) (α z a b f hk y l) (ap (m y a b f) (α z x a h k y l))))

    Ŝ2 : V2 ∙ refl ≡ ap Fe A2 ∙ V3
    Ŝ2 = conjSq Fe {A = A2} {B = refl} (sym nat2) rear3
                (whSq₂ Fe {p = α z a d gf hk y l} {q = α a b d g f y (m y z a hk l)}
                       {p' = α z b d g (m z a b f hk) y l} {q' = ap (m y b d g) (α z a b f hk y l)} {A = A2}
                       (ap (λ v → m y b d g (m y a b f v)) (α z x a h k y l)) (psq a b d z y g f hk l))

    Ŝ3 : V1 ∙ refl ≡ ap Fe (ap (λ u → m z x d u k) A3) ∙ V4
    Ŝ3 = natPaste Fe (λ u → m z x d u k) (λ u → m y x d u kl) (λ u → α z x d u k y l) A3
                  (psq a b d x y g f h kl)

    rear5 : α z b d g (m z x b fh k) y l
            ∙ (ap (m y b d g) (α z x b fh k y l) ∙ ap (m y b d g) (α x a b f h y kl))
          ≡ V5
    rear5 = ap (λ V → α z b d g (m z x b fh k) y l ∙ V)
               (sym (ap-∙ (m y b d g) (α z x b fh k y l) (α x a b f h y kl)))

    Ŝ4 : V4 ∙ refl ≡ ap Fe A4 ∙ V5
    Ŝ4 = conjSq Fe {A = A4} {B = refl} refl rear5
                (whSq₂ Fe {p = α z x d U' k y l} {q = α x b d g fh y kl}
                       {p' = α z b d g (m z x b fh k) y l} {q' = ap (m y b d g) (α z x b fh k y l)} {A = A4}
                       (ap (m y b d g) (α x a b f h y kl)) (psq x b d z y g fh k l))

    Ŝ5 : V5 ∙ refl ≡ ap Fe (ap (m z b d g) A5) ∙ V3
    Ŝ5 = natPaste Fe (m z b d g) (λ u → m y b d g (m y z b u l)) (λ u → α z b d g u y l) A5
                  (apSq (λ u → m y z b u l) (m y b d g) A5 (psq x a b z y f h k l))

    -- The two ways round.
    K5L : V1 ∙ refl ≡ ap Fe (ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)) ∙ V3
    K5L = paste Fe {Φa = V1} {Φb = V2} {Φc = V3} {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} Ŝ1 Ŝ2
        ∙ ap (λ P → ap Fe P ∙ V3) (π a b d x g f h z k)

    K5R : V1 ∙ refl ≡ ap Fe (ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)) ∙ V3
    K5R = paste Fe {Φa = V1} {Φb = V4} {Φc = V3}
                {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
                Ŝ3
                (paste Fe {Φa = V4} {Φb = V5} {Φc = V3}
                       {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} Ŝ4 Ŝ5)

  -- The associahedron K₅, filled.
  K5 : Set
  K5 = (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) (y : Ob) (l : H y z)
     → let open K5Args a b d x g f h z k y l in K5L ≡ K5R
