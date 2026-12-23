{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Every facet of the associahedron K_{n+1} arises exactly once, either as
-- the new top face or from a facet of K_n.
--
-- This is the combinatorial half of the facet correspondence in the paper,
-- for every number of letters.  The other half, that the Cayley translation
-- produces the facets in this way, is checked at K₆ in Cells.FacetsK6.
--
-- A facet of Stasheff's K_n, on the letters x₁ ⋯ x_n, is a block of
-- consecutive letters of length between 2 and n − 1.  We write it as a
-- triple (a, s, b): a letters before the block, s + 2 in it, b after
-- (so the block length s + 2 is at least 2 by construction), with
-- a + b ≥ 1 (Ok) and a + (s + 2) + b = n (EqN, by computation).  The
-- facet is K_r × K_{s+2}, r = a + b + 1: the cell c_{s+2} on the block
-- plugged into argument a + 1 of c_r (the term m_r ∘_{a+1} m_{s+2} of
-- the A∞ relation).
--
-- The Cayley cell K_{n+1} is the translation of K_n, so its boundary is a
-- new top face together with the translations of the facets of K_n.  Lemma F
-- says what the translation of one facet F = (a, s, b) of K_n contributes,
-- up to degenerate cells:
--
--   (1) (a, s, b + 1)        always: w appended to the outer cell;
--   (2) (a, s + 1, 0)        if b = 0: w appended to the inner cell;
--   (3) (s + 2, 0, 0)        if F is the top face (0, s, 1): the world
--                            shift, the block x_n w.
--
-- Lemma F is about the clauses of the Cayley translation (Cells.FacetsK6
-- checks it at K₆).  Its combinatorial half, for every n ≥ 3, is
--
--   facetRec : Facet (n + 1) ≃ ⊤ ⊎ Σ (F : Facet n) (⊤ ⊎ Ext F)
--
-- where ⊤ is the new top (0, n − 2, 1), and the summand over F is Lemma F's
-- list for F: the first element (1), and a second one, (2) or (3), exactly
-- when Ext F (b = 0, or F is the top face).  The backward map is Lemma F
-- (back, and back-tri for the triples); the forward map is fwd.  So every
-- facet of K_{n+1} is produced exactly once.  Counting: the facets of K_n
-- with Ext are the n − 2 with b = 0 and the top, so |Facet (n+1)| = |Facet
-- n| + n, and |Facet n| = n(n−1)/2 − 1.
--
-- The last part checks the triples by computation: the lists of facets at n
-- = 4, 5, 6 (sizes 5, 9, 14), the recursion as lists, and, block by block,
-- the tables in the headers of Level3.MacLaneK5 (K₅, the faces Ŝ1 … Ŝ5) and
-- of Cells.K4K5K6 (K₆, the faces CŜ1 … CŜ5, CapR₂π, the top).
------------------------------------------------------------------------

module Cayley.LowLevels.Cells.Facets where

open import Cayley.Foundations.Prelude
open import Agda.Builtin.List
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat using (_==_ ; _-_)

infixr 1 _⊎_

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

------------------------------------------------------------------------
-- Arithmetic by computation.

-- Addition by recursion on the right argument, so that the sizes below
-- compute when a block grows at its right end.
_⊕_ : ℕ → ℕ → ℕ
m ⊕ zero  = m
m ⊕ suc n = suc (m ⊕ n)

-- Equality of numbers as a computed type (⊤ or ⊥), so that its proofs
-- are unique by η.
EqN : ℕ → ℕ → Set
EqN zero    zero    = ⊤
EqN zero    (suc n) = ⊥
EqN (suc m) zero    = ⊥
EqN (suc m) (suc n) = EqN m n

EqN-prop : (m n : ℕ) (x y : EqN m n) → x ≡ y
EqN-prop zero    zero    x y = refl
EqN-prop zero    (suc n) () y
EqN-prop (suc m) zero    () y
EqN-prop (suc m) (suc n) x y = EqN-prop m n x y

EqN-refl : (n : ℕ) → EqN n n
EqN-refl zero    = tt
EqN-refl (suc n) = EqN-refl n

-- 0 ⊕ a is a, as far as EqN can tell.
L0 : (a m : ℕ) → EqN a m → EqN (zero ⊕ a) m
L0 zero    zero    e = e
L0 zero    (suc m) ()
L0 (suc a) zero    ()
L0 (suc a) (suc m) e = L0 a m e

L0' : (a m : ℕ) → EqN (zero ⊕ a) m → EqN a m
L0' zero    zero    e = e
L0' zero    (suc m) ()
L0' (suc a) zero    ()
L0' (suc a) (suc m) e = L0' a m e

------------------------------------------------------------------------
-- Facets.

-- a + b ≥ 1: the block is a proper part of the word.
Ok : ℕ → ℕ → Set
Ok zero    zero    = ⊥
Ok zero    (suc b) = ⊤
Ok (suc a) b       = ⊤

Ok-prop : (a b : ℕ) (x y : Ok a b) → x ≡ y
Ok-prop zero    zero    () y
Ok-prop zero    (suc b) x  y = refl
Ok-prop (suc a) b       x  y = refl

-- The number of letters of the facet (a, s, b): a + (s + 2) + b.
size : ℕ → ℕ → ℕ → ℕ
size a s b = suc (suc (a ⊕ (s ⊕ b)))

record Facet (n : ℕ) : Set where
  constructor fac
  field
    a s b : ℕ
    ok    : Ok a b
    eq    : EqN (size a s b) n
open Facet

fac-cong : {n a s b : ℕ} {o o' : Ok a b} {e e' : EqN (size a s b) n}
         → o ≡ o' → e ≡ e' → fac {n} a s b o e ≡ fac {n} a s b o' e'
fac-cong refl refl = refl

fac≡ : {n : ℕ} (a s b : ℕ) {o o' : Ok a b} {e e' : EqN (size a s b) n}
     → fac {n} a s b o e ≡ fac {n} a s b o' e'
fac≡ {n} a s b {o} {o'} {e} {e'} = fac-cong (Ok-prop a b o o') (EqN-prop (size a s b) n e e')

okS : (a b : ℕ) → Ok a (suc b)
okS zero    b = tt
okS (suc a) b = tt

sound : (m k : ℕ) → EqN m k → m ≡ k
sound zero    zero    e = refl
sound zero    (suc k) ()
sound (suc m) zero    ()
sound (suc m) (suc k) e = ap suc (sound m k e)

-- When Lemma F gives a second facet: the block ends the word (b = 0), or
-- the facet is the top face (a = 0, b = 1).
Ext : ℕ → ℕ → Set
Ext a       zero          = ⊤
Ext zero    (suc zero)    = ⊤
Ext zero    (suc (suc b)) = ⊥
Ext (suc a) (suc b)       = ⊥

Fib : {n : ℕ} → Facet n → Set
Fib F = ⊤ ⊎ Ext (a F) (b F)

------------------------------------------------------------------------
-- The recursion, for K_N with N = n + 3 ≥ 3.

module Rec (n : ℕ) where

  N : ℕ
  N = suc (suc (suc n))

  -- The top face of K_{N+1}: the block x₁ ⋯ x_N, then w.
  top : Facet (suc N)
  top = fac zero (suc n) (suc zero) tt (L0 n n (EqN-refl n))

  -- Lemma F: the facets of K_{N+1} that the translation of a facet of
  -- K_N contributes, (1) and then (2) or (3).
  back : ⊤ ⊎ Σ (Facet N) Fib → Facet (suc N)
  back (inl _)                                         = top
  back (inr (fac a s b o e , inl _))                   = fac a s (suc b) (okS a b) e
  back (inr (fac a s zero o e , inr _))                = fac a (suc s) zero o e
  back (inr (fac zero s (suc zero) o e , inr _))       = fac (suc (suc s)) zero zero tt (L0' s n e)
  back (inr (fac zero s (suc (suc b)) o e , inr ()))
  back (inr (fac (suc a) s (suc b) o e , inr ()))

  -- The facet map φ: which facet of K_N a facet of K_{N+1} comes from.
  fwd : Facet (suc N) → ⊤ ⊎ Σ (Facet N) Fib
  fwd (fac zero    s (suc zero)    o e)   = inl tt
  fwd (fac zero    s (suc (suc b)) o e)   = inr (fac zero s (suc b) tt e , inl tt)
  fwd (fac (suc a) s (suc b)       o e)   = inr (fac (suc a) s b tt e , inl tt)
  fwd (fac a       (suc s) zero    o e)   = inr (fac a s zero o e , inr tt)
  fwd (fac zero    zero zero       () e)
  fwd (fac (suc zero) zero zero    o ())
  fwd (fac (suc (suc a)) zero zero o e)   = inr (fac zero a (suc zero) tt (L0 a n e) , inr tt)

  fwd-back : (x : ⊤ ⊎ Σ (Facet N) Fib) → fwd (back x) ≡ x
  fwd-back (inl tt)                                          = refl
  fwd-back (inr (fac zero    s zero          () e , i))
  fwd-back (inr (fac zero    s (suc b)       o  e , inl tt)) = refl
  fwd-back (inr (fac (suc a) s b             o  e , inl tt)) = refl
  fwd-back (inr (fac (suc a) s zero          o  e , inr tt)) = refl
  fwd-back (inr (fac zero    s (suc zero)    o  e , inr tt)) =
    ap (λ e' → inr (fac zero s (suc zero) tt e' , inr tt))
       (EqN-prop (size zero s (suc zero)) N (L0 s n (L0' s n e)) e)
  fwd-back (inr (fac zero    s (suc (suc b)) o  e , inr ()))
  fwd-back (inr (fac (suc a) s (suc b)       o  e , inr ()))

  -- The top face is determined by its number of letters.
  topU : {x y : ℕ} (p : y ≡ x) {e₀ : EqN (size zero x (suc zero)) (suc N)}
         {e : EqN (size zero y (suc zero)) (suc N)}
       → fac {suc N} zero x (suc zero) tt e₀ ≡ fac {suc N} zero y (suc zero) tt e
  topU {x} refl = fac≡ zero x (suc zero)

  back-fwd : (F : Facet (suc N)) → back (fwd F) ≡ F
  back-fwd (fac zero    s (suc zero)    o e) = topU (sound s (suc n) (L0' s (suc n) e))
  back-fwd (fac zero    s (suc (suc b)) o e) = refl
  back-fwd (fac (suc a) s (suc b)       o e) = refl
  back-fwd (fac zero    s zero          () e)
  back-fwd (fac (suc a) (suc s) zero    o e) = refl
  back-fwd (fac (suc zero) zero zero    o ())
  back-fwd (fac (suc (suc a)) zero zero o e) = fac≡ (suc (suc a)) zero zero

  facetRec : Facet (suc N) ≃ (⊤ ⊎ Σ (Facet N) Fib)
  facetRec = fwd , ((back , back-fwd) , (back , fwd-back))

------------------------------------------------------------------------
-- Triples, and Lemma F on them.

Tri : Set
Tri = ℕ × (ℕ × ℕ)

tri : {n : ℕ} → Facet n → Tri
tri F = a F , (s F , b F)

-- Lemma F on triples: (1), then (2) if b = 0, then (3) if the triple is
-- the top face.
lemF : Tri → List Tri
lemF (a , (s , zero))          = (a , (s , suc zero)) ∷ (a , (suc s , zero)) ∷ []
lemF (zero , (s , suc zero))   = (zero , (s , suc (suc zero))) ∷ (suc (suc s) , (zero , zero)) ∷ []
lemF (a , (s , suc b))         = (a , (s , suc (suc b))) ∷ []

-- back is lemF, element by element.
nth : {A : Set} → List A → ℕ → A → A
nth []       i       d = d
nth (x ∷ xs) zero    d = x
nth (x ∷ xs) (suc i) d = nth xs i d

idx : {A B : Set} → A ⊎ B → ℕ
idx (inl _) = zero
idx (inr _) = suc zero

module _ (n : ℕ) where
  open Rec n

  back-tri : (F : Facet N) (i : Fib F) → tri (back (inr (F , i))) ≡ nth (lemF (tri F)) (idx i) (tri F)
  back-tri (fac a       s zero          o e) (inl _) = refl
  back-tri (fac a       s zero          o e) (inr _) = refl
  back-tri (fac zero    s (suc zero)    o e) (inl _) = refl
  back-tri (fac zero    s (suc zero)    o e) (inr _) = refl
  back-tri (fac zero    s (suc (suc b)) o e) (inl _) = refl
  back-tri (fac zero    s (suc (suc b)) o e) (inr ())
  back-tri (fac (suc a) s (suc b)       o e) (inl _) = refl
  back-tri (fac (suc a) s (suc b)       o e) (inr ())

------------------------------------------------------------------------
-- Checks by computation, at n = 4, 5, 6.

_++_ : {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

concatMap : {A B : Set} → (A → List B) → List A → List B
concatMap f []       = []
concatMap f (x ∷ xs) = f x ++ concatMap f xs

map : {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : {A : Set} → List A → ℕ
length []       = zero
length (x ∷ xs) = suc (length xs)

_&&_ : Bool → Bool → Bool
true  && y = y
false && y = false

ok? : ℕ → ℕ → Bool
ok? zero zero = false
ok? _    _    = true

if_then_else_ : {A : Set} → Bool → A → A → A
if true  then x else y = x
if false then x else y = y

-- All facets of K_n, by b, then a.
byA : ℕ → ℕ → ℕ → List Tri      -- b fixed; a from i up, s from r down
byA b i zero    = if ok? i b then (i , (zero , b)) ∷ [] else []
byA b i (suc r) = (if ok? i b then (i , (suc r , b)) ∷ [] else []) ++ byA b (suc i) r

byB : ℕ → ℕ → List Tri          -- b from j up, a + s + b fixed
byB j zero    = byA j zero zero
byB j (suc r) = byA j zero (suc r) ++ byB (suc j) r

facetsT : ℕ → List Tri
facetsT n = byB zero (n - 2)

eqT : Tri → Tri → Bool
eqT (a , (s , b)) (a' , (s' , b')) = (a == a') && ((s == s') && (b == b'))

count : Tri → List Tri → ℕ
count t []       = zero
count t (x ∷ xs) with eqT t x
... | true  = suc (count t xs)
... | false = count t xs

-- Two lists have the same elements with the same multiplicities.
same : List Tri → List Tri → Bool
same xs ys = go (xs ++ ys)
  where
    go : List Tri → Bool
    go []       = true
    go (t ∷ ts) = (count t xs == count t ys) && go ts

size4 : length (facetsT 4) ≡ 5
size4 = refl

size5 : length (facetsT 5) ≡ 9
size5 = refl

size6 : length (facetsT 6) ≡ 14
size6 = refl

-- The recursion, as lists: the new top and Lemma F's lists are the
-- facets of the next associahedron, each once.
rec4 : same ((zero , (suc (suc zero) , suc zero)) ∷ concatMap lemF (facetsT 4)) (facetsT 5) ≡ true
rec4 = refl

rec5 : same ((zero , (suc (suc (suc zero)) , suc zero)) ∷ concatMap lemF (facetsT 5)) (facetsT 6) ≡ true
rec5 = refl

------------------------------------------------------------------------
-- The tables, block by block.

data Letter : Set where
  g f h k l w : Letter

word : List Letter
word = g ∷ f ∷ h ∷ k ∷ l ∷ w ∷ []

drop : {A : Set} → ℕ → List A → List A
drop zero    xs       = xs
drop (suc i) []       = []
drop (suc i) (x ∷ xs) = drop i xs

take : {A : Set} → ℕ → List A → List A
take zero    xs       = []
take (suc i) []       = []
take (suc i) (x ∷ xs) = x ∷ take i xs

-- The block of a triple, in the word g f h k l w.
blk : Tri → List Letter
blk (a , (s , b)) = take (suc (suc s)) (drop a word)

-- The faces of K₅ by the edge of the pentagon they lie over (Level3.MacLaneK5's
-- header), from the edges of K₄ on g f h k, at the world l.  The edges:
-- α(gf,h,k), α(g,f,hk), α(g,f,h)·k (top), α(g,fh,k), g·α(f,h,k).
private
  t : ℕ → ℕ → ℕ → Tri
  t a s b = a , (s , b)

Ŝ1 Ŝ2 Ŝ3 Ŝ4 Ŝ5 : List (List Letter)
Ŝ1 = map blk (lemF (t 0 0 2))      -- α(gf,h,k)
Ŝ2 = map blk (lemF (t 2 0 0))      -- α(g,f,hk)
Ŝ3 = map blk (lemF (t 0 1 1))      -- α(g,f,h)·k, the top face of K₄
Ŝ4 = map blk (lemF (t 1 0 1))      -- α(g,fh,k)
Ŝ5 = map blk (lemF (t 1 1 0))      -- g·α(f,h,k)

-- π(gf,h,k,l), whiskered.
Ŝ1-tbl : Ŝ1 ≡ (g ∷ f ∷ []) ∷ []
Ŝ1-tbl = refl

-- α(g,f,−) along α(h,k,l), and π(g,f,hk,l).
Ŝ2-tbl : Ŝ2 ≡ (h ∷ k ∷ []) ∷ (h ∷ k ∷ l ∷ []) ∷ []
Ŝ2-tbl = refl

-- α(−,k,l) along α(g,f,h), and π(g,f,h,kl).
Ŝ3-tbl : Ŝ3 ≡ (g ∷ f ∷ h ∷ []) ∷ (k ∷ l ∷ []) ∷ []
Ŝ3-tbl = refl

-- π(g,fh,k,l).
Ŝ4-tbl : Ŝ4 ≡ (f ∷ h ∷ []) ∷ []
Ŝ4-tbl = refl

-- α(g,−,l) along α(f,h,k), and g·π(f,h,k,l).
Ŝ5-tbl : Ŝ5 ≡ (f ∷ h ∷ k ∷ []) ∷ (f ∷ h ∷ k ∷ l ∷ []) ∷ []
Ŝ5-tbl = refl

-- The faces of K₆ (Cells.K4K5K6's header), from the nine facets of K₅ on
-- g f h k l, at the world w, grouped by the face of K₅ they lie in.
CŜ1 CŜ2 CŜ3 CŜ4 CŜ5 CapR₂π : List (List Letter)
CŜ1    = map blk (lemF (t 0 0 3))                                -- π(gf,h,k,l)
CŜ2    = map blk (lemF (t 2 0 1) ++ lemF (t 2 1 0))              -- π(g,f,hk,l); α(g,f,−) along α(h,k,l)
CŜ3    = map blk (lemF (t 3 0 0) ++ lemF (t 0 1 2))              -- π(g,f,h,kl); α(−,k,l) along α(g,f,h)
CŜ4    = map blk (lemF (t 1 0 2))                                -- π(g,fh,k,l)
CŜ5    = map blk (lemF (t 1 2 0) ++ lemF (t 1 1 1))              -- g·π(f,h,k,l); α(g,−,l) along α(f,h,k)
CapR₂π = map blk (lemF (t 0 2 1))                                -- π(g,f,h,k)·l, the top face of K₅

CŜ1-tbl : CŜ1 ≡ (g ∷ f ∷ []) ∷ []
CŜ1-tbl = refl

-- c₅(g,f,hk,l,w); π(g,f,−,w) along α(h,k,l); α(g,f,−) along π(h,k,l,w).
CŜ2-tbl : CŜ2 ≡ (h ∷ k ∷ []) ∷ (h ∷ k ∷ l ∷ []) ∷ (h ∷ k ∷ l ∷ w ∷ []) ∷ []
CŜ2-tbl = refl

-- c₅(g,f,h,kl,w); π(g,f,h,−) along α(k,l,w); π(−,k,l,w) along α(g,f,h).
CŜ3-tbl : CŜ3 ≡ (k ∷ l ∷ []) ∷ (k ∷ l ∷ w ∷ []) ∷ (g ∷ f ∷ h ∷ []) ∷ []
CŜ3-tbl = refl

CŜ4-tbl : CŜ4 ≡ (f ∷ h ∷ []) ∷ []
CŜ4-tbl = refl

-- α(g,−,w) along π(f,h,k,l); g·c₅(f,h,k,l,w); π(g,−,l,w) along α(f,h,k).
CŜ5-tbl : CŜ5 ≡ (f ∷ h ∷ k ∷ l ∷ []) ∷ (f ∷ h ∷ k ∷ l ∷ w ∷ []) ∷ (f ∷ h ∷ k ∷ []) ∷ []
CŜ5-tbl = refl

-- α(−,l,w) along π(g,f,h,k); c₅(g,f,h,k,lw).
CapR₂π-tbl : CapR₂π ≡ (g ∷ f ∷ h ∷ k ∷ []) ∷ (l ∷ w ∷ []) ∷ []
CapR₂π-tbl = refl

-- With the new top c₅(g,f,h,k,l)·w (the block g f h k l), these are the
-- fourteen facets of K₆, each once.
K₆-tbl : same (t 0 3 1 ∷ (lemF (t 0 0 3) ++ (lemF (t 2 0 1) ++ (lemF (t 2 1 0) ++ (lemF (t 3 0 0)
               ++ (lemF (t 0 1 2) ++ (lemF (t 1 0 2) ++ (lemF (t 1 2 0) ++ (lemF (t 1 1 1)
               ++ lemF (t 0 2 1)))))))))) (facetsT 6) ≡ true
K₆-tbl = refl
