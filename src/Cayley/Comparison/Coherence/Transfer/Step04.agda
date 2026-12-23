{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- From (C) at one level, the tools to prove it at the next: the
-- compatibility with pairs of faces (by parametricity), and the split
-- relation of the next level.
--
-- Everything takes place on the table cones, where restriction is strictly
-- functorial.
--
-- Relations.Level.Lev (and Loops.Step02.AtLev) need an outer functoriality
-- Rᶠ, and the restriction of the tower's own cones, restrA = inv
-- toA ∘ restrT ∘ toA, has only an inner one.  So we work at the tables of a
-- State, where restrT has the outer RTᶠ and compatTᶠ.  The triviality of
-- polymorphic loops (PL, Loops.Step04) is moved there: eT is an equivalence
-- (eTq: brA, toA and eSk), so Loops.Step05.PLTab⁺ applies at the tables with
-- compat := ≡ᶠ→≡ compatTᶠ, and Loops.Step02.AtLev.Tr.R2 gives the type of R2
-- in Relations.Level.Lev.
--
--   Inv, ic, Tri, fill
--                   the record of a relation of level k on the tables CS
--                   over the data Λ one level up: a relation Inv along faces
--                   with contractible total spaces ic, and at the label
--                   triangles (last vertex at a label face) a relation Tri
--                   with unique fillers (fill), as Relations.Level.Lev.Contr
--                   has it;
--   R1Ty            R(j, 1) at every face: the strict restriction satisfies
--                   Inv (R1 of Relations.Level.Lev, over Λ);
--   AtState.plT     PL at the tables, over StepP.C' P (PLTab⁺);
--   WithR.R2        R(j, 2) at the label triangles, from R1, fill and plT
--                   (Loops.Step02.AtLev.Tr.R2); Lev's d = 2 family is Tri
--                   there and ⊤ above (TriX), since Lev reads Tri and R2
--                   only at hl = ≤r;
--   WithR.N L'      Relations.Level.Lev.Next at L', with labels pX L' and
--                   cones toA ∘ pC L' (OStep's tables are then the next
--                   State's, Ph2.next, on the nose: CS', restr' and R'ᶠ do
--                   not see OStep's Q and Φ);
--   WithR.Up        one level up: the next State st', and its table cones
--                   CS₊ with their restriction restr₊.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepSᵀ ; Tower ; Cᵀ ; CSᵀ ; e< ; e<P ; eSk ; _≤ᵉ_ ; ≤r ; ≤s ; ≤p ; ≡ᶠ→≡ ; _,ᵉ_)
open import Cayley.Comparison.Coherence.Relations.Step06 using (State ; module Ph2)
open import Cayley.Comparison.Coherence.Relations.Level using (module Lev)
import Cayley.Comparison.Coherence.Loops.Step02 as PA0
open import Cayley.Comparison.Coherence.Loops.Step05 using (PLTab⁺)

------------------------------------------------------------------------
-- The simplicial model at a level, read at the tables CS over data Λ.

record Route1 (k : ℕᵉ) {Λ : Set₁} (CS : Λ → (n : ℕᵉ) → k ≤ᵉ n → Set) : SSet₁ where
  field
    Inv  : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm → Set
    ic   : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
         → isContr (Σ (CS L m hm) (Inv L θ hm hn c))
    -- the d = 2 cells whose last vertex is at a label face (the only
    -- ones Lev, Lev.Contr and Relations.Step04 read)
    Tri  : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
           {c : CS L n hn} {c' : CS L m hm} {c'' : CS L k ≤r}
         → Inv L θ hm hn c c' → Inv L σ ≤r hm c' c'' → Inv L (θ ⊙ᵉ σ) ≤r hn c c'' → Set
    -- UC there: given the first edge and the composite, the middle edge
    -- with its cell is unique (Relations.Level.Lev.Contr's fill)
    fill : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
           {c : CS L n hn} {c' : CS L m hm} {z : CS L k ≤r} (i : Inv L θ hm hn c c') (d : Inv L (θ ⊙ᵉ σ) ≤r hn c z)
         → isContr (Σ (Inv L σ ≤r hm c' z) (λ j → Tri L θ σ hm hn i j d))

-- R(j, 1) at every face.
R1Ty : (k : ℕᵉ) {Λ : Set₁} (CS : Λ → (n : ℕᵉ) → k ≤ᵉ n → Set)
       (restr : (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS L n hn → CS L m hm)
     → Route1 k CS → SSet₁
R1Ty k {Λ} CS restr RI =
  (L : Λ) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS L n hn)
  → Route1.Inv RI L θ hm hn c (restr L θ hm hn c)

------------------------------------------------------------------------
-- At a State, over the data P one level up.

module AtState (k : ℕᵉ) (T : Tower k) (st : State k T) (P : StepP k (Cᵀ k T) (CSᵀ k T)) where

  open State st
  open StepP P using (C' ; pL ; pX ; pC)

  CSΛ : C' → (n : ℕᵉ) → k ≤ᵉ n → Set
  CSΛ L' = CSt (pL L')

  restrΛ : (L' : C') {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CSΛ L' n hn → CSΛ L' m hm
  restrΛ L' = restrT (pL L')

  -- The tables' comparison is an equivalence (brA: eSk ~ eT ∘ toA).
  eTq : (L : Cᵀ k T) (n : ℕᵉ) (h : k ≤ᵉ n) → isEquiv (eT L n h)
  eTq L n h = qinv→isEquiv g η ε
    where
      g : Sk k (fst (e< k T) L) n → CSt L n h
      g s = fst (toA L n h) (inv (eSk k T L n h) s)

      p : (y : CSt L n h) → eT L n h y ≡ fst (eSk k T L n h) (inv (toA L n h) y)
      p y = ap (eT L n h) (sym (inv-ε (toA L n h) y)) ∙ sym (brA L n h (inv (toA L n h) y))

      η : (y : CSt L n h) → g (eT L n h y) ≡ y
      η y = ap (λ s → fst (toA L n h) (inv (eSk k T L n h) s)) (p y)
          ∙ ap (fst (toA L n h)) (inv-η (eSk k T L n h) (inv (toA L n h) y))
          ∙ inv-ε (toA L n h) y

      ε : (s : Sk k (fst (e< k T) L) n) → eT L n h (g s) ≡ s
      ε s = sym (brA L n h (inv (eSk k T L n h) s)) ∙ inv-ε (eSk k T L n h) s

  eTE : (L' : C') (n : ℕᵉ) (h : k ≤ᵉ n) → CSΛ L' n h ≃ Sk k (fst (fst (e<P k T P) L')) n
  eTE L' n h = eT (pL L') n h , eTq (pL L') n h

  -- PL at the tables, over the data one level up (R1T's quantifier).
  plT : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (t : (x : Σ C' (λ L' → CSΛ L' n hn))
           → restrΛ (fst x) υ hl hm (restrΛ (fst x) θ hm hn (snd x)) ≡ restrΛ (fst x) υ hl hm (restrΛ (fst x) θ hm hn (snd x)))
        (x : Σ C' (λ L' → CSΛ L' n hn)) → t x ≡ refl
  plT = PLTab⁺ k (e<P k T P) CSΛ eTE restrΛ (λ L' θ hm hn c → ≡ᶠ→≡ (compatTᶠ (pL L') θ hm hn c))

  ----------------------------------------------------------------------
  -- The label faces' reading, and R1T's form from R(j, 1).

  -- (C)'s family on the tower's cones (Relations.Hypotheses.DGat's type).
  DGTy : SSet₁
  DGTy = (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) → CSᵀ k T (pL L') n (≤p h) → CSᵀ k T (pL L') k ≤r → Set

  ----------------------------------------------------------------------
  -- Over the simplicial model at this level and R(j, 1).

  module WithR (RI : Route1 k CSΛ) (R1 : R1Ty k CSΛ restrΛ RI) where

    open Route1 RI

    -- Lev's d = 2 family: Tri at the label triangles, ⊤ above them (Lev
    -- reads Tri and R2 only at hl = ≤r).
    TriX : (L : C') {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
           {c : CSΛ L n hn} {c' : CSΛ L m hm} {c'' : CSΛ L l hl}
         → Inv L θ hm hn c c' → Inv L υ hl hm c' c'' → Inv L (θ ⊙ᵉ υ) hl hn c c'' → Set
    TriX L θ υ ≤r     hm hn i j d = Tri L θ υ hm hn i j d
    TriX L θ υ (≤s _) hm hn i j d = ⊤

    module AL = PA0.AtLev k {C'} CSΛ restrΛ (λ L' → RTᶠ (pL L')) Inv ic TriX R1

    -- R(j, 2) (Lev's R2 type, at L'): by PA at the label triangles.
    R2 : (L' : C') {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         (c : CSΛ L' n hn)
       → TriX L' θ υ hl hm hn (R1 L' θ hm hn c) (R1 L' υ hl hm (restrΛ L' θ hm hn c))
              (coeᶠ (apᶠ (Inv L' (θ ⊙ᵉ υ) hl hn c) (RTᶠ (pL L') θ υ hl hm hn c)) (R1 L' (θ ⊙ᵉ υ) hl hn c))
    R2 L' θ υ ≤r     hm hn c = AL.Tr.R2 θ υ ≤r hm hn (λ L → fill L θ υ hm hn) (plT θ υ ≤r hm hn) L' c
    R2 L' θ υ (≤s _) hm hn c = tt

    cone : (L' : C') → pX L' → CSΛ L' k ≤r
    cone L' t = fst (toA (pL L') k ≤r) (pC L' t)

    module LevAt (L' : C') =
      Lev k (fst (e< k T) (pL L')) (CSΛ L') (eT (pL L')) (eTq (pL L')) (restrΛ L') (compatTᶠ (pL L')) (RTᶠ (pL L'))
          (Inv L') (ic L') (TriX L') (R1 L') (R2 L')

    module N (L' : C') = LevAt.Next L' (pX L') (cone L')

    --------------------------------------------------------------------
    -- One level up: the next State, its data P', RS(j, 1), the step.

    module Up (S : StepSᵀ k (T ,ᵉ P)) (P' : StepP (suc k) (Cᵀ (suc k) ((T ,ᵉ P) ,ᵉ S)) (CSᵀ (suc k) ((T ,ᵉ P) ,ᵉ S))) where

      st' : State (suc k) ((T ,ᵉ P) ,ᵉ S)
      st' = Ph2.next k T P S st

      CS₊ : StepP.C' P' → (n : ℕᵉ) → suc k ≤ᵉ n → Set
      CS₊ L'' = State.CSt st' (StepP.pL P' L'')

      restr₊ : (L'' : StepP.C' P') {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
             → CS₊ L'' n hn → CS₊ L'' m hm
      restr₊ L'' = State.restrT st' (StepP.pL P' L'')
