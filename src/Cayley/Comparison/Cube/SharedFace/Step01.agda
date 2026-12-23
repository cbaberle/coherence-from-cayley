{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Two transfers into a shared triangle agree at the relation that the
-- agreement builds, whatever the transfers are; in abstract form.
--
-- The agreement constructs a relation n_θ together with triangles T_c(n_θ)
-- and T_U(n_θ).  Each transfer turns one of them into a triangle T_L(n_θ).
-- Here is why the two are equal.  The triangle T_U(n_θ) was itself obtained
-- from one at a relation n* by moving it along a path, and that path was
-- built from the equality of the two transfers' results over n_θ and n*.
--
-- One cell type ΠW j B is abstracted as follows:
--
--   W, N, CR       the words of the edge (T, T′) and the values there; the
--                  relations, read by ev and built by lam (WordsN's evN and
--                  lamN), with ε (LamN.evN-lamN);
--   isU, isL       the words rooted in U's and in L's image, L's inside
--                  U's, U's decidable;
--   QU, QL         the leaves of T_U and T_L at a word, over all its
--                  completions (Leg.QG under Π), quotients at the rooted
--                  words (ptU, ptL: Leg.ptG);
--   TU, TL, evU,   the triangle labels, read at words (Leg.atCpl),
--   evL, extU,     and determined by their readings at the rooted
--   extL           words (every completion has a root);
--   P1, P2         the face transfers into (L, T, T′): ANY maps;
--   Fθ, F*, offU   the readings of nθ and n*, equal off U's image (Div's
--                  F₂₃ there is the given part, Fθ).
--
-- The result (Shared.coh) is
--
--   P2 nθ triUθ ≡ P1 nθ triCθ,   for any P1 and P2,
--
-- if at the words rooted in L triUθ's values are triU*'s, moved back along
-- the first component eqL of the agreement's whole path πL (hypL, which is
-- how Agree.AtCell.Cells.GU builds them).
--
-- In the proof, a path Π : nθ ≡ n* has as component at a word rooted in U
-- the first component of U's whole path πU (U's leaves are quotients); so
-- triUθ moves to triU* along Π.  At a word rooted in L that component is eqL
-- (hypL, and U's quotient again); so P1 nθ triCθ moves to P2 n* triU* along
-- Π by the second component of πL.  And P2 moves along Π by path induction.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.SharedFace.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no)

------------------------------------------------------------------------
-- Generic lemmas.

-- The second component of a path in a Σ-type, over its first.
snd-over : {A : Set} {B : A → Set} {u v : Σ A B} (π : u ≡ v) → tr B (ap fst π) (snd u) ≡ snd v
snd-over refl = refl

-- The first component of a Σ-path.
fst-Σ-path : {A : Set} {B : A → Set} {u v : Σ A B} (p : fst u ≡ fst v) (q : tr B p (snd u) ≡ snd v)
           → ap fst (Σ-path {u = u} {v = v} p q) ≡ p
fst-Σ-path {u = a , b} {v = .a , .b} refl refl = refl

tr-sym-r : {A : Set} (B : A → Set) {x y : A} (p : x ≡ y) (b : B y) → tr B p (tr B (sym p) b) ≡ b
tr-sym-r B refl b = refl

-- Transport along a path in the base commutes with a fibrewise map.
tr-map : {A : Set} (B C : A → Set) (f : (a : A) → B a → C a) {x y : A} (p : x ≡ y) (b : B x)
       → tr C p (f x b) ≡ f y (tr B p b)
tr-map B C f refl b = refl

-- A transported label, read at a word.
tr-read : {A W : Set} {N : W → Set} (ev : A → (w : W) → N w) (Q : (w : W) → N w → Set)
          (T : A → Set) (rd : (n : A) → T n → (w : W) → Q w (ev n w))
          {n n' : A} (p : n ≡ n') (t : T n) (w : W)
        → rd n' (tr T p t) w ≡ tr (Q w) (ap (λ m → ev m w) p) (rd n t w)
tr-read ev Q T rd refl t w = refl

tr-inj : {A : Set} (B : A → Set) {x y : A} (p : x ≡ y) {b b' : B x} → tr B p b ≡ tr B p b' → b ≡ b'
tr-inj B refl e = e

ap-ap : {A B C : Set} (f : A → B) (g : B → C) {x y : A} (p : x ≡ y) → ap g (ap f p) ≡ ap (λ a → g (f a)) p
ap-ap f g refl = refl

cancel3 : {A : Set} {a b x y : A} (e : a ≡ x) (h : a ≡ b) (e' : b ≡ y)
        → e ∙ (sym e ∙ h ∙ e') ∙ sym e' ≡ h
cancel3 refl h refl = ∙-unitʳ (h ∙ refl) ∙ ∙-unitʳ h

------------------------------------------------------------------------
-- Edges built from their readings: a path of readings gives a path of
-- edges, read back as the given one (ε + funext).

module LamExt {W : Set} {N : W → Set} {CR : Set} (ev : CR → (w : W) → N w) (lam : ((w : W) → N w) → CR)
              (ε : (F : (w : W) → N w) (w : W) → ev (lam F) w ≡ F w) where

  ε-nat : {F F' : (w : W) → N w} (φ : F ≡ F') (w : W)
        → ap (λ G → ev (lam G) w) φ ≡ ε F w ∙ happly φ w ∙ sym (ε F' w)
  ε-nat {F} refl w = sym (rinv (ε F w))
    where
      rinv : {x y : N w} (e : x ≡ y) → e ∙ sym e ≡ refl
      rinv refl = refl

  extλ : (F F' : (w : W) → N w) (h : (w : W) → ev (lam F) w ≡ ev (lam F') w)
       → Σ (lam F ≡ lam F') (λ p → (w : W) → ap (λ m → ev m w) p ≡ h w)
  extλ F F' h = ap lam (funext φ) , λ w →
      ap-ap lam (λ m → ev m w) (funext φ)
    ∙ ε-nat (funext φ) w
    ∙ ap (λ q → ε F w ∙ q ∙ sym (ε F' w)) (happly (happly-funext φ) w)
    ∙ cancel3 (ε F w) (h w) (ε F' w)
    where
      φ : (w : W) → F w ≡ F' w
      φ w = sym (ε F w) ∙ h w ∙ ε F' w

------------------------------------------------------------------------
-- The shared-face coherence.

module Shared
  (W : Set) (N : W → Set)
  (CR : Set) (ev : CR → (w : W) → N w) (lam : ((w : W) → N w) → CR)
  (ε : (F : (w : W) → N w) (w : W) → ev (lam F) w ≡ F w)
  -- the roots: L's image inside U's, U's decidable
  (isU isL : W → Set) (LU : (w : W) → isL w → isU w) (decU : (w : W) → Dec (isU w))
  -- the leaves of T_U and T_L at a word; quotients at the rooted words
  (QU QL : (w : W) → N w → Set)
  (ptU : (w : W) → isU w → isContr (Σ (N w) (QU w)))
  (ptL : (w : W) → isL w → isContr (Σ (N w) (QL w)))
  -- the labels, read at words, and determined by their rooted readings
  (TU TL : CR → Set)
  (evU : (n : CR) → TU n → (w : W) → QU w (ev n w))
  (evL : (n : CR) → TL n → (w : W) → QL w (ev n w))
  (extU : (n : CR) (t t' : TU n) → ((w : W) → isU w → evU n t w ≡ evU n t' w) → t ≡ t')
  (extL : (n : CR) (t t' : TL n) → ((w : W) → isL w → evL n t w ≡ evL n t' w) → t ≡ t')
  -- nθ's and n*'s readings, equal off U's image
  (Fθ F* : (w : W) → N w)
  (offU : (w : W) → (isU w → ⊥) → Fθ w ≡ F* w)
  -- the face transfers into (L, T, T′), and the agreement's triangles
  (Tc : CR → Set) (P1 : (n : CR) → Tc n → TL n) (P2 : (n : CR) → TU n → TL n)
  (triCθ : Tc (lam Fθ)) (triU* : TU (lam F*)) (triUθ : TU (lam Fθ)) where

  nθ n* : CR
  nθ = lam Fθ
  n* = lam F*

  -- The agreement's whole path at an L-rooted word (agreeL is its first
  -- component), and U's at a U-rooted word.
  πL : (w : W) → isL w
     → _≡_ {A = Σ (N w) (QL w)} (ev nθ w , evL nθ (P1 nθ triCθ) w) (ev n* w , evL n* (P2 n* triU*) w)
  πL w l = isContr→isProp (ptL w l) _ _

  eqL : (w : W) → isL w → ev nθ w ≡ ev n* w
  eqL w l = ap fst (πL w l)

  πU : (w : W) → isU w
     → _≡_ {A = Σ (N w) (QU w)} (ev nθ w , evU nθ triUθ w) (ev n* w , evU n* triU* w)
  πU w u = isContr→isProp (ptU w u) _ _

  -- The edge path, word by word: U's at the U-rooted words.
  hθ : (w : W) → Dec (isU w) → ev nθ w ≡ ev n* w
  hθ w (yes u) = ap fst (πU w u)
  hθ w (no nu) = ε Fθ w ∙ offU w nu ∙ sym (ε F* w)

  hθ-U : (w : W) (u : isU w) (d : Dec (isU w)) → hθ w d ≡ ap fst (πU w u)
  hθ-U w u (yes u') = ap (ap fst) (isProp→isSet (isContr→isProp (ptU w u)) (πU w u') (πU w u))
  hθ-U w u (no nu) = ⊥-elim (nu u)

  Πθ : Σ (nθ ≡ n*) (λ p → (w : W) → ap (λ m → ev m w) p ≡ hθ w (decU w))
  Πθ = LamExt.extλ ev lam ε Fθ F* (λ w → hθ w (decU w))

  -- triUθ moves to triU* along Πθ (for any triUθ).
  trU : tr TU (fst Πθ) triUθ ≡ triU*
  trU = extU n* _ _ λ w u →
      tr-read ev QU TU evU (fst Πθ) triUθ w
    ∙ ap (λ p → tr (QU w) p (evU nθ triUθ w)) (snd Πθ w ∙ hθ-U w u (decU w))
    ∙ snd-over (πU w u)

  -- The U-side's L-rooted part comes from the agreement's path.
  HypL : Set
  HypL = (w : W) (l : isL w) → evU nθ triUθ w ≡ tr (QU w) (sym (eqL w l)) (evU n* triU* w)

  module _ (hypL : HypL) where

    -- At an L-rooted word, U's path is the agreement's.
    U=L : (w : W) (l : isL w) → ap fst (πU w (LU w l)) ≡ eqL w l
    U=L w l = ap (ap fst) (isProp→isSet (isContr→isProp (ptU w (LU w l))) (πU w (LU w l)) σ)
            ∙ fst-Σ-path {B = QU w} {u = ev nθ w , evU nθ triUθ w} {v = ev n* w , evU n* triU* w} (eqL w l) q
      where
        q : tr (QU w) (eqL w l) (evU nθ triUθ w) ≡ evU n* triU* w
        q = ap (tr (QU w) (eqL w l)) (hypL w l) ∙ tr-sym-r (QU w) (eqL w l) (evU n* triU* w)

        σ : _≡_ {A = Σ (N w) (QU w)} (ev nθ w , evU nθ triUθ w) (ev n* w , evU n* triU* w)
        σ = Σ-path (eqL w l) q

    -- P1 nθ triCθ moves to P2 n* triU* along Πθ.
    trL : tr TL (fst Πθ) (P1 nθ triCθ) ≡ P2 n* triU*
    trL = extL n* _ _ λ w l →
        tr-read ev QL TL evL (fst Πθ) (P1 nθ triCθ) w
      ∙ ap (λ p → tr (QL w) p (evL nθ (P1 nθ triCθ) w)) (snd Πθ w ∙ hθ-U w (LU w l) (decU w) ∙ U=L w l)
      ∙ snd-over (πL w l)

    -- The shared-face coherence.
    coh : P2 nθ triUθ ≡ P1 nθ triCθ
    coh = tr-inj TL (fst Πθ) (tr-map TU TL P2 (fst Πθ) triUθ ∙ ap (P2 n*) trU ∙ sym trL)
