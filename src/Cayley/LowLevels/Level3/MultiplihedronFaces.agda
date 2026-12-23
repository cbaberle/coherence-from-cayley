{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- At the Cayley map, the multiplihedron J₄ evaluates to K₅: its five lateral
-- squares become the five lateral faces of K₅.
--
-- For each square, the vertical sides of the evaluated square are rewritten
-- to the paths V1 … V5 of K₅ (cv1 … cv5); the transported squares (J1, J2,
-- J4') evaluate to whiskerings, by induction on the transporting path
-- (E1gen, …), and the hexagons to pentagons (HEL).  The result is J₄≃K5.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.MultiplihedronFaces (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor)
open import Cayley.LowLevels.Level2.Explicit Ob using (refl-assoc)
open import Cayley.LowLevels.Level2.Base Ob using (ap₂ ; post∙)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (hA ; Pent ; HexPent ; H2 ; H2-∙ ; ap₂-fcL ; ap₂-fcR ; HP-ca ; HP-cb)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (module Args ; J₄ ; paste ; ∙-assoc ; whR ; ap₂-r ; ap₂-l)
open import Cayley.LowLevels.Level3.PointwisePaths Ob using (ev₂ ; Fe ; evSq ; ev-paste ; PathPath3E)
open import Cayley.LowLevels.Level3.MacLaneK5 Ob
open import Cayley.LowLevels.Level3.MultiplihedronValues Ob

------------------------------------------------------------------------
-- Evaluating ap₂ of the family composition with both arguments moving,
-- in either order.

module _ {H : Graph} where

  ap₂-fcA : {X Y W : Ob} {Φ₁ Φ₂ : Yon H Y W} {Ψ₁ Ψ₂ : Yon H X Y} (Q : Φ₁ ≡ Φ₂) (R : Ψ₁ ≡ Ψ₂) (z : Ob) (k : H z X)
          → H2 (ap₂ (famcomp (YonP H) X Y W) Q R) z k ≡ H2 Q z (Ψ₁ z k) ∙ ap (Φ₂ z) (H2 R z k)
  ap₂-fcA {Ψ₁ = Ψ₁} Q refl z k = ap₂-fcL {H = H} Q Ψ₁ z k ∙ sym (∙-unitʳ (H2 Q z (Ψ₁ z k)))

  ap₂-fcB : {X Y W : Ob} {Φ₁ Φ₂ : Yon H Y W} {Ψ₁ Ψ₂ : Yon H X Y} (Q : Φ₁ ≡ Φ₂) (R : Ψ₁ ≡ Ψ₂) (z : Ob) (k : H z X)
          → H2 (ap₂ (famcomp (YonP H) X Y W) Q R) z k ≡ ap (Φ₁ z) (H2 R z k) ∙ H2 Q z (Ψ₂ z k)
  ap₂-fcB {Φ₁ = Φ₁} refl R z k = ap₂-fcR {H = H} Φ₁ R z k ∙ sym (∙-unitʳ (ap (Φ₁ z) (H2 R z k)))

------------------------------------------------------------------------
-- Generic rearrangements of rewrites.

private
  CVA : {Z W' : Set} {o o' : Z} (g : o ≡ o' → W') {a₀ : W'} {c u' v : o ≡ o'}
        {X : a₀ ≡ g c} {L1 : c ≡ u'} {s : u' ≡ v ∙ refl} {t : u' ≡ v}
      → s ∙ ∙-unitʳ v ≡ t
      → (X ∙ ap g (L1 ∙ (s ∙ refl))) ∙ ap g (∙-unitʳ v) ≡ X ∙ ap g (L1 ∙ t)
  CVA g {X = refl} {L1 = refl} {s = refl} refl = refl

  CVB : {Z W' : Set} {o o' : Z} (g : o ≡ o' → W') {a₀ : W'} {w c c' : o ≡ o'}
        {X : a₀ ≡ g w} {R : w ≡ c} (e : c ≡ c')
      → (X ∙ ap g ((R ∙ sym (∙-unitʳ c)) ∙ ap (λ V → V ∙ refl) e)) ∙ ap g (∙-unitʳ c') ≡ X ∙ ap g (R ∙ e)
  CVB g {w = refl} {X = refl} {R = refl} refl = refl

  CVC : {Z Z' W' : Set} {o o' : Z} (G : Z → Z') (g : G o ≡ G o' → W') {a₀ : W'} {r₀ : G o ≡ G o'}
        {u' v : o ≡ o'} {X : a₀ ≡ g r₀} {R : r₀ ≡ ap G u'} {s : u' ≡ v ∙ refl} {t : u' ≡ v}
      → s ∙ ∙-unitʳ v ≡ t
      → (X ∙ ap g (R ∙ (ap (ap G) (s ∙ refl) ∙ (ap-∙ G v refl ∙ refl)))) ∙ ap g (∙-unitʳ (ap G v))
      ≡ X ∙ ap g (R ∙ ap (ap G) t)
  CVC G g {v = refl} {X = refl} {R = refl} {s = refl} refl = refl

  -- Rewrites that differ only in where a final rewrite is applied.
  GCV1 : {Z : Set} {i j k' n : Z} (p₁ : i ≡ j) (p₂ : j ≡ k') {a₀ : i ≡ n} {e₀ e₁ : j ≡ n} {c₀ c₁ c₂ : k' ≡ n}
         {X : a₀ ≡ p₁ ∙ e₀} {Lk : e₀ ≡ e₁} {Hh : e₁ ≡ p₂ ∙ c₀} {Lh : c₀ ≡ c₁} (u : c₁ ≡ c₂)
       → (X ∙ ap (λ V → p₁ ∙ V) (Lk ∙ (Hh ∙ ap (λ V → p₂ ∙ V) Lh))) ∙ ap (λ V → p₁ ∙ (p₂ ∙ V)) u
       ≡ X ∙ ap (λ V → p₁ ∙ V) (Lk ∙ (Hh ∙ ap (λ V → p₂ ∙ V) (Lh ∙ u)))
  GCV1 p₁ p₂ {X = refl} {Lk = refl} {Hh = refl} {Lh = refl} refl = refl

  CVC' : {Z Z' W' : Set} {o o' : Z} (G : Z → Z') (g : G o ≡ G o' → W') {a₀ : W'} {r₀ : G o ≡ G o'}
         {u' v : o ≡ o'} {X : a₀ ≡ g r₀} {R : r₀ ≡ ap G u'} {s : u' ≡ v ∙ refl} {t : u' ≡ v}
       → s ∙ ∙-unitʳ v ≡ t
       → (X ∙ ap g (R ∙ (ap (ap G) (s ∙ refl) ∙ ap-∙ G v refl))) ∙ ap g (∙-unitʳ (ap G v))
       ≡ X ∙ ap g (R ∙ ap (ap G) t)
  CVC' G g {v = refl} {X = refl} {R = refl} {s = refl} refl = refl

  GKK : {Z : Set} {i j n : Z} (v : i ≡ j) {c₀ : i ≡ n} {w₀ w₁ w₂ : j ≡ n}
        {H' : c₀ ≡ v ∙ w₀} {Rf : w₀ ≡ w₁} (u : w₁ ≡ w₂)
      → (H' ∙ ap (λ V → v ∙ V) Rf) ∙ ap (λ V → v ∙ V) u ≡ H' ∙ ap (λ V → v ∙ V) (Rf ∙ u)
  GKK v {H' = refl} {Rf = refl} refl = refl

  -- Moving an evaluation through G ∘ F, and back.
  GCV3 : {A₀ B₀ C₀ : Set} (F : A₀ → B₀) (G : B₀ → C₀) {b₀ : B₀} {e₀ e₁ : A₀} {v : b₀ ≡ F e₀} {q₀ q₁ : e₀ ≡ e₁}
         {c₀ : b₀ ≡ F e₁} {i₀ : C₀} (p₀ : i₀ ≡ G b₀) {r₀ : G b₀ ≡ G (F e₁)} {x₀ : i₀ ≡ G (F e₁)}
         {X : x₀ ≡ p₀ ∙ r₀} {R : r₀ ≡ ap G c₀} {K : c₀ ≡ v ∙ ap F q₀}
         (u : q₀ ≡ q₁) {K' : c₀ ≡ v ∙ ap F q₁} (kk : K ∙ ap (λ V → v ∙ V) (ap (ap F) u) ≡ K')
       → ((X ∙ ap (λ V → p₀ ∙ V) (R ∙ (ap (ap G) K ∙ (ap-∙ G v (ap F q₀) ∙ ap (λ V → ap G v ∙ V) (sym (ap-∘ F G q₀))))))
           ∙ ap (λ V → p₀ ∙ (ap G v ∙ V)) (ap (ap (λ w → G (F w))) u))
         ∙ ap (λ V → p₀ ∙ V) (ap (λ V → ap G v ∙ V) (ap-∘ F G q₁) ∙ sym (ap-∙ G v (ap F q₁)))
       ≡ X ∙ ap (λ V → p₀ ∙ V) (R ∙ ap (ap G) K')
  GCV3 F G {v = refl} {q₀ = refl} p₀ {X = refl} {R = refl} {K = refl} refl refl = refl

  GCV5 : {A₀ C₀ : Set} (G : A₀ → C₀) {b₀ e₀ e₁ : A₀} {v : b₀ ≡ e₀} {q₀ q₁ : e₀ ≡ e₁}
         {c₀ : b₀ ≡ e₁} {i₀ : C₀} (p₀ : i₀ ≡ G b₀) {r₀ : G b₀ ≡ G e₁} {x₀ : i₀ ≡ G e₁}
         {X : x₀ ≡ p₀ ∙ r₀} {R : r₀ ≡ ap G c₀} {K : c₀ ≡ v ∙ q₀}
         (u : q₀ ≡ q₁) {K' : c₀ ≡ v ∙ q₁} (kk : K ∙ ap (λ V → v ∙ V) u ≡ K')
       → ((X ∙ ap (λ V → p₀ ∙ V) (R ∙ (ap (ap G) K ∙ ap-∙ G v q₀)))
           ∙ ap (λ V → p₀ ∙ (ap G v ∙ V)) (ap (ap G) u))
         ∙ ap (λ V → p₀ ∙ V) (sym (ap-∙ G v q₁))
       ≡ X ∙ ap (λ V → p₀ ∙ V) (R ∙ ap (ap G) K')
  GCV5 G {v = refl} {q₀ = refl} p₀ {X = refl} {R = refl} {K = refl} refl refl = refl

-- The two evaluations of ap₂ of the family composition differ by a
-- naturality square.
module _ {H : Graph} {X' Y' W' : Ob} (y : Ob) (l : H y X') where

  GCV2 : {Φ₁ Φ₂ : Yon H Y' W'} {Ψ₁ Ψ₂ : Yon H X' Y'} {o : H y W'} (p₀ : o ≡ Φ₁ y (Ψ₁ y l))
         (q : Φ₁ ≡ Φ₂) (R : Ψ₁ ≡ Ψ₂) {r₁ : Ψ₁ y l ≡ Ψ₂ y l} (ur : H2 R y l ≡ r₁)
         {x₀ : o ≡ Φ₂ y (Ψ₂ y l)} (X : x₀ ≡ p₀ ∙ H2 (ap₂ (famcomp (YonP H) X' Y' W') (q ∙ refl) R) y l)
       → (X ∙ ap (λ V → p₀ ∙ V) (ap₂-fcB {H = H} (q ∙ refl) R y l
                                 ∙ ap (λ V → V ∙ H2 (q ∙ refl) y (Ψ₂ y l)) (ap (ap (Φ₁ y)) ur)))
         ∙ ap (λ V → p₀ ∙ (ap (Φ₁ y) r₁ ∙ V)) (H2u q y (Ψ₂ y l))
       ≡ ((X ∙ ap (λ V → p₀ ∙ V) (ap₂-fcA {H = H} (q ∙ refl) R y l
                                   ∙ ap (λ V → V ∙ ap (Φ₂ y) (H2 R y l)) (H2u q y (Ψ₁ y l))))
          ∙ ap (λ V → p₀ ∙ (H2 q y (Ψ₁ y l) ∙ V)) (ap (ap (Φ₂ y)) ur))
         ∙ sym (ap (λ V → p₀ ∙ V) (sym (nat-htpy (λ v → H2 q y v) r₁)))
  GCV2 p₀ refl refl refl refl = refl

------------------------------------------------------------------------
-- The lateral squares.

module _ {H : Graph} (m : Comp H) (φ : isFunctor (L m) m (famcomp (YonP H)))
         (hx : Hex' (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H)) where

  module EA (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) (y : Ob) (l : H y z) where

    open Args (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H) hx a b d x z g f h k public
    open K5Args m (hA m φ) (fst (HexPent m φ) hx) a b d x g f h z k y l public
      using (kl ; U ; U' ; hkl ; V1 ; V2 ; V3 ; V4 ; V5 ; Ŝ1 ; Ŝ2 ; Ŝ3 ; Ŝ4 ; Ŝ5 ; nat2 ; rear3 ; rear5 ; K5L ; K5R)
      renaming (Fe to Fe5)

    --------------------------------------------------------------------
    -- Ŝ1: the hexagon at (gf, h, k), transported along Φgf (J1).

    ΦA1 : {u : Yon H a d} → L m a d gf ≡ u → L m z d (m z x d (m x a d gf h) k) ≡ _
    ΦA1 P = φ z x d (m x a d gf h) k
          ∙ ap₂ (famcomp (YonP H) z x d) (φ x a d gf h ∙ ap₂ (famcomp (YonP H) x a d) P (refl {x = L m x a h}))
                (refl {x = L m z x k})

    ΦB1 : {u : Yon H a d} → L m a d gf ≡ u → L m z d (m z a d gf hk) ≡ _
    ΦB1 P = φ z a d gf hk ∙ ap₂ (famcomp (YonP H) z a d) P Φhk

    cv1P : {u : Yon H a d} (P : L m a d gf ≡ u)
         → H2 (ΦA1 P) y l ≡ hA m φ z x d U k y l ∙ (hA m φ x a d gf h y kl ∙ H2 P y hkl)
    cv1P P =
        H2-∙ (φ z x d (m x a d gf h) k)
             (ap₂ (famcomp (YonP H) z x d) (φ x a d gf h ∙ ap₂ (famcomp (YonP H) x a d) P (refl {x = L m x a h}))
                  (refl {x = L m z x k})) y l
      ∙ ap (λ V → hA m φ z x d U k y l ∙ V)
           ( ap₂-fcL {H = H} (φ x a d gf h ∙ ap₂ (famcomp (YonP H) x a d) P (refl {x = L m x a h})) (L m z x k) y l
           ∙ H2-∙ (φ x a d gf h) (ap₂ (famcomp (YonP H) x a d) P (refl {x = L m x a h})) y kl
           ∙ ap (λ V → hA m φ x a d gf h y kl ∙ V) (ap₂-fcL {H = H} P (L m x a h) y kl))

    cv2P : {u : Yon H a d} (P : L m a d gf ≡ u)
         → H2 (ΦB1 P) y l ≡ hA m φ z a d gf hk y l ∙ (ap (m y a d gf) (hA m φ z x a h k y l) ∙ H2 P y hkl)
    cv2P P =
        H2-∙ (φ z a d gf hk) (ap₂ (famcomp (YonP H) z a d) P Φhk) y l
      ∙ ap (λ V → hA m φ z a d gf hk y l ∙ V)
           ( ap₂-fcB {H = H} P Φhk y l
           ∙ ap (λ V → V ∙ H2 P y hkl) (ap (ap (L m a d gf y)) (H2u (φ z x a h k) y l)))

    ru1 = ap (λ V → hA m φ z x d U k y l ∙ V) (∙-unitʳ (hA m φ x a d gf h y kl))
    ru2 = ap (λ V → hA m φ z a d gf hk y l ∙ V) (∙-unitʳ (ap (m y a d gf) (hA m φ z x a h k y l)))

    E1gen : {u : Yon H a d} (P : L m a d gf ≡ u) (t : _)
          → conjSq Fe5 {A = A1} {B = refl} (cv1P P) (cv2P P)
                   (evSq (L m z d) y l {Φa = ΦA1 P} {Φb = ΦB1 P} {A₁ = A1} {B₁ = refl} (J1 P t))
          ≡ whSq₂ Fe5 {p = hA m φ z x d U k y l} {q = hA m φ x a d gf h y kl}
                      {p' = hA m φ z a d gf hk y l} {q' = ap (m y a d gf) (hA m φ z x a h k y l)} {A = A1}
                  (H2 P y hkl)
                  (conjSq Fe5 {A = A1} {B = refl} (cv1P refl ∙ ru1) (cv2P refl ∙ ru2)
                          (evSq (L m z d) y l {Φa = ΦA1 refl} {Φb = ΦB1 refl} {A₁ = A1} {B₁ = refl} t))
    E1gen refl t =
      sym (conjSq-cancel Fe5 {A = A1} {B = refl} (cv1P refl) ru1 (cv2P refl) ru2
                         (evSq (L m z d) y l {Φa = ΦA1 refl} {Φb = ΦB1 refl} {A₁ = A1} {B₁ = refl} t))

    e1 = ap (λ V → hA m φ z x d U k y l ∙ (hA m φ x a d gf h y kl ∙ V)) (H2u (φ a b d g f) y hkl)
    e2 = ap (λ V → hA m φ z a d gf hk y l ∙ (ap (m y a d gf) (hA m φ z x a h k y l) ∙ V)) (H2u (φ a b d g f) y hkl)

    cv1 : H2 ΦV1 y l ≡ V1
    cv1 = cv1P Φgf ∙ e1

    cv2 : H2 ΦV2 y l ≡ V2
    cv2 = cv2P Φgf ∙ e2

    HEL1 : conjSq Fe5 {A = A1} {B = refl} (cv1P refl ∙ ru1) (cv2P refl ∙ ru2)
                  (evSq (L m z d) y l {Φa = ΦA1 refl} {Φb = ΦB1 refl} {A₁ = A1} {B₁ = refl} (hx x a d z gf h k))
         ≡ psq m (hA m φ) (fst (HexPent m φ) hx) x a d z y gf h k l
    HEL1 =
        ap₂ (λ c c' → conjSq Fe5 {A = A1} {B = refl} c c'
                             (evSq (L m z d) y l {Φa = ΦA1 refl} {Φb = ΦB1 refl} {A₁ = A1} {B₁ = refl} (hx x a d z gf h k)))
            (CVA (λ V → hA m φ z x d U k y l ∙ V)
                 {X = H2-∙ (φ z x d (m x a d gf h) k)
                           (ap₂ (famcomp (YonP H) z x d) (φ x a d gf h ∙ refl) (refl {x = L m z x k})) y l}
                 {L1 = ap₂-fcL {H = H} (φ x a d gf h ∙ refl) (L m z x k) y l}
                 {s = H2-∙ (φ x a d gf h) refl y kl}
                 (H2-∙-unit (φ x a d gf h) y kl))
            (CVB (λ V → hA m φ z a d gf hk y l ∙ V)
                 {X = H2-∙ (φ z a d gf hk) (ap₂ (famcomp (YonP H) z a d) (refl {x = L m a d gf}) Φhk) y l}
                 {R = ap₂-fcR {H = H} (L m a d gf) Φhk y l}
                 (ap (ap (L m a d gf y)) (H2u (φ z x a h k) y l)))
      ∙ HEL m φ hx x a d z gf h k y l

    E1 : conjSq Fe5 {A = A1} {B = refl} cv1 cv2
                (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV2} {A₁ = A1} {B₁ = refl} S1)
       ≡ Ŝ1
    E1 =
        conjSq-∙ Fe5 {A = A1} {B = refl} (cv1P Φgf) e1 (cv2P Φgf) e2
                 (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV2} {A₁ = A1} {B₁ = refl} S1)
      ∙ ap (conjSq Fe5 {A = A1} {B = refl} e1 e2) (E1gen Φgf (hx x a d z gf h k))
      ∙ whSq₂-nat Fe5 {p = hA m φ z x d U k y l} {q = hA m φ x a d gf h y kl}
                      {p' = hA m φ z a d gf hk y l} {q' = ap (m y a d gf) (hA m φ z x a h k y l)} {A = A1}
                  (H2u (φ a b d g f) y hkl)
                  (conjSq Fe5 {A = A1} {B = refl} (cv1P refl ∙ ru1) (cv2P refl ∙ ru2)
                          (evSq (L m z d) y l {Φa = ΦA1 refl} {Φb = ΦB1 refl} {A₁ = A1} {B₁ = refl} (hx x a d z gf h k)))
      ∙ ap (whSq₂ Fe5 {p = hA m φ z x d U k y l} {q = hA m φ x a d gf h y kl}
                      {p' = hA m φ z a d gf hk y l} {q' = ap (m y a d gf) (hA m φ z x a h k y l)} {A = A1}
                  (hA m φ a b d g f y hkl))
           HEL1

    --------------------------------------------------------------------
    -- Ŝ2: the hexagon at (g, f, hk), transported along Φhk (J2).

    ΦA2 : {w : Yon H z a} → L m z a hk ≡ w → L m z d (m z a d gf hk) ≡ _
    ΦA2 Q = φ z a d gf hk ∙ ap₂ (famcomp (YonP H) z a d) Φgf Q

    ΦB2 : {w : Yon H z a} → L m z a hk ≡ w → L m z d (m z b d g (m z a b f hk)) ≡ _
    ΦB2 Q = φ z b d g (m z a b f hk)
          ∙ ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g})
                (φ z a b f hk ∙ ap₂ (famcomp (YonP H) z a b) (refl {x = L m a b f}) Q)

    cvA2 : {w : Yon H z a} (Q : L m z a hk ≡ w)
         → H2 (ΦA2 Q) y l
         ≡ hA m φ z a d gf hk y l
           ∙ (hA m φ a b d g f y (m y z a hk l) ∙ ap (λ v → m y b d g (m y a b f v)) (H2 Q y l))
    cvA2 Q =
        H2-∙ (φ z a d gf hk) (ap₂ (famcomp (YonP H) z a d) Φgf Q) y l
      ∙ ap (λ V → hA m φ z a d gf hk y l ∙ V)
           ( ap₂-fcA {H = H} Φgf Q y l
           ∙ ap (λ V → V ∙ ap (famcomp (YonP H) a b d (L m b d g) (L m a b f) y) (H2 Q y l))
                (H2u (φ a b d g f) y (m y z a hk l)))

    cvB2 : {w : Yon H z a} (Q : L m z a hk ≡ w)
         → H2 (ΦB2 Q) y l
         ≡ hA m φ z b d g (m z a b f hk) y l
           ∙ (ap (m y b d g) (hA m φ z a b f hk y l) ∙ ap (λ v → m y b d g (m y a b f v)) (H2 Q y l))
    cvB2 Q =
        H2-∙ (φ z b d g (m z a b f hk))
             (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g})
                  (φ z a b f hk ∙ ap₂ (famcomp (YonP H) z a b) (refl {x = L m a b f}) Q)) y l
      ∙ ap (λ V → hA m φ z b d g (m z a b f hk) y l ∙ V)
           ( ap₂-fcR {H = H} (L m b d g) (φ z a b f hk ∙ ap₂ (famcomp (YonP H) z a b) (refl {x = L m a b f}) Q) y l
           ∙ ap (ap (m y b d g))
                ( H2-∙ (φ z a b f hk) (ap₂ (famcomp (YonP H) z a b) (refl {x = L m a b f}) Q) y l
                ∙ ap (λ V → hA m φ z a b f hk y l ∙ V) (ap₂-fcR {H = H} (L m a b f) Q y l))
           ∙ ap-∙ (m y b d g) (hA m φ z a b f hk y l) (ap (L m a b f y) (H2 Q y l))
           ∙ ap (λ V → ap (m y b d g) (hA m φ z a b f hk y l) ∙ V)
                (sym (ap-∘ (L m a b f y) (m y b d g) (H2 Q y l))))

    ruA2 = ap (λ V → hA m φ z a d gf hk y l ∙ V) (∙-unitʳ (hA m φ a b d g f y (m y z a hk l)))
    ruB2 = ap (λ V → hA m φ z b d g (m z a b f hk) y l ∙ V) (∙-unitʳ (ap (m y b d g) (hA m φ z a b f hk y l)))

    E2gen : {w : Yon H z a} (Q : L m z a hk ≡ w) (t : _)
          → conjSq Fe5 {A = A2} {B = refl} (cvA2 Q) (cvB2 Q)
                   (evSq (L m z d) y l {Φa = ΦA2 Q} {Φb = ΦB2 Q} {A₁ = A2} {B₁ = refl} (J2 Q t))
          ≡ whSq₂ Fe5 {p = hA m φ z a d gf hk y l} {q = hA m φ a b d g f y (m y z a hk l)}
                      {p' = hA m φ z b d g (m z a b f hk) y l} {q' = ap (m y b d g) (hA m φ z a b f hk y l)}
                      {A = A2}
                  (ap (λ v → m y b d g (m y a b f v)) (H2 Q y l))
                  (conjSq Fe5 {A = A2} {B = refl} (cvA2 refl ∙ ruA2) (cvB2 refl ∙ ruB2)
                          (evSq (L m z d) y l {Φa = ΦA2 refl} {Φb = ΦB2 refl} {A₁ = A2} {B₁ = refl} t))
    E2gen refl t =
      sym (conjSq-cancel Fe5 {A = A2} {B = refl} (cvA2 refl) ruA2 (cvB2 refl) ruB2
                         (evSq (L m z d) y l {Φa = ΦA2 refl} {Φb = ΦB2 refl} {A₁ = A2} {B₁ = refl} t))

    HEL2 : conjSq Fe5 {A = A2} {B = refl} (cvA2 refl ∙ ruA2) (cvB2 refl ∙ ruB2)
                  (evSq (L m z d) y l {Φa = ΦA2 refl} {Φb = ΦB2 refl} {A₁ = A2} {B₁ = refl} (hx a b d z g f hk))
         ≡ psq m (hA m φ) (fst (HexPent m φ) hx) a b d z y g f hk l
    HEL2 =
        ap₂ (λ c c' → conjSq Fe5 {A = A2} {B = refl} c c'
                             (evSq (L m z d) y l {Φa = ΦA2 refl} {Φb = ΦB2 refl} {A₁ = A2} {B₁ = refl}
                                   (hx a b d z g f hk)))
            (CVB (λ V → hA m φ z a d gf hk y l ∙ V)
                 {X = H2-∙ (φ z a d gf hk) (ap₂ (famcomp (YonP H) z a d) Φgf (refl {x = L m z a hk})) y l}
                 {R = ap₂-fcL {H = H} Φgf (L m z a hk) y l}
                 (H2u (φ a b d g f) y (m y z a hk l)))
            (CVC (m y b d g) (λ V → hA m φ z b d g (m z a b f hk) y l ∙ V)
                 {X = H2-∙ (φ z b d g (m z a b f hk))
                           (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) (φ z a b f hk ∙ refl)) y l}
                 {R = ap₂-fcR {H = H} (L m b d g) (φ z a b f hk ∙ refl) y l}
                 {s = H2-∙ (φ z a b f hk) refl y l}
                 (H2-∙-unit (φ z a b f hk) y l))
      ∙ HEL m φ hx a b d z g f hk y l

    cv3 : H2 ΦV3 y l ≡ V3
    cv3 = H2-∙ (φ z b d g (m z a b f hk)) (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) Φf-hk) y l
        ∙ ap (λ V → hA m φ z b d g (m z a b f hk) y l ∙ V)
             (ap₂-fcR {H = H} (L m b d g) Φf-hk y l ∙ ap (ap (m y b d g)) (HP-cb m φ x a b z f h k y l))

    eA2 = ap (λ V → hA m φ z a d gf hk y l ∙ (hA m φ a b d g f y (m y z a hk l) ∙ V))
             (ap (ap (λ v → m y b d g (m y a b f v))) (H2u (φ z x a h k) y l))
    eB2 = ap (λ V → hA m φ z b d g (m z a b f hk) y l ∙ (ap (m y b d g) (hA m φ z a b f hk y l) ∙ V))
             (ap (ap (λ v → m y b d g (m y a b f v))) (H2u (φ z x a h k) y l))

    CV2 : cv2 ≡ (cvA2 Φhk ∙ eA2) ∙ sym nat2
    CV2 = GCV2 y l (hA m φ z a d gf hk y l) (φ a b d g f) Φhk (H2u (φ z x a h k) y l)
               (H2-∙ (φ z a d gf hk) (ap₂ (famcomp (YonP H) z a d) Φgf Φhk) y l)

    CV3 : (cvB2 Φhk ∙ eB2) ∙ rear3 ≡ cv3
    CV3 = GCV3 (L m a b f y) (m y b d g) (hA m φ z b d g (m z a b f hk) y l)
               {X = H2-∙ (φ z b d g (m z a b f hk)) (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) Φf-hk) y l}
               {R = ap₂-fcR {H = H} (L m b d g) Φf-hk y l}
               {K = H2-∙ (φ z a b f hk) (ap₂ (famcomp (YonP H) z a b) (refl {x = L m a b f}) Φhk) y l
                    ∙ ap (λ V → hA m φ z a b f hk y l ∙ V) (ap₂-fcR {H = H} (L m a b f) Φhk y l)}
               (H2u (φ z x a h k) y l)
               (GKK (hA m φ z a b f hk y l)
                    {H' = H2-∙ (φ z a b f hk) (ap₂ (famcomp (YonP H) z a b) (refl {x = L m a b f}) Φhk) y l}
                    {Rf = ap₂-fcR {H = H} (L m a b f) Φhk y l}
                    (ap (ap (L m a b f y)) (H2u (φ z x a h k) y l)))

    E2 : conjSq Fe5 {A = A2} {B = refl} cv2 cv3
                (evSq (L m z d) y l {Φa = ΦV2} {Φb = ΦV3} {A₁ = A2} {B₁ = refl} S2)
       ≡ Ŝ2
    E2 =
        ap₂ (λ c c' → conjSq Fe5 {A = A2} {B = refl} c c'
                             (evSq (L m z d) y l {Φa = ΦV2} {Φb = ΦV3} {A₁ = A2} {B₁ = refl} S2))
            CV2 (sym CV3)
      ∙ conjSq-∙ Fe5 {A = A2} {B = refl} (cvA2 Φhk ∙ eA2) (sym nat2) (cvB2 Φhk ∙ eB2) rear3
                 (evSq (L m z d) y l {Φa = ΦV2} {Φb = ΦV3} {A₁ = A2} {B₁ = refl} S2)
      ∙ ap (conjSq Fe5 {A = A2} {B = refl} (sym nat2) rear3)
           ( conjSq-∙ Fe5 {A = A2} {B = refl} (cvA2 Φhk) eA2 (cvB2 Φhk) eB2
                      (evSq (L m z d) y l {Φa = ΦV2} {Φb = ΦV3} {A₁ = A2} {B₁ = refl} S2)
           ∙ ap (conjSq Fe5 {A = A2} {B = refl} eA2 eB2) (E2gen Φhk (hx a b d z g f hk))
           ∙ whSq₂-nat Fe5 {p = hA m φ z a d gf hk y l} {q = hA m φ a b d g f y (m y z a hk l)}
                           {p' = hA m φ z b d g (m z a b f hk) y l} {q' = ap (m y b d g) (hA m φ z a b f hk y l)}
                           {A = A2}
                       (ap (ap (λ v → m y b d g (m y a b f v))) (H2u (φ z x a h k) y l))
                       (conjSq Fe5 {A = A2} {B = refl} (cvA2 refl ∙ ruA2) (cvB2 refl ∙ ruB2)
                               (evSq (L m z d) y l {Φa = ΦA2 refl} {Φb = ΦB2 refl} {A₁ = A2} {B₁ = refl}
                                     (hx a b d z g f hk)))
           ∙ ap (whSq₂ Fe5 {p = hA m φ z a d gf hk y l} {q = hA m φ a b d g f y (m y z a hk l)}
                           {p' = hA m φ z b d g (m z a b f hk) y l} {q' = ap (m y b d g) (hA m φ z a b f hk y l)}
                           {A = A2}
                       (ap (λ v → m y b d g (m y a b f v)) (hA m φ z x a h k y l)))
                HEL2)

    --------------------------------------------------------------------
    -- Ŝ4: the hexagon at (g, fh, k), transported along Φfh (J4').

    ΦA4 : {v : Yon H x b} → L m x b fh ≡ v → L m z d (m z x d (m x b d g fh) k) ≡ _
    ΦA4 R = φ z x d (m x b d g fh) k
          ∙ ap₂ (famcomp (YonP H) z x d) (φ x b d g fh ∙ ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) R)
                (refl {x = L m z x k})

    ΦB4 : {v : Yon H x b} → L m x b fh ≡ v → L m z d (m z b d g (m z x b fh k)) ≡ _
    ΦB4 R = φ z b d g (m z x b fh k)
          ∙ ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g})
                (φ z x b fh k ∙ ap₂ (famcomp (YonP H) z x b) R (refl {x = L m z x k}))

    cvA4 : {v : Yon H x b} (R : L m x b fh ≡ v)
         → H2 (ΦA4 R) y l
         ≡ hA m φ z x d U' k y l ∙ (hA m φ x b d g fh y kl ∙ ap (m y b d g) (H2 R y kl))
    cvA4 R =
        H2-∙ (φ z x d (m x b d g fh) k)
             (ap₂ (famcomp (YonP H) z x d) (φ x b d g fh ∙ ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) R)
                  (refl {x = L m z x k})) y l
      ∙ ap (λ V → hA m φ z x d U' k y l ∙ V)
           ( ap₂-fcL {H = H} (φ x b d g fh ∙ ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) R) (L m z x k) y l
           ∙ H2-∙ (φ x b d g fh) (ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) R) y kl
           ∙ ap (λ V → hA m φ x b d g fh y kl ∙ V) (ap₂-fcR {H = H} (L m b d g) R y kl))

    cvB4 : {v : Yon H x b} (R : L m x b fh ≡ v)
         → H2 (ΦB4 R) y l
         ≡ hA m φ z b d g (m z x b fh k) y l
           ∙ (ap (m y b d g) (hA m φ z x b fh k y l) ∙ ap (m y b d g) (H2 R y kl))
    cvB4 R =
        H2-∙ (φ z b d g (m z x b fh k))
             (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g})
                  (φ z x b fh k ∙ ap₂ (famcomp (YonP H) z x b) R (refl {x = L m z x k}))) y l
      ∙ ap (λ V → hA m φ z b d g (m z x b fh k) y l ∙ V)
           ( ap₂-fcR {H = H} (L m b d g) (φ z x b fh k ∙ ap₂ (famcomp (YonP H) z x b) R (refl {x = L m z x k})) y l
           ∙ ap (ap (m y b d g))
                ( H2-∙ (φ z x b fh k) (ap₂ (famcomp (YonP H) z x b) R (refl {x = L m z x k})) y l
                ∙ ap (λ V → hA m φ z x b fh k y l ∙ V) (ap₂-fcL {H = H} R (L m z x k) y l))
           ∙ ap-∙ (m y b d g) (hA m φ z x b fh k y l) (H2 R y kl))

    ruA4 = ap (λ V → hA m φ z x d U' k y l ∙ V) (∙-unitʳ (hA m φ x b d g fh y kl))
    ruB4 = ap (λ V → hA m φ z b d g (m z x b fh k) y l ∙ V) (∙-unitʳ (ap (m y b d g) (hA m φ z x b fh k y l)))

    E4gen : {v : Yon H x b} (R : L m x b fh ≡ v) (t : _)
          → conjSq Fe5 {A = A4} {B = refl} (cvA4 R) (cvB4 R)
                   (evSq (L m z d) y l {Φa = ΦA4 R} {Φb = ΦB4 R} {A₁ = A4} {B₁ = refl} (J4' R t))
          ≡ whSq₂ Fe5 {p = hA m φ z x d U' k y l} {q = hA m φ x b d g fh y kl}
                      {p' = hA m φ z b d g (m z x b fh k) y l} {q' = ap (m y b d g) (hA m φ z x b fh k y l)}
                      {A = A4}
                  (ap (m y b d g) (H2 R y kl))
                  (conjSq Fe5 {A = A4} {B = refl} (cvA4 refl ∙ ruA4) (cvB4 refl ∙ ruB4)
                          (evSq (L m z d) y l {Φa = ΦA4 refl} {Φb = ΦB4 refl} {A₁ = A4} {B₁ = refl} t))
    E4gen refl t =
      sym (conjSq-cancel Fe5 {A = A4} {B = refl} (cvA4 refl) ruA4 (cvB4 refl) ruB4
                         (evSq (L m z d) y l {Φa = ΦA4 refl} {Φb = ΦB4 refl} {A₁ = A4} {B₁ = refl} t))

    HEL4 : conjSq Fe5 {A = A4} {B = refl} (cvA4 refl ∙ ruA4) (cvB4 refl ∙ ruB4)
                  (evSq (L m z d) y l {Φa = ΦA4 refl} {Φb = ΦB4 refl} {A₁ = A4} {B₁ = refl} (hx x b d z g fh k))
         ≡ psq m (hA m φ) (fst (HexPent m φ) hx) x b d z y g fh k l
    HEL4 =
        ap₂ (λ c c' → conjSq Fe5 {A = A4} {B = refl} c c'
                             (evSq (L m z d) y l {Φa = ΦA4 refl} {Φb = ΦB4 refl} {A₁ = A4} {B₁ = refl}
                                   (hx x b d z g fh k)))
            (CVA (λ V → hA m φ z x d U' k y l ∙ V)
                 {X = H2-∙ (φ z x d (m x b d g fh) k)
                           (ap₂ (famcomp (YonP H) z x d) (φ x b d g fh ∙ refl) (refl {x = L m z x k})) y l}
                 {L1 = ap₂-fcL {H = H} (φ x b d g fh ∙ refl) (L m z x k) y l}
                 {s = H2-∙ (φ x b d g fh) refl y kl}
                 (H2-∙-unit (φ x b d g fh) y kl))
            (CVC' (m y b d g) (λ V → hA m φ z b d g (m z x b fh k) y l ∙ V)
                  {X = H2-∙ (φ z b d g (m z x b fh k))
                            (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) (φ z x b fh k ∙ refl)) y l}
                  {R = ap₂-fcR {H = H} (L m b d g) (φ z x b fh k ∙ refl) y l}
                  {s = H2-∙ (φ z x b fh k) refl y l}
                  (H2-∙-unit (φ z x b fh k) y l))
      ∙ HEL m φ hx x b d z g fh k y l

    -- The sides of Ŝ4, as Ŝ3 and Ŝ5 rewrite them.
    cv4 : H2 ΦV4 y l ≡ V4
    cv4 = H2-∙ (φ z x d (m x b d g fh) k) (ap₂ (famcomp (YonP H) z x d) Φg-fh (refl {x = L m z x k})) y l
        ∙ ap (λ V → hA m φ z x d U' k y l ∙ V)
             (ap₂-fcL {H = H} Φg-fh (L m z x k) y l ∙ HP-cb m φ a b d x g f h y kl)

    cv5 : H2 ΦV5 y l ≡ V5
    cv5 = H2-∙ (φ z b d g (m z x b fh k)) (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) Φfh-k) y l
        ∙ ap (λ V → hA m φ z b d g (m z x b fh k) y l ∙ V)
             (ap₂-fcR {H = H} (L m b d g) Φfh-k y l ∙ ap (ap (m y b d g)) (HP-ca m φ x a b z f h k y l))

    e4 = ap (λ V → hA m φ z x d U' k y l ∙ (hA m φ x b d g fh y kl ∙ V))
            (ap (ap (m y b d g)) (H2u (φ x a b f h) y kl))
    e5 = ap (λ V → hA m φ z b d g (m z x b fh k) y l ∙ (ap (m y b d g) (hA m φ z x b fh k y l) ∙ V))
            (ap (ap (m y b d g)) (H2u (φ x a b f h) y kl))

    CV4 : cvA4 Φfh ∙ e4 ≡ cv4
    CV4 = GCV1 (hA m φ z x d U' k y l) (hA m φ x b d g fh y kl)
               {X = H2-∙ (φ z x d (m x b d g fh) k) (ap₂ (famcomp (YonP H) z x d) Φg-fh (refl {x = L m z x k})) y l}
               {Lk = ap₂-fcL {H = H} Φg-fh (L m z x k) y l}
               {Hh = H2-∙ (φ x b d g fh) (ap₂ (famcomp (YonP H) x b d) (refl {x = L m b d g}) Φfh) y kl}
               {Lh = ap₂-fcR {H = H} (L m b d g) Φfh y kl}
               (ap (ap (m y b d g)) (H2u (φ x a b f h) y kl))

    CV5 : (cvB4 Φfh ∙ e5) ∙ rear5 ≡ cv5
    CV5 = GCV5 (m y b d g) (hA m φ z b d g (m z x b fh k) y l)
               {X = H2-∙ (φ z b d g (m z x b fh k)) (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) Φfh-k) y l}
               {R = ap₂-fcR {H = H} (L m b d g) Φfh-k y l}
               {K = H2-∙ (φ z x b fh k) (ap₂ (famcomp (YonP H) z x b) Φfh (refl {x = L m z x k})) y l
                    ∙ ap (λ V → hA m φ z x b fh k y l ∙ V) (ap₂-fcL {H = H} Φfh (L m z x k) y l)}
               (H2u (φ x a b f h) y kl)
               (GKK (hA m φ z x b fh k y l)
                    {H' = H2-∙ (φ z x b fh k) (ap₂ (famcomp (YonP H) z x b) Φfh (refl {x = L m z x k})) y l}
                    {Rf = ap₂-fcL {H = H} Φfh (L m z x k) y l}
                    (H2u (φ x a b f h) y kl))

    E4 : conjSq Fe5 {A = A4} {B = refl} cv4 cv5
                (evSq (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {A₁ = A4} {B₁ = refl} S4)
       ≡ Ŝ4
    E4 =
        ap₂ (λ c c' → conjSq Fe5 {A = A4} {B = refl} c c'
                             (evSq (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {A₁ = A4} {B₁ = refl} S4))
            (sym CV4 ∙ sym (∙-unitʳ (cvA4 Φfh ∙ e4))) (sym CV5)
      ∙ conjSq-∙ Fe5 {A = A4} {B = refl} (cvA4 Φfh ∙ e4) refl (cvB4 Φfh ∙ e5) rear5
                 (evSq (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {A₁ = A4} {B₁ = refl} S4)
      ∙ ap (conjSq Fe5 {A = A4} {B = refl} refl rear5)
           ( conjSq-∙ Fe5 {A = A4} {B = refl} (cvA4 Φfh) e4 (cvB4 Φfh) e5
                      (evSq (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {A₁ = A4} {B₁ = refl} S4)
           ∙ ap (conjSq Fe5 {A = A4} {B = refl} e4 e5) (E4gen Φfh (hx x b d z g fh k))
           ∙ whSq₂-nat Fe5 {p = hA m φ z x d U' k y l} {q = hA m φ x b d g fh y kl}
                           {p' = hA m φ z b d g (m z x b fh k) y l} {q' = ap (m y b d g) (hA m φ z x b fh k y l)}
                           {A = A4}
                       (ap (ap (m y b d g)) (H2u (φ x a b f h) y kl))
                       (conjSq Fe5 {A = A4} {B = refl} (cvA4 refl ∙ ruA4) (cvB4 refl ∙ ruB4)
                               (evSq (L m z d) y l {Φa = ΦA4 refl} {Φb = ΦB4 refl} {A₁ = A4} {B₁ = refl}
                                     (hx x b d z g fh k)))
           ∙ ap (whSq₂ Fe5 {p = hA m φ z x d U' k y l} {q = hA m φ x b d g fh y kl}
                           {p' = hA m φ z b d g (m z x b fh k) y l} {q' = ap (m y b d g) (hA m φ z x b fh k y l)}
                           {A = A4}
                       (ap (m y b d g) (hA m φ x a b f h y kl)))
                HEL4)

    --------------------------------------------------------------------
    -- What is left of a whiskered square at refl.

    R3 : {f₀ f₁ : Yon H z d} (p : f₀ ≡ f₁)
       → ap (λ V → V ∙ refl) (sym (H2-∙ p refl y l ∙ refl))
         ∙ ((sym (H2-∙ (p ∙ refl) refl y l) ∙ (ap (λ R → H2 R y l) ((∙-assoc p refl refl ∙ refl) ∙ refl) ∙ refl))
            ∙ ap (λ V → V) (H2-∙ p refl y l ∙ refl))
       ≡ ∙-unitʳ (H2 p y l ∙ refl) ∙ refl
    R3 refl = refl

    --------------------------------------------------------------------
    -- Ŝ3: the hexagon at (g, f, h), whiskered by k (whR).

    cvW : {V : H x d} {Y₁ : Yon H x d} (W : L m x d V ≡ Y₁) {Vw : m y x d V kl ≡ Y₁ y kl} (c : H2 W y kl ≡ Vw)
        → H2 (φ z x d V k ∙ ap₂ (famcomp (YonP H) z x d) W (refl {x = L m z x k})) y l ≡ hA m φ z x d V k y l ∙ Vw
    cvW {V} W c = H2-∙ (φ z x d V k) (ap₂ (famcomp (YonP H) z x d) W (refl {x = L m z x k})) y l
                ∙ ap (λ X → hA m φ z x d V k y l ∙ X) (ap₂-fcL {H = H} W (L m z x k) y l ∙ c)

    E3gen : {V V' : H x d} (A : V ≡ V') {Y₁ : Yon H x d} (W₁ : L m x d V ≡ Y₁) (W₂ : L m x d V' ≡ Y₁)
            (sq : W₁ ∙ refl ≡ ap (L m x d) A ∙ W₂)
            {Va : m y x d V kl ≡ Y₁ y kl} {Vb : m y x d V' kl ≡ Y₁ y kl} (c₁ : H2 W₁ y kl ≡ Va) (c₂ : H2 W₂ y kl ≡ Vb)
          → conjSq Fe5 {A = ap (λ u → m z x d u k) A} {B = refl} (cvW W₁ c₁) (cvW W₂ c₂)
                   (evSq (L m z d) y l {Φa = φ z x d V k ∙ ap₂ (famcomp (YonP H) z x d) W₁ (refl {x = L m z x k})}
                                       {Φb = φ z x d V' k ∙ ap₂ (famcomp (YonP H) z x d) W₂ (refl {x = L m z x k})}
                                       {A₁ = ap (λ u → m z x d u k) A} {B₁ = refl}
                         ( ap (λ X → (φ z x d V k ∙ X) ∙ refl) (ap₂-r (famcomp (YonP H) z x d) {b = L m z x k} W₁)
                         ∙ whR (L m x d) (L m z d) (λ u → m z x d u k) (λ v → famcomp (YonP H) z x d v (L m z x k))
                               (λ u → φ z x d u k) W₁ refl A W₂ sq
                         ∙ ap (λ X → ap (L m z d) (ap (λ u → m z x d u k) A) ∙ (φ z x d V' k ∙ X))
                              (sym (ap₂-r (famcomp (YonP H) z x d) {b = L m z x k} W₂))))
          ≡ natPaste Fe5 (λ u → m z x d u k) (λ u → m y x d u kl) (λ u → hA m φ z x d u k y l) A
                     (conjSq (λ u → m y x d u kl) {A = A} {B = refl} c₁ c₂
                             (evSq (L m x d) y kl {Φa = W₁} {Φb = W₂} {A₁ = A} {B₁ = refl} sq))
    E3gen {V} refl refl _ refl refl refl = R3 (φ z x d V k)

    CV1 : cv1 ≡ cvW Φgf-h (HP-ca m φ a b d x g f h y kl)
    CV1 = GCV1 (hA m φ z x d U k y l) (hA m φ x a d gf h y kl)
               {X = H2-∙ (φ z x d (m x a d gf h) k) (ap₂ (famcomp (YonP H) z x d) Φgf-h (refl {x = L m z x k})) y l}
               {Lk = ap₂-fcL {H = H} Φgf-h (L m z x k) y l}
               {Hh = H2-∙ (φ x a d gf h) (ap₂ (famcomp (YonP H) x a d) Φgf (refl {x = L m x a h})) y kl}
               {Lh = ap₂-fcL {H = H} Φgf (L m x a h) y kl}
               (H2u (φ a b d g f) y hkl)

    E3 : conjSq Fe5 {A = ap (λ u → m z x d u k) A3} {B = refl} cv1 cv4
                (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV4} {A₁ = ap (λ u → m z x d u k) A3} {B₁ = refl} S3)
       ≡ Ŝ3
    E3 =
        ap (λ c → conjSq Fe5 {A = ap (λ u → m z x d u k) A3} {B = refl} c cv4
                         (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV4} {A₁ = ap (λ u → m z x d u k) A3} {B₁ = refl} S3))
           CV1
      ∙ E3gen A3 Φgf-h Φg-fh (hx a b d x g f h) (HP-ca m φ a b d x g f h y kl) (HP-cb m φ a b d x g f h y kl)
      ∙ ap (natPaste Fe5 (λ u → m z x d u k) (λ u → m y x d u kl) (λ u → hA m φ z x d u k y l) A3)
           (HEL m φ hx a b d x g f h y kl)

    --------------------------------------------------------------------
    -- Ŝ5: the hexagon at (f, h, k), whiskered by g (whR).

    cvW5 : {V : H z b} {Y₁ : Yon H z b} (W : L m z b V ≡ Y₁) {Vw : m y z b V l ≡ Y₁ y l} (c : H2 W y l ≡ Vw)
         → H2 (φ z b d g V ∙ ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) W) y l
         ≡ hA m φ z b d g V y l ∙ ap (m y b d g) Vw
    cvW5 {V} W c = H2-∙ (φ z b d g V) (ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) W) y l
                 ∙ ap (λ X → hA m φ z b d g V y l ∙ X) (ap₂-fcR {H = H} (L m b d g) W y l ∙ ap (ap (m y b d g)) c)

    E5gen : {V V' : H z b} (A : V ≡ V') {Y₁ : Yon H z b} (W₁ : L m z b V ≡ Y₁) (W₂ : L m z b V' ≡ Y₁)
            (sq : W₁ ∙ refl ≡ ap (L m z b) A ∙ W₂)
            {Va : m y z b V l ≡ Y₁ y l} {Vb : m y z b V' l ≡ Y₁ y l} (c₁ : H2 W₁ y l ≡ Va) (c₂ : H2 W₂ y l ≡ Vb)
          → conjSq Fe5 {A = ap (m z b d g) A} {B = refl} (cvW5 W₁ c₁) (cvW5 W₂ c₂)
                   (evSq (L m z d) y l {Φa = φ z b d g V ∙ ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) W₁}
                                       {Φb = φ z b d g V' ∙ ap₂ (famcomp (YonP H) z b d) (refl {x = L m b d g}) W₂}
                                       {A₁ = ap (m z b d g) A} {B₁ = refl}
                         ( ap (λ X → (φ z b d g V ∙ X) ∙ refl) (ap₂-l (famcomp (YonP H) z b d) {a = L m b d g} W₁)
                         ∙ whR (L m z b) (L m z d) (m z b d g) (famcomp (YonP H) z b d (L m b d g))
                               (λ u → φ z b d g u) W₁ refl A W₂ sq
                         ∙ ap (λ X → ap (L m z d) (ap (m z b d g) A) ∙ (φ z b d g V' ∙ X))
                              (sym (ap₂-l (famcomp (YonP H) z b d) {a = L m b d g} W₂))))
          ≡ natPaste Fe5 (m z b d g) (λ u → m y b d g (m y z b u l)) (λ u → hA m φ z b d g u y l) A
                     (apSq (λ u → m y z b u l) (m y b d g) A
                           (conjSq (λ u → m y z b u l) {A = A} {B = refl} c₁ c₂
                                   (evSq (L m z b) y l {Φa = W₁} {Φb = W₂} {A₁ = A} {B₁ = refl} sq)))
    E5gen {V} refl refl _ refl refl refl = R3 (φ z b d g V)

    E5 : conjSq Fe5 {A = ap (m z b d g) A5} {B = refl} cv5 cv3
                (evSq (L m z d) y l {Φa = ΦV5} {Φb = ΦV3} {A₁ = ap (m z b d g) A5} {B₁ = refl} S5)
       ≡ Ŝ5
    E5 =
        E5gen A5 Φfh-k Φf-hk (hx x a b z f h k) (HP-ca m φ x a b z f h k y l) (HP-cb m φ x a b z f h k y l)
      ∙ ap (λ S → natPaste Fe5 (m z b d g) (λ u → m y b d g (m y z b u l)) (λ u → hA m φ z b d g u y l) A5
                           (apSq (λ u → m y z b u l) (m y b d g) A5 S))
           (HEL m φ hx x a b z f h k y l)

    --------------------------------------------------------------------
    -- The two sides of J₄, evaluated, are the two ways round K₅.

    PR = ap (λ u → m z x d u k) A3 ∙ (A4 ∙ ap (m z b d g) A5)

    eR : conjSq Fe5 {A = PR} {B = refl} cv1 cv3
                (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = PR} {B₁ = refl} CR)
       ≡ K5R
    eR =
        ap (λ S → conjSq Fe5 {A = PR} {B = refl} cv1 cv3
                         (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = PR} {B₁ = refl} S))
           CR-β
      ∙ ap (conjSq Fe5 {A = PR} {B = refl} cv1 cv3)
           ( ev-paste (L m z d) y l {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3}
                      {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
                      S3
                      (paste (L m z d) {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3}
                             {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} S4 S5)
           ∙ ap (λ Z → paste Fe5 {Φa = H2 ΦV1 y l} {Φb = H2 ΦV4 y l} {Φc = H2 ΦV3 y l}
                             {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
                             (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV4} {A₁ = ap (λ u → m z x d u k) A3} {B₁ = refl} S3)
                             Z)
                (ev-paste (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3}
                          {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} S4 S5))
      ∙ sym (paste-conj Fe5 {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
                        cv1 cv4 cv3
                        (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV4} {A₁ = ap (λ u → m z x d u k) A3} {B₁ = refl} S3)
                        (paste Fe5 {Φa = H2 ΦV4 y l} {Φb = H2 ΦV5 y l} {Φc = H2 ΦV3 y l}
                               {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
                               (evSq (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {A₁ = A4} {B₁ = refl} S4)
                               (evSq (L m z d) y l {Φa = ΦV5} {Φb = ΦV3} {A₁ = ap (m z b d g) A5} {B₁ = refl} S5)))
      ∙ ap (paste Fe5 {Φa = V1} {Φb = V4} {Φc = V3}
                  {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl}
                  (conjSq Fe5 {A = ap (λ u → m z x d u k) A3} {B = refl} cv1 cv4
                          (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV4} {A₁ = ap (λ u → m z x d u k) A3} {B₁ = refl} S3)))
           (sym (paste-conj Fe5 {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} cv4 cv5 cv3
                            (evSq (L m z d) y l {Φa = ΦV4} {Φb = ΦV5} {A₁ = A4} {B₁ = refl} S4)
                            (evSq (L m z d) y l {Φa = ΦV5} {Φb = ΦV3} {A₁ = ap (m z b d g) A5} {B₁ = refl} S5)))
      ∙ ap₂ (λ s t → paste Fe5 {Φa = V1} {Φb = V4} {Φc = V3}
                           {A₁ = ap (λ u → m z x d u k) A3} {A₂ = A4 ∙ ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} s t)
            E3
            (ap₂ (λ s t → paste Fe5 {Φa = V4} {Φb = V5} {Φc = V3}
                                {A₁ = A4} {A₂ = ap (m z b d g) A5} {B₁ = refl} {B₂ = refl} s t)
                 E4 E5)

    eCL : conjSq Fe5 {A = A1 ∙ A2} {B = refl} cv1 cv3
                 (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = A1 ∙ A2} {B₁ = refl} CL)
        ≡ paste Fe5 {Φa = V1} {Φb = V2} {Φc = V3} {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} Ŝ1 Ŝ2
    eCL =
        ap (λ S → conjSq Fe5 {A = A1 ∙ A2} {B = refl} cv1 cv3
                         (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = A1 ∙ A2} {B₁ = refl} S))
           CL-β
      ∙ ap (conjSq Fe5 {A = A1 ∙ A2} {B = refl} cv1 cv3)
           (ev-paste (L m z d) y l {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3}
                     {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} S1 S2)
      ∙ sym (paste-conj Fe5 {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} cv1 cv2 cv3
                        (evSq (L m z d) y l {Φa = ΦV1} {Φb = ΦV2} {A₁ = A1} {B₁ = refl} S1)
                        (evSq (L m z d) y l {Φa = ΦV2} {Φb = ΦV3} {A₁ = A2} {B₁ = refl} S2))
      ∙ ap₂ (λ s t → paste Fe5 {Φa = V1} {Φb = V2} {Φc = V3} {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} s t)
            E1 E2

    eL : conjSq Fe5 {A = PR} {B = refl} cv1 cv3
                (evSq' (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = PR} {B₁ = refl}
                       (ev₂ (CL ∙ ap (λ P → ap (L m z d) P ∙ ΦV3) (fst (HexPent m φ) hx a b d x g f h z k)) y l))
       ≡ K5L
    eL =
        ap (λ E → conjSq Fe5 {A = PR} {B = refl} cv1 cv3
                         (evSq' (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = PR} {B₁ = refl} E))
           (ap-∙ (λ R → H2 R y l) CL (ap (λ P → ap (L m z d) P ∙ ΦV3) (fst (HexPent m φ) hx a b d x g f h z k)))
      ∙ topLemma (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {B₁ = refl} cv1 cv3 {A₁ = A1 ∙ A2} {A₂ = PR}
                 (ev₂ CL y l) (fst (HexPent m φ) hx a b d x g f h z k)
      ∙ ap (λ X → X ∙ ap (λ P → ap Fe5 P ∙ V3) (fst (HexPent m φ) hx a b d x g f h z k)) eCL

    -- Pointwise: J₄ at the Cayley map, evaluated at (y , l), is K₅.
    pointE : (ev₂ (CL ∙ ap (λ P → ap (L m z d) P ∙ ΦV3) (fst (HexPent m φ) hx a b d x g f h z k)) y l
              ≡ ev₂ CR y l)
           ≃ (K5L ≡ K5R)
    pointE =
        apE (convE (L m z d) y l {Φa = ΦV1} {Φb = ΦV3} {A₁ = PR} {B₁ = refl} cv1 cv3)
      ● pre∙ (sym eL)
      ● post∙ eR

  ----------------------------------------------------------------------
  -- J₄ at the Cayley data (φ , hx), with the pentagonator of hx, is K₅
  -- for the associator hA φ and that pentagonator.

  reflP' : Pent (famcomp (YonP H)) (refl-assoc H)
  reflP' a b d x g f h z k = refl

  J₄≃K5 : J₄ (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H) hx (fst (HexPent m φ) hx) reflP'
        ≃ K5 m (hA m φ) (fst (HexPent m φ) hx)
  J₄≃K5 =
    Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h → Π-fib λ z → Π-fib λ k →
        PathPath3E {Θ = Args.CL (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H) hx a b d x z g f h k
                        ∙ ap (λ P → ap (L m z d) P
                                    ∙ Args.ΦV3 (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H) hx a b d x z g f h k)
                             (fst (HexPent m φ) hx a b d x g f h z k)}
                   {Θ' = Args.CR (L m) m (famcomp (YonP H)) φ (hA m φ) (refl-assoc H) hx a b d x z g f h k}
      ● Π-fib (λ y → Π-fib (λ l → EA.pointE a b d x g f h z k y l))
