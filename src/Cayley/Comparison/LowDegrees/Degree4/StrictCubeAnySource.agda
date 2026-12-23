{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- For a strict target and any source, the relational cell J₄ is the cube of
-- the data transported along the source's associator and pentagonator.
--
-- Degree4.StrictCube needs a source whose composition is judgmentally
-- associative.  Here the source is arbitrary: along any F : H → Fam P, with
-- any associator α and pentagonator π on H, the relational cell J₄ with the
-- strict (refl) cells of the target is the cube of Degree4.CubeLemma, for
-- the data transported along the source cells.
--
-- The J₄ code of Level3.Multiplihedron.Args is restated with the source
-- composites and the paths between them as variables, in two stages:
--   DefsA: the three source types of the flag (homs z → d, x → d,
--          z → b), the whiskering maps, and the five associator paths;
--   DefsB: after the two whiskered paths, one type with three
--          composites v₁ v₂ v₃ and three paths, related by π.
-- thmA (path induction on the whiskered paths A3, A5) and thmB (on A1, A4,
-- and then π, which eliminates A2) land on Degree4.StrictCube.Defs, and
-- Degree4.StrictCube.thm gives the cube.  The transported data are defined
-- by the same inductions (φT, pT, hT, …), so no hypothesis on the source is
-- needed; in particular no strictness.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level2.Base Ob using (ap₂ ; post∙)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste ; whR ; ap₂-r ; ap₂-l ; ∙-assoc ; J₄ ; module Args)
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.Comparison.LowDegrees.Degree4.StrictCube Ob using (HexT ; module Defs ; thm)

------------------------------------------------------------------------
-- Transport along a path in the source, by path induction.

φT : {Y G : Set} (FY : Y → G) {y y' : Y} (A : y ≡ y') {W : G} → FY y' ≡ W → FY y ≡ W
φT FY refl φ = φ

pT : {Z X : Set} (mg : Z → X) {t t' : Z} (A : t ≡ t') {x : X} → x ≡ mg t' → x ≡ mg t
pT mg refl p = p

module _ {Ob' : Set} (P : Ob → Ob' → Set) where

  private
    n = famcomp P

  -- A hexagon whose source associator is a path A between composites.
  HexB : {i j k l : Ob} {X : Set} (FX : X → Fam P i l) {v v' : X} (A : v ≡ v')
         {W : Fam P j l} {U : Fam P i k} (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
       → FX v ≡ n i j l W V → W ≡ n j k l G F' → FX v' ≡ n i k l G U → U ≡ n i j k F' V → Set
  HexB {i} {j} {k} {l} FX A G F' V o in1 rhs in2 =
    (o ∙ ap₂ (n i j l) (in1 ∙ refl) (refl {x = V})) ∙ refl ≡ ap FX A ∙ (rhs ∙ ap₂ (n i k l) (refl {x = G}) (in2 ∙ refl))

  hT : {i j k l : Ob} {X : Set} (FX : X → Fam P i l) {v v' : X} (A : v ≡ v')
       {W : Fam P j l} {U : Fam P i k} (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
       {o : FX v ≡ n i j l W V} {in1 : W ≡ n j k l G F'} {rhs : FX v' ≡ n i k l G U} {in2 : U ≡ n i j k F' V}
     → HexB FX A G F' V o in1 rhs in2 → HexT P G F' V o in1 (φT FX A rhs) in2
  hT FX refl G F' V h = h

  ----------------------------------------------------------------------
  -- Second stage: three composites in one source type.

  module DefsB {z x a b d : Ob}
    (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
    (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d)
    (Ffhk : Fam P z b) (Fgfh : Fam P x d)
    {X : Set} (FX : X → Fam P z d) {v₁ v₂ v₃ : X}
    (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
    (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ023 : Ffhk ≡ n z a b Ff Fhk)
    (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ134 : Fgfh ≡ n x b d Fg Ffh)
    (φ014 : FX v₁ ≡ n z x d Fgfh Fk) (φ024 : FX v₂ ≡ n z a d Fgf Fhk) (φ034 : FX v₃ ≡ n z b d Fg Ffhk)
    (A1 : v₁ ≡ v₂) (A2 : v₂ ≡ v₃) (A4 : v₁ ≡ v₃) (π : A1 ∙ A2 ≡ A4 ∙ refl)
    (hx0123 : HexT P Ff Fh Fk φ013 φ123 φ023 φ012) (hx1234 : HexT P Fg Ff Fh φ124 φ234 φ134 φ123)
    (hx0124 : HexB FX A1 Fgf Fh Fk φ014 φ124 φ024 φ012) (hx0134 : HexB FX A4 Fg Ffh Fk φ014 φ134 φ034 φ013)
    (hx0234 : HexB FX A2 Fg Ff Fhk φ024 φ234 φ034 φ023)
    where

    Φgf   = φ234 ∙ ap₂ (n a b d) (refl {x = Fg}) (refl {x = Ff})
    Φgf-h = φ124 ∙ ap₂ (n x a d) Φgf (refl {x = Fh})
    ΦV1   = φ014 ∙ ap₂ (n z x d) Φgf-h (refl {x = Fk})
    Φhk   = φ012 ∙ ap₂ (n z x a) (refl {x = Fh}) (refl {x = Fk})
    ΦV2   = φ024 ∙ ap₂ (n z a d) Φgf Φhk
    Φf-hk = φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) Φhk
    ΦV3   = φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) Φf-hk
    Φfh   = φ123 ∙ ap₂ (n x a b) (refl {x = Ff}) (refl {x = Fh})
    Φg-fh = φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) Φfh
    ΦV4   = φ014 ∙ ap₂ (n z x d) Φg-fh (refl {x = Fk})
    Φfh-k = φ013 ∙ ap₂ (n z x b) Φfh (refl {x = Fk})
    ΦV5   = φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) Φfh-k

    J1 : {u : Fam P a d} (Q : Fgf ≡ u)
       → (φ014 ∙ ap₂ (n z x d) (φ124 ∙ ap₂ (n x a d) (refl {x = Fgf}) (refl {x = Fh})) (refl {x = Fk})) ∙ refl
         ≡ ap FX A1 ∙ (φ024 ∙ ap₂ (n z a d) (refl {x = Fgf}) Φhk)
       → (φ014 ∙ ap₂ (n z x d) (φ124 ∙ ap₂ (n x a d) Q (refl {x = Fh})) (refl {x = Fk})) ∙ refl
         ≡ ap FX A1 ∙ (φ024 ∙ ap₂ (n z a d) Q Φhk)
    J1 refl t = t

    J2 : {w : Fam P z a} (Q : Fhk ≡ w)
       → (φ024 ∙ ap₂ (n z a d) Φgf (refl {x = Fhk})) ∙ refl
         ≡ ap FX A2 ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) (refl {x = Fhk})))
       → (φ024 ∙ ap₂ (n z a d) Φgf Q) ∙ refl
         ≡ ap FX A2 ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) Q))
    J2 refl t = t

    J4' : {v : Fam P x b} (R : Ffh ≡ v)
        → (φ014 ∙ ap₂ (n z x d) (φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) (refl {x = Ffh})) (refl {x = Fk})) ∙ refl
          ≡ ap FX A4 ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ013 ∙ ap₂ (n z x b) (refl {x = Ffh}) (refl {x = Fk})))
        → (φ014 ∙ ap₂ (n z x d) (φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) R) (refl {x = Fk})) ∙ refl
          ≡ ap FX A4 ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ013 ∙ ap₂ (n z x b) R (refl {x = Fk})))
    J4' refl t = t

    whRL : {X' Y' : Set} (nk : X' → Y') {V₀ Y₁ Y₂ : X'} {s₀ : Y'} (wk : s₀ ≡ nk V₀)
           {W₁ : V₀ ≡ Y₁} {B₀ : Y₁ ≡ Y₂} {W₂ : V₀ ≡ Y₂}
         → W₁ ∙ B₀ ≡ refl ∙ W₂
         → (wk ∙ ap nk W₁) ∙ ap nk B₀ ≡ refl ∙ (wk ∙ ap nk W₂)
    whRL nk wk {W₁ = W₁} {B₀} sq =
        ∙-assoc wk (ap nk W₁) (ap nk B₀)
      ∙ ap (λ X' → wk ∙ X') (sym (ap-∙ nk W₁ B₀) ∙ ap (ap nk) sq)

    S1 = J1 Φgf hx0124
    S2 = J2 Φhk hx0234
    S4 = J4' Φfh hx0134

    S3 : ΦV1 ∙ refl ≡ refl ∙ ΦV4
    S3 =
        ap (λ X' → (φ014 ∙ X') ∙ refl) (ap₂-r (n z x d) {b = Fk} Φgf-h)
      ∙ whRL (λ v → n z x d v Fk) φ014 hx1234
      ∙ ap (λ X' → refl ∙ (φ014 ∙ X')) (sym (ap₂-r (n z x d) {b = Fk} Φg-fh))

    S5 : ΦV5 ∙ refl ≡ refl ∙ ΦV3
    S5 =
        ap (λ X' → (φ034 ∙ X') ∙ refl) (ap₂-l (n z b d) {a = Fg} Φfh-k)
      ∙ whRL (n z b d Fg) φ034 hx0123
      ∙ ap (λ X' → refl ∙ (φ034 ∙ X')) (sym (ap₂-l (n z b d) {a = Fg} Φf-hk))

    CL = paste FX {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3} {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} S1 S2

    CR = paste FX {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3} {A₁ = refl} {A₂ = A4 ∙ refl} {B₁ = refl} {B₂ = refl}
               S3 (paste FX {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3} {A₁ = A4} {A₂ = refl} {B₁ = refl} {B₂ = refl} S4 S5)

    J₄B : Set
    J₄B = CL ∙ ap (λ Q → ap FX Q ∙ ΦV3) π ≡ CR

  -- The hexagon on the middle pair, transported along A1, A4 and π.
  hT2 : {z a b d : Ob} {X : Set} (FX : X → Fam P z d) {v₁ v₂ v₃ : X}
        (A1 : v₁ ≡ v₂) (A2 : v₂ ≡ v₃) (A4 : v₁ ≡ v₃) (π : A1 ∙ A2 ≡ A4 ∙ refl)
        {Fhk : Fam P z a} {Fgf : Fam P a d} {Ffhk : Fam P z b} (Fg : Fam P b d) (Ff : Fam P a b)
        {φ024 : FX v₂ ≡ n z a d Fgf Fhk} {φ234 : Fgf ≡ n a b d Fg Ff}
        {φ034 : FX v₃ ≡ n z b d Fg Ffhk} {φ023 : Ffhk ≡ n z a b Ff Fhk}
      → HexB FX A2 Fg Ff Fhk φ024 φ234 φ034 φ023
      → HexT P Fg Ff Fhk (φT FX A1 φ024) φ234 (φT FX A4 φ034) φ023
  hT2 FX refl .refl refl refl Fg Ff h = h

  thmB : {z x a b d : Ob}
         (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
         (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d) (Ffhk : Fam P z b) (Fgfh : Fam P x d)
         {X : Set} (FX : X → Fam P z d) {v₁ v₂ v₃ : X}
         (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
         (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ023 : Ffhk ≡ n z a b Ff Fhk)
         (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ134 : Fgfh ≡ n x b d Fg Ffh)
         (φ014 : FX v₁ ≡ n z x d Fgfh Fk) (φ024 : FX v₂ ≡ n z a d Fgf Fhk) (φ034 : FX v₃ ≡ n z b d Fg Ffhk)
         (A1 : v₁ ≡ v₂) (A2 : v₂ ≡ v₃) (A4 : v₁ ≡ v₃) (π : A1 ∙ A2 ≡ A4 ∙ refl)
         (hx0123 : HexT P Ff Fh Fk φ013 φ123 φ023 φ012) (hx1234 : HexT P Fg Ff Fh φ124 φ234 φ134 φ123)
         (hx0124 : HexB FX A1 Fgf Fh Fk φ014 φ124 φ024 φ012) (hx0134 : HexB FX A4 Fg Ffh Fk φ014 φ134 φ034 φ013)
         (hx0234 : HexB FX A2 Fg Ff Fhk φ024 φ234 φ034 φ023)
       → DefsB.J₄B Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh FX φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
                   A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234
       ≃ Defs.J₄L P Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh (FX v₁) φ012 φ123 φ234 φ013 φ023 φ124 φ134
                  φ014 (φT FX A1 φ024) (φT FX A4 φ034)
                  hx0123 hx1234
                  (hT FX A1 Fgf Fh Fk {o = φ014} {in1 = φ124} {rhs = φ024} {in2 = φ012} hx0124)
                  (hT FX A4 Fg Ffh Fk {o = φ014} {in1 = φ134} {rhs = φ034} {in2 = φ013} hx0134)
                  (hT2 FX A1 A2 A4 π Fg Ff {φ024 = φ024} {φ234 = φ234} {φ034 = φ034} {φ023 = φ023} hx0234)
  thmB Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh FX {v₁} φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
       refl .(refl ∙ refl) refl refl hx0123 hx1234 hx0124 hx0134 hx0234 =
      pre∙ (sym (ap (λ X' → X' ∙ refl) CL≡)) ● post∙ CR≡
    where
      module B = DefsB Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh FX φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
                       refl (refl ∙ refl) refl refl hx0123 hx1234 hx0124 hx0134 hx0234
      module D = Defs P Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh (FX v₁) φ012 φ123 φ234 φ013 φ023 φ124 φ134
                      φ014 φ024 φ034 hx0123 hx1234 hx0124 hx0134 hx0234
      J1≡ : {u : Fam P _ _} (Q : Fgf ≡ u) (t : _) → B.J1 Q t ≡ D.J1 Q t
      J1≡ refl t = refl
      J2≡ : {w : Fam P _ _} (Q : Fhk ≡ w) (t : _) → B.J2 Q t ≡ D.J2 Q t
      J2≡ refl t = refl
      J4≡ : {v : Fam P _ _} (Q : Ffh ≡ v) (t : _) → B.J4' Q t ≡ D.J4' Q t
      J4≡ refl t = refl
      CL≡ : B.CL ≡ D.CL
      CL≡ = ap₂ (λ s₁ s₂ → paste FX {Φa = B.ΦV1} {Φb = B.ΦV2} {Φc = B.ΦV3}
                                 {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} s₁ s₂)
                (J1≡ B.Φgf hx0124) (J2≡ B.Φhk hx0234)
      CR≡ : B.CR ≡ D.CR
      CR≡ = ap (λ s → paste FX {Φa = B.ΦV1} {Φb = B.ΦV4} {Φc = B.ΦV3}
                            {A₁ = refl} {A₂ = refl ∙ refl} {B₁ = refl} {B₂ = refl} B.S3
                            (paste FX {Φa = B.ΦV4} {Φb = B.ΦV5} {Φc = B.ΦV3}
                                   {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} s B.S5))
               (J4≡ B.Φfh hx0134)

  ----------------------------------------------------------------------
  -- First stage: the source types of the flag, with the whiskered paths.

  module DefsA {z x a b d : Ob}
    (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
    (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d)
    {X Y Zt : Set} (FX : X → Fam P z d) (FY : Y → Fam P x d) (FZ : Zt → Fam P z b)
    (mk : Y → X) (mg : Zt → X) {y₁ y₂ : Y} {t₁ t₂ : Zt} {x₂ : X}
    (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
    (φk : (u : Y) → FX (mk u) ≡ n z x d (FY u) Fk) (φg : (u : Zt) → FX (mg u) ≡ n z b d Fg (FZ u))
    (φ124 : FY y₁ ≡ n x a d Fgf Fh) (φ134 : FY y₂ ≡ n x b d Fg Ffh)
    (φ013 : FZ t₁ ≡ n z x b Ffh Fk) (φ023 : FZ t₂ ≡ n z a b Ff Fhk)
    (φ024 : FX x₂ ≡ n z a d Fgf Fhk)
    (A3 : y₁ ≡ y₂) (A5 : t₁ ≡ t₂) (A1 : mk y₁ ≡ x₂) (A2 : x₂ ≡ mg t₂) (A4 : mk y₂ ≡ mg t₁)
    (π : A1 ∙ A2 ≡ ap mk A3 ∙ (A4 ∙ ap mg A5))
    (hx0123 : HexB FZ A5 Ff Fh Fk φ013 φ123 φ023 φ012)
    (hx1234 : HexB FY A3 Fg Ff Fh φ124 φ234 φ134 φ123)
    (hx0124 : HexB FX A1 Fgf Fh Fk (φk y₁) φ124 φ024 φ012)
    (hx0134 : HexB FX A4 Fg Ffh Fk (φk y₂) φ134 (φg t₁) φ013)
    (hx0234 : HexB FX A2 Fg Ff Fhk φ024 φ234 (φg t₂) φ023)
    where

    Φgf   = φ234 ∙ ap₂ (n a b d) (refl {x = Fg}) (refl {x = Ff})
    Φgf-h = φ124 ∙ ap₂ (n x a d) Φgf (refl {x = Fh})
    ΦV1   = φk y₁ ∙ ap₂ (n z x d) Φgf-h (refl {x = Fk})
    Φhk   = φ012 ∙ ap₂ (n z x a) (refl {x = Fh}) (refl {x = Fk})
    ΦV2   = φ024 ∙ ap₂ (n z a d) Φgf Φhk
    Φf-hk = φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) Φhk
    ΦV3   = φg t₂ ∙ ap₂ (n z b d) (refl {x = Fg}) Φf-hk
    Φfh   = φ123 ∙ ap₂ (n x a b) (refl {x = Ff}) (refl {x = Fh})
    Φg-fh = φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) Φfh
    ΦV4   = φk y₂ ∙ ap₂ (n z x d) Φg-fh (refl {x = Fk})
    Φfh-k = φ013 ∙ ap₂ (n z x b) Φfh (refl {x = Fk})
    ΦV5   = φg t₁ ∙ ap₂ (n z b d) (refl {x = Fg}) Φfh-k

    J1 : {u : Fam P a d} (Q : Fgf ≡ u)
       → (φk y₁ ∙ ap₂ (n z x d) (φ124 ∙ ap₂ (n x a d) (refl {x = Fgf}) (refl {x = Fh})) (refl {x = Fk})) ∙ refl
         ≡ ap FX A1 ∙ (φ024 ∙ ap₂ (n z a d) (refl {x = Fgf}) Φhk)
       → (φk y₁ ∙ ap₂ (n z x d) (φ124 ∙ ap₂ (n x a d) Q (refl {x = Fh})) (refl {x = Fk})) ∙ refl
         ≡ ap FX A1 ∙ (φ024 ∙ ap₂ (n z a d) Q Φhk)
    J1 refl t = t

    J2 : {w : Fam P z a} (Q : Fhk ≡ w)
       → (φ024 ∙ ap₂ (n z a d) Φgf (refl {x = Fhk})) ∙ refl
         ≡ ap FX A2 ∙ (φg t₂ ∙ ap₂ (n z b d) (refl {x = Fg}) (φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) (refl {x = Fhk})))
       → (φ024 ∙ ap₂ (n z a d) Φgf Q) ∙ refl
         ≡ ap FX A2 ∙ (φg t₂ ∙ ap₂ (n z b d) (refl {x = Fg}) (φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) Q))
    J2 refl t = t

    J4' : {v : Fam P x b} (R : Ffh ≡ v)
        → (φk y₂ ∙ ap₂ (n z x d) (φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) (refl {x = Ffh})) (refl {x = Fk})) ∙ refl
          ≡ ap FX A4 ∙ (φg t₁ ∙ ap₂ (n z b d) (refl {x = Fg}) (φ013 ∙ ap₂ (n z x b) (refl {x = Ffh}) (refl {x = Fk})))
        → (φk y₂ ∙ ap₂ (n z x d) (φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) R) (refl {x = Fk})) ∙ refl
          ≡ ap FX A4 ∙ (φg t₁ ∙ ap₂ (n z b d) (refl {x = Fg}) (φ013 ∙ ap₂ (n z x b) R (refl {x = Fk})))
    J4' refl t = t

    S1 = J1 Φgf hx0124
    S2 = J2 Φhk hx0234
    S4 = J4' Φfh hx0134

    S3 : ΦV1 ∙ refl ≡ ap FX (ap mk A3) ∙ ΦV4
    S3 =
        ap (λ X' → (φk y₁ ∙ X') ∙ refl) (ap₂-r (n z x d) {b = Fk} Φgf-h)
      ∙ whR FY FX mk (λ v → n z x d v Fk) φk Φgf-h refl A3 Φg-fh hx1234
      ∙ ap (λ X' → ap FX (ap mk A3) ∙ (φk y₂ ∙ X')) (sym (ap₂-r (n z x d) {b = Fk} Φg-fh))

    S5 : ΦV5 ∙ refl ≡ ap FX (ap mg A5) ∙ ΦV3
    S5 =
        ap (λ X' → (φg t₁ ∙ X') ∙ refl) (ap₂-l (n z b d) {a = Fg} Φfh-k)
      ∙ whR FZ FX mg (n z b d Fg) φg Φfh-k refl A5 Φf-hk hx0123
      ∙ ap (λ X' → ap FX (ap mg A5) ∙ (φg t₂ ∙ X')) (sym (ap₂-l (n z b d) {a = Fg} Φf-hk))

    CL = paste FX {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3} {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} S1 S2

    CR = paste FX {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3} {A₁ = ap mk A3} {A₂ = A4 ∙ ap mg A5} {B₁ = refl} {B₂ = refl}
               S3 (paste FX {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3} {A₁ = A4} {A₂ = ap mg A5} {B₁ = refl} {B₂ = refl} S4 S5)

    J₄A : Set
    J₄A = CL ∙ ap (λ Q → ap FX Q ∙ ΦV3) π ≡ CR

  -- Transport of the remaining data along A3 and A5.
  πT : {X Y Zt : Set} (mk : Y → X) (mg : Zt → X) {y₁ y₂ : Y} {t₁ t₂ : Zt} {x₂ : X}
       (A3 : y₁ ≡ y₂) (A5 : t₁ ≡ t₂) (A1 : mk y₁ ≡ x₂) (A2 : x₂ ≡ mg t₂) (A4 : mk y₂ ≡ mg t₁)
     → A1 ∙ A2 ≡ ap mk A3 ∙ (A4 ∙ ap mg A5) → A1 ∙ pT mg A5 A2 ≡ φT mk A3 A4 ∙ refl
  πT mk mg refl refl A1 A2 A4 π = π

  hT3 : {z x b d : Ob} {X Y : Set} (FX : X → Fam P z d) (FY : Y → Fam P x d) (mk : Y → X)
        {Fk : Fam P z x} {Fg : Fam P b d} {Ffh : Fam P x b} {Ffhk : Fam P z b} {v : X}
        (φk : (u : Y) → FX (mk u) ≡ n z x d (FY u) Fk)
        {y₁ y₂ : Y} (A3 : y₁ ≡ y₂) (A4 : mk y₂ ≡ v)
        {φ134 : FY y₂ ≡ n x b d Fg Ffh} {φ034 : FX v ≡ n z b d Fg Ffhk} {φ013 : Ffhk ≡ n z x b Ffh Fk}
      → HexB FX A4 Fg Ffh Fk (φk y₂) φ134 φ034 φ013
      → HexB FX (φT mk A3 A4) Fg Ffh Fk (φk y₁) (φT FY A3 φ134) φ034 φ013
  hT3 FX FY mk φk refl A4 h = h

  hT5 : {z a b d : Ob} {X Zt : Set} (FX : X → Fam P z d) (FZ : Zt → Fam P z b) (mg : Zt → X)
        {Fhk : Fam P z a} {Fgf : Fam P a d} {Fg : Fam P b d} {Ff : Fam P a b}
        (φg : (u : Zt) → FX (mg u) ≡ n z b d Fg (FZ u))
        {t₁ t₂ : Zt} (A5 : t₁ ≡ t₂) {x₂ : X} (A2 : x₂ ≡ mg t₂)
        {φ024 : FX x₂ ≡ n z a d Fgf Fhk} {φ234 : Fgf ≡ n a b d Fg Ff} {φ023 : FZ t₂ ≡ n z a b Ff Fhk}
      → HexB FX A2 Fg Ff Fhk φ024 φ234 (φg t₂) φ023
      → HexB FX (pT mg A5 A2) Fg Ff Fhk φ024 φ234 (φg t₁) (φT FZ A5 φ023)
  hT5 FX FZ mg φg refl A2 h = h

  thmA : {z x a b d : Ob}
         (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
         (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d)
         {X Y Zt : Set} (FX : X → Fam P z d) (FY : Y → Fam P x d) (FZ : Zt → Fam P z b)
         (mk : Y → X) (mg : Zt → X) {y₁ y₂ : Y} {t₁ t₂ : Zt} {x₂ : X}
         (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
         (φk : (u : Y) → FX (mk u) ≡ n z x d (FY u) Fk) (φg : (u : Zt) → FX (mg u) ≡ n z b d Fg (FZ u))
         (φ124 : FY y₁ ≡ n x a d Fgf Fh) (φ134 : FY y₂ ≡ n x b d Fg Ffh)
         (φ013 : FZ t₁ ≡ n z x b Ffh Fk) (φ023 : FZ t₂ ≡ n z a b Ff Fhk)
         (φ024 : FX x₂ ≡ n z a d Fgf Fhk)
         (A3 : y₁ ≡ y₂) (A5 : t₁ ≡ t₂) (A1 : mk y₁ ≡ x₂) (A2 : x₂ ≡ mg t₂) (A4 : mk y₂ ≡ mg t₁)
         (π : A1 ∙ A2 ≡ ap mk A3 ∙ (A4 ∙ ap mg A5))
         (hx0123 : HexB FZ A5 Ff Fh Fk φ013 φ123 φ023 φ012)
         (hx1234 : HexB FY A3 Fg Ff Fh φ124 φ234 φ134 φ123)
         (hx0124 : HexB FX A1 Fgf Fh Fk (φk y₁) φ124 φ024 φ012)
         (hx0134 : HexB FX A4 Fg Ffh Fk (φk y₂) φ134 (φg t₁) φ013)
         (hx0234 : HexB FX A2 Fg Ff Fhk φ024 φ234 (φg t₂) φ023)
       → DefsA.J₄A Fk Fh Ff Fg Fhk Ffh Fgf FX FY FZ mk mg φ012 φ123 φ234 φk φg φ124 φ134 φ013 φ023 φ024
                   A3 A5 A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234
       ≃ DefsB.J₄B Fk Fh Ff Fg Fhk Ffh Fgf (FZ t₁) (FY y₁) FX φ012 φ123 φ234 φ013 (φT FZ A5 φ023)
                   φ124 (φT FY A3 φ134) (φk y₁) φ024 (φg t₁)
                   A1 (pT mg A5 A2) (φT mk A3 A4) (πT mk mg A3 A5 A1 A2 A4 π)
                   (hT FZ A5 Ff Fh Fk {o = φ013} {in1 = φ123} {rhs = φ023} {in2 = φ012} hx0123)
                   (hT FY A3 Fg Ff Fh {o = φ124} {in1 = φ234} {rhs = φ134} {in2 = φ123} hx1234)
                   hx0124
                   (hT3 FX FY mk {Fk = Fk} {Fg = Fg} {Ffh = Ffh} {Ffhk = FZ t₁} {v = mg t₁} φk A3 A4
                        {φ134 = φ134} {φ034 = φg t₁} {φ013 = φ013} hx0134)
                   (hT5 FX FZ mg {Fhk = Fhk} {Fgf = Fgf} {Fg = Fg} {Ff = Ff} φg A5 A2
                        {φ024 = φ024} {φ234 = φ234} {φ023 = φ023} hx0234)
  thmA Fk Fh Ff Fg Fhk Ffh Fgf FX FY FZ mk mg {y₁} {.y₁} {t₁} {.t₁} φ012 φ123 φ234 φk φg φ124 φ134 φ013 φ023 φ024
       refl refl A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234 =
      pre∙ (sym (ap (λ X' → X' ∙ ap (λ Q → ap FX Q ∙ A.ΦV3) π) CL≡)) ● post∙ CR≡
    where
      module A = DefsA Fk Fh Ff Fg Fhk Ffh Fgf FX FY FZ mk mg φ012 φ123 φ234 φk φg φ124 φ134 φ013 φ023 φ024
                       refl refl A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234
      module B = DefsB Fk Fh Ff Fg Fhk Ffh Fgf (FZ t₁) (FY y₁) FX φ012 φ123 φ234 φ013 φ023
                       φ124 φ134 (φk y₁) φ024 (φg t₁) A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234
      J1≡ : {u : Fam P _ _} (Q : Fgf ≡ u) (t : _) → A.J1 Q t ≡ B.J1 Q t
      J1≡ refl t = refl
      J2≡ : {w : Fam P _ _} (Q : Fhk ≡ w) (t : _) → A.J2 Q t ≡ B.J2 Q t
      J2≡ refl t = refl
      J4≡ : {v : Fam P _ _} (Q : Ffh ≡ v) (t : _) → A.J4' Q t ≡ B.J4' Q t
      J4≡ refl t = refl
      CL≡ : A.CL ≡ B.CL
      CL≡ = ap₂ (λ s₁ s₂ → paste FX {Φa = A.ΦV1} {Φb = A.ΦV2} {Φc = A.ΦV3}
                                 {A₁ = A1} {A₂ = A2} {B₁ = refl} {B₂ = refl} s₁ s₂)
                (J1≡ A.Φgf hx0124) (J2≡ A.Φhk hx0234)
      CR≡ : A.CR ≡ B.CR
      CR≡ = ap (λ s → paste FX {Φa = A.ΦV1} {Φb = A.ΦV4} {Φc = A.ΦV3}
                            {A₁ = refl} {A₂ = A4 ∙ refl} {B₁ = refl} {B₂ = refl} A.S3
                            (paste FX {Φa = A.ΦV4} {Φb = A.ΦV5} {Φc = A.ΦV3}
                                   {A₁ = A4} {A₂ = refl} {B₁ = refl} {B₂ = refl} s A.S5))
               (J4≡ A.Φfh hx0134)

  ----------------------------------------------------------------------
  -- Any source.

  -- The codomain of an equivalence.
  Cod : {A : Set} {B : Set} → A ≃ B → Set
  Cod {B = B} _ = B

  module Gen {H : Graph} (F : GMap H (Fam P)) (m : Comp H)
             (φ : isFunctor F m (famcomp P)) (α : Assoc m)
             (hx : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

    module At (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) where
      private
        module R = Args F m n φ α (reflA P) hx a b d x z g f h k
      gf = m a b d g f
      fh = m x a b f h
      hk = m z x a h k

      module A = DefsA (F z x k) (F x a h) (F a b f) (F b d g) (F z a hk) (F x b fh) (F a d gf)
                       (F z d) (F x d) (F z b) (λ u → m z x d u k) (m z b d g)
                       {y₁ = m x a d gf h} {y₂ = m x b d g fh} {t₁ = m z x b fh k} {t₂ = m z a b f hk}
                       {x₂ = m z a d gf hk}
                       (φ z x a h k) (φ x a b f h) (φ a b d g f) (λ u → φ z x d u k) (λ u → φ z b d g u)
                       (φ x a d gf h) (φ x b d g fh) (φ z x b fh k) (φ z a b f hk) (φ z a d gf hk)
                       (α a b d g f x h) (α x a b f h z k) (α x a d gf h z k) (α a b d g f z hk)
                       (α x b d g fh z k) (π a b d x g f h z k)
                       (hx x a b z f h k) (hx a b d x g f h) (hx x a d z gf h k)
                       (hx x b d z g fh k) (hx a b d z g f hk)

      J1≡ : {u : Fam P a d} (Q : F a d gf ≡ u) (t : _) → R.J1 Q t ≡ A.J1 Q t
      J1≡ refl t = refl

      J2≡ : {w : Fam P z a} (Q : F z a hk ≡ w) (t : _) → R.J2 Q t ≡ A.J2 Q t
      J2≡ refl t = refl

      J4≡ : {v : Fam P x b} (Q : F x b fh ≡ v) (t : _) → R.J4' Q t ≡ A.J4' Q t
      J4≡ refl t = refl

      CL≡ : R.CL ≡ A.CL
      CL≡ = R.CL-β ∙ ap₂ (λ s₁ s₂ → paste (F z d) {Φa = R.ΦV1} {Φb = R.ΦV2} {Φc = R.ΦV3}
                                             {A₁ = R.A1} {A₂ = R.A2} {B₁ = refl} {B₂ = refl} s₁ s₂)
                         (J1≡ R.Φgf (hx x a d z gf h k)) (J2≡ R.Φhk (hx a b d z g f hk))

      CR≡ : R.CR ≡ A.CR
      CR≡ = R.CR-β ∙ ap (λ s → paste (F z d) {Φa = R.ΦV1} {Φb = R.ΦV4} {Φc = R.ΦV3}
                                     {A₁ = ap (λ u → m z x d u k) R.A3} {A₂ = R.A4 ∙ ap (m z b d g) R.A5}
                                     {B₁ = refl} {B₂ = refl} R.S3
                                     (paste (F z d) {Φa = R.ΦV4} {Φb = R.ΦV5} {Φc = R.ΦV3}
                                            {A₁ = R.A4} {A₂ = ap (m z b d g) R.A5} {B₁ = refl} {B₂ = refl} s R.S5))
                        (J4≡ R.Φfh (hx x b d z g fh k))

      inst : (R.CL ∙ ap (λ Q → ap (F z d) Q ∙ R.ΦV3) (π a b d x g f h z k) ≡ R.CR) ≃ A.J₄A
      inst = pre∙ (sym (ap (λ X' → X' ∙ ap (λ Q → ap (F z d) Q ∙ R.ΦV3) (π a b d x g f h z k)) CL≡)) ● post∙ CR≡

      -- The data, transported along the source cells.
      private
        Fk = F z x k ; Fh = F x a h ; Ff = F a b f ; Fg = F b d g
        Fhk = F z a hk ; Ffh = F x b fh ; Fgf = F a d gf
        mk : H x d → H z d
        mk u = m z x d u k
        mg = m z b d g
        y₁ = m x a d gf h ; t₁ = m z x b fh k
        φk : (u : H x d) → F z d (mk u) ≡ n z x d (F x d u) Fk
        φk u = φ z x d u k
        φg : (u : H z b) → F z d (mg u) ≡ n z b d Fg (F z b u)
        φg u = φ z b d g u
        A3 = α a b d g f x h ; A5 = α x a b f h z k ; A1 = α x a d gf h z k
        A2 = α a b d g f z hk ; A4 = α x b d g fh z k ; πa = π a b d x g f h z k
        φ023B = φT (F z b) A5 (φ z a b f hk)
        φ134B = φT (F x d) A3 (φ x b d g fh)
        A2B = pT mg A5 A2
        A4B = φT mk A3 A4
        πB = πT mk mg A3 A5 A1 A2 A4 πa
        hx0123B = hT (F z b) A5 Ff Fh Fk {o = φ z x b fh k} {in1 = φ x a b f h} {rhs = φ z a b f hk}
                     {in2 = φ z x a h k} (hx x a b z f h k)
        hx1234B = hT (F x d) A3 Fg Ff Fh {o = φ x a d gf h} {in1 = φ a b d g f} {rhs = φ x b d g fh}
                     {in2 = φ x a b f h} (hx a b d x g f h)
        hx0134B = hT3 (F z d) (F x d) mk {Fk = Fk} {Fg = Fg} {Ffh = Ffh} {Ffhk = F z b t₁} {v = mg t₁} φk A3 A4
                      {φ134 = φ x b d g fh} {φ034 = φg t₁} {φ013 = φ z x b fh k} (hx x b d z g fh k)
        hx0234B = hT5 (F z d) (F z b) mg {Fhk = Fhk} {Fgf = Fgf} {Fg = Fg} {Ff = Ff} φg A5 A2
                      {φ024 = φ z a d gf hk} {φ234 = φ a b d g f} {φ023 = φ z a b f hk} (hx a b d z g f hk)

      cubeG = inst
            ● thmA Fk Fh Ff Fg Fhk Ffh Fgf (F z d) (F x d) (F z b) mk mg
                   (φ z x a h k) (φ x a b f h) (φ a b d g f) φk φg
                   (φ x a d gf h) (φ x b d g fh) (φ z x b fh k) (φ z a b f hk) (φ z a d gf hk)
                   A3 A5 A1 A2 A4 πa
                   (hx x a b z f h k) (hx a b d x g f h) (hx x a d z gf h k) (hx x b d z g fh k) (hx a b d z g f hk)
            ● thmB Fk Fh Ff Fg Fhk Ffh Fgf (F z b t₁) (F x d y₁) (F z d)
                   (φ z x a h k) (φ x a b f h) (φ a b d g f) (φ z x b fh k) φ023B
                   (φ x a d gf h) φ134B (φk y₁) (φ z a d gf hk) (φg t₁)
                   A1 A2B A4B πB hx0123B hx1234B (hx x a d z gf h k) hx0134B hx0234B
            ● thm P Fk Fh Ff Fg
                  (φ z x a h k) (φ x a b f h) (φ a b d g f) (φ z x b fh k) (φ x a d gf h) (φk y₁)
                  φ023B hx0123B φ134B hx1234B
                  (φT (F z d) A1 (φ z a d gf hk))
                  (hT (F z d) A1 Fgf Fh Fk {o = φk y₁} {in1 = φ x a d gf h} {rhs = φ z a d gf hk}
                      {in2 = φ z x a h k} (hx x a d z gf h k))
                  (φT (F z d) A4B (φg t₁))
                  (hT (F z d) A4B Fg Ffh Fk {o = φk y₁} {in1 = φ134B} {rhs = φg t₁}
                      {in2 = φ z x b fh k} hx0134B)
                  (hT2 (F z d) A1 A2B A4B πB Fg Ff {φ024 = φ z a d gf hk} {φ234 = φ a b d g f}
                       {φ034 = φg t₁} {φ023 = φ023B} hx0234B)

      -- The cube at this flag, for the transported data.
      Cube : Set
      Cube = Cod cubeG

    -- J₄ with a strict target, along any F out of any source, is the cube
    -- at every point of every flag.
    J₄-cubesG : J₄ F m n φ α (reflA P) hx π (reflP P)
              ≃ ((a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) → At.Cube a b d x g f h z k)
    J₄-cubesG =
      Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
      Π-fib λ z → Π-fib λ k → At.cubeG a b d x g f h z k
