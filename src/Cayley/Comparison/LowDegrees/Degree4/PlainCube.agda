{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The cube that J₄ becomes over a strict target can be stated with data at
-- points only, with no paths between functions.
--
-- Degree4.StrictCube.Defs states the cube for one flag with function-level
-- data (paths and 2-paths of functions).  Here the same cube is stated over
-- pointwise data only: the pointwise functoriality paths H2 φ and the
-- pointwise squares that Instances.FamilyHomsLevel1.HexSq makes of the
-- hexagons (`sqPt`, the same formula), turned into Degree4.CubeLemma's
-- orientation (`PlainP`).  Then
--   plainE : Defs.CubeAll ≃ ((z' : Ob') (y : P z z') → PlainP …)
-- by the same path induction as Degree4.StrictCube.thm.  No function
-- extensionality is used: this is what lets the comparison with the
-- dependent tower use pointwise lower data.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.PlainCube (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level2.Base Ob using (ap₂)
open import Cayley.LowLevels.Level2.Correctness Ob using (H2 ; H2-∙ ; PathPathE)
open import Cayley.Comparison.LowDegrees.Degree4.FlagCube using (CubeT ; CubeT-β)
open import Cayley.Comparison.LowDegrees.Degree4.PointwiseTransport using (φT' ; pT' ; πT' ; hTp ; hT2p ; hT3p ; hT5p)
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA)
open import Cayley.Instances.FamilyHomsLevel1 Ob using (PSq)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource Ob using (φT ; pT ; hT ; hT2 ; hT3 ; hT5 ; πT ; HexB ; module Gen)
open import Cayley.Comparison.LowDegrees.Degree4.StrictCube Ob using (elimU ; HexT ; module Defs ; L-fcL ; L-fcR)

cong∙ : {A : Set ℓ} {a b c : A} {p p' : a ≡ b} {q q' : b ≡ c} → p ≡ p' → q ≡ q' → p ∙ q ≡ p' ∙ q'
cong∙ refl refl = refl

post∙' : {A : Set} {x y z : A} (r : y ≡ z) → (x ≡ y) ≃ (x ≡ z)
post∙' refl = ≃-refl

-- The domain and codomain of an equivalence.
DomT CodT : {A B : Set} → A ≃ B → Set
DomT {A = A} _ = A
CodT {B = B} _ = B

module _ {Ob' : Set} (P : Ob → Ob' → Set) where

  private
    n = famcomp P

  -- The two sides of a hexagon at a point, as in
  -- Instances.FamilyHomsLevel1.HexSq (with the strict associators).
  cl : {i j k l : Ob} {X : Fam P i l} {W : Fam P j l} (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
       (o : X ≡ n i j l W V) (in1 : W ≡ n j k l G F') (z' : Ob') (y : P i z')
     → H2 ((o ∙ ap₂ (n i j l) (in1 ∙ refl) (refl {x = V})) ∙ refl) z' y ≡ H2 o z' y ∙ H2 in1 z' (V z' y)
  cl {i} {j} {k} {l} G F' V o in1 z' y =
      ap (λ Q → H2 Q z' y) (∙-unitʳ (o ∙ ap₂ (n i j l) (in1 ∙ refl) (refl {x = V})))
    ∙ H2-∙ o (ap₂ (n i j l) (in1 ∙ refl) (refl {x = V})) z' y
    ∙ cong∙ {p = H2 o z' y} refl
            (L-fcL P (in1 ∙ refl) V z' y ∙ ap (λ Q → H2 Q z' (V z' y)) (∙-unitʳ in1))

  -- The right side.
  crS : {i j k l : Ob} {X : Fam P i l} {U : Fam P i k} (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
        (rhs : X ≡ n i k l G U) (in2 : U ≡ n i j k F' V) (z' : Ob') (y : P i z')
      → H2 (rhs ∙ ap₂ (n i k l) (refl {x = G}) (in2 ∙ refl)) z' y ≡ H2 rhs z' y ∙ ap (G z') (H2 in2 z' y)
  crS {i} {j} {k} {l} G F' V rhs in2 z' y =
      H2-∙ rhs (ap₂ (n i k l) (refl {x = G}) (in2 ∙ refl)) z' y
    ∙ cong∙ {p = H2 rhs z' y} refl
            (L-fcR P G (in2 ∙ refl) z' y ∙ ap (ap (G z')) (ap (λ Q → H2 Q z' y) (∙-unitʳ in2)))

  -- The pointwise square of a hexagon (HexSq's formula), and the
  -- equivalence it is.  Opaque, like Degree4.FlagCube: comparisons at closed flags
  -- then compare the hexagons and their sides, not the formula.
  opaque
    sqPt : {i j k l : Ob} {X : Fam P i l} {W : Fam P j l} {U : Fam P i k}
           (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
           (o : X ≡ n i j l W V) (in1 : W ≡ n j k l G F') (rhs : X ≡ n i k l G U) (in2 : U ≡ n i j k F' V)
         → HexT P G F' V o in1 rhs in2 → (z' : Ob') (y : P i z')
         → H2 o z' y ∙ H2 in1 z' (V z' y) ≡ H2 rhs z' y ∙ ap (G z') (H2 in2 z' y)
    sqPt G F' V o in1 rhs in2 h z' y =
      fst (pre∙ (sym (cl G F' V o in1 z' y)) ● post∙' (crS G F' V rhs in2 z' y)) (fst PathPathE h z' y)

    sqPt-isEquiv : {i j k l : Ob} {X : Fam P i l} {W : Fam P j l} {U : Fam P i k}
                   (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
                   (o : X ≡ n i j l W V) (in1 : W ≡ n j k l G F') (rhs : X ≡ n i k l G U) (in2 : U ≡ n i j k F' V)
                 → isEquiv {A = HexT P G F' V o in1 rhs in2} (λ h z' y → sqPt G F' V o in1 rhs in2 h z' y)
    sqPt-isEquiv G F' V o in1 rhs in2 =
      snd (PathPathE ● Π-fib (λ z' → Π-fib (λ y →
             pre∙ (sym (cl G F' V o in1 z' y)) ● post∙' (crS G F' V rhs in2 z' y))))

  sqPtE : {i j k l : Ob} {X : Fam P i l} {W : Fam P j l} {U : Fam P i k}
          (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
          (o : X ≡ n i j l W V) (in1 : W ≡ n j k l G F') (rhs : X ≡ n i k l G U) (in2 : U ≡ n i j k F' V)
        → HexT P G F' V o in1 rhs in2
        ≃ ((z' : Ob') (y : P i z') → H2 o z' y ∙ H2 in1 z' (V z' y) ≡ H2 rhs z' y ∙ ap (G z') (H2 in2 z' y))
  sqPtE G F' V o in1 rhs in2 =
    (λ h z' y → sqPt G F' V o in1 rhs in2 h z' y) , sqPt-isEquiv G F' V o in1 rhs in2

  -- A hexagon whose source associator is a path A, at points, by
  -- induction on A: at refl it is sqPtE.
  eqAg : {i j k l : Ob} {X : Set} (FX : X → Fam P i l) {u v : X} (A : u ≡ v)
         (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j) {W : Fam P j l} {U : Fam P i k}
         (o : FX u ≡ n i j l W V) (in1 : W ≡ n j k l G F') (rhs : FX v ≡ n i k l G U) (in2 : U ≡ n i j k F' V)
       → HexB P FX A G F' V o in1 rhs in2
       ≃ ((z' : Ob') (y : P i z')
          → H2 o z' y ∙ H2 in1 z' (V z' y) ≡ ap (λ t → FX t z' y) A ∙ (H2 rhs z' y ∙ ap (G z') (H2 in2 z' y)))
  eqAg FX refl G F' V o in1 rhs in2 = sqPtE G F' V o in1 rhs in2

  sqA : {i j k l : Ob} {X : Set} (FX : X → Fam P i l) {u v : X} (A : u ≡ v)
        (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j) {W : Fam P j l} {U : Fam P i k}
        (o : FX u ≡ n i j l W V) (in1 : W ≡ n j k l G F') (rhs : FX v ≡ n i k l G U) (in2 : U ≡ n i j k F' V)
      → HexB P FX A G F' V o in1 rhs in2 → (z' : Ob') (y : P i z')
      → H2 o z' y ∙ H2 in1 z' (V z' y) ≡ ap (λ t → FX t z' y) A ∙ (H2 rhs z' y ∙ ap (G z') (H2 in2 z' y))
  sqA FX A G F' V o in1 rhs in2 h = fst (eqAg FX A G F' V o in1 rhs in2) h

  ----------------------------------------------------------------------
  -- The cube of one flag over pointwise data.

  module PlainDefs {z x a b d : Ob}
    (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
    (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d)
    (Ffhk : Fam P z b) (Fgfh : Fam P x d) (Fall : Fam P z d)
    (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
    (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ023 : Ffhk ≡ n z a b Ff Fhk)
    (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ134 : Fgfh ≡ n x b d Fg Ffh)
    (φ014 : Fall ≡ n z x d Fgfh Fk) (φ024 : Fall ≡ n z a d Fgf Fhk) (φ034 : Fall ≡ n z b d Fg Ffhk)
    (hx0123 : HexT P Ff Fh Fk φ013 φ123 φ023 φ012) (hx1234 : HexT P Fg Ff Fh φ124 φ234 φ134 φ123)
    (hx0124 : HexT P Fgf Fh Fk φ014 φ124 φ024 φ012) (hx0134 : HexT P Fg Ffh Fk φ014 φ134 φ034 φ013)
    (hx0234 : HexT P Fg Ff Fhk φ024 φ234 φ034 φ023)
    where

    module Pt (z' : Ob') (y : P z z') where
      a' = Fk z' y
      g = Ff z'
      h = Fg z'
      j = Fgf z'
      θ : (β : P a z') → j β ≡ h (g β)
      θ β = H2 φ234 z' β
      p = H2 φ023 z' y
      q = H2 φ034 z' y
      r = H2 φ024 z' y
      p' = H2 φ123 z' a'
      q' = H2 φ134 z' a'
      r' = H2 φ124 z' a'
      u = H2 φ012 z' y
      v = H2 φ013 z' y
      w = H2 φ014 z' y

      σS  = sqPt Fg Ff Fhk φ024 φ234 φ034 φ023 hx0234 z' y
      σR  = sqPt Fgf Fh Fk φ014 φ124 φ024 φ012 hx0124 z' y
      σP  = sqPt Ff Fh Fk φ013 φ123 φ023 φ012 hx0123 z' y
      σQ  = sqPt Fg Ffh Fk φ014 φ134 φ034 φ013 hx0134 z' y
      σS' = sqPt Fg Ff Fh φ124 φ234 φ134 φ123 hx1234 z' a'

      Cube : Set
      Cube = CubeT g h j θ p q r p' q' r' u v w σS σS' σP σQ σR

    CubeAll : Set
    CubeAll = (z' : Ob') (y : P z z') → Pt.Cube z' y

  ----------------------------------------------------------------------
  -- The base point, and the theorem.

  module PBase {z x a b d : Ob} (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d) where

    Fall₀ : Fam P z d
    Fall₀ = n z x d (n x a d (n a b d Fg Ff) Fh) Fk

    module L (σ : _≡_ {A = Fall₀ ≡ Fall₀} refl refl) =
      Defs P Fk Fh Ff Fg (n z x a Fh Fk) (n x a b Ff Fh) (n a b d Fg Ff)
           (n z x b (n x a b Ff Fh) Fk) (n x a d (n a b d Fg Ff) Fh) Fall₀
           refl refl refl refl refl refl refl refl refl refl
           refl refl refl refl σ
    module R (σ : _≡_ {A = Fall₀ ≡ Fall₀} refl refl) =
      PlainDefs Fk Fh Ff Fg (n z x a Fh Fk) (n x a b Ff Fh) (n a b d Fg Ff)
           (n z x b (n x a b Ff Fh) Fk) (n x a d (n a b d Fg Ff) Fh) Fall₀
           refl refl refl refl refl refl refl refl refl refl
           refl refl refl refl σ

    private
      k : {G G' : Fam P z d} {Φ Ψ : G ≡ G'} (ρ : Φ ≡ Ψ) (z' : Ob') (y : P z z')
        → fst PathPathE ρ z' y ≡ ap (λ s → H2 s z' y) ρ
      k refl z' y = refl

    opaque
      unfolding sqPt
      baseE : (σ : _≡_ {A = Fall₀ ≡ Fall₀} refl refl) → L.CubeAll σ ≃ R.CubeAll σ
      baseE σ = Π-fib (λ z' → Π-fib (λ y →
          pre∙ (sym (∙-unitʳ _))
        ● pre∙ (ap sym (k σ z' y))
        ● ≃-sym (trE (λ X → X) (CubeT-β _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _))))

  plainE : {z x a b d : Ob} (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
           {Fhk : Fam P z a} {Ffh : Fam P x b} {Fgf : Fam P a d}
           {Ffhk : Fam P z b} {Fgfh : Fam P x d} {Fall : Fam P z d}
           (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
           (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ014 : Fall ≡ n z x d Fgfh Fk)
         → (φ023 : Ffhk ≡ n z a b Ff Fhk) (hx0123 : HexT P Ff Fh Fk φ013 φ123 φ023 φ012)
         → (φ134 : Fgfh ≡ n x b d Fg Ffh) (hx1234 : HexT P Fg Ff Fh φ124 φ234 φ134 φ123)
         → (φ024 : Fall ≡ n z a d Fgf Fhk) (hx0124 : HexT P Fgf Fh Fk φ014 φ124 φ024 φ012)
         → (φ034 : Fall ≡ n z b d Fg Ffhk) (hx0134 : HexT P Fg Ffh Fk φ014 φ134 φ034 φ013)
         → (hx0234 : HexT P Fg Ff Fhk φ024 φ234 φ034 φ023)
         → Defs.CubeAll P Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh Fall φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
                          hx0123 hx1234 hx0124 hx0134 hx0234
         ≃ PlainDefs.CubeAll Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh Fall φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
                             hx0123 hx1234 hx0124 hx0134 hx0234
  plainE Fk Fh Ff Fg refl refl refl refl refl refl = elimU (elimU (elimU (elimU (PBase.baseE Fk Fh Ff Fg))))

  ----------------------------------------------------------------------
  -- Transported data.  Degree4.StrictCubeAnySource transports the data of a
  -- flag along the source cells at the level of functions (φT, hT, …); here
  -- the same is done at points (Degree4.FlagCube's φT', hTp, …) to the
  -- pointwise data (H2 of the functoriality paths, sqA of the hexagons).  The
  -- two cubes agree, by the same two-stage path induction as
  -- Degree4.StrictCubeAnySource.thmA/thmB.

  -- Second stage: one source type, three composites, related by π.
  ptB : {z x a b d : Ob}
        (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
        (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d) (Ffhk : Fam P z b) (Fgfh : Fam P x d)
        {X : Set} (FX : X → Fam P z d) {v₁ v₂ v₃ : X}
        (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
        (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ023 : Ffhk ≡ n z a b Ff Fhk)
        (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ134 : Fgfh ≡ n x b d Fg Ffh)
        (φ014 : FX v₁ ≡ n z x d Fgfh Fk) (φ024 : FX v₂ ≡ n z a d Fgf Fhk) (φ034 : FX v₃ ≡ n z b d Fg Ffhk)
        (A1 : v₁ ≡ v₂) (A2 : v₂ ≡ v₃) (A4 : v₁ ≡ v₃) (π : A1 ∙ A2 ≡ A4 ∙ refl)
        (hx0123 : HexT P Ff Fh Fk φ013 φ123 φ023 φ012) (hx1234 : HexT P Fg Ff Fh φ124 φ234 φ134 φ123)
        (hx0124 : HexB P FX A1 Fgf Fh Fk φ014 φ124 φ024 φ012) (hx0134 : HexB P FX A4 Fg Ffh Fk φ014 φ134 φ034 φ013)
        (hx0234 : HexB P FX A2 Fg Ff Fhk φ024 φ234 φ034 φ023)
        (z' : Ob') (y : P z z')
      → PlainDefs.Pt.Cube Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh (FX v₁) φ012 φ123 φ234 φ013 φ023 φ124 φ134
                          φ014 (φT FX A1 φ024) (φT FX A4 φ034)
                          hx0123 hx1234
                          (hT P FX A1 Fgf Fh Fk {o = φ014} {in1 = φ124} {rhs = φ024} {in2 = φ012} hx0124)
                          (hT P FX A4 Fg Ffh Fk {o = φ014} {in1 = φ134} {rhs = φ034} {in2 = φ013} hx0134)
                          (hT2 P FX A1 A2 A4 π Fg Ff {φ024 = φ024} {φ234 = φ234} {φ034 = φ034} {φ023 = φ023} hx0234)
                          z' y
      ≃ CubeT (Ff z') (Fg z') (Fgf z') (λ β → H2 φ234 z' β)
               (H2 φ023 z' y) (φT' (λ t → FX t z' y) A4 (H2 φ034 z' y)) (φT' (λ t → FX t z' y) A1 (H2 φ024 z' y))
               (H2 φ123 z' (Fk z' y)) (H2 φ134 z' (Fk z' y)) (H2 φ124 z' (Fk z' y))
               (H2 φ012 z' y) (H2 φ013 z' y) (H2 φ014 z' y)
               (hT2p (λ t → FX t z' y) A1 A2 A4 π (H2 φ024 z' y) (H2 φ234 z' (Fhk z' y)) (H2 φ034 z' y)
                     (ap (Fg z') (H2 φ023 z' y)) (sqA FX A2 Fg Ff Fhk φ024 φ234 φ034 φ023 hx0234 z' y))
               (sqPt Fg Ff Fh φ124 φ234 φ134 φ123 hx1234 z' (Fk z' y))
               (sqPt Ff Fh Fk φ013 φ123 φ023 φ012 hx0123 z' y)
               (hTp (λ t → FX t z' y) A4 (H2 φ014 z' y) (H2 φ134 z' (Fk z' y)) (H2 φ034 z' y)
                    (ap (Fg z') (H2 φ013 z' y)) (sqA FX A4 Fg Ffh Fk φ014 φ134 φ034 φ013 hx0134 z' y))
               (hTp (λ t → FX t z' y) A1 (H2 φ014 z' y) (H2 φ124 z' (Fk z' y)) (H2 φ024 z' y)
                    (ap (Fgf z') (H2 φ012 z' y)) (sqA FX A1 Fgf Fh Fk φ014 φ124 φ024 φ012 hx0124 z' y))
  ptB Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh FX φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
      refl .refl refl refl hx0123 hx1234 hx0124 hx0134 hx0234 z' y = ≃-refl

  -- First stage: the three source types of a flag and the whiskering
  -- maps. The pointwise transported cube, as a function of the data.
  RHSA : {z x a b d : Ob}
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
        (hx0123 : HexB P FZ A5 Ff Fh Fk φ013 φ123 φ023 φ012)
        (hx1234 : HexB P FY A3 Fg Ff Fh φ124 φ234 φ134 φ123)
        (hx0124 : HexB P FX A1 Fgf Fh Fk (φk y₁) φ124 φ024 φ012)
        (hx0134 : HexB P FX A4 Fg Ffh Fk (φk y₂) φ134 (φg t₁) φ013)
        (hx0234 : HexB P FX A2 Fg Ff Fhk φ024 φ234 (φg t₂) φ023)
        (z' : Ob') (y : P z z')
      → Set
  RHSA Fk Fh Ff Fg Fhk Ffh Fgf FX FY FZ mk mg {y₁} {y₂} {t₁} {t₂} {x₂} φ012 φ123 φ234 φk φg φ124 φ134 φ013 φ023 φ024 A3 A5 A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234 z' y =
    CubeT (Ff z') (Fg z') (Fgf z') (λ β → H2 φ234 z' β)
      (φT' (λ t → FZ t z' y) A5 (H2 φ023 z' y))
      (φT' (λ t → FX t z' y) (φT' mk A3 A4) (H2 (φg t₁) z' y))
      (φT' (λ t → FX t z' y) A1 (H2 φ024 z' y))
      (H2 φ123 z' (Fk z' y))
      (φT' (λ t → FY t z' (Fk z' y)) A3 (H2 φ134 z' (Fk z' y)))
      (H2 φ124 z' (Fk z' y))
      (H2 φ012 z' y) (H2 φ013 z' y) (H2 (φk y₁) z' y)
      (hT2p (λ t → FX t z' y) A1 (pT' mg A5 A2) (φT' mk A3 A4) (πT' mk mg A3 A5 A1 A2 A4 π)
            (H2 φ024 z' y) (H2 φ234 z' (Fhk z' y)) (H2 (φg t₁) z' y)
            (ap (Fg z') (φT' (λ t → FZ t z' y) A5 (H2 φ023 z' y)))
            (hT5p (λ t → FX t z' y) mg (λ t → FZ t z' y) (Fg z') (λ u → H2 (φg u) z' y) A5 A2
                  (H2 φ024 z' y) (H2 φ234 z' (Fhk z' y)) (H2 φ023 z' y)
                  (sqA FX A2 Fg Ff Fhk φ024 φ234 (φg t₂) φ023 hx0234 z' y)))
      (hTp (λ t → FY t z' (Fk z' y)) A3 (H2 φ124 z' (Fk z' y)) (H2 φ234 z' (Fh z' (Fk z' y)))
           (H2 φ134 z' (Fk z' y)) (ap (Fg z') (H2 φ123 z' (Fk z' y)))
           (sqA FY A3 Fg Ff Fh φ124 φ234 φ134 φ123 hx1234 z' (Fk z' y)))
      (hTp (λ t → FZ t z' y) A5 (H2 φ013 z' y) (H2 φ123 z' (Fk z' y)) (H2 φ023 z' y) (ap (Ff z') (H2 φ012 z' y))
           (sqA FZ A5 Ff Fh Fk φ013 φ123 φ023 φ012 hx0123 z' y))
      (hTp (λ t → FX t z' y) (φT' mk A3 A4) (H2 (φk y₁) z' y) (φT' (λ u → FY u z' (Fk z' y)) A3 (H2 φ134 z' (Fk z' y)))
           (H2 (φg t₁) z' y) (ap (Fg z') (H2 φ013 z' y))
           (hT3p (λ t → FX t z' y) mk (λ u → FY u z' (Fk z' y)) (λ u → H2 (φk u) z' y) A3 A4
                 (H2 φ134 z' (Fk z' y)) (H2 (φg t₁) z' y) (ap (Fg z') (H2 φ013 z' y))
                 (sqA FX A4 Fg Ffh Fk (φk y₂) φ134 (φg t₁) φ013 hx0134 z' y)))
      (hTp (λ t → FX t z' y) A1 (H2 (φk y₁) z' y) (H2 φ124 z' (Fk z' y)) (H2 φ024 z' y) (ap (Fgf z') (H2 φ012 z' y))
           (sqA FX A1 Fgf Fh Fk (φk y₁) φ124 φ024 φ012 hx0124 z' y))

  ptA : {z x a b d : Ob}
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
        (hx0123 : HexB P FZ A5 Ff Fh Fk φ013 φ123 φ023 φ012)
        (hx1234 : HexB P FY A3 Fg Ff Fh φ124 φ234 φ134 φ123)
        (hx0124 : HexB P FX A1 Fgf Fh Fk (φk y₁) φ124 φ024 φ012)
        (hx0134 : HexB P FX A4 Fg Ffh Fk (φk y₂) φ134 (φg t₁) φ013)
        (hx0234 : HexB P FX A2 Fg Ff Fhk φ024 φ234 (φg t₂) φ023)
        (z' : Ob') (y : P z z')
      → PlainDefs.Pt.Cube Fk Fh Ff Fg Fhk Ffh Fgf (FZ t₁) (FY y₁) (FX (mk y₁))
          φ012 φ123 φ234 φ013 (φT FZ A5 φ023) φ124 (φT FY A3 φ134) (φk y₁)
          (φT FX A1 φ024) (φT FX (φT mk A3 A4) (φg t₁))
          (hT P FZ A5 Ff Fh Fk {o = φ013} {in1 = φ123} {rhs = φ023} {in2 = φ012} hx0123)
          (hT P FY A3 Fg Ff Fh {o = φ124} {in1 = φ234} {rhs = φ134} {in2 = φ123} hx1234)
          (hT P FX A1 Fgf Fh Fk {o = φk y₁} {in1 = φ124} {rhs = φ024} {in2 = φ012} hx0124)
          (hT P FX (φT mk A3 A4) Fg Ffh Fk {o = φk y₁} {in1 = φT FY A3 φ134} {rhs = φg t₁} {in2 = φ013}
              (hT3 P FX FY mk {Fk = Fk} {Fg = Fg} {Ffh = Ffh} {Ffhk = FZ t₁} {v = mg t₁} φk A3 A4
                   {φ134 = φ134} {φ034 = φg t₁} {φ013 = φ013} hx0134))
          (hT2 P FX A1 (pT mg A5 A2) (φT mk A3 A4) (πT P mk mg A3 A5 A1 A2 A4 π) Fg Ff
               {φ024 = φ024} {φ234 = φ234} {φ034 = φg t₁} {φ023 = φT FZ A5 φ023}
               (hT5 P FX FZ mg {Fhk = Fhk} {Fgf = Fgf} {Fg = Fg} {Ff = Ff} φg A5 A2
                    {φ024 = φ024} {φ234 = φ234} {φ023 = φ023} hx0234))
          z' y
      ≃ RHSA Fk Fh Ff Fg Fhk Ffh Fgf FX FY FZ mk mg φ012 φ123 φ234 φk φg φ124 φ134 φ013 φ023 φ024 A3 A5 A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234 z' y
  ptA Fk Fh Ff Fg Fhk Ffh Fgf FX FY FZ mk mg {y₁} {.y₁} {t₁} {.t₁} φ012 φ123 φ234 φk φg φ124 φ134 φ013 φ023 φ024
      refl refl A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234 z' y =
    ptB Fk Fh Ff Fg Fhk Ffh Fgf (FZ t₁) (FY y₁) FX φ012 φ123 φ234 φ013 φ023 φ124 φ134 (φk y₁) φ024 (φg t₁)
        A1 A2 A4 π hx0123 hx1234 hx0124 hx0134 hx0234 z' y

------------------------------------------------------------------------
-- Instances.FamilyHomsLevel1.HexSq, written so that at a strict associator
-- the square at a point is `sqPt` judgmentally.  (HexSq itself uses private
-- copies of the evaluation lemmas, which do not agree with L-fcL and L-fcR
-- judgmentally on neutral paths.)

module _ {H : Graph} {Ob' : Set} {P : Ob → Ob' → Set} (F : GMap H (Fam P))
         (m : Comp H) (φ : isFunctor F m (famcomp P)) (α : Assoc m) where

  private
    fc : Comp (Fam P)
    fc = famcomp P

  HexSqG : Hex' F m fc φ α (reflA P) ≃ PSq F m φ α
  HexSqG =
    Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
      eqAg P (F x d) (α a b d g f x h) (F b d g) (F a b f) (F x a h)
           (φ x a d (m a b d g f) h) (φ a b d g f) (φ x b d g (m x a b f h)) (φ x a b f h)

------------------------------------------------------------------------
-- Any source: Degree4.StrictCubeAnySource's cube at a flag, for the
-- transported data, as the pointwise cube of the same data.  (At a closed
-- flag of a source whose cells compute to refl there, the transported data
-- are the plain data, and the pointwise cube is a cube of plain pointwise
-- data.)

module GenPlain {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
                (φ : isFunctor F m (famcomp P)) (α : Assoc m)
                (hx : Hex' F m (famcomp P) φ α (reflA P)) (π : Pent m α) where

  private
    n = famcomp P

  module At (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) where
    gf = m a b d g f
    fh = m x a b f h
    hk = m z x a h k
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
    πB = πT P mk mg A3 A5 A1 A2 A4 πa
    hx0123B = hT P (F z b) A5 Ff Fh Fk {o = φ z x b fh k} {in1 = φ x a b f h} {rhs = φ z a b f hk}
                 {in2 = φ z x a h k} (hx x a b z f h k)
    hx1234B = hT P (F x d) A3 Fg Ff Fh {o = φ x a d gf h} {in1 = φ a b d g f} {rhs = φ x b d g fh}
                 {in2 = φ x a b f h} (hx a b d x g f h)
    hx0134B = hT3 P (F z d) (F x d) mk {Fk = Fk} {Fg = Fg} {Ffh = Ffh} {Ffhk = F z b t₁} {v = mg t₁} φk A3 A4
                  {φ134 = φ x b d g fh} {φ034 = φg t₁} {φ013 = φ z x b fh k} (hx x b d z g fh k)
    hx0234B = hT5 P (F z d) (F z b) mg {Fhk = Fhk} {Fgf = Fgf} {Fg = Fg} {Ff = Ff} φg A5 A2
                  {φ024 = φ z a d gf hk} {φ234 = φ a b d g f} {φ023 = φ z a b f hk} (hx a b d z g f hk)

    genPlain = plainE P Fk Fh Ff Fg
                (φ z x a h k) (φ x a b f h) (φ a b d g f) (φ z x b fh k) (φ x a d gf h) (φk y₁)
                φ023B hx0123B φ134B hx1234B
                (φT (F z d) A1 (φ z a d gf hk))
                (hT P (F z d) A1 Fgf Fh Fk {o = φk y₁} {in1 = φ x a d gf h} {rhs = φ z a d gf hk}
                    {in2 = φ z x a h k} (hx x a d z gf h k))
                (φT (F z d) A4B (φg t₁))
                (hT P (F z d) A4B Fg Ffh Fk {o = φk y₁} {in1 = φ134B} {rhs = φg t₁}
                    {in2 = φ z x b fh k} hx0134B)
                (hT2 P (F z d) A1 A2B A4B πB Fg Ff {φ024 = φ z a d gf hk} {φ234 = φ a b d g f}
                     {φ034 = φg t₁} {φ023 = φ023B} hx0234B)

    -- The pointwise cube of the transported data.
    Cube : Set
    Cube = Cod genPlain
      where
        Cod : {A B : Set} → A ≃ B → Set
        Cod {B = B} _ = B

  cubeP : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
        → Gen.At.Cube P F m φ α hx π a b d x g f h z k ≃ At.Cube a b d x g f h z k
  cubeP a b d x g f h z k = At.genPlain a b d x g f h z k

  -- The cube at a flag, for the data transported at points.
  module AtT (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x) where
    open At a b d x g f h z k

    Rt : (z' : Ob') (y : P z z') → Set
    Rt = RHSA P Fk Fh Ff Fg Fhk Ffh Fgf (F z d) (F x d) (F z b) mk mg
              (φ z x a h k) (φ x a b f h) (φ a b d g f) φk φg
              (φ x a d gf h) (φ x b d g fh) (φ z x b fh k) (φ z a b f hk) (φ z a d gf hk)
              A3 A5 A1 A2 A4 πa
              (hx x a b z f h k) (hx a b d x g f h) (hx x a d z gf h k) (hx x b d z g fh k) (hx a b d z g f hk)

    ptE : (z' : Ob') (y : P z z') → PlainDefs.Pt.Cube P Fk Fh Ff Fg Fhk Ffh Fgf (F z b t₁) (F x d y₁) (F z d (mk y₁))
            (φ z x a h k) (φ x a b f h) (φ a b d g f) (φ z x b fh k) φ023B (φ x a d gf h) φ134B (φk y₁)
            (φT (F z d) A1 (φ z a d gf hk)) (φT (F z d) A4B (φg t₁))
            hx0123B hx1234B
            (hT P (F z d) A1 Fgf Fh Fk {o = φk y₁} {in1 = φ x a d gf h} {rhs = φ z a d gf hk}
                {in2 = φ z x a h k} (hx x a d z gf h k))
            (hT P (F z d) A4B Fg Ffh Fk {o = φk y₁} {in1 = φ134B} {rhs = φg t₁}
                {in2 = φ z x b fh k} hx0134B)
            (hT2 P (F z d) A1 A2B A4B πB Fg Ff {φ024 = φ z a d gf hk} {φ234 = φ a b d g f}
                 {φ034 = φg t₁} {φ023 = φ023B} hx0234B)
            z' y
          ≃ Rt z' y
    ptE = ptA P Fk Fh Ff Fg Fhk Ffh Fgf (F z d) (F x d) (F z b) mk mg
              (φ z x a h k) (φ x a b f h) (φ a b d g f) φk φg
              (φ x a d gf h) (φ x b d g fh) (φ z x b fh k) (φ z a b f hk) (φ z a d gf hk)
              A3 A5 A1 A2 A4 πa
              (hx x a b z f h k) (hx a b d x g f h) (hx x a d z gf h k) (hx x b d z g fh k) (hx a b d z g f hk)

  cubeT : (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
        → Gen.At.Cube P F m φ α hx π a b d x g f h z k ≃ ((z' : Ob') (y : P z z') → AtT.Rt a b d x g f h z k z' y)
  cubeT a b d x g f h z k = cubeP a b d x g f h z k ● Π-fib (λ z' → Π-fib (λ y → AtT.ptE a b d x g f h z k z' y))
