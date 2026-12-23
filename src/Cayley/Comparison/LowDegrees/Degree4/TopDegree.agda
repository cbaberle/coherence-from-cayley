{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- SST≤ 4 splits at the top degree: level-1 data in degrees ≤ 3, a type of
-- 4-simplices, and for each a cone with transported cubes.
--
--   SST≤4-top : SST≤ 4 ≃ Σ (L : Data1 3). Σ (X : Set). (X → ConeT L)
--
-- From Degree4.CayleySide: level-1 data over thinnings with
-- Degree4.StrictCubeAnySource's cube at every point of every flag.  The
-- level-1 data become LowDegrees.TruncatedData1's pointwise data (Data1 4)
-- as in Degree3.CayleySide, with the hexagons turned into squares by
-- Degree4.PlainCube.HexSqG (by induction on the associator, so that the
-- squares are Degree4.PlainCube's).  Only the object tuple [4] → [3] → [2] →
-- [1] → [0] carries flags (Degree4.TransportedCones.flagsE), and at every
-- flag of it the cube is, by Degree4.PlainCube.cubeT, the pointwise cube
-- transported along the associativity paths of thinnings, which is
-- Degree4.TransportedCones's CubeCaseL of the restricted data judgmentally.
-- Then LowDegrees.TruncatedData1.tower1 splits off the top degree; the cubes
-- all start at the top, so they go with the cone.  No function
-- extensionality is used in the families, so the comparison with the
-- dependent tower (Dep≤3 for the lower data, by Degree3.Main.e3) sees
-- pointwise data.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.TopDegree where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Comparison.CayleySide.TruncatedData
open import Cayley.Comparison.LowDegrees.TruncatedData1
import Cayley.Recursion.Structures (Ob 4) as R
open import Cayley.LowLevels.Level1 (Ob 4) using (isFunctor)
open import Cayley.LowLevels.Level2.CoreLemma (Ob 4) using (Hex')
open import Cayley.LowLevels.Level3.Base1 (Ob 4) using (RHom₁)
open import Cayley.LowLevels.Level3.TopEnd (Ob 4) using (reflA)
open import Cayley.Instances.FamilyHomsLevel1 (Ob 4) using (PSq)
open import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource (Ob 4) using (module Gen)
open import Cayley.Comparison.LowDegrees.Degree4.PlainCube (Ob 4) using (HexSqG ; module GenPlain)
open import Cayley.Comparison.CayleySide.TruncatedTypes 4 using (C≤[_] ; SST≤ ; lookupE)
open import Cayley.Comparison.LowDegrees.ThinningGraph 4
open import Cayley.Comparison.LowDegrees.Degree4.CayleySide using (πTH ; Cubes ; SST≤4-cubes)
open import Cayley.Comparison.LowDegrees.Degree4.TransportedCones

private
  ⊤-Π : {B : ⊤ → Set} → ((u : ⊤) → B u) ≃ B tt
  ⊤-Π = (λ φ → φ tt) , qinv→isEquiv (λ b _ → b) (λ _ → refl) (λ _ → refl)

  -- Moving the point to the front.
  swapE : {K H F G Y : Set} {T : K → H → F → G → Y → Set}
        → ((k : K) (h : H) (f : F) (g : G) (z' : ⊤) (y : Y) → T k h f g y)
        ≃ ((y : Y) (k : K) (h : H) (f : F) (g : G) → T k h f g y)
  swapE = (λ Φ y k h f g → Φ k h f g tt y)
        , qinv→isEquiv (λ Ψ k h f g z' y → Ψ y k h f g) (λ _ → refl) (λ _ → refl)

  Σ-assocE : {A : Set₁} {B : A → Set} {C : Σ A B → Set}
           → Σ (Σ A B) C ≃ Σ A (λ a → Σ (B a) (λ b → C (a , b)))
  Σ-assocE = (λ { ((a , b) , c) → a , b , c })
           , qinv→isEquiv (λ { (a , b , c) → (a , b) , c }) (λ _ → refl) (λ _ → refl)

  Σ-assocE₀ : {A : Set} {B : A → Set} {C : Σ A B → Set}
            → Σ (Σ A B) C ≃ Σ A (λ a → Σ (B a) (λ b → C (a , b)))
  Σ-assocE₀ = (λ { ((a , b) , c) → a , b , c })
            , qinv→isEquiv (λ { (a , b , c) → (a , b) , c }) (λ _ → refl) (λ _ → refl)

module _ (Xs : Fam 4) where

  private
    X : Ob 4 → Set
    X = lookup Xs

    P : Ob 4 → ⊤ → Set
    P a _ = X a

    fc : R.Comp C≤[ X ]
    fc = R.famcomp P

  -- The level-1 conversion of Degree3.CayleySide, in degree 4.
  gmapE : R.GMap TH C≤[ X ] ≃ ThForm 4 Xs
  gmapE = Π-fib (λ a → Π-fib (λ b → Π-fib (λ h → ⊤-Π)))

  fnE : (F : R.GMap TH C≤[ X ]) → isFunctor F TH-comp fc ≃ Fn 4 (fst gmapE F)
  fnE F = Π-fib (λ a → Π-fib (λ b → Π-fib (λ c → Π-fib (λ g → Π-fib (λ f → happly₂E ● ⊤-Π)))))

  sqE : (F : R.GMap TH C≤[ X ]) (φ : isFunctor F TH-comp fc)
      → PSq F TH-comp φ TH-assoc ≃ Sq 4 (fst gmapE F) (fst (fnE F) φ)
  sqE F φ = Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h → ⊤-Π

  module _ (F : R.GMap TH C≤[ X ]) (φ : isFunctor F TH-comp fc) where

    sqConv : Hex' F TH-comp fc φ TH-assoc (reflA P) ≃ Sq 4 (fst gmapE F) (fst (fnE F) φ)
    sqConv = HexSqG F TH-comp φ TH-assoc ● sqE F φ

    -- The cubes, as a family on the converted data.
    cubesE : (hx : Hex' F TH-comp fc φ TH-assoc (reflA P))
           → Cubes X F (φ , hx) ≃ CubesD (Xs , fst gmapE F , fst (fnE F) φ , fst sqConv hx)
    cubesE hx =
        flagsE (λ a b d x g f h z k → Gen.At.Cube P F TH-comp φ TH-assoc hx πTH a b d x g f h z k)
      ● Π-fib (λ k → Π-fib (λ h → Π-fib (λ f → Π-fib (λ g →
          GenPlain.cubeT P F TH-comp φ TH-assoc hx πTH a2 a1 a0 a3 g f h a4 k))))
      ● swapE

  dataE4 : Σ (R.GMap TH C≤[ X ]) (λ F → Σ (RHom₁ F TH-comp fc TH-assoc (reflA P)) (Cubes X F))
         ≃ Σ (ThForm 4 Xs) (λ F' → Σ (Fn 4 F') (λ fn → Σ (Sq 4 F' fn) (λ sq → CubesD (Xs , F' , fn , sq))))
  dataE4 =
      Σ-fib (λ F →
          Σ-assocE₀
        ● Σ-fib (λ φ →
              Σ-fib (cubesE F φ)
            ● Σ-base (sqConv F φ) (λ sq → CubesD (Xs , fst gmapE F , fst (fnE F) φ , sq)))
        ● Σ-base (fnE F) (λ fn → Σ (Sq 4 (fst gmapE F) fn) (λ sq → CubesD (Xs , fst gmapE F , fn , sq))))
    ● Σ-base gmapE (λ F' → Σ (Fn 4 F') (λ fn → Σ (Sq 4 F' fn) (λ sq → CubesD (Xs , F' , fn , sq))))

-- SST≤ 4 as level-1 data of degree 4 with the cubes.
SST≤4-D : SST≤ ≃ Σ (Data1 4) CubesD
SST≤4-D =
    SST≤4-cubes
  ● ≃-sym (Σ-base (lookupE 4) (λ X → Σ (R.GMap TH C≤[ X ]) (λ F →
             Σ (RHom₁ F TH-comp (R.famcomp (λ a (_ : ⊤) → X a)) TH-assoc (reflA (λ a (_ : ⊤) → X a))) (Cubes X F))))
  ● Σ-fib dataE4
  ● reassoc
  where
    reassoc : Σ (Fam 4) (λ Xs → Σ (ThForm 4 Xs) (λ F' → Σ (Fn 4 F') (λ fn → Σ (Sq 4 F' fn) (λ sq → CubesD (Xs , F' , fn , sq)))))
            ≃ Σ (Data1 4) CubesD
    reassoc = (λ { (Xs , F' , fn , sq , c) → (Xs , F' , fn , sq) , c })
            , qinv→isEquiv (λ { ((Xs , F' , fn , sq) , c) → Xs , F' , fn , sq , c }) (λ _ → refl) (λ _ → refl)

-- The top split.
SST≤4-top : SST≤ ≃ Σ (Data1 3) (λ L → Σ Set (λ X → X → ConeT L))
SST≤4-top =
    SST≤4-D
  ● ≃-sym (Σ-base (tower1 3) CubesD)
  ● split
  where
    split : Σ (Σ (Data1 3) (λ L → Σ Set (λ X → X → Cone1Of L))) (λ t → CubesD (fst (tower1 3) t))
          ≃ Σ (Data1 3) (λ L → Σ Set (λ X → X → ConeT L))
    split = (λ { ((L , X₄ , κ) , cs) → L , X₄ , (λ y → κ y , cs y) })
          , qinv→isEquiv (λ { (L , X₄ , κc) → (L , X₄ , (λ y → fst (κc y))) , (λ y → snd (κc y)) })
                         (λ _ → refl) (λ _ → refl)
