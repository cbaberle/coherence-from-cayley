{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- When the source and the target are strictly associative, the relational
-- cell J₄, evaluated at points, is a cube: five hexagons and a naturality
-- square.
--
-- The cube is the one that the dependent side produces (Degree4.CubeLemma).
--
-- Setting: one flag  z →k x →h a →f b →g d  of a strict source (all source
-- composites coincide, associator and pentagonator refl), into a family
-- graph with the strict (refl) associator and pentagonator.  The data are
-- the ten maps F_ij, the ten functoriality paths φ_ijk and the five
-- hexagons; the code of the J₄ cell (Level3.Multiplihedron.Args) is restated
-- here with these as variables (Defs).  Then
--
--   thm : J₄L ≃ ((z' : Ob') (y : P z z') → Cube at y)
--
-- where the cube is Degree4.CubeLemma's, with u = φ₀₁₂(y), v = φ₀₁₃(y),
-- w = φ₀₁₄(y), p = φ₀₂₃(y), q = φ₀₃₄(y), r = φ₀₂₄(y), primed at
-- a = F_k y, θ = φ₂₃₄, and its five squares the hexagons evaluated at
-- y (or at a, for S'):  S = hx₀₂₃₄, P = hx₀₁₂₃, Q = hx₀₁₃₄, R = hx₀₁₂₄,
-- S' = hx₁₂₃₄.  N(u) is the sixth face.
--
-- Proof: path induction.  Six of the paths have a free end and are
-- eliminated; the other four are then loops, each paired with a hexagon
-- that makes the pair contractible (elimU).  What is left is one 2-loop
-- σ (the hexagon hx₀₂₃₄), and there both sides are σ ≡ refl, the
-- second pointwise.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree4.StrictCube (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level2.Base Ob using (ap₂ ; post∙)
open import Cayley.LowLevels.Level2.Correctness Ob using (H2 ; H2-∙ ; PathPathE)
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste ; ap₂-r ; ap₂-l ; ∙-assoc ; J₄ ; module Args)
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (symE)
open import Cayley.Comparison.LowDegrees.Degree4.CubeLemma using (_∙'_ ; module Faces)

------------------------------------------------------------------------
-- Generic lemmas.

∙≡∙' : {A : Set ℓ} {x y z : A} (p : x ≡ y) (q : y ≡ z) → p ∙ q ≡ p ∙' q
∙≡∙' p refl = ∙-unitʳ p

ap-id-λ : {A : Set ℓ} {x y : A} (p : x ≡ y) → ap (λ z → z) p ≡ p
ap-id-λ refl = refl

-- A loop paired with a path from refl to it (up to a unit) is
-- contractible.
elimU : {G : Set} {g : G} {C : (φ : g ≡ g) → refl ≡ φ ∙ refl → Set}
      → C refl refl → (φ : g ≡ g) (t : refl ≡ φ ∙ refl) → C φ t
elimU {G} {g} {C} c φ t = tr (C φ) (cancel t (∙-unitʳ φ)) (aux φ (t ∙ ∙-unitʳ φ))
  where
    aux : (φ' : g ≡ g) (t' : refl ≡ φ') → C φ' (t' ∙ sym (∙-unitʳ φ'))
    aux .refl refl = c
    cancel : {X : Set} {x₀ y₀ z₀ : X} (s : x₀ ≡ y₀) (u : y₀ ≡ z₀) → (s ∙ u) ∙ sym u ≡ s
    cancel refl refl = refl

module _ {Ob' : Set} (P : Ob → Ob' → Set) where

  private
    n = famcomp P

  -- Evaluation of ap₂ of composition at a point.
  L-fcL : {i j l : Ob} {W W' : Fam P j l} (Ψ : W ≡ W') (V : Fam P i j) (z' : Ob') (y : P i z')
        → H2 (ap₂ (n i j l) Ψ (refl {x = V})) z' y ≡ H2 Ψ z' (V z' y)
  L-fcL refl V z' y = refl

  L-fcR : {i j l : Ob} (G : Fam P j l) {V V' : Fam P i j} (Ξ : V ≡ V') (z' : Ob') (y : P i z')
        → H2 (ap₂ (n i j l) (refl {x = G}) Ξ) z' y ≡ ap (G z') (H2 Ξ z' y)
  L-fcR G refl z' y = refl

  L-fc2 : {i j l : Ob} {G G' : Fam P j l} {V V' : Fam P i j} (Ψ : G ≡ G') (Ξ : V ≡ V') (z' : Ob') (y : P i z')
        → H2 (ap₂ (n i j l) Ψ Ξ) z' y ≡ ap (G z') (H2 Ξ z' y) ∙ H2 Ψ z' (V' z' y)
  L-fc2 refl refl z' y = refl

  unitR : {i j : Ob} {G G' : Fam P i j} (φ : G ≡ G') (z' : Ob') (y : P i z') → H2 (φ ∙ refl) z' y ≡ H2 φ z' y
  unitR φ z' y = ap (λ s → H2 s z' y) (∙-unitʳ φ)

  -- The two sides of a hexagon, at a point.
  hL : {i j l : Ob} {X : Fam P i l} {W W' : Fam P j l} (V : Fam P i j)
       (o : X ≡ n i j l W V) (Ψ : W ≡ W') (z' : Ob') (y : P i z')
     → H2 ((o ∙ ap₂ (n i j l) Ψ (refl {x = V})) ∙ refl) z' y ≡ H2 o z' y ∙ H2 Ψ z' (V z' y)
  hL {i} {j} {l} V o Ψ z' y =
      ap (λ s → H2 s z' y) (∙-unitʳ (o ∙ ap₂ (n i j l) Ψ (refl {x = V})))
    ∙ (H2-∙ o (ap₂ (n i j l) Ψ (refl {x = V})) z' y ∙ ap (λ X' → H2 o z' y ∙ X') (L-fcL Ψ V z' y))

  hR : {i k l : Ob} {X : Fam P i l} (G : Fam P k l) {U U' : Fam P i k}
       (o : X ≡ n i k l G U) (Ξ : U ≡ U') (z' : Ob') (y : P i z')
     → H2 (o ∙ ap₂ (n i k l) (refl {x = G}) Ξ) z' y ≡ H2 o z' y ∙ ap (G z') (H2 Ξ z' y)
  hR {i} {k} {l} G o Ξ z' y =
    H2-∙ o (ap₂ (n i k l) (refl {x = G}) Ξ) z' y ∙ ap (λ X' → H2 o z' y ∙ X') (L-fcR G Ξ z' y)

  -- 2-paths of paths of binary functions are pointwise.
  PPPE : {i j : Ob} {G G' : Fam P i j} {Φ Ψ : G ≡ G'} {σ τ : Φ ≡ Ψ}
       → (σ ≡ τ) ≃ ((z' : Ob') (y : P i z') → ap (λ s → H2 s z' y) σ ≡ ap (λ s → H2 s z' y) τ)
  PPPE {σ = σ} {τ} =
      apE PathPathE
    ● happlyE ● Π-fib (λ z' → happlyE)
    ● Π-fib (λ z' → Π-fib (λ y → pre∙ (sym (k σ z' y)) ● post∙ (k τ z' y)))
    where
      k : (ρ : _) (z' : Ob') (y : _) → fst PathPathE ρ z' y ≡ ap (λ s → H2 s z' y) ρ
      k refl z' y = refl

  -- The hexagon type with strict ends.
  HexT : {i j k l : Ob} {X : Fam P i l} {W : Fam P j l} {U : Fam P i k}
         (G : Fam P k l) (F' : Fam P j k) (V : Fam P i j)
       → X ≡ n i j l W V → W ≡ n j k l G F' → X ≡ n i k l G U → U ≡ n i j k F' V → Set
  HexT {i} {j} {k} {l} G F' V o in1 rhs in2 =
    (o ∙ ap₂ (n i j l) (in1 ∙ refl) (refl {x = V})) ∙ refl ≡ rhs ∙ ap₂ (n i k l) (refl {x = G}) (in2 ∙ refl)

  ----------------------------------------------------------------------
  -- One flag: the J₄ cell and the cube.

  module Defs {z x a b d : Ob}
    (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
    (Fhk : Fam P z a) (Ffh : Fam P x b) (Fgf : Fam P a d)
    (Ffhk : Fam P z b) (Fgfh : Fam P x d) (Fall : Fam P z d)
    (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
    (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ023 : Ffhk ≡ n z a b Ff Fhk)
    (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ134 : Fgfh ≡ n x b d Fg Ffh)
    (φ014 : Fall ≡ n z x d Fgfh Fk) (φ024 : Fall ≡ n z a d Fgf Fhk) (φ034 : Fall ≡ n z b d Fg Ffhk)
    (hx0123 : HexT Ff Fh Fk φ013 φ123 φ023 φ012) (hx1234 : HexT Fg Ff Fh φ124 φ234 φ134 φ123)
    (hx0124 : HexT Fgf Fh Fk φ014 φ124 φ024 φ012) (hx0134 : HexT Fg Ffh Fk φ014 φ134 φ034 φ013)
    (hx0234 : HexT Fg Ff Fhk φ024 φ234 φ034 φ023)
    where

    -- Level3.Multiplihedron.Args, with strict source and target cells.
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
         ≡ refl ∙ (φ024 ∙ ap₂ (n z a d) (refl {x = Fgf}) Φhk)
       → (φ014 ∙ ap₂ (n z x d) (φ124 ∙ ap₂ (n x a d) Q (refl {x = Fh})) (refl {x = Fk})) ∙ refl
         ≡ refl ∙ (φ024 ∙ ap₂ (n z a d) Q Φhk)
    J1 refl t = t

    J2 : {w : Fam P z a} (Q : Fhk ≡ w)
       → (φ024 ∙ ap₂ (n z a d) Φgf (refl {x = Fhk})) ∙ refl
         ≡ refl ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) (refl {x = Fhk})))
       → (φ024 ∙ ap₂ (n z a d) Φgf Q) ∙ refl
         ≡ refl ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ023 ∙ ap₂ (n z a b) (refl {x = Ff}) Q))
    J2 refl t = t

    J4' : {v : Fam P x b} (R : Ffh ≡ v)
        → (φ014 ∙ ap₂ (n z x d) (φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) (refl {x = Ffh})) (refl {x = Fk})) ∙ refl
          ≡ refl ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ013 ∙ ap₂ (n z x b) (refl {x = Ffh}) (refl {x = Fk})))
        → (φ014 ∙ ap₂ (n z x d) (φ134 ∙ ap₂ (n x b d) (refl {x = Fg}) R) (refl {x = Fk})) ∙ refl
          ≡ refl ∙ (φ034 ∙ ap₂ (n z b d) (refl {x = Fg}) (φ013 ∙ ap₂ (n z x b) R (refl {x = Fk})))
    J4' refl t = t

    -- whR of Level3.Multiplihedron at a reflexive source path.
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

    -- The two sides of the pentagon (Level3.Multiplihedron.CL and
    -- Level3.Multiplihedron.CR, by CL-β, CR-β). The function argument of
    -- paste only enters through ap of reflexive paths, so any function will
    -- do.
    F⊤ : ⊤ → Fam P z d
    F⊤ _ = Fall

    CL = paste F⊤ {Φa = ΦV1} {Φb = ΦV2} {Φc = ΦV3} {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} S1 S2

    CR = paste F⊤ {Φa = ΦV1} {Φb = ΦV4} {Φc = ΦV3} {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl}
               S3 (paste F⊤ {Φa = ΦV4} {Φb = ΦV5} {Φc = ΦV3} {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} S4 S5)

    -- The relational cell, with strict ends.
    J₄L : Set
    J₄L = CL ∙ refl ≡ CR

    -- The cube at a point.
    module Pt (z' : Ob') (y : P z z') where
      a' = Fk z' y
      g = Ff z'
      h = Fg z'
      j = Fgf z'
      θ : (β : P a z') → j β ≡ h (g β)
      θ β = H2 Φgf z' β
      p = H2 φ023 z' y
      q = H2 φ034 z' y
      r = H2 φ024 z' y
      p' = H2 Φfh z' a'
      q' = H2 φ134 z' a'
      r' = H2 φ124 z' a'
      u = H2 Φhk z' y
      v = H2 φ013 z' y
      w = H2 φ014 z' y

      ev : {G G' : Fam P z d} {Φ Ψ : G ≡ G'} → Φ ≡ Ψ → H2 Φ z' y ≡ H2 Ψ z' y
      ev σ = ap (λ s → H2 s z' y) σ

      -- The five hexagons as squares at the point.
      Spt : q ∙ ap h p ≡ r ∙ θ (Fhk z' y)
      Spt = sym (hR Fg φ034 (φ023 ∙ refl) z' y ∙ ap (λ X' → q ∙ ap h X') (unitR φ023 z' y))
          ∙ (sym (ev hx0234) ∙ hL Fhk φ024 Φgf z' y)

      Rpt : r ∙' ap j u ≡ w ∙ r'
      Rpt = sym (hR Fgf φ024 Φhk z' y ∙ ∙≡∙' r (ap j u))
          ∙ (sym (ev hx0124) ∙ (hL Fk φ014 (φ124 ∙ refl) z' y ∙ ap (λ X' → w ∙ X') (unitR φ124 z' a')))

      Ppt : p ∙' ap g u ≡ v ∙ p'
      Ppt = sym (hR Ff φ023 Φhk z' y ∙ ∙≡∙' p (ap g u))
          ∙ (sym (ap (λ s → H2 s z' y) hx0123) ∙ hL Fk φ013 Φfh z' y)

      Qpt : q ∙' ap h v ≡ w ∙ q'
      Qpt = sym ((hR Fg φ034 (φ013 ∙ refl) z' y ∙ ap (λ X' → q ∙ ap h X') (unitR φ013 z' y)) ∙ ∙≡∙' q (ap h v))
          ∙ (sym (ev hx0134) ∙ (hL Fk φ014 (φ134 ∙ refl) z' y ∙ ap (λ X' → w ∙ X') (unitR φ134 z' a')))

      S'pt : q' ∙ ap h p' ≡ r' ∙ θ (Fh z' a')
      S'pt = sym (hR Fg φ134 Φfh z' a') ∙ (sym (ap (λ s → H2 s z' a') hx1234) ∙ hL Fh φ124 Φgf z' a')

      Cube : Set
      Cube = Faces.Cube g h j θ p q r p' q' r' u v w Spt S'pt Ppt Qpt Rpt

    CubeAll : Set
    CubeAll = (z' : Ob') (y : P z z') → Pt.Cube z' y

  ----------------------------------------------------------------------
  -- At the base point: every path refl, every hexagon refl but the last.

  module Base {z x a b d : Ob} (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d) where

    Fall₀ : Fam P z d
    Fall₀ = n z x d (n x a d (n a b d Fg Ff) Fh) Fk

    module D (σ : _≡_ {A = Fall₀ ≡ Fall₀} refl refl) =
      Defs Fk Fh Ff Fg (n z x a Fh Fk) (n x a b Ff Fh) (n a b d Fg Ff)
           (n z x b (n x a b Ff Fh) Fk) (n x a d (n a b d Fg Ff) Fh) Fall₀
           refl refl refl refl refl refl refl refl refl refl
           refl refl refl refl σ

    unitσ : (σ : _≡_ {A = Fall₀ ≡ Fall₀} refl refl) → (ap (λ X' → X') σ ∙ refl) ∙ refl ≡ σ
    unitσ σ = ∙-unitʳ _ ∙ (∙-unitʳ _ ∙ ap-id-λ σ)

    baseE : (σ : _≡_ {A = Fall₀ ≡ Fall₀} refl refl) → D.J₄L σ ≃ D.CubeAll σ
    baseE σ =
        pre∙ (sym (unitσ σ))
      ● PPPE
      ● Π-fib (λ z' → Π-fib (λ y → apE symE ● pre∙ (∙-unitʳ _)))

  ----------------------------------------------------------------------
  -- The theorem.

  thm : {z x a b d : Ob} (Fk : Fam P z x) (Fh : Fam P x a) (Ff : Fam P a b) (Fg : Fam P b d)
        {Fhk : Fam P z a} {Ffh : Fam P x b} {Fgf : Fam P a d}
        {Ffhk : Fam P z b} {Fgfh : Fam P x d} {Fall : Fam P z d}
        (φ012 : Fhk ≡ n z x a Fh Fk) (φ123 : Ffh ≡ n x a b Ff Fh) (φ234 : Fgf ≡ n a b d Fg Ff)
        (φ013 : Ffhk ≡ n z x b Ffh Fk) (φ124 : Fgfh ≡ n x a d Fgf Fh) (φ014 : Fall ≡ n z x d Fgfh Fk)
      → (φ023 : Ffhk ≡ n z a b Ff Fhk) (hx0123 : HexT Ff Fh Fk φ013 φ123 φ023 φ012)
      → (φ134 : Fgfh ≡ n x b d Fg Ffh) (hx1234 : HexT Fg Ff Fh φ124 φ234 φ134 φ123)
      → (φ024 : Fall ≡ n z a d Fgf Fhk) (hx0124 : HexT Fgf Fh Fk φ014 φ124 φ024 φ012)
      → (φ034 : Fall ≡ n z b d Fg Ffhk) (hx0134 : HexT Fg Ffh Fk φ014 φ134 φ034 φ013)
      → (hx0234 : HexT Fg Ff Fhk φ024 φ234 φ034 φ023)
      → Defs.J₄L Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh Fall φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
                 hx0123 hx1234 hx0124 hx0134 hx0234
      ≃ Defs.CubeAll Fk Fh Ff Fg Fhk Ffh Fgf Ffhk Fgfh Fall φ012 φ123 φ234 φ013 φ023 φ124 φ134 φ014 φ024 φ034
                     hx0123 hx1234 hx0124 hx0134 hx0234
  thm Fk Fh Ff Fg refl refl refl refl refl refl = elimU (elimU (elimU (elimU (Base.baseE Fk Fh Ff Fg))))

------------------------------------------------------------------------
-- A strictly associative source: relation-preserving maps.
--
-- Composition is composition of functions (and of the witnesses), so it
-- is judgmentally associative: the associator and the pentagonator are
-- refl.  (Δ₊ is not of this form: its proofs of m < n compose only up to
-- a path.  Degree4.StrictCubeAnySource removes the hypothesis on the source.)

module SMap (U : Ob → Set) (R : (o : Ob) → U o → U o → Set) where

  SM : Graph
  SM a b = Σ (U a → U b) (λ f → (i j : U a) → R a i j → R b (f i) (f j))

  smc : Comp SM
  smc a b c g f = (λ i → fst g (fst f i)) , (λ i j r → snd g (fst f i) (fst f j) (snd f i j r))

  sma : Assoc smc
  sma a b c g f x h = refl

  smp : Pent smc sma
  smp a b d x g f h z k = refl

  -- Level-2 hom data with strict ends, along any F out of SM into a
  -- family graph, are cubes.
  module _ {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap SM (Fam P))
           (φ : isFunctor F smc (famcomp P)) (hx : Hex' F smc (famcomp P) φ sma (reflA P)) where

    private
      n = famcomp P

    module At (a b d x : Ob) (g : SM b d) (f : SM a b) (h : SM x a) (z : Ob) (k : SM z x) where
      private
        module A = Args F smc n φ sma (reflA P) hx a b d x z g f h k
      gf = smc a b d g f
      fh = smc x a b f h
      hk = smc z x a h k
      fhk = smc z x b fh k
      gfh = smc x a d gf h
      gfhk = smc z x d gfh k

      module D = Defs P (F z x k) (F x a h) (F a b f) (F b d g)
                      (F z a hk) (F x b fh) (F a d gf) (F z b fhk) (F x d gfh) (F z d gfhk)
                      (φ z x a h k) (φ x a b f h) (φ a b d g f)
                      (φ z x b fh k) (φ z a b f hk) (φ x a d gf h) (φ x b d g fh)
                      (φ z x d gfh k) (φ z a d gf hk) (φ z b d g fhk)
                      (hx x a b z f h k) (hx a b d x g f h) (hx x a d z gf h k)
                      (hx x b d z g fh k) (hx a b d z g f hk)

      J1≡ : {u : Fam P a d} (Q : F a d gf ≡ u) (t : _) → A.J1 Q t ≡ D.J1 Q t
      J1≡ refl t = refl

      J2≡ : {w : Fam P z a} (Q : F z a hk ≡ w) (t : _) → A.J2 Q t ≡ D.J2 Q t
      J2≡ refl t = refl

      J4≡ : {v : Fam P x b} (Q : F x b fh ≡ v) (t : _) → A.J4' Q t ≡ D.J4' Q t
      J4≡ refl t = refl

      CL≡ : A.CL ≡ D.CL
      CL≡ = A.CL-β ∙ ap₂ (λ s₁ s₂ → paste (F z d) {Φa = A.ΦV1} {Φb = A.ΦV2} {Φc = A.ΦV3}
                                             {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} s₁ s₂)
                         (J1≡ A.Φgf (hx x a d z gf h k)) (J2≡ A.Φhk (hx a b d z g f hk))

      CR≡ : A.CR ≡ D.CR
      CR≡ = A.CR-β ∙ ap (λ s → paste (F z d) {Φa = A.ΦV1} {Φb = A.ΦV4} {Φc = A.ΦV3}
                                     {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} A.S3
                                     (paste (F z d) {Φa = A.ΦV4} {Φb = A.ΦV5} {Φc = A.ΦV3}
                                            {A₁ = refl} {A₂ = refl} {B₁ = refl} {B₂ = refl} s A.S5))
                        (J4≡ A.Φfh (hx x b d z g fh k))

      inst : (A.CL ∙ refl ≡ A.CR) ≃ D.J₄L
      inst = pre∙ (sym (ap (λ X' → X' ∙ refl) CL≡)) ● post∙ CR≡

      cube : (A.CL ∙ refl ≡ A.CR) ≃ D.CubeAll
      cube = inst ● thm P (F z x k) (F x a h) (F a b f) (F b d g)
                         (φ z x a h k) (φ x a b f h) (φ a b d g f) (φ z x b fh k) (φ x a d gf h) (φ z x d gfh k)
                         (φ z a b f hk) (hx x a b z f h k) (φ x b d g fh) (hx a b d x g f h)
                         (φ z a d gf hk) (hx x a d z gf h k) (φ z b d g fhk) (hx x b d z g fh k)
                         (hx a b d z g f hk)

    -- The theorem: the multiplihedron cell J₄ with strict ends is the
    -- cube, at every point of every flag.
    J₄-cubes : J₄ F smc n φ sma (reflA P) hx smp (reflP P)
             ≃ ((a b d x : Ob) (g : SM b d) (f : SM a b) (h : SM x a) (z : Ob) (k : SM z x)
                → At.D.CubeAll a b d x g f h z k)
    J₄-cubes =
      Π-fib λ a → Π-fib λ b → Π-fib λ d → Π-fib λ x → Π-fib λ g → Π-fib λ f → Π-fib λ h →
      Π-fib λ z → Π-fib λ k → At.cube a b d x g f h z k
