{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- In degrees at most 1 and 2, the Cayley definition agrees with the
-- dependent tower: a graph, and a graph with a family of types over its
-- triangles.
--
--   Dep≤1 = Σ (V : Set). V → V → Set
--   Dep≤2 = Σ (V : Set). Σ (E : V → V → Set).
--             (a b c : V) → E a b → E b c → E a c → Set
--
--   SST≤1≃Dep≤1 : SST≤ 1 ≃ Dep≤1
--   SST≤2≃Dep≤2 : SST≤ 2 ≃ Dep≤2
--
-- where SST≤ N is the Cayley definition on degrees 0..N
-- (CayleySide.TruncatedTypes).  The types of simplices are arbitrary: there
-- is no truncation hypothesis.
--
-- The proof goes through the explicit data of CayleySide.TruncatedData.
-- Each level of the dependent tower is turned into a type with a map to the
-- boundary of a simplex (the family–map equivalence, famMapInv), and the
-- boundary type of the dependent tower is identified with the type of cones
-- of CayleySide.TruncatedData over the lower levels (cone0E, cone1E).  The
-- equivalences are built from the dependent side, so that each forward map
-- computes and the next boundary type can be read off.
------------------------------------------------------------------------

module Cayley.Comparison.LowDegrees.Degree2 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Instances.SemiSimplicialTypes using (z<s ; s<s ; fzero ; fsuc)
open import Cayley.Comparison.DependentSide.Thinnings
open import Cayley.Comparison.CayleySide.TruncatedData
import Cayley.Comparison.CayleySide.TruncatedTypes as SL

------------------------------------------------------------------------
-- Families and maps.

private
  trfun : {A A' B : Set} (q : A ≡ A') (g : A → B) → tr (λ X → X → B) q g ≡ (λ a → g (tr id (sym q) a))
  trfun refl g = refl

  trsym : {A A' : Set} (q : A ≡ A') (u : A) → tr id (sym q) (tr id q u) ≡ u
  trsym refl u = refl

  tr-ua-sym : {A A' : Set} (e : A ≃ A') (y : A') → tr id (sym (ua e)) y ≡ inv e y
  tr-ua-sym e y = ap (tr id (sym (ua e))) (sym (tr-ua e (inv e y) ∙ inv-ε e y)) ∙ trsym (ua e) (inv e y)

-- A family over B is a type with a map to B.
famMapInv : {B : Set} → (B → Set) ≃ Σ Set (λ X → X → B)
famMapInv {B} = (λ P → Σ B P , fst) , qinv→isEquiv back η ε
  where
    back : Σ Set (λ X → X → B) → B → Set
    back (X , f) w = Σ X (λ x → w ≡ f x)

    η : (P : B → Set) → back (Σ B P , fst) ≡ P
    η P = funext (λ w → ua (e w))
      where
        e : (w : B) → Σ (Σ B P) (λ x → w ≡ fst x) ≃ P w
        e w = (λ { ((w' , u) , p) → tr P (sym p) u })
            , qinv→isEquiv (λ u → (w , u) , refl) (λ { ((w' , u) , refl) → refl }) (λ _ → refl)

    ε : (Xf : Σ Set (λ X → X → B)) → (Σ B (back Xf) , fst) ≡ Xf
    ε (X , f) = Σ-path (ua eX) (trfun (ua eX) fst ∙ funext (λ x → ap fst (tr-ua-sym eX x)))
      where
        eX : Σ B (λ w → Σ X (λ x → w ≡ f x)) ≃ X
        eX = (λ { (w , x , p) → x })
           , qinv→isEquiv (λ x → f x , x , refl) (λ { (w , x , refl) → refl }) (λ _ → refl)

postE : {A B C : Set} → B ≃ C → (A → B) ≃ (A → C)
postE e = Π-fib (λ _ → e)

------------------------------------------------------------------------
-- Thinnings in degrees ≤ 2.

-- The two endpoints of an edge (as faces of [1]).
v0₁ v1₁ : Th 1 2
v0₁ = keep (skip done)
v1₁ = skip (keep done)

-- The three vertices and three edges of a triangle.
w0 w1 w2 : Th 1 3
w0 = keep (skip (skip done))
w1 = skip (keep (skip done))
w2 = skip (skip (keep done))

Th21 : Th 2 1 → ⊥
Th21 (keep ())
Th21 (skip ())

e01 e02 e12 : Th 2 3
e01 = keep (keep (skip done))
e02 = keep (skip (keep done))
e12 = skip (keep (keep done))

------------------------------------------------------------------------
-- Degree 1: the boundary of an edge is a pair of vertices.

module _ (V : Set) where

  private
    D₀ : Data zero
    D₀ = fst base V

    G₀ : ThForm zero V
    G₀ = fst (snd D₀)

  maps0 : V × V → ConeMaps V G₀
  maps0 (a , b) fzero (keep (skip done) , z<s) = a
  maps0 (a , b) fzero (skip (keep done) , z<s) = b
  maps0 (a , b) (fsuc ()) h

  maps0E : (V × V) ≃ ConeMaps V G₀
  maps0E =
    maps0 , qinv→isEquiv (λ c → c fzero (v0₁ , z<s) , c fzero (v1₁ , z<s)) (λ _ → refl)
      (λ c → funext (λ b → funext (lem c b)))
    where
      lem : (c : ConeMaps V G₀) (b : Ob zero) (h : Up zero b) → maps0 (c fzero (v0₁ , z<s) , c fzero (v1₁ , z<s)) b h ≡ c b h
      lem c fzero (keep (skip done) , z<s) = refl
      lem c fzero (skip (keep done) , z<s) = refl
      lem c (fsuc ()) h

  law0-contr : (c : ConeMaps V G₀) → isContr (ConeLaw V G₀ c)
  law0-contr c = ctr , λ λ' → funext (λ b → funext (λ b' → funext (λ g → funext (λ f → lem λ' b b' g f))))
    where
      ctr : ConeLaw V G₀ c
      ctr fzero     fzero     g f = ⊥-elim (Hm-top zero g)
      ctr fzero     (fsuc ()) g f
      ctr (fsuc ()) b'        g f

      lem : (λ' : ConeLaw V G₀ c) (b b' : Ob zero) (g : Hm zero b b') (f : Up zero b) → ctr b b' g f ≡ λ' b b' g f
      lem λ' fzero     fzero     g f = ⊥-elim (Hm-top zero g)
      lem λ' fzero     (fsuc ()) g f
      lem λ' (fsuc ()) b'        g f

  cone0E : (V × V) ≃ ConeOf D₀
  cone0E = ≃-sym (Σ-contr-fib (λ ab → law0-contr (maps0 ab))) ● Σ-base maps0E (ConeLaw V G₀)

------------------------------------------------------------------------
-- The dependent towers.

Dep≤1 : Set₁
Dep≤1 = Σ Set (λ V → V → V → Set)

B₂ : Dep≤1 → Set
B₂ (V , E) = Σ V (λ a → Σ V (λ b → Σ V (λ c → E a b × E b c × E a c)))

Dep≤2 : Set₁
Dep≤2 = Σ Set (λ V → Σ (V → V → Set) (λ E → (a b c : V) → E a b → E b c → E a c → Set))

------------------------------------------------------------------------
-- Degree ≤ 1.

e1 : Dep≤1 ≃ Data 1
e1 =
    Σ-fib (λ V → uncurryE ● famMapInv ● Σ-fib (λ X → postE (cone0E V)))
  ● Σ-base base (λ L → Σ Set (λ X → X → ConeOf L))
  ● tower zero
  where
    uncurryE : {V : Set} → (V → V → Set) ≃ (V × V → Set)
    uncurryE = (λ E w → E (fst w) (snd w))
             , qinv→isEquiv (λ P a b → P (a , b)) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- Degree 2: the boundary of a triangle.

module _ (V : Set) (X₁ : Set) (d : X₁ → V × V) where

  private
    L₁ : Data 1
    L₁ = fst (tower zero) (fst base V , X₁ , λ x → fst (cone0E V) (d x))

    Xs₁ : Fam 1
    Xs₁ = fst L₁

    G₁ : ThForm 1 Xs₁
    G₁ = fst (snd L₁)

  Tup : Set
  Tup = V × V × V × X₁ × X₁ × X₁

  maps1 : Tup → ConeMaps Xs₁ G₁
  maps1 (x0 , x1 , x2 , y01 , y12 , y02) fzero (keep (keep (skip done)) , s<s z<s) = y01
  maps1 (x0 , x1 , x2 , y01 , y12 , y02) fzero (keep (skip (keep done)) , s<s z<s) = y02
  maps1 (x0 , x1 , x2 , y01 , y12 , y02) fzero (skip (keep (keep done)) , s<s z<s) = y12
  maps1 (x0 , x1 , x2 , y01 , y12 , y02) (fsuc fzero) (keep (skip (skip done)) , z<s) = x0
  maps1 (x0 , x1 , x2 , y01 , y12 , y02) (fsuc fzero) (skip (keep (skip done)) , z<s) = x1
  maps1 (x0 , x1 , x2 , y01 , y12 , y02) (fsuc fzero) (skip (skip (keep done)) , z<s) = x2
  maps1 t fzero (skip (skip t') , _) = ⊥-elim (Th21 t')
  maps1 t (fsuc (fsuc ())) h

  maps1E : Tup ≃ ConeMaps Xs₁ G₁
  maps1E =
    maps1 , qinv→isEquiv rest (λ _ → refl) (λ c → funext (λ b → funext (lem c b)))
    where
      rest : ConeMaps Xs₁ G₁ → Tup
      rest c = c (fsuc fzero) (w0 , z<s) , c (fsuc fzero) (w1 , z<s) , c (fsuc fzero) (w2 , z<s)
             , c fzero (e01 , s<s z<s) , c fzero (e12 , s<s z<s) , c fzero (e02 , s<s z<s)

      lem : (c : ConeMaps Xs₁ G₁) (b : Ob 1) (h : Up 1 b) → maps1 (rest c) b h ≡ c b h
      lem c fzero (keep (keep (skip done)) , s<s z<s) = refl
      lem c fzero (keep (skip (keep done)) , s<s z<s) = refl
      lem c fzero (skip (keep (keep done)) , s<s z<s) = refl
      lem c (fsuc fzero) (keep (skip (skip done)) , z<s) = refl
      lem c (fsuc fzero) (skip (keep (skip done)) , z<s) = refl
      lem c (fsuc fzero) (skip (skip (keep done)) , z<s) = refl
      lem c fzero (skip (skip t') , _) = ⊥-elim (Th21 t')
      lem c (fsuc (fsuc ())) h

  -- The six incidences of a triangle: each vertex is the corresponding
  -- endpoint of each edge through it.
  Laws : Tup → Set
  Laws (x0 , x1 , x2 , y01 , y12 , y02) =
      (x0 ≡ fst (d y01)) × (x1 ≡ snd (d y01))
    × (x1 ≡ fst (d y12)) × (x2 ≡ snd (d y12))
    × (x0 ≡ fst (d y02)) × (x2 ≡ snd (d y02))

  lawE : (t : Tup) → Laws t ≃ ConeLaw Xs₁ G₁ (maps1 t)
  lawE t@(x0 , x1 , x2 , y01 , y12 , y02) =
    asm , qinv→isEquiv rest (λ _ → refl)
            (λ λ' → funext (λ b → funext (λ b' → funext (λ g → funext (λ f → lem λ' b b' g f)))))
    where
      asm : Laws t → ConeLaw Xs₁ G₁ (maps1 t)
      asm (p1 , p2 , p3 , p4 , p5 , p6) fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) = p1
      asm (p1 , p2 , p3 , p4 , p5 , p6) fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) = p2
      asm (p1 , p2 , p3 , p4 , p5 , p6) fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) = p3
      asm (p1 , p2 , p3 , p4 , p5 , p6) fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) = p4
      asm (p1 , p2 , p3 , p4 , p5 , p6) fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) = p5
      asm (p1 , p2 , p3 , p4 , p5 , p6) fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) = p6
      asm ps fzero (fsuc fzero) g (skip (skip t') , _) = ⊥-elim (Th21 t')
      asm ps fzero        fzero            g f = ⊥-elim (Hm-top 1 g)
      asm ps (fsuc fzero) fzero            g f = ⊥-elim (Hm-up zero fzero g)
      asm ps (fsuc fzero) (fsuc fzero)     g f = ⊥-elim (Hm-top zero g)
      asm ps b            (fsuc (fsuc ())) g f
      asm ps (fsuc (fsuc ())) b'           g f

      rest : ConeLaw Xs₁ G₁ (maps1 t) → Laws t
      rest λ' = λ' fzero (fsuc fzero) (v0₁ , z<s) (e01 , s<s z<s)
              , λ' fzero (fsuc fzero) (v1₁ , z<s) (e01 , s<s z<s)
              , λ' fzero (fsuc fzero) (v0₁ , z<s) (e12 , s<s z<s)
              , λ' fzero (fsuc fzero) (v1₁ , z<s) (e12 , s<s z<s)
              , λ' fzero (fsuc fzero) (v0₁ , z<s) (e02 , s<s z<s)
              , λ' fzero (fsuc fzero) (v1₁ , z<s) (e02 , s<s z<s)

      lem : (λ' : ConeLaw Xs₁ G₁ (maps1 t)) (b b' : Ob 1) (g : Hm 1 b b') (f : Up 1 b)
          → asm (rest λ') b b' g f ≡ λ' b b' g f
      lem λ' fzero (fsuc fzero) (keep (skip done) , z<s) (keep (keep (skip done)) , s<s z<s) = refl
      lem λ' fzero (fsuc fzero) (skip (keep done) , z<s) (keep (keep (skip done)) , s<s z<s) = refl
      lem λ' fzero (fsuc fzero) (keep (skip done) , z<s) (skip (keep (keep done)) , s<s z<s) = refl
      lem λ' fzero (fsuc fzero) (skip (keep done) , z<s) (skip (keep (keep done)) , s<s z<s) = refl
      lem λ' fzero (fsuc fzero) (keep (skip done) , z<s) (keep (skip (keep done)) , s<s z<s) = refl
      lem λ' fzero (fsuc fzero) (skip (keep done) , z<s) (keep (skip (keep done)) , s<s z<s) = refl
      lem λ' fzero (fsuc fzero) g (skip (skip t') , _) = ⊥-elim (Th21 t')
      lem λ' fzero        fzero            g f = ⊥-elim (Hm-top 1 g)
      lem λ' (fsuc fzero) fzero            g f = ⊥-elim (Hm-up zero fzero g)
      lem λ' (fsuc fzero) (fsuc fzero)     g f = ⊥-elim (Hm-top zero g)
      lem λ' b            (fsuc (fsuc ())) g f
      lem λ' (fsuc (fsuc ())) b'           g f

  coneTup : Σ Tup Laws ≃ ConeOf L₁
  coneTup = Σ-fib lawE ● Σ-base maps1E (ConeLaw Xs₁ G₁)

-- With X₁ the total space of a family of edges, a cone is a triangle
-- boundary of the dependent tower.
cone1E : (D : Dep≤1) → B₂ D ≃ Σ (Tup (fst D) (Σ (fst D × fst D) (λ w → snd D (fst w) (snd w))) fst)
                                 (Laws (fst D) (Σ (fst D × fst D) (λ w → snd D (fst w) (snd w))) fst)
cone1E (V , E) =
    to , qinv→isEquiv from (λ _ → refl)
           (λ { ((x0 , x1 , x2 , ((_ , _) , u) , ((_ , _) , v) , ((_ , _) , w))
                , refl , refl , refl , refl , refl , refl) → refl })
  where
    X₁ : Set
    X₁ = Σ (V × V) (λ w → E (fst w) (snd w))

    to : B₂ (V , E) → Σ (Tup V X₁ fst) (Laws V X₁ fst)
    to (a , b , c , u , v , w) =
      (a , b , c , ((a , b) , u) , ((b , c) , v) , ((a , c) , w)) , refl , refl , refl , refl , refl , refl

    from : Σ (Tup V X₁ fst) (Laws V X₁ fst) → B₂ (V , E)
    from ((x0 , x1 , x2 , ((a , b) , u) , ((b' , c) , v) , ((a' , c') , w)) , p1 , p2 , p3 , p4 , p5 , p6) =
        x0 , x1 , x2
      , tr (λ z → E (fst z) (snd z)) (sym (×-path p1 p2)) u
      , tr (λ z → E (fst z) (snd z)) (sym (×-path p3 p4)) v
      , tr (λ z → E (fst z) (snd z)) (sym (×-path p5 p6)) w

------------------------------------------------------------------------
-- Degree ≤ 2.

e2 : Dep≤2 ≃ Data 2
e2 =
    curryE
  ● Σ-fib (λ D → famMapInv ● Σ-fib (λ X → postE (cone1E D ● coneTup (fst D) _ fst)))
  ● Σ-base e1 (λ L → Σ Set (λ X → X → ConeOf L))
  ● tower 1
  where
    curryE : Dep≤2 ≃ Σ Dep≤1 (λ D → B₂ D → Set)
    curryE = (λ { (V , E , T) → (V , E) , (λ { (a , b , c , x , y , z) → T a b c x y z }) })
           , qinv→isEquiv (λ { ((V , E) , T) → V , E , (λ a b c x y z → T (a , b , c , x , y , z)) })
                          (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- The comparisons.

SST≤1≃Dep≤1 : SL.SST≤ 1 ≃ Dep≤1
SST≤1≃Dep≤1 = SL.SST≤-Data 1 (s<s z<s) ● ≃-sym e1

SST≤2≃Dep≤2 : SL.SST≤ 2 ≃ Dep≤2
SST≤2≃Dep≤2 = SL.SST≤-Data 2 (s<s (s<s z<s)) ● ≃-sym e2
