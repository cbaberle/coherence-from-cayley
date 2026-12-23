{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Assorted lemmas on triangles over varying edges: how they are transported,
-- how canonical composites step, and paths of three triangles that share
-- edges.
--
--   tr3ᵛ, po3-∙   transport of a triangle family along paths of its
--                 three relations, and the composition of two steps;
--   apo3-₂₃, apo3-₁₂, apo3-₂   a fibrewise map of triangles that moves
--                 two relation slots (resp. one) carries a step over
--                 the paths to one over their images; the untouched
--                 slot's path is passed on unchanged (no ap id);
--   canStep       a canonical composite (the centre of a family of
--                 composites, as a function of its two edges) steps
--                 along any two edge paths, over the ap₂ of the
--                 composite (Squares.Composites.ctxC restricts on the nose);
--   KJT           the junction Tower.Junction (from the tower's nI to the
--                 cube's constant) applied to a triangle over the
--                 junctioned relation (JT, a dependent transport along
--                 KJ's rI, so its 2→3 relation is KJ.One.J on the
--                 nose), and its level step over KJ.Two.Jstep (JTstep,
--                 by path induction on a based path out of (ν , refl));
--   PTT.pathTT    a path in the total space of three triangles sharing
--                 their edges (Chain3.WedgeTower.TT's shape) from paths of
--                 the six relations (points fixed) and three steps.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step43 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.Cube.Tower.Junction as KJ

------------------------------------------------------------------------
-- Triangle transports and their composition.

ap₂ᵛ : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
ap₂ᵛ f refl refl = refl

-- Opaque, so that a stuck transport is compared by its arguments (its
-- paths are never whnf'd at the cube's point); the lemmas below are
-- proved inside the block.
opaque
  tr3ᵛ : {A B C : Set} (T : A → B → C → Set) {a a' : A} {b b' : B} {c c' : C}
       → a ≡ a' → b ≡ b' → c ≡ c' → T a b c → T a' b' c'
  tr3ᵛ T refl refl refl t = t

  po3-∙ : {A B C : Set} (T : A → B → C → Set) {a a' a'' : A} {b b' b'' : B} {c c' c'' : C}
          (p : a ≡ a') (q : b ≡ b') (r : c ≡ c') (p' : a' ≡ a'') (q' : b' ≡ b'') (r' : c' ≡ c'')
          {x : T a b c} {y : T a' b' c'} {z : T a'' b'' c''}
        → tr3ᵛ T p q r x ≡ y → tr3ᵛ T p' q' r' y ≡ z → tr3ᵛ T (p ∙ p') (q ∙ q') (r ∙ r') x ≡ z
  po3-∙ T refl refl refl p' q' r' refl s = s

  ------------------------------------------------------------------------
  -- Fibrewise maps of triangles.

  -- moving slots 2 and 3 (an operation at the third vertex)
  apo3-₂₃ : {A B C B' C' : Set} (T : A → B → C → Set) (T' : A → B' → C' → Set)
            (f : B → B') (g : C → C') (h : {a : A} {b : B} {c : C} → T a b c → T' a (f b) (g c))
            {a a' : A} {b b' : B} {c c' : C} (p : a ≡ a') (q : b ≡ b') (r : c ≡ c') {x : T a b c} {y : T a' b' c'}
          → tr3ᵛ T p q r x ≡ y → tr3ᵛ T' p (ap f q) (ap g r) (h x) ≡ h y
  apo3-₂₃ T T' f g h refl refl refl refl = refl

  -- moving slots 1 and 2 (an operation at the second vertex)
  apo3-₁₂ : {A B C A' B' : Set} (T : A → B → C → Set) (T' : A' → B' → C → Set)
            (f : A → A') (g : B → B') (h : {a : A} {b : B} {c : C} → T a b c → T' (f a) (g b) c)
            {a a' : A} {b b' : B} {c c' : C} (p : a ≡ a') (q : b ≡ b') (r : c ≡ c') {x : T a b c} {y : T a' b' c'}
          → tr3ᵛ T p q r x ≡ y → tr3ᵛ T' (ap f p) (ap g q) r (h x) ≡ h y
  apo3-₁₂ T T' f g h refl refl refl refl = refl

  -- moving slot 2 only
  apo3-₂ : {A B C B' : Set} (T : A → B → C → Set) (T' : A → B' → C → Set)
           (g : B → B') (h : {a : A} {b : B} {c : C} → T a b c → T' a (g b) c)
           {a a' : A} {b b' : B} {c c' : C} (p : a ≡ a') (q : b ≡ b') (r : c ≡ c') {x : T a b c} {y : T a' b' c'}
         → tr3ᵛ T p q r x ≡ y → tr3ᵛ T' p (ap g q) r (h x) ≡ h y
  apo3-₂ T T' g h refl refl refl refl = refl

  ------------------------------------------------------------------------
  -- Canonical composites step along their edges.

  canStep : {A B C : Set} {T : A → B → C → Set} (f : (a : A) (b : B) → Σ C (T a b))
            {a a' : A} {b b' : B} (p : a ≡ a') (q : b ≡ b')
          → tr3ᵛ T p q (ap₂ᵛ (λ a b → fst (f a b)) p q) (snd (f a b)) ≡ snd (f a' b')
  canStep f refl refl = refl

------------------------------------------------------------------------
-- The junction from the tower's nI to the cube's constant, on triangles.

module KJT {NI Xθ : Set} (pNI : isProp NI) (x₀ : Xθ) (ν : Xθ → NI)
           (C : NI → Set) (D : Set) (R : (μ : Xθ → NI) → C (μ x₀) → D → Set)
           (Lp : Set) (N₁ : (n : NI) → Lp → C n → Set) (R₁₃ : Lp → D → Set)
           (T : (μ : Xθ → NI) (l : Lp) (c : C (μ x₀)) (d : D) → N₁ (μ x₀) l c → R μ c d → R₁₃ l d → Set) where

  open KJ.Junc pNI x₀ ν

  trN : {l : Lp} {c : C (ν x₀)} {m : NI} (e : ν x₀ ≡ m) → N₁ (ν x₀) l c → N₁ m l (tr C e c)
  trN refl x = x

  F : {l : Lp} {c : C (ν x₀)} {d : D} (r₁₂ : N₁ (ν x₀) l c) (r₁₃ : R₁₃ l d) (ι : Ix) → One.B C D R c d ι → Set
  F {l} {c} {d} r₁₂ r₁₃ (μ , e) r = T μ l (tr C e c) d (trN e r₁₂) r r₁₃

  opaque
    trDep : {l : Lp} {c : C (ν x₀)} {d : D} (r₁₂ : N₁ (ν x₀) l c) (r₁₃ : R₁₃ l d) {ι ι' : Ix} (p : ι ≡ ι')
            {r : One.B C D R c d ι} → F r₁₂ r₁₃ ι r → F r₁₂ r₁₃ ι' (tr (One.B C D R c d) p r)
    trDep r₁₂ r₁₃ refl t = t

  JT : {l : Lp} {c : C (ν x₀)} {d : D} {r₁₂ : N₁ (ν x₀) l c} {r : R ν c d} {r₁₃ : R₁₃ l d}
     → T ν l c d r₁₂ r r₁₃ → T (λ _ → ν x₀) l c d r₁₂ (One.J C D R r) r₁₃
  JT {r₁₂ = r₁₂} {r₁₃ = r₁₃} t = trDep r₁₂ r₁₃ rI t

-- Its level step: the level-(suc i) data project fibrewise (pC, pD, pL;
-- pR as in KJ.Two, pN, p₁₃ and pT likewise).
module KJTStep {NI Xθ : Set} (pNI : isProp NI) (x₀ : Xθ) (ν : Xθ → NI)
           (C C' : NI → Set) (pC : {n : NI} → C' n → C n) (D D' : Set) (pD : D' → D)
           (R : (μ : Xθ → NI) → C (μ x₀) → D → Set) (R' : (μ : Xθ → NI) → C' (μ x₀) → D' → Set)
           (pR : (μ : Xθ → NI) {c : C' (μ x₀)} {d : D'} → R' μ c d → R μ (pC c) (pD d))
           (Lp Lp' : Set) (pL : Lp' → Lp)
           (N₁ : (n : NI) → Lp → C n → Set) (N₁' : (n : NI) → Lp' → C' n → Set)
           (pN : (n : NI) {l : Lp'} {c : C' n} → N₁' n l c → N₁ n (pL l) (pC c))
           (R₁₃ : Lp → D → Set) (R₁₃' : Lp' → D' → Set) (p₁₃ : {l : Lp'} {d : D'} → R₁₃' l d → R₁₃ (pL l) (pD d))
           (T : (μ : Xθ → NI) (l : Lp) (c : C (μ x₀)) (d : D) → N₁ (μ x₀) l c → R μ c d → R₁₃ l d → Set)
           (T' : (μ : Xθ → NI) (l : Lp') (c : C' (μ x₀)) (d : D') → N₁' (μ x₀) l c → R' μ c d → R₁₃' l d → Set)
           (pT : (μ : Xθ → NI) {l : Lp'} {c : C' (μ x₀)} {d : D'} {r₁₂ : N₁' (μ x₀) l c} {r : R' μ c d} {r₁₃ : R₁₃' l d}
               → T' μ l c d r₁₂ r r₁₃ → T μ (pL l) (pC c) (pD d) (pN (μ x₀) r₁₂) (pR μ r) (p₁₃ r₁₃)) where

  open KJ.Junc pNI x₀ ν
  module W  = Two C C' pC D D' pD R R' pR

  -- the junction on both levels, by their full names (no module copies,
  -- so that consumers meet them by their arguments)
  KF = KJT.F pNI x₀ ν C D R Lp N₁ R₁₃ T
  KF' = KJT.F pNI x₀ ν C' D' R' Lp' N₁' R₁₃' T'
  KtrN = KJT.trN pNI x₀ ν C D R Lp N₁ R₁₃ T
  KtrN' = KJT.trN pNI x₀ ν C' D' R' Lp' N₁' R₁₃' T'
  KtrDep = KJT.trDep pNI x₀ ν C D R Lp N₁ R₁₃ T
  KtrDep' = KJT.trDep pNI x₀ ν C' D' R' Lp' N₁' R₁₃' T'

  -- pN along e commutes with trN
  trNnat : {l : Lp'} {c : C' (ν x₀)} {m : NI} (e : ν x₀ ≡ m) (x : N₁' (ν x₀) l c)
         → tr (λ c₀ → N₁ m (pL l) c₀) (W.trnat e c) (pN m (KtrN' e x)) ≡ KtrN e (pN (ν x₀) x)
  trNnat refl x = refl

  -- the projection of triangles at any index
  ΦT : {l : Lp'} {c : C' (ν x₀)} {d : D'} (r₁₂ : N₁' (ν x₀) l c) (r₁₃ : R₁₃' l d) (ι : Ix) {r : One.B C' D' R' c d ι}
     → KF' r₁₂ r₁₃ ι r → KF (pN (ν x₀) r₁₂) (p₁₃ r₁₃) ι (W.Φ c d ι r)
  ΦT {l} {c} {d} r₁₂ r₁₃ (μ , e) {r} t =
    J₂ (W.trnat e c) (trNnat e r₁₂) (pT μ t)
    where
      J₂ : {c₀ c₁ : C (μ x₀)} (q : c₀ ≡ c₁) {u₀ : N₁ (μ x₀) (pL l) c₀} {u₁ : N₁ (μ x₀) (pL l) c₁}
         → tr (λ c' → N₁ (μ x₀) (pL l) c') q u₀ ≡ u₁ → {s : R μ c₀ (pD d)}
         → T μ (pL l) c₀ (pD d) u₀ s (p₁₃ r₁₃) → T μ (pL l) c₁ (pD d) u₁ (tr (λ c' → R μ c' (pD d)) q s) (p₁₃ r₁₃)
      J₂ refl refl t' = t'

  -- the step at any based path out of (ν , refl)
  opaque
   unfolding KJT.trDep
   stepG : {l : Lp'} {c : C' (ν x₀)} {d : D'} (r₁₂ : N₁' (ν x₀) l c) (r₁₃ : R₁₃' l d) {ι' : Ix} (p : (ν , refl) ≡ ι')
           {r : R' ν c d} (t : T' ν l c d r₁₂ r r₁₃)
         → tr (KF (pN (ν x₀) r₁₂) (p₁₃ r₁₃) ι') (W.trΦ c d p r) (ΦT r₁₂ r₁₃ ι' (KtrDep' r₁₂ r₁₃ p t))
           ≡ KtrDep (pN (ν x₀) r₁₂) (p₁₃ r₁₃) p (pT ν t)
   stepG r₁₂ r₁₃ refl t = refl

  -- at rI: the projected junctioned triangle, along Jstep, is the
  -- junctioned projected triangle
  JTstep : {l : Lp'} {c : C' (ν x₀)} {d : D'} {r₁₂ : N₁' (ν x₀) l c} {r : R' ν c d} {r₁₃ : R₁₃' l d}
           (t : T' ν l c d r₁₂ r r₁₃)
         → tr (λ s → T (λ _ → ν x₀) (pL l) (pC c) (pD d) (pN (ν x₀) r₁₂) s (p₁₃ r₁₃)) (W.Jstep r)
              (pT (λ _ → ν x₀) (KJT.JT pNI x₀ ν C' D' R' Lp' N₁' R₁₃' T' t))
           ≡ KJT.JT pNI x₀ ν C D R Lp N₁ R₁₃ T (pT ν t)
  JTstep {r₁₂ = r₁₂} {r₁₃ = r₁₃} t = stepG r₁₂ r₁₃ rI t

------------------------------------------------------------------------
-- Paths in the total space of three triangles sharing their edges.

module PTT {P₁ P₂ P₃ P₄ : Set}
           (R₁₂ : P₁ → P₂ → Set) (R₂₃ : P₂ → P₃ → Set) (R₁₃ : P₁ → P₃ → Set)
           (R₃₄ : P₃ → P₄ → Set) (R₂₄ : P₂ → P₄ → Set) (R₁₄ : P₁ → P₄ → Set)
           (TD : (γ₁ : P₁) (γ₂ : P₂) (γ₃ : P₃) → R₁₂ γ₁ γ₂ → R₂₃ γ₂ γ₃ → R₁₃ γ₁ γ₃ → Set)
           (TX : (γ₂ : P₂) (γ₃ : P₃) (γ₄ : P₄) → R₂₃ γ₂ γ₃ → R₃₄ γ₃ γ₄ → R₂₄ γ₂ γ₄ → Set)
           (TA : (γ₁ : P₁) (γ₃ : P₃) (γ₄ : P₄) → R₁₃ γ₁ γ₃ → R₃₄ γ₃ γ₄ → R₁₄ γ₁ γ₄ → Set) where

  TTg : Set
  TTg = Σ P₁ (λ γ₁ → Σ P₂ (λ γ₂ → Σ P₃ (λ γ₃ → Σ P₄ (λ γ₄ → Σ (R₁₂ γ₁ γ₂) (λ γ₁₂ → Σ (R₂₃ γ₂ γ₃) (λ γ₂₃ →
        Σ (R₁₃ γ₁ γ₃) (λ γ₁₃ → Σ (R₃₄ γ₃ γ₄) (λ γ₃₄ → Σ (R₂₄ γ₂ γ₄) (λ γ₂₄ → Σ (R₁₄ γ₁ γ₄) (λ γ₁₄ →
          TD γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃ × (TX γ₂ γ₃ γ₄ γ₂₃ γ₃₄ γ₂₄ × TA γ₁ γ₃ γ₄ γ₁₃ γ₃₄ γ₁₄)))))))))))

  opaque
   unfolding tr3ᵛ
   pathTT : {γ₁ : P₁} {γ₂ : P₂} {γ₃ : P₃} {γ₄ : P₄}
            {x₁₂ y₁₂ : R₁₂ γ₁ γ₂} {x₂₃ y₂₃ : R₂₃ γ₂ γ₃} {x₁₃ y₁₃ : R₁₃ γ₁ γ₃}
            {x₃₄ y₃₄ : R₃₄ γ₃ γ₄} {x₂₄ y₂₄ : R₂₄ γ₂ γ₄} {x₁₄ y₁₄ : R₁₄ γ₁ γ₄}
            (e₁₂ : x₁₂ ≡ y₁₂) (e₂₃ : x₂₃ ≡ y₂₃) (e₁₃ : x₁₃ ≡ y₁₃) (e₃₄ : x₃₄ ≡ y₃₄) (e₂₄ : x₂₄ ≡ y₂₄) (e₁₄ : x₁₄ ≡ y₁₄)
            {d : TD γ₁ γ₂ γ₃ x₁₂ x₂₃ x₁₃} {d' : TD γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃}
            {x : TX γ₂ γ₃ γ₄ x₂₃ x₃₄ x₂₄} {x' : TX γ₂ γ₃ γ₄ y₂₃ y₃₄ y₂₄}
            {a : TA γ₁ γ₃ γ₄ x₁₃ x₃₄ x₁₄} {a' : TA γ₁ γ₃ γ₄ y₁₃ y₃₄ y₁₄}
          → tr3ᵛ (TD γ₁ γ₂ γ₃) e₁₂ e₂₃ e₁₃ d ≡ d'
          → tr3ᵛ (TX γ₂ γ₃ γ₄) e₂₃ e₃₄ e₂₄ x ≡ x'
          → tr3ᵛ (TA γ₁ γ₃ γ₄) e₁₃ e₃₄ e₁₄ a ≡ a'
          → _≡_ {A = TTg} (γ₁ , γ₂ , γ₃ , γ₄ , x₁₂ , x₂₃ , x₁₃ , x₃₄ , x₂₄ , x₁₄ , d , x , a)
                          (γ₁ , γ₂ , γ₃ , γ₄ , y₁₂ , y₂₃ , y₁₃ , y₃₄ , y₂₄ , y₁₄ , d' , x' , a')
   pathTT refl refl refl refl refl refl refl refl refl = refl
