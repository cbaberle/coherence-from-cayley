{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A given relation on triangles of arrows agrees with the canonical one once
-- a single equation holds for each composable pair, if it has unique
-- quotients.
--
-- Naturality supplies its triangle relations in their own form, and the
-- simplicial model reads triangles in the canonical form of Letters.Graphs
-- (Graphs.Step01.CanTri.TlC).  Along the path between the two, triangles of
-- cells are carried back and forth.  The packages S₁, S₂, S₁₃ on the three
-- edges, with their closures, are fixed here.
--
--   eqInd      equivalence induction for families of types over any
--              index type (univalence and Setup.GraphPackages.hindL);
--   Side       a triangle relation with its closure (NatTri's Tl, Tlm);
--   Ix, unc,   the relation uncurried over Σ a b u₀ (Tot a b u₀);
--   cur        cur ∘ unc is the identity judgmentally, unc ∘ cur by η;
--   TlmZ       a closure read at uncurried arguments;
--   Compat     a fibrewise equivalence of relations carries one
--              closure to the other;
--   sidePath   a fibrewise equivalence with Compat gives a path of
--              sides (equivalence induction, then funext);
--   ψ-equiv    over a family with a contractible total and a point d₀ over
--              c, the map (x ≡ c) → P x by path induction is an equivalence;
--   ctr3       contractibility of the triangle data over u₀, from
--              functional S₁, S₁₃ and unique quotients (D23);
--   Can.Cmp    for a given side (Tl, Tlm) with d₀ (the canonical point
--              satisfies Tl), functional S₁, S₁₃ and D23:
--                Ψ        an equivalence TlC ≃ Tl;
--                CC       the one remaining condition: at the canonical
--                         points, Ψ of the canonical closure clo is the
--                         given closure of d₀ and d₀;
--                canPath  (TlC cpt, TlmC clo) ≡ (Tl, Tlm) from CC;
--                toC,     NatTri's context triangles over the given
--                fromC    side to triangles over the canonical one, and
--                         back (tr along canPath), with the round trips;
--   triTl      NatTri's context triangles carried along any path of
--              sides over the same packages (edges unchanged).
--
-- So over fixed packages the comparison costs exactly CC, a single equation
-- per composable pair.  It is not automatic: the closures are not
-- propositions, since the values of TlC are identity types of Tot, whose
-- paths are 2-paths of the third type of arrows.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Main using (module NatTri)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (D23)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Graphs.Step01 using (module CanTri)
open import Cayley.Comparison.Cube.Setup.GraphPackages using (hindL)

------------------------------------------------------------------------
-- Equivalence induction for families of types.

module _ {I : Set ℓ} (P : I → Set) where

  FamEq : (I → Set) → Set ℓ
  FamEq P' = (i : I) → P i ≃ P' i

  eqInd : (Φ : (P' : I → Set) → FamEq P' → Set ℓ'') → Φ P (λ _ → ≃-refl)
        → (P' : I → Set) (E : FamEq P') → Φ P' E
  eqInd Φ b P' E =
    tr (Φ P') (funext (λ i → ua-β (E i)))
       (hindL {f = P} (λ P'' K → Φ P'' (λ i → idtoeqv (K i))) b P' (λ i → ua (E i)))

------------------------------------------------------------------------
-- The J-map out of a based identity family is an equivalence onto any
-- family with a contractible total.

module _ {A : Set} (P : A → Set) (c : A) (d₀ : P c) where

  ψ : (x : A) → x ≡ c → P x
  ψ _ refl = d₀

  module _ (cP : isContr (Σ A P)) where

    private
      pP : (w : Σ A P) → w ≡ (c , d₀)
      pP w = sym (snd cP w) ∙ snd cP (c , d₀)

      φ : (x : A) → P x → x ≡ c
      φ x d = ap fst (pP (x , d))

      ψφ : (w : Σ A P) (r : w ≡ (c , d₀)) → ψ (fst w) (ap fst r) ≡ snd w
      ψφ _ refl = refl

      φψ : (x : A) (e : x ≡ c) → φ x (ψ x e) ≡ e
      φψ _ refl = ap (ap fst) (∙-invˡ (snd cP (c , d₀)))

    ψ-equiv : (x : A) → (x ≡ c) ≃ P x
    ψ-equiv x = ψ x , qinv→isEquiv (φ x) (φψ x) (λ d → ψφ (x , d) (pP (x , d)))

------------------------------------------------------------------------
-- Contractibility of a Σ over two contractible types and a family of
-- contractible quotients.

ctr3 : {A₁ A₃ : Set} (B : A₁ → A₃ → Set) (C : (x : A₁) (y : A₃) → B x y → Set)
     → isContr A₁ → isContr A₃ → ((x : A₁) (y : A₃) → isContr (Σ (B x y) (C x y)))
     → isContr (Σ (Σ A₁ (λ x → Σ A₃ (λ y → B x y))) (λ z → C (fst z) (fst (snd z)) (snd (snd z))))
ctr3 {A₁} {A₃} B C (x₀ , hx) (y₀ , hy) k =
  ((x₀ , (y₀ , fst (fst (k x₀ y₀)))) , snd (fst (k x₀ y₀))) ,
  λ w → hlp (fst (fst w)) (fst (snd (fst w))) (hx (fst (fst w))) (hy (fst (snd (fst w)))) (snd (snd (fst w))) (snd w)
  where
    hlp : (x : A₁) (y : A₃) → x₀ ≡ x → y₀ ≡ y → (b : B x y) (cc : C x y b)
        → _≡_ {A = Σ (Σ A₁ (λ x' → Σ A₃ (λ y' → B x' y'))) (λ z → C (fst z) (fst (snd z)) (snd (snd z)))}
              ((x₀ , (y₀ , fst (fst (k x₀ y₀)))) , snd (fst (k x₀ y₀))) ((x , (y , b)) , cc)
    hlp _ _ refl refl b cc = ap (λ q → (x₀ , (y₀ , fst q)) , snd q) (snd (k x₀ y₀) (b , cc))

------------------------------------------------------------------------
-- Sides over fixed packages.

module TlSide {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
       (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
       (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
       (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
       (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
       (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
            → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
       (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
       (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
            → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
       (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
       (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
             → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f)) where

  open Syntax using (Con)
  module CT = CanTri ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃
  open CT using (Tot ; comp)

  TlT : Set₁
  TlT = (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b)

  TlmT : TlT → Set
  TlmT = TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃

  Side : Set₁
  Side = Σ TlT TlmT

  ----------------------------------------------------------------------
  -- Uncurrying over the Σ-total of the triangle data.

  Ix : Set
  Ix = Σ Ob₁ (λ a → Σ Ob₁ (λ b → Σ (H₁ a b) (λ u₀ → Tot a b u₀)))

  ix : (a b : Ob₁) (u₀ : H₁ a b) → Tot a b u₀ → Ix
  ix a b u₀ z = a , (b , (u₀ , z))

  uncZ : TlT → (a b : Ob₁) (u₀ : H₁ a b) → Tot a b u₀ → Set
  uncZ Tl a b u₀ z = Tl a b u₀ (fst (fst z)) (fst (fst (snd z))) (snd (fst z)) (snd (snd z)) (snd (fst (snd z)))

  unc : TlT → Ix → Set
  unc Tl i = uncZ Tl (fst i) (fst (snd i)) (fst (snd (snd i))) (snd (snd (snd i)))

  cur : (Ix → Set) → TlT
  cur P a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃ = P (a , (b , (u₀ , ((u₁ , s₁₂) , ((u₂ , s₁₃) , s₂₃)))))

  -- A closure at Σ-total arguments.
  TlmZ : (Tl : TlT) → TlmT Tl → (a b c : Ob₁) {g : H₁ b c} {f : H₁ a b} (zg : Tot b c g) (zf : Tot a b f)
       → uncZ Tl b c g zg → uncZ Tl a b f zf → uncZ Tl a c (m₁ a b c g f) (comp a b c zg zf)
  TlmZ Tl Tlm a b c zg zf hg hf = Tlm a b c hg hf

  -- Closures agree from agreement at Σ-total arguments.
  private
    TlmF : TlT → Set
    TlmF Tl = (a b c : Ob₁) (g : H₁ b c) (f : H₁ a b) (zg : Tot b c g) (zf : Tot a b f)
            → uncZ Tl b c g zg → uncZ Tl a b f zf → uncZ Tl a c (m₁ a b c g f) (comp a b c zg zf)

    flatT : (Tl : TlT) → TlmT Tl → TlmF Tl
    flatT Tl Tlm a b c g f zg zf = TlmZ Tl Tlm a b c {g} {f} zg zf

    recur : (Tl : TlT) → TlmF Tl → TlmT Tl
    recur Tl F a b c {g₁} {g₂} {g₃} {f₁} {f₂} {f₃} {g₁₂} {g₂₃} {g₁₃} {f₁₂} {f₂₃} {f₁₃} hg hf =
      F a b c g₁ f₁ ((g₂ , g₁₂) , ((g₃ , g₁₃) , g₂₃)) ((f₂ , f₁₂) , ((f₃ , f₁₃) , f₂₃)) hg hf

  tlm-ext : (Tl : TlT) (Tlm Tlm' : TlmT Tl)
          → ((a b c : Ob₁) {g : H₁ b c} {f : H₁ a b} (zg : Tot b c g) (zf : Tot a b f)
             (hg : uncZ Tl b c g zg) (hf : uncZ Tl a b f zf)
             → TlmZ Tl Tlm a b c zg zf hg hf ≡ TlmZ Tl Tlm' a b c zg zf hg hf)
          → Tlm ≡ Tlm'
  tlm-ext Tl Tlm Tlm' H =
    ap (recur Tl) {flatT Tl Tlm} {flatT Tl Tlm'}
       (funext λ a → funext λ b → funext λ c → funext λ g → funext λ f →
        funext λ zg → funext λ zf → funext λ hg → funext λ hf → H a b c {g} {f} zg zf hg hf)

  ----------------------------------------------------------------------
  -- A fibrewise equivalence carrying one closure to the other gives a
  -- path of sides.

  Compat : (Tl : TlT) (Tlm : TlmT Tl) (P' : Ix → Set) (E : FamEq (unc Tl) P') (Tlm' : TlmT (cur P')) → Set
  Compat Tl Tlm P' E Tlm' =
    (a b c : Ob₁) {g : H₁ b c} {f : H₁ a b} (zg : Tot b c g) (zf : Tot a b f)
    (hg : uncZ Tl b c g zg) (hf : uncZ Tl a b f zf)
    → fst (E (ix a c (m₁ a b c g f) (comp a b c zg zf))) (TlmZ Tl Tlm a b c zg zf hg hf)
      ≡ TlmZ (cur P') Tlm' a b c zg zf (fst (E (ix b c g zg)) hg) (fst (E (ix a b f zf)) hf)

  sidePath : (Tl : TlT) (Tlm : TlmT Tl) (P' : Ix → Set) (E : FamEq (unc Tl) P') (Tlm' : TlmT (cur P'))
           → Compat Tl Tlm P' E Tlm' → _≡_ {A = Side} (Tl , Tlm) (cur P' , Tlm')
  sidePath Tl Tlm =
    eqInd (unc Tl)
      (λ P' E → (Tlm' : TlmT (cur P')) → Compat Tl Tlm P' E Tlm' → _≡_ {A = Side} (Tl , Tlm) (cur P' , Tlm'))
      (λ Tlm' C → ap (λ z → _,_ {B = TlmT} Tl z) (tlm-ext Tl Tlm Tlm' C))

  ----------------------------------------------------------------------
  -- NatTri's context triangles along a path of sides.

  module _ (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
           {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂}
           {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
           {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃} where

    TriAt : Side → Set
    TriAt D = NatTri.⟦_⟧Cᵀ ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ (fst D) (snd D)
                           Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃

    triTl : {D D' : Side} → D ≡ D' → TriAt D → TriAt D'
    triTl = tr TriAt

    triTl⁻ : {D D' : Side} → D ≡ D' → TriAt D' → TriAt D
    triTl⁻ e = tr TriAt (sym e)

    triTl-ε : {D D' : Side} (e : D ≡ D') (t : TriAt D') → triTl e (triTl⁻ e t) ≡ t
    triTl-ε refl t = refl

  ----------------------------------------------------------------------
  -- The canonical-point side against a given one.

  module Can (cpt : (a b : Ob₁) (u₀ : H₁ a b) → Tot a b u₀) (clo : CT.CloTy cpt) where

    TlC : TlT
    TlC = CT.TlC cpt

    TlmC : TlmT TlC
    TlmC = CT.TlmC cpt clo

    module Cmp (Tl : TlT) (Tlm : TlmT Tl)
               (d₀ : (a b : Ob₁) (u₀ : H₁ a b) → uncZ Tl a b u₀ (cpt a b u₀))
               (f1 : (a b : Ob₁) (u₀ : H₁ a b) → isContr (Σ (H₂ (ι₁ a) (ι₁ b)) (S₁ a b u₀)))
               (f13 : (a b : Ob₁) (u₀ : H₁ a b) → isContr (Σ (H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))) (S₁₃ a b u₀)))
               (dq : (a b : Ob₁) → D23 (Tl a b)) where

      ctr : (a b : Ob₁) (u₀ : H₁ a b) → isContr (Σ (Tot a b u₀) (uncZ Tl a b u₀))
      ctr a b u₀ = ctr3 (λ w₁ w₃ → S₂ (ι₁ a) (ι₁ b) (fst w₁) (fst w₃))
                        (λ w₁ w₃ s → Tl a b u₀ (fst w₁) (fst w₃) (snd w₁) s (snd w₃))
                        (f1 a b u₀) (f13 a b u₀)
                        (λ w₁ w₃ → dq a b u₀ (fst w₁) (fst w₃) (snd w₁) (snd w₃))

      -- The J-map from TlC to Tl.
      Ψ : (a b : Ob₁) (u₀ : H₁ a b) (z : Tot a b u₀) → z ≡ cpt a b u₀ → uncZ Tl a b u₀ z
      Ψ a b u₀ = ψ (uncZ Tl a b u₀) (cpt a b u₀) (d₀ a b u₀)

      E : FamEq (unc TlC) (unc Tl)
      E i = ψ-equiv (uncZ Tl (fst i) (fst (snd i)) (fst (snd (snd i))))
                    (cpt (fst i) (fst (snd i)) (fst (snd (snd i))))
                    (d₀ (fst i) (fst (snd i)) (fst (snd (snd i))))
                    (ctr (fst i) (fst (snd i)) (fst (snd (snd i))))
                    (snd (snd (snd i)))

      -- The remaining condition, at the canonical points only.
      CC : Set
      CC = (a b c : Ob₁) (g : H₁ b c) (f : H₁ a b)
         → Ψ a c (m₁ a b c g f) (comp a b c (cpt b c g) (cpt a b f)) (clo a b c g f)
           ≡ TlmZ Tl Tlm a b c (cpt b c g) (cpt a b f) (d₀ b c g) (d₀ a b f)

      compat : CC → Compat TlC TlmC (unc Tl) E Tlm
      compat cc a b c {g} {f} zg zf hg hf = hlp zg zf hg hf
        where
          hlp : (zg : Tot b c g) (zf : Tot a b f) (hg : zg ≡ cpt b c g) (hf : zf ≡ cpt a b f)
              → Ψ a c (m₁ a b c g f) (comp a b c zg zf) (TlmZ TlC TlmC a b c zg zf hg hf)
                ≡ TlmZ Tl Tlm a b c zg zf (Ψ b c g zg hg) (Ψ a b f zf hf)
          hlp _ _ refl refl = cc a b c g f

      canPath : CC → _≡_ {A = Side} (TlC , TlmC) (Tl , Tlm)
      canPath cc = sidePath TlC TlmC (unc Tl) E Tlm (compat cc)

      -- NatTri's context triangles, both ways.
      module _ (cc : CC) (Γ : Con) {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
               {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ S₁ Sm₁ Γ γ₁ γ₂}
               {γ₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ S₂ Sm₂ Γ γ₂ γ₃}
               {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃ Sm₁₃ Γ γ₁ γ₃} where

        toC : TriAt Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} (Tl , Tlm) → TriAt Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} (TlC , TlmC)
        toC = triTl⁻ Γ (canPath cc)

        fromC : TriAt Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} (TlC , TlmC) → TriAt Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} (Tl , Tlm)
        fromC = triTl Γ (canPath cc)

        fromC-toC : (t : TriAt Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₁₃} (Tl , Tlm)) → fromC (toC t) ≡ t
        fromC-toC = triTl-ε Γ (canPath cc)
