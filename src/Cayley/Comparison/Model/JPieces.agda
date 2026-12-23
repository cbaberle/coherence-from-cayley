{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Lemmas for the J rule of the simplicial model: applied to data that are
-- coercions of the reflexive data, J returns a coercion of the base case.
--
-- They are stated for J in all its forms: at vertices, edges, and triangles
-- (the forms of the naturality relations), and above.
--
--   cong3, Jb-c,   generic outer lemmas: a three-argument family at
--   Jᶠ-c           related triples; J and Jᶠ at a coercion of refl are
--                  coercions of the base;
--   eP             IdV's label family at the reflexive diagram is a's
--                  label ≡ y: by cases, reflᶠ at levels 0 and 1, β2s at
--                  level 2, JD-β above;
--   Jstd-c, JR-c   Interp's Jstd and NatI's JR at a coercion of refl are
--                  coercions of the base (outer K);
--   JM             the one-clause body of Jt's labels at levels ≥ 3 over
--                  the lower term J₀: the Reedy J (JD) over the based-path
--                  diagram, with base Jᶠ on the top pair; JtF-refl: at a
--                  point related to the reflexive one it is a coercion of
--                  the base value.
--
-- At a triangle, an edge of the boundary is NatI's JR at the restricted
-- edge data (Jt's edge label at the restricted closure); JT needs JR at
-- the triangle's own vertex paths, with motives in the triangle's terms.
-- The vertex values are restricted along ⊙ᵉ-assoc by the model's dlab,
-- and the P- and C-level restriction proofs (labresΣ) are functions of
-- the vertex value and path, so they cannot be matched:
--
--   PX, PXC        labresΣ zero's body restated over the Γ-level data, so
--                  that matching the Γ-level data (outer K for the loops)
--                  reduces them to reflᶠ; judgmentally the model's at
--                  closed thinnings;
--   RD, Edge       the restriction data of a vertex, and an edge of the
--                  triangle over two of them: the restricted relation, the
--                  path-over coercion cvq (po2dl), and the edge motive in
--                  the triangle's terms (Ct);
--   jrdl           JR at the restricted data is a coercion of JR at the
--                  triangle's paths;
--   c-rf           refl at a coercion is a coercion of refl;
--   ct-ty          the edge motive in the triangle's terms, at the base,
--                  is the restricted motive at the base (the edge base is
--                  the restricted one coerced along it);
--   jrr            JR at restricted data that is a coercion of the
--                  reflexive data is a coercion of its base;
--   JT-c           NatTri's JT at data that is a coercion of the reflexive
--                  data is a coercion of its base.
------------------------------------------------------------------------

module Cayley.Comparison.Model.JPieces where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ ; trF⊤ ; pairD)
open import Cayley.Comparison.Model.OuterPairs using (coe-sym′)
open import Cayley.Comparison.Model.JUpToEquality using (Jb ; Jᶠ ; coe-sym)
open import Cayley.Comparison.Model.JOnTuples using (happ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Pi using (pairCL)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq)
open import Cayley.Comparison.Model.IdentityLayers using (po2dl ; β2s)
open import Cayley.Comparison.Model.BasedPaths using (P ; Plab ; reflD ; JD ; JD-β)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2 ; JR)
open import Cayley.Correctness.Syntax.Base using (Jstd)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3 ; JT)

------------------------------------------------------------------------
-- Generic outer lemmas.

-- A family of three arguments at related triples.
cong3 : {R : Set} (Pl Z : R → Set) (G : (r : R) → Pl r → Z r → Set) {r r' : R} (e : r ≡ᶠ r')
        {p : Pl r} {p' : Pl r'} → coeᶠ (apᶠ Pl e) p ≡ᶠ p' → {z : Z r} {z' : Z r'} → coeᶠ (apᶠ Z e) z ≡ᶠ z'
      → G r p z ≡ᶠ G r' p' z'
cong3 Pl Z G reflᶠ reflᶠ reflᶠ = reflᶠ

-- J at a path outer-equal to refl is a coercion of the base.
Jb-c : {A : Set} {u : A} (Pc : (y : A) → u ≡ y → Set) (c : Pc u refl) (w : u ≡ u) → w ≡ᶠ refl → CoeOf (Jb Pc c u w) c
Jb-c Pc c .refl reflᶠ = cmk reflᶠ reflᶠ

-- Jᶠ at a coercion of refl is a coercion of the base.
Jᶠ-c : {A : Set} {u : A} (T : A → Set) (E : (y : A) → (u ≡ y) ≡ᶠ T y) (Cf : (y : A) → T y → Set)
       (c : Cf u (coeᶠ (E u) refl)) (q : T u) → CoeOf q (refl {x = u}) → CoeOf (Jᶠ T E Cf c u q) c
Jᶠ-c {u = u} T E Cf c q (cmk cp ce) = aux q (ce ∙ᶠ coe-irrᶠ cp (E u) refl)
  where
    aux : (q' : T u) → q' ≡ᶠ coeᶠ (E u) refl → CoeOf (Jᶠ T E Cf c u q') c
    aux _ reflᶠ =
      c-∘ (c-co (apᶠ (Cf u) (coe-sym (E u) (coeᶠ (E u) refl))) _)
          (Jb-c (λ y p → Cf y (coeᶠ (E y) p)) c (coeᶠ (symᶠ (E u)) (coeᶠ (E u) refl)) (coe-sym′ (E u) refl))

------------------------------------------------------------------------
-- IdV's label family at the reflexive diagram is a's label ≡ y (by
-- cases: the hybrid layers at levels 0–2, JD-β above).

eP : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) (σ : Thᵉ (suc k) (suc d))
     (s : CS k (fstᵉ Γ) σ) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s))
   → Plab k Γ A a σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s))
          (pairCL k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) γ y) (reflD k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s)
     ≡ᶠ (sndᵉ a σ s γ ≡ y)
eP zero                Γ A a σ s γ y = reflᶠ
eP (suc zero)          Γ A a σ s γ y = reflᶠ
eP (suc (suc zero))    Γ A a σ s γ y = β2s Γ A a σ s γ y _ _ _
eP (suc (suc (suc k))) Γ A a σ s γ y =
  happ (JD-β (suc (suc (suc k))) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (λ q' r' → sndᵉ A σ s γ q' → Set) (λ y' → sndᵉ a σ s γ ≡ y')) y

-- Jstd and JR at a path that is a coercion of refl are coercions of the
-- base (outer K).
Jstd-c : {Z : Set} {z₀ : Z} (Pc : (z : Z) → z₀ ≡ z → Set) (c : Pc z₀ refl) (w : z₀ ≡ z₀)
       → CoeOf w (refl {x = z₀}) → CoeOf (Jstd Pc c w) c
Jstd-c Pc c _ (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

JR-c : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) {a₁ : A₁} {a₂ : A₂} (aᵣ : R a₁ a₂)
       (C₁ : (y : A₁) → a₁ ≡ y → Set) (C₂ : (y : A₂) → a₂ ≡ y → Set)
       (Cᵣ : (y₁ : A₁) (y₂ : A₂) (yᵣ : R y₁ y₂) (q₁ : a₁ ≡ y₁) (q₂ : a₂ ≡ y₂)
           → PathOver2 R q₁ q₂ aᵣ yᵣ → C₁ y₁ q₁ → C₂ y₂ q₂ → Set)
       {d₁ : C₁ a₁ refl} {d₂ : C₂ a₂ refl} (dᵣ : Cᵣ a₁ a₂ aᵣ refl refl refl d₁ d₂)
       {q₁ : a₁ ≡ a₁} {q₂ : a₂ ≡ a₂} → q₁ ≡ᶠ refl → q₂ ≡ᶠ refl
     → (qᵣ : PathOver2 R q₁ q₂ aᵣ aᵣ) → CoeOf qᵣ (refl {x = aᵣ}) → CoeOf (JR R aᵣ C₁ C₂ Cᵣ dᵣ q₁ q₂ qᵣ) dᵣ
JR-c R aᵣ C₁ C₂ Cᵣ dᵣ reflᶠ reflᶠ _ (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- The one-clause body of Jt's top labels, over the lower term J₀.

module JM (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A)
          (C : DTw (suc k) (ext (suc k) (ext (suc k) Γ A) (P (suc k) Γ A a)))
          (J₀ : DSec k (ext k (ext k (fstᵉ Γ) (fstᵉ A)) (P k (fstᵉ Γ) (fstᵉ A) (fstᵉ a))) (fstᵉ C)) where

  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  a₀ = fstᵉ a
  P₀ = P k Γ₀ A₀ a₀
  Γ'₀ = ext k Γ₀ A₀
  Γ''₀ = ext k Γ'₀ P₀

  -- C's label type at a decomposed closure and label.
  CF : (σ : Thᵉ (suc k) (suc d)) (s : CS k Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) (q : DSk k Γ₀ A₀ σ s)
       (r : DSk k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q)) (y : sndᵉ A σ s γ q)
     → Plab k Γ A a σ (pairCS k Γ₀ A₀ σ s q) (pairCL k Γ A σ s q γ y) r → Set
  CF σ s γ q r y p =
    sndᵉ C σ (pairCS k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q) r)
           (pairCL k (ext (suc k) Γ A) (P (suc k) Γ A a) σ (pairCS k Γ₀ A₀ σ s q) r (pairCL k Γ A σ s q γ y) p)
           (dsk k Γ''₀ (fstᵉ C) J₀ σ (pairCS k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q) r))

  M : (σ : Thᵉ (suc k) (suc d)) (s : CS k Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) (q : DSk k Γ₀ A₀ σ s)
    → DSk k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q) → Set
  M σ s γ q r = (y : sndᵉ A σ s γ q) (p : Plab k Γ A a σ (pairCS k Γ₀ A₀ σ s q) (pairCL k Γ A σ s q γ y) r) → CF σ s γ q r y p

  -- The type of the base value b₀.
  B₀ : (σ : Thᵉ (suc k) (suc d)) (s : CS k Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) → Set
  B₀ σ s γ = CF σ s γ (dsk k Γ₀ A₀ a₀ σ s) (reflD k Γ₀ A₀ a₀ σ s) (sndᵉ a σ s γ)
                (coeᶠ (symᶠ (eP k Γ A a σ s γ (sndᵉ a σ s γ))) refl)

  base : (σ : Thᵉ (suc k) (suc d)) (s : CS k Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) → B₀ σ s γ
       → M σ s γ (dsk k Γ₀ A₀ a₀ σ s) (reflD k Γ₀ A₀ a₀ σ s)
  base σ s γ b =
    Jᶠ (λ y → Plab k Γ A a σ (pairCS k Γ₀ A₀ σ s (dsk k Γ₀ A₀ a₀ σ s)) (pairCL k Γ A σ s (dsk k Γ₀ A₀ a₀ σ s) γ y)
                   (reflD k Γ₀ A₀ a₀ σ s))
       (λ y → symᶠ (eP k Γ A a σ s γ y)) (CF σ s γ (dsk k Γ₀ A₀ a₀ σ s) (reflD k Γ₀ A₀ a₀ σ s)) b

  JtF : (σ : Thᵉ (suc k) (suc d)) (s : CS k Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) → B₀ σ s γ
      → (q : DSk k Γ₀ A₀ σ s) (r : DSk k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q)) → M σ s γ q r
  JtF σ s γ b q r = JD k Γ₀ A₀ a₀ σ s (M σ s γ) (base σ s γ b) q r

  -- At a point related to the reflexive one, the body is a coercion of
  -- the base value.
  JtF-refl : (σ : Thᵉ (suc k) (suc d)) (s : CS k Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) (b : B₀ σ s γ)
             {q : DSk k Γ₀ A₀ σ s} (eq : q ≡ᶠ dsk k Γ₀ A₀ a₀ σ s)
             {r : DSk k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q)}
             (er : coeᶠ (apᶠ (λ q' → DSk k Γ'₀ P₀ σ (pairCS k Γ₀ A₀ σ s q')) eq) r ≡ᶠ reflD k Γ₀ A₀ a₀ σ s)
             {y : sndᵉ A σ s γ q} (ey : coeᶠ (apᶠ (sndᵉ A σ s γ) eq) y ≡ᶠ sndᵉ a σ s γ)
             {p : Plab k Γ A a σ (pairCS k Γ₀ A₀ σ s q) (pairCL k Γ A σ s q γ y) r}
           → CoeOf p (refl {x = sndᵉ a σ s γ}) → CoeOf (JtF σ s γ b q r y p) b
  JtF-refl σ s γ b reflᶠ reflᶠ reflᶠ {p} ep =
    c-eq (happ (happ (JD-β k Γ₀ A₀ a₀ σ s (M σ s γ) (base σ s γ b)) (sndᵉ a σ s γ)) p)
         (Jᶠ-c (λ y → Plab k Γ A a σ (pairCS k Γ₀ A₀ σ s (dsk k Γ₀ A₀ a₀ σ s)) (pairCL k Γ A σ s (dsk k Γ₀ A₀ a₀ σ s) γ y)
                            (reflD k Γ₀ A₀ a₀ σ s))
               (λ y → symᶠ (eP k Γ A a σ s γ y)) (CF σ s γ (dsk k Γ₀ A₀ a₀ σ s) (reflD k Γ₀ A₀ a₀ σ s)) b p ep)

------------------------------------------------------------------------
-- The triangle's edges: JR at the restricted data against JR at the
-- triangle's own paths.

module _ {I : SSet} (CL : I → ⊤ → Set) (V : (i : I) → ⊤ → CL i tt → ⊤ → Set) (af : (i : I) (γ : CL i tt) → V i tt γ tt)
         (Cf : (i : I) → ⊤ → Σ (Σ (CL i tt) (λ x → V i tt x tt)) (λ x → af i (fst x) ≡ snd x) → ⊤ → Set)
         (Dm : (i : I) (γ : CL i tt) → Cf i tt ((γ , af i γ) , refl) tt) where

  TE : (i : I) → ⊤ → Set
  TE i c = Σ (CL i tt) (λ x → V i tt x tt)

  GP : (i : I) (c : ⊤) → TE i c → ⊤ → Set
  GP i c x u = af i (fst x) ≡ snd x

  TP : (i : I) → ⊤ → Set
  TP i c = Σ (TE i c) (λ x → GP i c x tt)

  tV : {i j : I} (e : i ≡ᵉ j) (pΓ : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt) {γ : CL i tt} {γ' : CL j tt}
       (lrΓ : trF (λ i c → CL i tt) e pΓ γ ≡ᶠ γ') (uΓ : trF (λ _ _ → ⊤) e pΓ tt ≡ᶠ tt) → V i tt γ tt → V j tt γ' tt
  tV e pΓ lrΓ uΓ z = trG {S = λ _ → ⊤} {T = λ i c → CL i tt} {U = λ _ _ → ⊤} (λ i c x _ → V i tt x tt) e pΓ lrΓ uΓ z

  -- labresΣ zero's body, over the Γ-level data.
  PX : {i j : I} (e : i ≡ᵉ j) (pE pΓ : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt) {γ : CL i tt} {γ' : CL j tt}
       (lrE : trF (λ i c → CL i tt) e pE γ ≡ᶠ γ') (lrΓ : trF (λ i c → CL i tt) e pΓ γ ≡ᶠ γ')
       (uΓ : trF (λ _ _ → ⊤) e pΓ tt ≡ᶠ tt) (z : V i tt γ tt)
     → trF TE e pE (γ , z) ≡ᶠ (γ' , tV e pΓ lrΓ uΓ z)
  PX e pE pΓ lrE lrΓ uΓ z =
    pairD {S = λ _ → ⊤} {A = λ i c → CL i tt} {B = λ i c x → V i tt x tt} e pE lrE
          (trG-irr {S = λ _ → ⊤} {T = λ i c → CL i tt} {U = λ _ _ → ⊤} (λ i c x _ → V i tt x tt) e pE pΓ lrE lrΓ
                   (trF⊤ {S = λ _ → ⊤} e pE) uΓ z ∙ᶠ reflᶠ)

  tP : {i j : I} (e : i ≡ᵉ j) (pE pΓ : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt) {γ : CL i tt} {γ' : CL j tt}
       (lrE : trF (λ i c → CL i tt) e pE γ ≡ᶠ γ') (lrΓ : trF (λ i c → CL i tt) e pΓ γ ≡ᶠ γ')
       (uΓ : trF (λ _ _ → ⊤) e pΓ tt ≡ᶠ tt) (uE : trF (λ _ _ → ⊤) e pE tt ≡ᶠ tt) (z : V i tt γ tt)
     → af i γ ≡ z → af j γ' ≡ tV e pΓ lrΓ uΓ z
  tP e pE pΓ lrE lrΓ uΓ uE z r =
    trG {S = λ _ → ⊤} {T = TE} {U = λ _ _ → ⊤} GP e pE (PX e pE pΓ lrE lrΓ uΓ z) uE r

  -- labresΣ zero's body one level up (the C-level label (γ , z) , r).
  PXC : {i j : I} (e : i ≡ᵉ j) (pC pE pΓ : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt) {γ : CL i tt} {γ' : CL j tt}
        (lrC : trF (λ i c → CL i tt) e pC γ ≡ᶠ γ') (lrE : trF (λ i c → CL i tt) e pE γ ≡ᶠ γ')
        (lrΓ : trF (λ i c → CL i tt) e pΓ γ ≡ᶠ γ')
        (uΓ : trF (λ _ _ → ⊤) e pΓ tt ≡ᶠ tt) (uE : trF (λ _ _ → ⊤) e pE tt ≡ᶠ tt) (z : V i tt γ tt) (r : af i γ ≡ z)
      → trF TP e pC ((γ , z) , r) ≡ᶠ ((γ' , tV e pΓ lrΓ uΓ z) , tP e pE pΓ lrE lrΓ uΓ uE z r)
  PXC e pC pE pΓ lrC lrE lrΓ uΓ uE z r =
    pairD {S = λ _ → ⊤} {A = TE} {B = λ i c x → GP i c x tt} e pC (PX e pC pΓ lrC lrΓ uΓ z)
          (trG-irr {S = λ _ → ⊤} {T = TE} {U = λ _ _ → ⊤} (λ i c x _ → GP i c x tt) e pC pE
                   (PX e pC pΓ lrC lrΓ uΓ z) (PX e pE pΓ lrE lrΓ uΓ z) (trF⊤ {S = λ _ → ⊤} e pC) uE r ∙ᶠ reflᶠ)

  tC : {i j : I} (e : i ≡ᵉ j) (pC pE pΓ : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt) {γ : CL i tt} {γ' : CL j tt}
       (lrC : trF (λ i c → CL i tt) e pC γ ≡ᶠ γ') (lrE : trF (λ i c → CL i tt) e pE γ ≡ᶠ γ')
       (lrΓ : trF (λ i c → CL i tt) e pΓ γ ≡ᶠ γ')
       (uΓ : trF (λ _ _ → ⊤) e pΓ tt ≡ᶠ tt) (uE : trF (λ _ _ → ⊤) e pE tt ≡ᶠ tt) (uC : trF (λ _ _ → ⊤) e pC tt ≡ᶠ tt)
       (z : V i tt γ tt) (r : af i γ ≡ z)
     → Cf i tt ((γ , z) , r) tt → Cf j tt ((γ' , tV e pΓ lrΓ uΓ z) , tP e pE pΓ lrE lrΓ uΓ uE z r) tt
  tC e pC pE pΓ lrC lrE lrΓ uΓ uE uC z r c =
    trG {S = λ _ → ⊤} {T = TP} {U = λ _ _ → ⊤} Cf e pC (PXC e pC pE pΓ lrC lrE lrΓ uΓ uE z r) uC c

  -- The restriction data of one vertex of an edge.
  record RD (i j : I) (γ : CL i tt) (γ' : CL j tt) : SSet where
    constructor rd
    field
      e   : i ≡ᵉ j
      pΓ  : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt
      pE  : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt
      pC  : trᵉ (λ _ → ⊤) e tt ≡ᶠ tt
      lrΓ : trF (λ i c → CL i tt) e pΓ γ ≡ᶠ γ'
      lrE : trF (λ i c → CL i tt) e pE γ ≡ᶠ γ'
      lrC : trF (λ i c → CL i tt) e pC γ ≡ᶠ γ'
      uΓ  : trF (λ _ _ → ⊤) e pΓ tt ≡ᶠ tt
      uE  : trF (λ _ _ → ⊤) e pE tt ≡ᶠ tt
      uC  : trF (λ _ _ → ⊤) e pC tt ≡ᶠ tt

  module _ {i j : I} {γ : CL i tt} {γ' : CL j tt} (D : RD i j γ γ') where
    open RD D
    rV : V i tt γ tt → V j tt γ' tt
    rV = tV e pΓ lrΓ uΓ
    rP : (z : V i tt γ tt) → af i γ ≡ z → af j γ' ≡ rV z
    rP = tP e pE pΓ lrE lrΓ uΓ uE
    rX : (z : V i tt γ tt) → trF TE e pE (γ , z) ≡ᶠ (γ' , rV z)
    rX = PX e pE pΓ lrE lrΓ uΓ
    rC : (z : V i tt γ tt) (r : af i γ ≡ z) → Cf i tt ((γ , z) , r) tt → Cf j tt ((γ' , rV z) , rP z r) tt
    rC = tC e pC pE pΓ lrC lrE lrΓ uΓ uE uC

  module Edge {i₀ j₀ i₁ j₁ : I} {γ₀ : CL i₀ tt} {γ₀' : CL j₀ tt} {γ₁ : CL i₁ tt} {γ₁' : CL j₁ tt}
              (D₀ : RD i₀ j₀ γ₀ γ₀') (D₁ : RD i₁ j₁ γ₁ γ₁')
              (R : ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤)) → Set)
              (hd : _≡ᶠ_ {A = ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤))}
                         (tt , (rV D₀ (af i₀ γ₀) , (rV D₁ (af i₁ γ₁) , tt))) (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
              (aυ : R (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
              (Cυ : (z₀ : V j₀ tt γ₀' tt) (z₁ : V j₁ tt γ₁' tt) (zᵣ : R (tt , (z₀ , (z₁ , tt))))
                    (r₀ : af j₀ γ₀' ≡ z₀) (r₁ : af j₁ γ₁' ≡ z₁)
                  → PathOver2 (λ y₀ y₁ → R (tt , (y₀ , (y₁ , tt)))) r₀ r₁ aυ zᵣ
                  → Cf j₀ tt ((γ₀' , z₀) , r₀) tt → Cf j₁ tt ((γ₁' , z₁) , r₁) tt → Set) where

    -- The triangle's edge relation, base and path-over coercion.
    Rt : V i₀ tt γ₀ tt → V i₁ tt γ₁ tt → Set
    Rt z₀ z₁ = R (tt , (rV D₀ z₀ , (rV D₁ z₁ , tt)))

    at : Rt (af i₀ γ₀) (af i₁ γ₁)
    at = coeᶠ (apᶠ R (symᶠ hd)) aυ

    cvq : {z₀ : V i₀ tt γ₀ tt} {z₁ : V i₁ tt γ₁ tt} (r₀ : af i₀ γ₀ ≡ z₀) (r₁ : af i₁ γ₁ ≡ z₁) (zᵣ : Rt z₀ z₁)
        → PathOver2 (λ y₀ y₁ → R (tt , (y₀ , (y₁ , tt)))) (rP D₀ z₀ r₀) (rP D₁ z₁ r₁) aυ zᵣ ≡ᶠ PathOver2 Rt r₀ r₁ at zᵣ
    cvq {z₀} {z₁} r₀ r₁ zᵣ =
      po2dl CL V af (RD.e D₀) (RD.e D₁) (RD.pΓ D₀) (RD.pΓ D₁) (RD.lrΓ D₀) (RD.lrΓ D₁) (RD.uΓ D₀) (RD.uΓ D₁) r₀ r₁
            (RD.pE D₀) (RD.pE D₁) (rX D₀ z₀) (rX D₁ z₁) (RD.uE D₀) (RD.uE D₁) R hd aυ zᵣ

    -- The edge motive in the triangle's terms.
    Ct : (z₀ : V i₀ tt γ₀ tt) (z₁ : V i₁ tt γ₁ tt) (zᵣ : Rt z₀ z₁) (r₀ : af i₀ γ₀ ≡ z₀) (r₁ : af i₁ γ₁ ≡ z₁)
       → PathOver2 Rt r₀ r₁ at zᵣ → Cf i₀ tt ((γ₀ , z₀) , r₀) tt → Cf i₁ tt ((γ₁ , z₁) , r₁) tt → Set
    Ct z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ =
      Cυ (rV D₀ z₀) (rV D₁ z₁) zᵣ (rP D₀ z₀ r₀) (rP D₁ z₁ r₁) (coeᶠ (symᶠ (cvq r₀ r₁ zᵣ)) rᵣ) (rC D₀ z₀ r₀ c₀) (rC D₁ z₁ r₁ c₁)

  -- JR at the restricted edge data is a coercion of JR at the triangle's
  -- own vertex paths (matching the Γ-level data; the rest are loops).
  jrdl : {i₀ j₀ i₁ j₁ : I} {γ₀ : CL i₀ tt} {γ₀' : CL j₀ tt} {γ₁ : CL i₁ tt} {γ₁' : CL j₁ tt}
         (D₀ : RD i₀ j₀ γ₀ γ₀') (D₁ : RD i₁ j₁ γ₁ γ₁')
         (R : ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤)) → Set)
         (hd : _≡ᶠ_ {A = ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤))}
                    (tt , (rV D₀ (af i₀ γ₀) , (rV D₁ (af i₁ γ₁) , tt))) (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
         (aυ : R (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
         (Cυ : (z₀ : V j₀ tt γ₀' tt) (z₁ : V j₁ tt γ₁' tt) (zᵣ : R (tt , (z₀ , (z₁ , tt))))
               (r₀ : af j₀ γ₀' ≡ z₀) (r₁ : af j₁ γ₁' ≡ z₁)
             → PathOver2 (λ y₀ y₁ → R (tt , (y₀ , (y₁ , tt)))) r₀ r₁ aυ zᵣ
             → Cf j₀ tt ((γ₀' , z₀) , r₀) tt → Cf j₁ tt ((γ₁' , z₁) , r₁) tt → Set)
         (dυ : Cυ (af j₀ γ₀') (af j₁ γ₁') aυ refl refl refl (Dm j₀ γ₀') (Dm j₁ γ₁'))
         (dt : Edge.Ct D₀ D₁ R hd aυ Cυ (af i₀ γ₀) (af i₁ γ₁) (Edge.at D₀ D₁ R hd aυ Cυ) refl refl refl (Dm i₀ γ₀) (Dm i₁ γ₁))
       → CoeOf dt dυ
       → {y₀ : V i₀ tt γ₀ tt} {y₁ : V i₁ tt γ₁ tt} (g₀ : af i₀ γ₀ ≡ y₀) (g₁ : af i₁ γ₁ ≡ y₁)
         {bυ : R (tt , (rV D₀ y₀ , (rV D₁ y₁ , tt)))}
         (Re : PathOver2 (λ z₀ z₁ → R (tt , (z₀ , (z₁ , tt)))) (rP D₀ y₀ g₀) (rP D₁ y₁ g₁) aυ bυ)
       → CoeOf (JR (λ z₀ z₁ → R (tt , (z₀ , (z₁ , tt)))) aυ (λ z r → Cf j₀ tt ((γ₀' , z) , r) tt)
                   (λ z r → Cf j₁ tt ((γ₁' , z) , r) tt) Cυ dυ (rP D₀ y₀ g₀) (rP D₁ y₁ g₁) Re)
               (JR (Edge.Rt D₀ D₁ R hd aυ Cυ) (Edge.at D₀ D₁ R hd aυ Cυ) (λ z r → Cf i₀ tt ((γ₀ , z) , r) tt)
                   (λ z r → Cf i₁ tt ((γ₁ , z) , r) tt) (Edge.Ct D₀ D₁ R hd aυ Cυ) dt g₀ g₁
                   (coeᶠ (Edge.cvq D₀ D₁ R hd aυ Cυ g₀ g₁ bυ) Re))
  jrdl (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)
       (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)
       R reflᶠ aυ Cυ dυ dt (cmk reflᶠ reflᶠ) g₀ g₁ Re = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- The triangle's base and β pieces.

c-rf : {A B : Set} {x : A} {y : B} → CoeOf x y → CoeOf (refl {x = x}) (refl {x = y})
c-rf (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

module _ {I : SSet} (CL : I → ⊤ → Set) (V : (i : I) → ⊤ → CL i tt → ⊤ → Set) (af : (i : I) (γ : CL i tt) → V i tt γ tt)
         (Cf : (i : I) → ⊤ → Σ (Σ (CL i tt) (λ x → V i tt x tt)) (λ x → af i (fst x) ≡ snd x) → ⊤ → Set)
         (Dm : (i : I) (γ : CL i tt) → Cf i tt ((γ , af i γ) , refl) tt) where

  ct-ty : {i₀ j₀ i₁ j₁ : I} {γ₀ : CL i₀ tt} {γ₀' : CL j₀ tt} {γ₁ : CL i₁ tt} {γ₁' : CL j₁ tt}
          (D₀ : RD CL V af Cf Dm i₀ j₀ γ₀ γ₀') (D₁ : RD CL V af Cf Dm i₁ j₁ γ₁ γ₁')
          (R : ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤)) → Set)
          (hd : _≡ᶠ_ {A = ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤))}
                     (tt , (rV CL V af Cf Dm D₀ (af i₀ γ₀) , (rV CL V af Cf Dm D₁ (af i₁ γ₁) , tt)))
                     (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
          (aυ : R (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
          (Cυ : (z₀ : V j₀ tt γ₀' tt) (z₁ : V j₁ tt γ₁' tt) (zᵣ : R (tt , (z₀ , (z₁ , tt))))
                (r₀ : af j₀ γ₀' ≡ z₀) (r₁ : af j₁ γ₁' ≡ z₁)
              → PathOver2 (λ y₀ y₁ → R (tt , (y₀ , (y₁ , tt)))) r₀ r₁ aυ zᵣ
              → Cf j₀ tt ((γ₀' , z₀) , r₀) tt → Cf j₁ tt ((γ₁' , z₁) , r₁) tt → Set)
        → Cυ (af j₀ γ₀') (af j₁ γ₁') aυ refl refl refl (Dm j₀ γ₀') (Dm j₁ γ₁')
          ≡ᶠ Edge.Ct CL V af Cf Dm D₀ D₁ R hd aυ Cυ (af i₀ γ₀) (af i₁ γ₁) (Edge.at CL V af Cf Dm D₀ D₁ R hd aυ Cυ)
                     refl refl refl (Dm i₀ γ₀) (Dm i₁ γ₁)
  ct-ty (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)
        (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ) R reflᶠ aυ Cυ = reflᶠ

  jrr : {i₀ j₀ i₁ j₁ : I} {γ₀ : CL i₀ tt} {γ₀' : CL j₀ tt} {γ₁ : CL i₁ tt} {γ₁' : CL j₁ tt}
        (D₀ : RD CL V af Cf Dm i₀ j₀ γ₀ γ₀') (D₁ : RD CL V af Cf Dm i₁ j₁ γ₁ γ₁')
        (R : ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤)) → Set)
        (hd : _≡ᶠ_ {A = ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤))}
                   (tt , (rV CL V af Cf Dm D₀ (af i₀ γ₀) , (rV CL V af Cf Dm D₁ (af i₁ γ₁) , tt)))
                   (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
        (aυ : R (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
        (Cυ : (z₀ : V j₀ tt γ₀' tt) (z₁ : V j₁ tt γ₁' tt) (zᵣ : R (tt , (z₀ , (z₁ , tt))))
              (r₀ : af j₀ γ₀' ≡ z₀) (r₁ : af j₁ γ₁' ≡ z₁)
            → PathOver2 (λ y₀ y₁ → R (tt , (y₀ , (y₁ , tt)))) r₀ r₁ aυ zᵣ
            → Cf j₀ tt ((γ₀' , z₀) , r₀) tt → Cf j₁ tt ((γ₁' , z₁) , r₁) tt → Set)
        (dυ : Cυ (af j₀ γ₀') (af j₁ γ₁') aυ refl refl refl (Dm j₀ γ₀') (Dm j₁ γ₁'))
        {y₀ : V i₀ tt γ₀ tt} {y₁ : V i₁ tt γ₁ tt} (ey₀ : y₀ ≡ᶠ af i₀ γ₀) (ey₁ : y₁ ≡ᶠ af i₁ γ₁)
        (g₀ : af i₀ γ₀ ≡ y₀) (g₁ : af i₁ γ₁ ≡ y₁) → CoeOf g₀ (refl {x = af i₀ γ₀}) → CoeOf g₁ (refl {x = af i₁ γ₁})
      → {bυ : R (tt , (rV CL V af Cf Dm D₀ y₀ , (rV CL V af Cf Dm D₁ y₁ , tt)))} → CoeOf bυ aυ
      → (Re : PathOver2 (λ z₀ z₁ → R (tt , (z₀ , (z₁ , tt)))) (rP CL V af Cf Dm D₀ y₀ g₀) (rP CL V af Cf Dm D₁ y₁ g₁) aυ bυ)
      → CoeOf Re (refl {x = aυ})
      → CoeOf (JR (λ z₀ z₁ → R (tt , (z₀ , (z₁ , tt)))) aυ (λ z r → Cf j₀ tt ((γ₀' , z) , r) tt)
                  (λ z r → Cf j₁ tt ((γ₁' , z) , r) tt) Cυ dυ (rP CL V af Cf Dm D₀ y₀ g₀) (rP CL V af Cf Dm D₁ y₁ g₁) Re)
              dυ
  jrr (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)
      (rd reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ)
      R reflᶠ aυ Cυ dυ reflᶠ reflᶠ _ _ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) _ (cmk reflᶠ reflᶠ) =
    cmk reflᶠ reflᶠ

-- JT at data that is a coercion of the reflexive data is a coercion of
-- its base.
JT-c : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (Aᵀ : Tri A₁₂ A₂₃ A₁₃)
       {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃} (aᵀ : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
       (C₁ : (z : A₁) → a₁ ≡ z → Set) (C₂ : (z : A₂) → a₂ ≡ z → Set) (C₃ : (z : A₃) → a₃ ≡ z → Set)
       (C₁₂ : (z₁ : A₁) (z₂ : A₂) (z₁₂ : A₁₂ z₁ z₂) (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) → PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂ → C₁ z₁ r₁ → C₂ z₂ r₂ → Set)
       (C₂₃ : (z₂ : A₂) (z₃ : A₃) (z₂₃ : A₂₃ z₂ z₃) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) → PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃ → C₂ z₂ r₂ → C₃ z₃ r₃ → Set)
       (C₁₃ : (z₁ : A₁) (z₃ : A₃) (z₁₃ : A₁₃ z₁ z₃) (r₁ : a₁ ≡ z₁) (r₃ : a₃ ≡ z₃) → PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃ → C₁ z₁ r₁ → C₃ z₃ r₃ → Set)
       (Cᵀ : (z₁ : A₁) (z₂ : A₂) (z₃ : A₃) (z₁₂ : A₁₂ z₁ z₂) (z₂₃ : A₂₃ z₂ z₃) (z₁₃ : A₁₃ z₁ z₃) (zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃)
             (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃) (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃)
             (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃) → PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ
           → (c₁ : C₁ z₁ r₁) (c₂ : C₂ z₂ r₂) (c₃ : C₃ z₃ r₃) → C₁₂ z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → C₂₃ z₂ z₃ z₂₃ r₂ r₃ r₂₃ c₂ c₃
           → C₁₃ z₁ z₃ z₁₃ r₁ r₃ r₁₃ c₁ c₃ → Set)
       {d₁ : C₁ a₁ refl} {d₂ : C₂ a₂ refl} {d₃ : C₃ a₃ refl}
       {d₁₂ : C₁₂ a₁ a₂ a₁₂ refl refl refl d₁ d₂} {d₂₃ : C₂₃ a₂ a₃ a₂₃ refl refl refl d₂ d₃} {d₁₃ : C₁₃ a₁ a₃ a₁₃ refl refl refl d₁ d₃}
       (dᵀ : Cᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃ aᵀ refl refl refl refl refl refl refl d₁ d₂ d₃ d₁₂ d₂₃ d₁₃)
       {z₁ : A₁} {z₂ : A₂} {z₃ : A₃} (e₁ : z₁ ≡ᶠ a₁) (e₂ : z₂ ≡ᶠ a₂) (e₃ : z₃ ≡ᶠ a₃)
       {z₁₂ : A₁₂ z₁ z₂} {z₂₃ : A₂₃ z₂ z₃} {z₁₃ : A₁₃ z₁ z₃} → CoeOf z₁₂ a₁₂ → CoeOf z₂₃ a₂₃ → CoeOf z₁₃ a₁₃
     → {zᵀ : Aᵀ z₁ z₂ z₃ z₁₂ z₂₃ z₁₃} → CoeOf zᵀ aᵀ
     → (r₁ : a₁ ≡ z₁) (r₂ : a₂ ≡ z₂) (r₃ : a₃ ≡ z₃)
     → CoeOf r₁ (refl {x = a₁}) → CoeOf r₂ (refl {x = a₂}) → CoeOf r₃ (refl {x = a₃})
     → (r₁₂ : PathOver2 A₁₂ r₁ r₂ a₁₂ z₁₂) (r₂₃ : PathOver2 A₂₃ r₂ r₃ a₂₃ z₂₃) (r₁₃ : PathOver2 A₁₃ r₁ r₃ a₁₃ z₁₃)
     → CoeOf r₁₂ (refl {x = a₁₂}) → CoeOf r₂₃ (refl {x = a₂₃}) → CoeOf r₁₃ (refl {x = a₁₃})
     → (rᵀ : PO3 Aᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ aᵀ zᵀ) → CoeOf rᵀ (refl {x = aᵀ})
     → CoeOf (JT Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ r₁ r₂ r₃ r₁₂ r₂₃ r₁₃ rᵀ) dᵀ
JT-c Aᵀ aᵀ C₁ C₂ C₃ C₁₂ C₂₃ C₁₃ Cᵀ dᵀ reflᶠ reflᶠ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
     _ _ _ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) _ _ _ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
     _ (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ
