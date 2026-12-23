{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- Based path types in the simplicial model at vertices, edges, and
-- triangles, where they have the form that the naturality relations give
-- them.
--
-- At faces of dimension ≥ 3 a based path type is defined by J
-- (Model.BasedPaths).  Below that we use instead a path type at vertices,
-- NatI's PathOver2 at edges, and NatTri's PO3 at triangles
-- (Triangles.Generic, boundary order (12, 23, 13) = (01, 12, 02)), so that
-- the model agrees with the naturality relations on the nose.  The J of
-- Model.BasedPaths works over these layers, since it only needs E k.
--
--   po2dl      at a vertex-level restriction, PathOver2 over the
--              restricted vertex paths is PathOver2 over the
--              unrestricted ones of the relation precomposed with the
--              A-family's restriction (every datum matched on refl, so at
--              closed faces it reduces to reflᶠ);
--   cc-refl,   a coercion of refl along a loop is refl; PO3 at refl
--   PO3r       vertex paths and loops equal to refl is an identity type;
--   po2-coe    a PathOver2 whose data are coercions of another's is
--              outer-equal to it, given the relations as a Σ-packed outer
--              equality (inner paths cannot be eliminated into ≡ᶠ);
--   FA, xs     the top layer's A-label types over a lower A-diagram, and
--              the base points;
--   PL0, P1s,  IdV's levels 0–2 restated before the mutual block,
--   PF1s, P2s  judgmentally Model.BasedPaths's P: a's label ≡ y at vertices,
--              PathOver2 of A's edge relation at edges;
--   PF2b, PF2s the triangle layer: PO3 of A's triangle relation, each
--              edge path moved off the restricted vertex paths by po2dl;
--              PF2s is its opaque name (Model.JTriangles's PF2s-unf unfolds
--              it);
--   β2s        at the reflexive diagram the triangle layer is an identity
--              type (the base case of E 2).
------------------------------------------------------------------------

module Cayley.Comparison.Model.IdentityLayers where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ;
                               Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trG)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3)

------------------------------------------------------------------------
-- Generic lemmas.

module _ {I : SSet} (CL : I → ⊤ → Set) (V : (i : I) → ⊤ → CL i tt → ⊤ → Set) (af : (i : I) (γ : CL i tt) → V i tt γ tt) where

  TE : (i : I) → ⊤ → Set
  TE i c = Σ (CL i tt) (λ x → V i tt x tt)

  GP : (i : I) (c : ⊤) → TE i c → ⊤ → Set
  GP i c x u = af i (fst x) ≡ snd x

  po2dl : {i₀ j₀ i₁ j₁ : I} (e₀ : i₀ ≡ᵉ j₀) (e₁ : i₁ ≡ᵉ j₁)
          -- the A-family's restriction data
          (pΓ₀ : trᵉ (λ _ → ⊤) e₀ tt ≡ᶠ tt) (pΓ₁ : trᵉ (λ _ → ⊤) e₁ tt ≡ᶠ tt)
          {γ₀ : CL i₀ tt} {γ₀' : CL j₀ tt} (lr₀ : trF (λ i c → CL i c) e₀ pΓ₀ γ₀ ≡ᶠ γ₀')
          {γ₁ : CL i₁ tt} {γ₁' : CL j₁ tt} (lr₁ : trF (λ i c → CL i c) e₁ pΓ₁ γ₁ ≡ᶠ γ₁')
          (uΓ₀ : trF (λ _ _ → ⊤) e₀ pΓ₀ tt ≡ᶠ tt) (uΓ₁ : trF (λ _ _ → ⊤) e₁ pΓ₁ tt ≡ᶠ tt)
          -- the vertex labels and paths
          {y₀ : V i₀ tt γ₀ tt} {y₁ : V i₁ tt γ₁ tt} (g₀ : af i₀ γ₀ ≡ y₀) (g₁ : af i₁ γ₁ ≡ y₁)
          -- the P-family's restriction data
          (pE₀ : trᵉ (λ _ → ⊤) e₀ tt ≡ᶠ tt) (pE₁ : trᵉ (λ _ → ⊤) e₁ tt ≡ᶠ tt)
          (px₀ : trF TE e₀ pE₀ (γ₀ , y₀) ≡ᶠ (γ₀' , trG (λ i c x u → V i c x u) e₀ pΓ₀ lr₀ uΓ₀ y₀))
          (px₁ : trF TE e₁ pE₁ (γ₁ , y₁) ≡ᶠ (γ₁' , trG (λ i c x u → V i c x u) e₁ pΓ₁ lr₁ uΓ₁ y₁))
          (uE₀ : trF (λ _ _ → ⊤) e₀ pE₀ tt ≡ᶠ tt) (uE₁ : trF (λ _ _ → ⊤) e₁ pE₁ tt ≡ᶠ tt)
          -- the edge relation, the edge labels, and a's restricted boundary
          (R : ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤)) → Set)
          (hd : _≡ᶠ_ {A = ⊤ × (V j₀ tt γ₀' tt × (V j₁ tt γ₁' tt × ⊤))}
                     (tt , (trG (λ i c x u → V i c x u) e₀ pΓ₀ lr₀ uΓ₀ (af i₀ γ₀) , (trG (λ i c x u → V i c x u) e₁ pΓ₁ lr₁ uΓ₁ (af i₁ γ₁) , tt)))
                     (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
          (aυ : R (tt , (af j₀ γ₀' , (af j₁ γ₁' , tt))))
          (bυ : R (tt , (trG (λ i c x u → V i c x u) e₀ pΓ₀ lr₀ uΓ₀ y₀ , (trG (λ i c x u → V i c x u) e₁ pΓ₁ lr₁ uΓ₁ y₁ , tt))))
        → PathOver2 (λ z₀ z₁ → R (tt , (z₀ , (z₁ , tt)))) (trG GP e₀ pE₀ px₀ uE₀ g₀) (trG GP e₁ pE₁ px₁ uE₁ g₁) aυ bυ
          ≡ᶠ PathOver2 (λ z₀ z₁ → R (tt , (trG (λ i c x u → V i c x u) e₀ pΓ₀ lr₀ uΓ₀ z₀ , (trG (λ i c x u → V i c x u) e₁ pΓ₁ lr₁ uΓ₁ z₁ , tt))))
                       g₀ g₁ (coeᶠ (apᶠ R (symᶠ hd)) aυ) bυ
  po2dl reflᵉ reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ g₀ g₁ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ R reflᶠ aυ bυ = reflᶠ

ap3ᶠ : {A B C : Set} {D : Set₁} (f : A → B → C → D) {a a' : A} {b b' : B} {c c' : C}
     → a ≡ᶠ a' → b ≡ᶠ b' → c ≡ᶠ c' → f a b c ≡ᶠ f a' b' c'
ap3ᶠ f reflᶠ reflᶠ reflᶠ = reflᶠ

-- A coercion of refl along a loop, through any middle type, is refl.
cc-refl : {B C : Set} {x : B} (Q : (x ≡ x) ≡ᶠ C) (P : C ≡ᶠ (x ≡ x)) → coeᶠ P (coeᶠ Q refl) ≡ᶠ refl
cc-refl reflᶠ reflᶠ = reflᶠ

-- NatTri's PO3 at three refl vertex paths and three loops equal to refl.
PO3r : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (Aᵀ : Tri A₁₂ A₂₃ A₁₃)
       {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {a₁₂ : A₁₂ a₁ a₂} {a₂₃ : A₂₃ a₂ a₃} {a₁₃ : A₁₃ a₁ a₃}
       {c₁₂ : a₁₂ ≡ a₁₂} {c₂₃ : a₂₃ ≡ a₂₃} {c₁₃ : a₁₃ ≡ a₁₃}
     → c₁₂ ≡ᶠ refl → c₂₃ ≡ᶠ refl → c₁₃ ≡ᶠ refl → (u v : Aᵀ a₁ a₂ a₃ a₁₂ a₂₃ a₁₃)
     → PO3 Aᵀ refl refl refl c₁₂ c₂₃ c₁₃ u v ≡ᶠ (u ≡ v)
PO3r Aᵀ reflᶠ reflᶠ reflᶠ u v = reflᶠ

-- Inner paths cannot be eliminated into an outer equality (2LTT), so
-- the two relations are related as functions (from the Cv's pointwise
-- label equality by funextᶠ), the rest by CoeOf, matched in order:
-- points, relations, paths, labels.
po2-coe : {A₀ A₁ B₀ B₁ : Set} {R : A₀ → A₁ → Set} {S : B₀ → B₁ → Set}
          {a₀ y₀ : A₀} {a₁ y₁ : A₁} {b₀ z₀ : B₀} {b₁ z₁ : B₁}
          {p₀ : a₀ ≡ y₀} {p₁ : a₁ ≡ y₁} {aᵣ : R a₀ a₁} {yᵣ : R y₀ y₁}
          {p₀' : b₀ ≡ z₀} {p₁' : b₁ ≡ z₁} {bᵣ : S b₀ b₁} {zᵣ : S z₀ z₁}
        → CoeOf b₀ a₀ → CoeOf b₁ a₁ → CoeOf z₀ y₀ → CoeOf z₁ y₁
        → _≡ᶠ_ {A = Σ Set (λ X → Σ Set (λ Y → X → Y → Set))} (A₀ , (A₁ , R)) (B₀ , (B₁ , S))
        → CoeOf p₀' p₀ → CoeOf p₁' p₁ → CoeOf bᵣ aᵣ → CoeOf zᵣ yᵣ
        → PathOver2 R p₀ p₁ aᵣ yᵣ ≡ᶠ PathOver2 S p₀' p₁' bᵣ zᵣ
po2-coe (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) reflᶠ
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------
-- The top layer's A-label types over a lower A-diagram q, and the base
-- points: the labels of dsk a at the faces of σ.

FA : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ)
   → DSk k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ s) → Thᵉ (suc k) (suc m) → Set
FA k Γ A σ s q τ = sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                          (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) q)

xs : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (a : DSec (suc k) Γ A) {m : ℕᵉ}
     (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Γ σ) (τ : Thᵉ (suc k) (suc m))
   → FA k Γ A σ s (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ (LvlR.dec (sndᵉ Γ) σ s)) τ
xs k Γ A a σ s τ =
  coeᶠ (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))
            (symᶠ (dres-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ τ (LvlR.dec (sndᵉ Γ) σ s))))
       (sndᵉ a (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))

------------------------------------------------------------------------
-- The hybrid layers at levels 0–2, outside the mutual block, so that the
-- triangle layer can be opaque: an opaque
-- definition cannot be in a mutual block, so P at levels 1 and 2 is
-- restated here (P1s, P2s), judgmentally Model.BasedPaths's P.

-- The vertex layer: a's label ≡ y (PF zero's reduct).
PL0 : {d : ℕᵉ} (Γ : CTw (suc zero) d) (A : DTw (suc zero) Γ) (a : DSec (suc zero) Γ A) (σ : Thᵉ (suc zero) (suc d))
      (s : CS zero (ext zero {d} (fstᵉ Γ) (fstᵉ A)) σ) → CLΣ zero Γ A σ s → DSk zero (ext zero {d} (fstᵉ Γ) (fstᵉ A)) ttᵉ σ s → Set
PL0 Γ A a σ s x r = sndᵉ a σ tt (fst x) ≡ snd x

P1s : {d : ℕᵉ} (Γ : CTw (suc zero) d) (A : DTw (suc zero) Γ) (a : DSec (suc zero) Γ A) → DTw (suc zero) (ext (suc zero) Γ A)
P1s Γ A a = ttᵉ ,ᵉ PL0 Γ A a

-- The hybrid edge layer: NatI's PathOver2 of A's edge relation along
-- the two vertex paths, from a's edge label.
PF1s : {d : ℕᵉ} (Γ : CTw (suc (suc zero)) d) (A : DTw (suc (suc zero)) Γ) (a : DSec (suc (suc zero)) Γ A)
       (σ : Thᵉ (suc (suc zero)) (suc d)) (s : CS (suc zero) (fstᵉ Γ) σ) (q : DSk (suc zero) (fstᵉ Γ) (fstᵉ A) σ s)
       (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
     → DSk (suc zero) (ext (suc zero) (fstᵉ Γ) (fstᵉ A)) (P1s (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ
           (pairCS (suc zero) (fstᵉ Γ) (fstᵉ A) σ s q) → Set
PF1s Γ A a σ s q γ y (_ , (p₀ , (p₁ , _))) =
  PathOver2 (λ y₀ y₁ → sndᵉ A σ s γ (tt , (y₀ , (y₁ , tt)))) p₀ p₁ (sndᵉ a σ s γ) y

P2s : {d : ℕᵉ} (Γ : CTw (suc (suc zero)) d) (A : DTw (suc (suc zero)) Γ) (a : DSec (suc (suc zero)) Γ A)
    → DTw (suc (suc zero)) (ext (suc (suc zero)) Γ A)
P2s Γ A a = P1s (fstᵉ Γ) (fstᵉ A) (fstᵉ a) ,ᵉ (λ σ s x r → PF1s Γ A a σ (fst s) (snd s) (fst x) (snd x) r)

-- The hybrid triangle layer (PF2b transparent, PF2s its opaque name):
-- NatTri's PO3 (boundary order 12, 23, 13), each edge path moved off
-- the restricted vertex paths by po2dl.  Closed tests compute it with
-- `unfolding PF2s`.
PF2b : {d : ℕᵉ} (Γ : CTw (suc (suc (suc zero))) d) (A : DTw (suc (suc (suc zero))) Γ) (a : DSec (suc (suc (suc zero))) Γ A)
       (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ Γ) σ)
       (q : DSk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
     → DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ) (fstᵉ A)) (P2s (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ
           (pairCS (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s q) → Set
PF2b Γ A a σ s q γ y r =
  PO3 {A₁₂ = Ar e01} {A₂₃ = Ar e12} {A₁₃ = Ar e02}
      (λ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ → sndᵉ A σ s γ ((tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))))
      (fst (snd (fst r)))
      (fst (snd (snd (fst r))))
      (fst (snd (snd (snd (fst r)))))
      cv01 cv12 cv02 (sndᵉ a σ s γ) y
  where
    Γ₀ = fstᵉ Γ
    Γ₁ = fstᵉ Γ₀
    A₀ = fstᵉ A
    Av = fstᵉ A₀
    av = fstᵉ (fstᵉ a)
    s₁ = LvlR.dec (sndᵉ Γ₀) σ s
    w₀ w₁ : Thᵉ (suc zero) (suc (suc zero))
    w₀ = keep (skip done)
    w₁ = skip (keep done)
    e01 e12 e02 : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))
    e01 = keep (keep (skip done))
    e12 = skip (keep (keep done))
    e02 = keep (skip (keep done))
    dlA : (υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) (w : Thᵉ (suc zero) (suc (suc zero))) → _ → _
    dlA υ w z = dlab zero Γ₁ (fstᵉ Av) (sndᵉ Av) σ υ w s₁ tt z
    Ar : (υ : Thᵉ (suc (suc zero)) (suc (suc (suc zero)))) → _ → _ → Set
    Ar υ z₀ z₁ = sndᵉ A₀ (σ ⊙ᵉ υ) (res (suc zero) Γ₁ σ υ s₁) (LvlR.lab (sndᵉ Γ₀) σ s υ) (tt , (dlA υ w₀ z₀ , (dlA υ w₁ z₁ , tt)))
    cv01 =
      coeᶠ (po2dl (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (sndᵉ Av) (λ i γ' → sndᵉ av i tt γ')
                  (symᵉ (⊙ᵉ-assoc σ (keep (keep (skip done))) w₀)) (symᵉ (⊙ᵉ-assoc σ (keep (keep (skip done))) w₁))
                  (Pth zero Γ₁ σ (keep (keep (skip done))) w₀ s₁) (Pth zero Γ₁ σ (keep (keep (skip done))) w₁ s₁)
                  (LvlR.lab-res (sndᵉ Γ₁) σ (keep (keep (skip done))) w₀ s₁ (Pth zero Γ₁ σ (keep (keep (skip done))) w₀ s₁)) (LvlR.lab-res (sndᵉ Γ₁) σ (keep (keep (skip done))) w₁ s₁ (Pth zero Γ₁ σ (keep (keep (skip done))) w₁ s₁))
                  (dpu zero Γ₁ (fstᵉ Av) σ (keep (keep (skip done))) w₀ s₁ tt) (dpu zero Γ₁ (fstᵉ Av) σ (keep (keep (skip done))) w₁ s₁ tt)
                  (fst (snd (fst r)))
                  (fst (snd (snd (fst r))))
                  (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (keep (skip done))) w₀ (s₁ , fst q)) (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (keep (skip done))) w₁ (s₁ , fst q))
                  (LvlR.lab-res (sndᵉ (ext (suc zero) Γ₁ Av)) σ (keep (keep (skip done))) w₀ (s₁ , fst q) (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (keep (skip done))) w₀ (s₁ , fst q)))
                  (LvlR.lab-res (sndᵉ (ext (suc zero) Γ₁ Av)) σ (keep (keep (skip done))) w₁ (s₁ , fst q) (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (keep (skip done))) w₁ (s₁ , fst q)))
                  (dpu zero (ext (suc zero) Γ₁ Av) ttᵉ σ (keep (keep (skip done))) w₀ (s₁ , fst q) tt) (dpu zero (ext (suc zero) Γ₁ Av) ttᵉ σ (keep (keep (skip done))) w₁ (s₁ , fst q) tt)
                  (sndᵉ A₀ (σ ⊙ᵉ (keep (keep (skip done)))) (res (suc zero) Γ₁ σ (keep (keep (skip done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (keep (skip done)))))
                  (dres-dsk (suc zero) Γ₁ Av av σ (keep (keep (skip done))) s₁)
                  (sndᵉ (fstᵉ a) (σ ⊙ᵉ (keep (keep (skip done)))) (res (suc zero) Γ₁ σ (keep (keep (skip done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (keep (skip done)))))
                  (ix {suc (suc zero)} {suc (suc (suc zero))} {FA (suc zero) Γ₀ A₀ σ s (fst q)} (snd q) (keep (keep (skip done)))))
           (fst (fst (snd r)))
    cv12 =
      coeᶠ (po2dl (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (sndᵉ Av) (λ i γ' → sndᵉ av i tt γ')
                  (symᵉ (⊙ᵉ-assoc σ (skip (keep (keep done))) w₀)) (symᵉ (⊙ᵉ-assoc σ (skip (keep (keep done))) w₁))
                  (Pth zero Γ₁ σ (skip (keep (keep done))) w₀ s₁) (Pth zero Γ₁ σ (skip (keep (keep done))) w₁ s₁)
                  (LvlR.lab-res (sndᵉ Γ₁) σ (skip (keep (keep done))) w₀ s₁ (Pth zero Γ₁ σ (skip (keep (keep done))) w₀ s₁)) (LvlR.lab-res (sndᵉ Γ₁) σ (skip (keep (keep done))) w₁ s₁ (Pth zero Γ₁ σ (skip (keep (keep done))) w₁ s₁))
                  (dpu zero Γ₁ (fstᵉ Av) σ (skip (keep (keep done))) w₀ s₁ tt) (dpu zero Γ₁ (fstᵉ Av) σ (skip (keep (keep done))) w₁ s₁ tt)
                  (fst (snd (snd (fst r))))
                  (fst (snd (snd (snd (fst r)))))
                  (Pth zero (ext (suc zero) Γ₁ Av) σ (skip (keep (keep done))) w₀ (s₁ , fst q)) (Pth zero (ext (suc zero) Γ₁ Av) σ (skip (keep (keep done))) w₁ (s₁ , fst q))
                  (LvlR.lab-res (sndᵉ (ext (suc zero) Γ₁ Av)) σ (skip (keep (keep done))) w₀ (s₁ , fst q) (Pth zero (ext (suc zero) Γ₁ Av) σ (skip (keep (keep done))) w₀ (s₁ , fst q)))
                  (LvlR.lab-res (sndᵉ (ext (suc zero) Γ₁ Av)) σ (skip (keep (keep done))) w₁ (s₁ , fst q) (Pth zero (ext (suc zero) Γ₁ Av) σ (skip (keep (keep done))) w₁ (s₁ , fst q)))
                  (dpu zero (ext (suc zero) Γ₁ Av) ttᵉ σ (skip (keep (keep done))) w₀ (s₁ , fst q) tt) (dpu zero (ext (suc zero) Γ₁ Av) ttᵉ σ (skip (keep (keep done))) w₁ (s₁ , fst q) tt)
                  (sndᵉ A₀ (σ ⊙ᵉ (skip (keep (keep done)))) (res (suc zero) Γ₁ σ (skip (keep (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (skip (keep (keep done)))))
                  (dres-dsk (suc zero) Γ₁ Av av σ (skip (keep (keep done))) s₁)
                  (sndᵉ (fstᵉ a) (σ ⊙ᵉ (skip (keep (keep done)))) (res (suc zero) Γ₁ σ (skip (keep (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (skip (keep (keep done)))))
                  (ix {suc (suc zero)} {suc (suc (suc zero))} {FA (suc zero) Γ₀ A₀ σ s (fst q)} (snd q) (skip (keep (keep done)))))
           (fst (fst (snd (snd r))))
    cv02 =
      coeᶠ (po2dl (λ i c → LvlR.CL (sndᵉ Γ₁) i c) (sndᵉ Av) (λ i γ' → sndᵉ av i tt γ')
                  (symᵉ (⊙ᵉ-assoc σ (keep (skip (keep done))) w₀)) (symᵉ (⊙ᵉ-assoc σ (keep (skip (keep done))) w₁))
                  (Pth zero Γ₁ σ (keep (skip (keep done))) w₀ s₁) (Pth zero Γ₁ σ (keep (skip (keep done))) w₁ s₁)
                  (LvlR.lab-res (sndᵉ Γ₁) σ (keep (skip (keep done))) w₀ s₁ (Pth zero Γ₁ σ (keep (skip (keep done))) w₀ s₁)) (LvlR.lab-res (sndᵉ Γ₁) σ (keep (skip (keep done))) w₁ s₁ (Pth zero Γ₁ σ (keep (skip (keep done))) w₁ s₁))
                  (dpu zero Γ₁ (fstᵉ Av) σ (keep (skip (keep done))) w₀ s₁ tt) (dpu zero Γ₁ (fstᵉ Av) σ (keep (skip (keep done))) w₁ s₁ tt)
                  (fst (snd (fst r)))
                  (fst (snd (snd (snd (fst r)))))
                  (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (skip (keep done))) w₀ (s₁ , fst q)) (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (skip (keep done))) w₁ (s₁ , fst q))
                  (LvlR.lab-res (sndᵉ (ext (suc zero) Γ₁ Av)) σ (keep (skip (keep done))) w₀ (s₁ , fst q) (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (skip (keep done))) w₀ (s₁ , fst q)))
                  (LvlR.lab-res (sndᵉ (ext (suc zero) Γ₁ Av)) σ (keep (skip (keep done))) w₁ (s₁ , fst q) (Pth zero (ext (suc zero) Γ₁ Av) σ (keep (skip (keep done))) w₁ (s₁ , fst q)))
                  (dpu zero (ext (suc zero) Γ₁ Av) ttᵉ σ (keep (skip (keep done))) w₀ (s₁ , fst q) tt) (dpu zero (ext (suc zero) Γ₁ Av) ttᵉ σ (keep (skip (keep done))) w₁ (s₁ , fst q) tt)
                  (sndᵉ A₀ (σ ⊙ᵉ (keep (skip (keep done)))) (res (suc zero) Γ₁ σ (keep (skip (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (skip (keep done)))))
                  (dres-dsk (suc zero) Γ₁ Av av σ (keep (skip (keep done))) s₁)
                  (sndᵉ (fstᵉ a) (σ ⊙ᵉ (keep (skip (keep done)))) (res (suc zero) Γ₁ σ (keep (skip (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (skip (keep done)))))
                  (ix {suc (suc zero)} {suc (suc (suc zero))} {FA (suc zero) Γ₀ A₀ σ s (fst q)} (snd q) (keep (skip (keep done)))))
           (fst (snd (fst (snd r))))

opaque
  PF2s : {d : ℕᵉ} (Γ : CTw (suc (suc (suc zero))) d) (A : DTw (suc (suc (suc zero))) Γ) (a : DSec (suc (suc (suc zero))) Γ A)
         (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ Γ) σ)
         (q : DSk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q)
       → DSk (suc (suc zero)) (ext (suc (suc zero)) (fstᵉ Γ) (fstᵉ A)) (P2s (fstᵉ Γ) (fstᵉ A) (fstᵉ a)) σ
             (pairCS (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) σ s q) → Set
  PF2s = PF2b

-- At the reflexive diagram (vertex paths refl, edge components
-- coercions of refl) the triangle layer is an identity type.
opaque
  unfolding PF2s
  β2s : {d : ℕᵉ} (Γ : CTw (suc (suc (suc zero))) d) (A : DTw (suc (suc (suc zero))) Γ) (a : DSec (suc (suc (suc zero))) Γ A)
        (σ : Thᵉ (suc (suc (suc zero))) (suc d)) (s : CS (suc (suc zero)) (fstᵉ Γ) σ) (γ : LvlR.CL (sndᵉ Γ) σ s)
        (y : sndᵉ A σ s γ (dsk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s))
        (Q01 : (xs (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (keep (keep (skip done))) ≡ xs (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (keep (keep (skip done)))) ≡ᶠ _)
        (Q02 : (xs (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (keep (skip (keep done))) ≡ xs (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (keep (skip (keep done)))) ≡ᶠ _)
        (Q12 : (xs (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (skip (keep (keep done))) ≡ xs (suc zero) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s (skip (keep (keep done)))) ≡ᶠ _)
      → PF2s Γ A a σ s (dsk (suc (suc zero)) (fstᵉ Γ) (fstᵉ A) (fstᵉ a) σ s) γ y
             ((tt , (refl , (refl , (refl , tt)))) , ((coeᶠ Q01 refl , (coeᶠ Q02 refl , tt)) , ((coeᶠ Q12 refl , tt) , (tt , tt))))
        ≡ᶠ (sndᵉ a σ s γ ≡ y)
  β2s Γ A a σ s γ y Q01 Q02 Q12 = PO3r _ (cc-refl Q01 _) (cc-refl Q12 _) (cc-refl Q02 _) _ _
