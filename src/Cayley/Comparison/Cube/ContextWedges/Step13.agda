{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Chain 3's three given faces meet in three edges and the vertex 2: the
-- restrictions to these, and the outer equalities between different ways to
-- restrict.
--
-- The second half (Mv) moves an agreement of closures from the standard
-- 3-face, and one spelling of the context, to any 3-face and another
-- spelling.
--
-- At a context tower Γ (letter level suc k, dimension 3) and the 3-face
-- keep σ, with chain 3's faces {0,1,2} = keep σ ⊙ keep e01 (D),
-- {0,2,3} = keep σ ⊙ keep e12 (A′) and {1,2,3} = keep σ ⊙ δb3 (Xn):
--
--   E02, a02, g02        the edge {0,2}: D's local edge {0,2}, and A′'s
--                        local edge {0,1} moved there along ⊙-assoc;
--   V2, ve, w12, w23     the vertex 2, and the restrictions to it of the
--                        edges {0,2}, {1,2}, {2,3} (moved along ⊙-assoc);
--   t12ᶠ, t23ᶠ, tbᶠ      the squares at vertex 2: the two ways from a
--                        face (D, A′, Xn) to vertex 2 agree, by res-⊙ at
--                        the identity 3-face (matching σ ≡ᵉ id); t12, t23,
--                        tb are their inner paths;
--   IsO, isO-…, isO-uniq inner paths that are images (inn) of outer ones,
--                        and their uniqueness (outer K);
--   π2, vtx2             the path at vertex 2 that a wedge's {0,2}
--                        agreement must have, and the vertex-2 coherence
--                        of a wedge whose three agreements are IsO: by
--                        isO-uniq;
--   FibT.FibTy           the type of Step12.RdG.rd-fib's fibredness
--                        hypothesis, named (so that a face's instance is
--                        elaborated once);
--   _≡¹_, tr¹, _∙¹_      outer equality of outer types in SSet₁ (context
--                        towers);
--   σ12, σ23, σ02        an agreement of the closures at the identity
--                        3-face in one spelling Γ of the context tower
--                        (where every ⊙-assoc is reflᵉ and the moves
--                        compute) is one at keep σ in another spelling Γ′,
--                        after the readings' move along σ ≡ᵉ id (σ-id): by
--                        matching both paths.  So the one change of
--                        spelling is a comparison of context towers, never
--                        of restrictions.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step13 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; symᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.Contexts using (CTw ; CS ; res ; res-⊙)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; inn)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
open import Cayley.Comparison.Model.Contexts using ()
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)

pattern N3 = suc (suc (suc zero))

id3 : Thᵉ N3 N3
id3 = keep (keep (keep done))

δb3 : Thᵉ N3 (suc N3)
δb3 = δ₀ (suc (suc zero))

-- the vertices of an edge
v0 v1 : Thᵉ (suc zero) (suc (suc zero))
v0 = keep (skip done)
v1 = skip (keep done)

------------------------------------------------------------------------
-- Inner paths that are inn of outer ones.

record IsO {A : Set} {x y : A} (p : x ≡ y) : SSet where
  constructor iso
  field
    oP : x ≡ᶠ y
    oE : p ≡ inn oP
open IsO public

module _ {A : Set} where

  inn-∙ : {x y z : A} (P : x ≡ᶠ y) (Q : y ≡ᶠ z) → inn P ∙ inn Q ≡ inn (P ∙ᶠ Q)
  inn-∙ reflᶠ reflᶠ = refl

  inn-sym : {x y : A} (P : x ≡ᶠ y) → sym (inn P) ≡ inn (symᶠ P)
  inn-sym reflᶠ = refl

  innK : {x y : A} (P Q : x ≡ᶠ y) → inn P ≡ inn Q
  innK reflᶠ reflᶠ = refl

  isO-inn : {x y : A} (P : x ≡ᶠ y) → IsO (inn P)
  isO-inn P = iso P refl

  isO-∙ : {x y z : A} {p : x ≡ y} {q : y ≡ z} → IsO p → IsO q → IsO (p ∙ q)
  isO-∙ {p = p} {q} (iso P eP) (iso Q eQ) =
    iso (P ∙ᶠ Q) (ap (λ u → u ∙ q) eP ∙ ap (λ v → inn P ∙ v) eQ ∙ inn-∙ P Q)

  isO-sym : {x y : A} {p : x ≡ y} → IsO p → IsO (sym p)
  isO-sym (iso P eP) = iso (symᶠ P) (ap sym eP ∙ inn-sym P)

  -- two IsO paths with the same ends are equal (outer K)
  isO-uniq : {x y : A} {p q : x ≡ y} → IsO p → IsO q → p ≡ q
  isO-uniq (iso P eP) (iso Q eQ) = eP ∙ innK P Q ∙ sym eQ

inn-ap : {A B : Set} (f : A → B) {x y : A} (P : x ≡ᶠ y) → ap f (inn P) ≡ inn (apᶠ f P)
inn-ap f reflᶠ = refl

isO-ap : {A B : Set} (f : A → B) {x y : A} {p : x ≡ y} → IsO p → IsO (ap f p)
isO-ap f (iso P eP) = iso (apᶠ f P) (ap (ap f) eP ∙ inn-ap f P)

------------------------------------------------------------------------
-- Outer equality of context towers.

data _≡¹_ {A : SSet₁} (x : A) : A → SSet₁ where
  refl¹ : x ≡¹ x

tr¹ : {A : SSet₁} (F : A → Set) {x y : A} → x ≡¹ y → F x → F y
tr¹ F refl¹ u = u

_∙¹_ : {A : SSet₁} {x y z : A} → x ≡¹ y → y ≡¹ z → x ≡¹ z
refl¹ ∙¹ q = q

module At (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  -- the edge {0,2}
  E02 : Thᵉ N3 N3 → Set
  E02 σ = CS (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02)

  a02 : (σ : Thᵉ N3 N3) → CS (suc k) Γ (keep σ ⊙ᵉ keep e01) → E02 σ
  a02 σ = res (suc k) Γ (keep σ ⊙ᵉ keep e01) e02

  g02 : (σ : Thᵉ N3 N3) → CS (suc k) Γ (keep σ ⊙ᵉ keep e12) → E02 σ
  g02 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) e02))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e12) e01) (res (suc k) Γ (keep σ ⊙ᵉ keep e12) e01 x))

  -- the vertex 2, and the edges' restrictions to it
  V2 : Thᵉ N3 N3 → Set
  V2 σ = CS (suc k) Γ (((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) ⊙ᵉ v1)

  ve : (σ : Thᵉ N3 N3) → E02 σ → V2 σ
  ve σ = res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ e02) v1

  w12 : (σ : Thᵉ N3 N3) → CS (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) → V2 σ
  w12 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e02 v1))
              (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) (δ₀ (suc zero)) v1)
                 (res (suc k) Γ ((keep σ ⊙ᵉ keep e01) ⊙ᵉ δ₀ (suc zero)) v1 x))

  w23 : (σ : Thᵉ N3 N3) → CS (suc k) Γ ((keep σ ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) → V2 σ
  w23 σ x = trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e01) e02 v1))
              (trᵉ (CS (suc k) Γ) (symᵉ (⊙ᵉ-assoc (keep σ) (keep e01) (e02 ⊙ᵉ v1)))
                 (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ) (keep e12) (δ₀ (suc zero) ⊙ᵉ v0))
                    (trᵉ (CS (suc k) Γ) (⊙ᵉ-assoc (keep σ ⊙ᵉ keep e12) (δ₀ (suc zero)) v0)
                       (res (suc k) Γ ((keep σ ⊙ᵉ keep e12) ⊙ᵉ δ₀ (suc zero)) v0 x))))

  -- Third's squares at vertex 2 (outer), by res-⊙ at the identity 3-face
  t12ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : CS (suc k) Γ (keep σ ⊙ᵉ keep e01))
       → ve σ (a02 σ f) ≡ᶠ w12 σ (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f)
  t12ᶠ .id3 reflᵉ f =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) e02 v1 f) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e01) (δ₀ (suc zero)) v1 f

  t23ᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : CS (suc k) Γ (keep σ ⊙ᵉ keep e12))
       → ve σ (g02 σ g) ≡ᶠ w23 σ (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ g)
  t23ᶠ .id3 reflᵉ g =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) e01 v1 g) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ keep e12) (δ₀ (suc zero)) v0 g

  tbᶠ : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : CS (suc k) Γ (keep σ ⊙ᵉ δb3))
      → w12 σ (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b) ≡ᶠ w23 σ (U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b)
  tbᶠ .id3 reflᵉ b =
    symᶠ (res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e01 v1 b) ∙ᶠ res-⊙ (suc k) Γ (keep id3 ⊙ᵉ δb3) e12 v0 b

  t12 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (f : CS (suc k) Γ (keep σ ⊙ᵉ keep e01))
      → ve σ (a02 σ f) ≡ w12 σ (U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f)
  t12 σ p f = inn (t12ᶠ σ p f)

  t23 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (g : CS (suc k) Γ (keep σ ⊙ᵉ keep e12))
      → ve σ (g02 σ g) ≡ w23 σ (U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ g)
  t23 σ p g = inn (t23ᶠ σ p g)

  tb : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : CS (suc k) Γ (keep σ ⊙ᵉ δb3))
     → w12 σ (U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b) ≡ w23 σ (U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b)
  tb σ p b = inn (tbᶠ σ p b)

  -- the vertex-2 path a wedge's {0,2} agreement must have (Third.π2)
  π2 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : CS (suc k) Γ (keep σ ⊙ᵉ δb3))
       (f : CS (suc k) Γ (keep σ ⊙ᵉ keep e01)) (q₁ : U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)
       (g : CS (suc k) Γ (keep σ ⊙ᵉ keep e12)) (q₂ : U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ g ≡ U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b)
     → ve σ (a02 σ f) ≡ ve σ (g02 σ g)
  π2 σ p b f q₁ g q₂ = t12 σ p f ∙ ap (w12 σ) q₁ ∙ tb σ p b ∙ sym (ap (w23 σ) q₂) ∙ sym (t23 σ p g)

  -- the vertex-2 coherence of a wedge whose agreements are IsO
  vtx2 : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : CS (suc k) Γ (keep σ ⊙ᵉ δb3))
         (f : CS (suc k) Γ (keep σ ⊙ᵉ keep e01)) {q₁ : U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f ≡ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b}
         (g : CS (suc k) Γ (keep σ ⊙ᵉ keep e12)) {q₂ : U1.R1E.Edge.∂e k (keep σ) Γ e12 reflᵉ g ≡ U1.R1E.Edge.eE k (keep σ) Γ e12 reflᵉ b}
         {s : a02 σ f ≡ g02 σ g}
       → IsO q₁ → IsO q₂ → IsO s → ap (ve σ) s ≡ π2 σ p b f q₁ g q₂
  vtx2 σ p b f g o₁ o₂ o =
    isO-uniq (isO-ap (ve σ) o)
             (isO-∙ (isO-inn (t12ᶠ σ p f)) (isO-∙ (isO-ap (w12 σ) o₁) (isO-∙ (isO-inn (tbᶠ σ p b))
               (isO-∙ (isO-sym (isO-ap (w23 σ) o₂)) (isO-sym (isO-inn (t23ᶠ σ p g)))))))

  -- the readings' move along σ ≡ᵉ id
  mvD : {σ : Thᵉ N3 N3} → σ ≡ᵉ id3 → CS (suc k) Γ (keep id3 ⊙ᵉ keep e01) → CS (suc k) Γ (keep σ ⊙ᵉ keep e01)
  mvD p = trᵉ (λ s → CS (suc k) Γ (keep s ⊙ᵉ keep e01)) (symᵉ p)

  mvA : {σ : Thᵉ N3 N3} → σ ≡ᵉ id3 → CS (suc k) Γ (keep id3 ⊙ᵉ keep e12) → CS (suc k) Γ (keep σ ⊙ᵉ keep e12)
  mvA p = trᵉ (λ s → CS (suc k) Γ (keep s ⊙ᵉ keep e12)) (symᵉ p)

  mvX : {σ : Thᵉ N3 N3} → σ ≡ᵉ id3 → CS (suc k) Γ (keep id3 ⊙ᵉ δb3) → CS (suc k) Γ (keep σ ⊙ᵉ δb3)
  mvX p = trᵉ (λ s → CS (suc k) Γ (keep s ⊙ᵉ δb3)) (symᵉ p)

-- the agreements, moved from one spelling Γ of the tower to another Γ′
module Mv (k : ℕᵉ) (Γ Γ' : CTw (suc k) N3) where

  open At k Γ' using (a02 ; g02 ; mvD ; mvA ; mvX)

  σ12 : (e : Γ ≡¹ Γ') (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep e01)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ δb3))
      → res (suc k) Γ (keep id3 ⊙ᵉ keep e01) (δ₀ (suc zero)) c ≡ᶠ res (suc k) Γ (keep id3 ⊙ᵉ δb3) e01 c'
      → U1.R1E.Edge.∂e k (keep σ) Γ' e01 reflᵉ (mvD p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e01)) e c))
        ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ' e01 reflᵉ (mvX p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ δb3)) e c'))
  σ12 refl¹ .id3 reflᵉ c c' H = H

  σ23 : (e : Γ ≡¹ Γ') (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep e12)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ δb3))
      → res (suc k) Γ (keep id3 ⊙ᵉ keep e12) (δ₀ (suc zero)) c ≡ᶠ res (suc k) Γ (keep id3 ⊙ᵉ δb3) e12 c'
      → U1.R1E.Edge.∂e k (keep σ) Γ' e12 reflᵉ (mvA p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e12)) e c))
        ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ' e12 reflᵉ (mvX p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ δb3)) e c'))
  σ23 refl¹ .id3 reflᵉ c c' H = H

  σ02 : (e : Γ ≡¹ Γ') (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (c : CS (suc k) Γ (keep id3 ⊙ᵉ keep e01)) (c' : CS (suc k) Γ (keep id3 ⊙ᵉ keep e12))
      → res (suc k) Γ (keep id3 ⊙ᵉ keep e01) e02 c ≡ᶠ res (suc k) Γ (keep id3 ⊙ᵉ keep e12) e01 c'
      → a02 σ (mvD p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e01)) e c)) ≡ᶠ g02 σ (mvA p (tr¹ (λ G → CS (suc k) G (keep id3 ⊙ᵉ keep e12)) e c'))
  σ02 refl¹ .id3 reflᵉ c c' H = H

-- K1.RdG.rd-fib's fibredness hypothesis, as a named type
module FibT {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
            (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)
  open FaceG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (module Q₁ ; module Q₂ ; module Q₃ ; Side3 ; TriAt)
  open K1.RdG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (Post)

  FibTy : (P₁ : Q₁.Pkg) (P₂ : Q₂.Pkg) (P₃ : Q₃.Pkg) (D : Side3 P₁ P₂ P₃) (Γ : Con) (A : Ty Γ) {Z₀ Z₁ : Set} (pr : Z₁ → Z₀)
          (F₀ : Post P₁ P₂ P₃ D Γ Z₀) (F₁ : Post P₁ P₂ P₃ D (Γ ▷ A) Z₁) → Set
  FibTy P₁ P₂ P₃ D Γ A pr F₀ F₁ =
    {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
    (y₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂)
    (y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃)
    (y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃)
    (u : TriAt P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃)
    → pr (F₁ y₁₂ y₂₃ y₁₃ u) ≡ F₀ (fst y₁₂) (fst y₂₃) (fst y₁₃) (fst u)
