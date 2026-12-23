{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The operations that build given wedges preserve paths that come from outer
-- ones, together with their witnesses, and such paths are unique.
--
-- A given wedge reads its {0,1} agreement through the vertex 0, while its
-- coherence pins it through the vertex 1.  So the step of its horn needs a
-- 3-cell at the vertex 1, and this uniqueness supplies it.
--
--   IsO², io²-…   an IsO path whose inner witness is itself strongly IsO
--                 (ContextWedges.Step18.IsOs) as a 2-path; closed under
--                 ContextWedges.Step13's combinators (inn, ∙, sym, ap), and
--                 the uniqueness 2-path of two such paths is strongly IsO
--                 (io²-uniq);
--   isos-trfst    ContextWedges.Step12.trᵉ-fst is strongly IsO (the first
--                 half of the readings' steps);
--   FibS.IsOsFib  the readings' steps are strongly IsO pointwise, as a type;
--   V1s.vtx1s     ContextWedges.Step32.V1.vtx1 at inn of outer agreements is
--                 strongly IsO;
--   Wdg.wdg       a wedge from outer agreements (q₁, q₂, s inn, and the
--                 coherence V1.vtx1): the shape of the given wedges.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Links.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Contexts using (CTw)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02)
import Cayley.Comparison.Cube.TowerState.Step18 as U1
open import Cayley.Comparison.Cube.ContextWedges.Step18
open import Cayley.Comparison.Cube.ContextWedges.Step19 using (id3)
import Cayley.Comparison.Cube.ContextWedges.Step30 as W0
import Cayley.Comparison.Cube.ContextWedges.Step13 as G1
import Cayley.Comparison.Cube.ContextWedges.Step12 as K1
import Cayley.Comparison.Cube.ContextWedges.Step32 as I0
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)

pattern N3 = suc (suc (suc zero))

------------------------------------------------------------------------
-- G1.IsO paths whose witness is strongly IsO.

record IsO² {A : Set} {x y : A} {p : x ≡ y} (o : G1.IsO p) : SSet where
  constructor io²
  field os : IsOs (G1.oE o)
open IsO² public

module _ {A : Set} where

  isos-inn-∙ : {x y z : A} (P : x ≡ᶠ y) (Q : y ≡ᶠ z) → IsOs (G1.inn-∙ P Q)
  isos-inn-∙ reflᶠ reflᶠ = isos-refl

  isos-inn-sym : {x y : A} (P : x ≡ᶠ y) → IsOs (G1.inn-sym P)
  isos-inn-sym reflᶠ = isos-refl

  isos-innK : {x y : A} (P Q : x ≡ᶠ y) → IsOs (G1.innK P Q)
  isos-innK reflᶠ reflᶠ = isos-refl

  io²-inn : {x y : A} (P : x ≡ᶠ y) → IsO² (G1.isO-inn P)
  io²-inn P = io² isos-refl

  io²-∙ : {x y z : A} {p : x ≡ y} {q : y ≡ z} {o : G1.IsO p} {o' : G1.IsO q}
        → IsO² o → IsO² o' → IsO² (G1.isO-∙ o o')
  io²-∙ {o = o} {o'} (io² s) (io² s') =
    io² (isos-∙ (isos-ap _ s) (isos-∙ (isos-ap _ s') (isos-inn-∙ (G1.oP o) (G1.oP o'))))

  io²-sym : {x y : A} {p : x ≡ y} {o : G1.IsO p} → IsO² o → IsO² (G1.isO-sym o)
  io²-sym {o = o} (io² s) = io² (isos-∙ (isos-ap sym s) (isos-inn-sym (G1.oP o)))

  -- the uniqueness 2-path of two IsO² paths is strongly IsO
  io²-uniq : {x y : A} {p q : x ≡ y} {o : G1.IsO p} {o' : G1.IsO q}
           → IsO² o → IsO² o' → IsOs (G1.isO-uniq o o')
  io²-uniq {o = o} {o'} (io² s) (io² s') =
    isos-∙ s (isos-∙ (isos-innK (G1.oP o) (G1.oP o')) (isos-sym s'))

isos-inn-ap : {A B : Set} (f : A → B) {x y : A} (P : x ≡ᶠ y) → IsOs (G1.inn-ap f P)
isos-inn-ap f reflᶠ = isos-refl

io²-ap : {A B : Set} (f : A → B) {x y : A} {p : x ≡ y} {o : G1.IsO p} → IsO² o → IsO² (G1.isO-ap f o)
io²-ap f {o = o} (io² s) = io² (isos-∙ (isos-ap (ap f) s) (isos-inn-ap f (G1.oP o)))

-- the readings' move is strongly IsO
isos-trfst : {I : SSet} (A : I → Set) (B : (i : I) → A i → Set) {i j : I} (p : i ≡ᵉ j) (u : Σ (A i) (B i))
           → IsOs (K1.trᵉ-fst A B p u)
isos-trfst A B reflᵉ u = isos-refl

-- K1.RdG.rd-fib's fibredness hypothesis is strongly IsO pointwise
-- (ContextWedges.Step13.FibT.IsOFib with an outer witness equation)
module FibS {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
            (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
            (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
            (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open Syntax using (Con ; Ty ; _▷_)
  open FaceG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (module Q₁ ; module Q₂ ; module Q₃ ; Side3 ; TriAt)
  open K1.RdG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (Post)

  IsOsFib : (P₁ : Q₁.Pkg) (P₂ : Q₂.Pkg) (P₃ : Q₃.Pkg) (D : Side3 P₁ P₂ P₃) (Γ : Con) (A : Ty Γ) {Z₀ Z₁ : Set} (pr : Z₁ → Z₀)
            (F₀ : Post P₁ P₂ P₃ D Γ Z₀) (F₁ : Post P₁ P₂ P₃ D (Γ ▷ A) Z₁) → G1.FibT.FibTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ P₁ P₂ P₃ D Γ A pr F₀ F₁ → SSet
  IsOsFib P₁ P₂ P₃ D Γ A pr F₀ F₁ Ffib =
    {γ₁ : Interp.⟦_⟧C H₁ m₁ (Γ ▷ A)} {γ₂ : Interp.⟦_⟧C H₂ m₂ (Γ ▷ A)} {γ₃ : Interp.⟦_⟧C H₃ m₃ (Γ ▷ A)}
    (y₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) (Γ ▷ A) γ₁ γ₂)
    (y₂₃ : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) (Γ ▷ A) γ₂ γ₃)
    (y₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) (Γ ▷ A) γ₁ γ₃)
    (u : TriAt P₁ P₂ P₃ D (Γ ▷ A) γ₁ γ₂ γ₃ y₁₂ y₂₃ y₁₃)
    → IsOs (Ffib y₁₂ y₂₃ y₁₃ u)

------------------------------------------------------------------------
-- The vertex-1 coherence at inn of outer agreements, and the wedges of
-- that shape.

module V1s (k : ℕᵉ) (Γ : CTw (suc k) N3) where

  open W0.At k Γ using (Fb ; Fa ; Fa' ; a02 ; g02 ; ve)

  vtx1s : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ) (f : Fa σ) (g : Fa' σ)
          (Q₁ : U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)
          (Q₂ : U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)
          (S : a02 σ f ≡ᶠ g02 σ g)
        → IsOs (I0.V1.vtx1 k Γ σ p b f g (G1.isO-inn Q₁) (G1.isO-inn Q₂) (G1.isO-inn S))
  vtx1s σ p b f g Q₁ Q₂ S =
    io²-uniq (io²-ap (ve σ) (io²-inn S))
             (io²-∙ (io²-inn _) (io²-∙ (io²-ap _ (io²-inn Q₁)) (io²-∙ (io²-inn _)
               (io²-∙ (io²-sym (io²-ap _ (io²-inn Q₂))) (io²-sym (io²-inn _))))))

  wdg : (σ : Thᵉ N3 N3) (p : σ ≡ᵉ id3) (b : Fb σ) (f : Fa σ) (g : Fa' σ)
        (Q₁ : U1.R1E.Edge.∂e k (keep σ) Γ e01 reflᵉ f ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e01 reflᵉ b)
        (Q₂ : U1.R1E.Edge.∂e k (keep σ) Γ e02 reflᵉ g ≡ᶠ U1.R1E.Edge.eE k (keep σ) Γ e02 reflᵉ b)
        (S : a02 σ f ≡ᶠ g02 σ g)
      → W0.At.Wd' k Γ σ p b
  wdg σ p b f g Q₁ Q₂ S =
    (f , inn Q₁) , (g , inn Q₂) , inn S , I0.V1.vtx1 k Γ σ p b f g (G1.isO-inn Q₁) (G1.isO-inn Q₂) (G1.isO-inn S)
