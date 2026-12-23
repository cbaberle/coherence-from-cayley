{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Towers built separately over one small model can be compared at a common
-- canonical point, and moving to it commutes with passing to the next level.
--
-- The ∫-partner of a cell is the related cell over the category of elements
-- (Elements.Main).  Independently built towers over one small model have
-- small points fst (fst E (inv E μ)) (each its own Peel.E) and ∫-partners
-- (each its own partT, with its own abstract isProp proof) that agree only
-- up to ε'-paths.  Each tower relocates its partner to the canonical partner
-- (unique, by Elements.Main.ctx-contr) at the common small point fst μ:
--
--   Lift       paths in a Σ with contractible fibres: liftP (any path of
--              base points lifts, to any target point), liftP-fst,
--              unique (two paths with the same base path agree), and its
--              base law unique-fst;
--   trTri      moving a ternary relation along paths of its 1→2 and 1→3
--              sides;
--   TowerRel   at a tower T of RestParts.Tower:
--     SC, can, reloc, proj, relocStep   the small contexts (a small point
--              with a partner), the canonical partner, the lift to it,
--              the level projection (can projects to can by refl), and:
--              the projection of a relocation one level up is the
--              relocation, whenever their base paths agree;
--     relR, relR-step   a relation on small ∫-points moved along a path
--              of small contexts, and its first component one level up;
--     relocTF, relocT-stepF   T's relocation, and its level step, for any
--              big point π and any path ζ : fst E π ≡ μ; at π = inv E μ
--              the path is εT μ (ε'ᵒ of CohPeel's E), and the coherence
--              CohR is TopParts.PeelingCoherence's Coh;
--     relNT, relNT-step   T's NatI relation moved to the canonical small
--              partner, and its level step;
--     relNTF, relNT-stepF   the same for any π and ζ, of which relNT and
--              relNT-step are instances, so that a generic statement
--              over them meets these steps by its arguments, which keeps
--              later checks fast.
--
-- Two towers over one small model (the (R2) instance; the squares' three
-- towers) each use their own TowerRel; their small contexts and canonical
-- partners agree on the nose.
--
-- Cost: any comparison that reduces ε'
-- or η of the composite Peel.E (suc i) is past 10 GB, and it happens as
-- soon as two spellings of a term containing it, or of its small points,
-- differ (a second module application of Peel or of the small model, an
-- alias, an inline ε'ᵒ elaborated in two places).  So reloc is opaque
-- (Lift.liftP is abstract), the ε'-paths are the opaque ε'ᵒ behind one
-- named εT, and everything is stated with T's and CohPeel's names.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.TopParts.Relocation where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; apE ; ε' ; τ ; ap-∙ ; ap-sym ; cong3)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet)
open import Cayley.Comparison.Naturality.Elements.Main using (module BridgeFun)
open import Cayley.Comparison.Naturality.RestParts.Tower using (module Tower)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.TopParts.CounitCoherence using (ap-fst-Σp ; ε'ᵒ)
open import Cayley.Comparison.Naturality.TopParts.PeelingCoherence using (module CohPeel)

------------------------------------------------------------------------
-- ap along an equivalence undoes its injectivity proof (used for
-- Lift.unique-fst; as Chain3.Step10.ap-inj-ret).

private
  nat-ε : {A B : Set} (e : A ≃ B) {b b' : B} (q : b ≡ b') → sym (ε' e b) ∙ ap (λ y → fst e (inv e y)) q ∙ ε' e b' ≡ q
  nat-ε e {b} refl = ∙-invˡ (ε' e b)

  ap-inj-ret : {A B : Set} (e : A ≃ B) {x y : A} (p q : x ≡ y) (H : ap (fst e) p ≡ ap (fst e) q)
             → ap (ap (fst e)) (sym (inv-η (apE e) p) ∙ ap (inv (apE e)) H ∙ inv-η (apE e) q) ≡ H
  ap-inj-ret e p q H =
      ap-∙ (fst E') (sym (inv-η E' p)) (ap (inv E') H ∙ inv-η E' q)
    ∙ ap (λ r → ap (fst E') (sym (inv-η E' p)) ∙ r) (ap-∙ (fst E') (ap (inv E') H) (inv-η E' q))
    ∙ cong3 (ap-sym (fst E') (inv-η E' p) ∙ ap sym (τ E' p)) (sym (ap-∘ (inv E') (fst E') H)) (τ E' q)
    ∙ nat-ε E' H
    where
      E' = apE e

------------------------------------------------------------------------
-- Paths in a Σ-type with contractible fibres.

module Lift {A : Set} (B : A → Set) (c : (a : A) → isContr (B a)) where

  fstE : Σ A B ≃ A
  fstE = fst , qinv→isEquiv (λ a → a , fst (c a)) (λ w → Σ-path refl (snd (c (fst w)) (snd w))) (λ _ → refl)

  abstract
    -- Two paths with the same base path agree.
    unique : {u v : Σ A B} (p q : u ≡ v) → ap fst p ≡ ap fst q → p ≡ q
    unique p q H = sym (inv-η (apE fstE) p) ∙ ap (inv (apE fstE)) H ∙ inv-η (apE fstE) q

    -- Its base law.
    unique-fst : {u v : Σ A B} (p q : u ≡ v) (H : ap fst p ≡ ap fst q) → ap (ap fst) (unique p q H) ≡ H
    unique-fst p q H = ap-inj-ret fstE p q H

    -- The lift of a path of base points, to any point of the target fibre.
    liftP : {a a' : A} (p : a ≡ a') (x : B a) (y : B a') → _≡_ {A = Σ A B} (a , x) (a' , y)
    liftP {a' = a'} p x y = Σ-path p (isContr→isProp (c a') _ y)

    liftP-fst : {a a' : A} (p : a ≡ a') (x : B a) (y : B a') → ap fst (liftP p x y) ≡ p
    liftP-fst {a' = a'} p x y = ap-fst-Σp p (isContr→isProp (c a') _ y)

------------------------------------------------------------------------
-- Moving a ternary relation along paths of its 1→2 and 1→3 sides.

trTri : {A₁ A₂ A₃ : Set} {R₁₂ : A₁ → A₂ → Set} {R₂₃ : A₂ → A₃ → Set} {R₁₃ : A₁ → A₃ → Set} (T : Tri R₁₂ R₂₃ R₁₃)
        {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {r₁₂ r₁₂' : R₁₂ a₁ a₂} {r₂₃ : R₂₃ a₂ a₃} {r₁₃ r₁₃' : R₁₃ a₁ a₃}
      → r₁₂ ≡ r₁₂' → r₁₃ ≡ r₁₃' → T a₁ a₂ a₃ r₁₂ r₂₃ r₁₃ → T a₁ a₂ a₃ r₁₂' r₂₃ r₁₃'
trTri T refl refl t = t

------------------------------------------------------------------------
-- At an RestParts.Tower.Tower: the small contexts (with the tower's own names:
-- a second module application of the small model would spell the same
-- small points with other names, and comparing those inside ε' of
-- Peel.E (suc i) reduces it), the relocation of the tower's partner,
-- and its level step.

module TowerRel {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set)
                (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
                (hH : (a b : Fin (suc (suc n))) → isSet (H a b))
                (Q : Fin (suc (suc n)) → ⊤ → Set)
                (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
                (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                   → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
                (noIn : (a : Fin (suc (suc n))) → H a fzero → ⊥) where

  module T  = Tower H m hH Q F φ noIn
  module CP = CohPeel T.Bb.G T.Bb.pr T.Bs.G T.Bs.pr T.Tb.Pc T.Tb.Ac T.Tb.stc T.Tb.zc
                      T.Ts.Pc T.Ts.Ac T.Ts.stc T.Ts.zc T.Tb.Top T.Tb.Rest T.Tb.spl
  module BF = BridgeFun T.H' T.m' T.Q' T.F' T.φ'

  ----------------------------------------------------------------------
  -- The small contexts: a small point with an ∫-partner (as T.Inv
  -- spells the partner's type).

  Part : (i : ℕᵉ) (gs : T.Bs.G i) → T.Ts.Pc i gs → Set
  Part i gs λ' = Σ (T.Ms.I∫.⟦ Γₖ i ⟧C) (λ γ∫' → T.Ms.𝔅C (Γₖ i) γ∫' (fst gs) (fst (snd gs)) (T.cpeS i gs λ') (snd (snd gs)))

  SC : (i : ℕᵉ) → T.Bs.G i → Set
  SC i gs = Σ (T.Ts.Pc i gs) (Part i gs)

  partC : (i : ℕᵉ) (gs : T.Bs.G i) (λ' : T.Ts.Pc i gs) → isContr (Part i gs λ')
  partC i gs λ' = BF.ctx-contr i (fst gs) (fst (snd gs)) (T.cpeS i gs λ') (snd (snd gs))

  -- The canonical partner (Elements.Main.ctx∫).
  can : (i : ℕᵉ) (gs : T.Bs.G i) (λ' : T.Ts.Pc i gs) → Part i gs λ'
  can i gs λ' = fst (partC i gs λ')

  module L (i : ℕᵉ) (gs : T.Bs.G i) = Lift (Part i gs) (partC i gs)

  -- The relocation of a partner along a path of small points.
  reloc : (i : ℕᵉ) (gs : T.Bs.G i) {λ₁ λ₂ : T.Ts.Pc i gs} (p : λ₁ ≡ λ₂) (x : Part i gs λ₁)
        → _≡_ {A = SC i gs} (λ₁ , x) (λ₂ , can i gs λ₂)
  reloc i gs p x = L.liftP i gs p x (can i gs _)

  reloc-fst : (i : ℕᵉ) (gs : T.Bs.G i) {λ₁ λ₂ : T.Ts.Pc i gs} (p : λ₁ ≡ λ₂) (x : Part i gs λ₁)
            → ap fst (reloc i gs p x) ≡ p
  reloc-fst i gs p x = L.liftP-fst i gs p x (can i gs _)

  unique : (i : ℕᵉ) (gs : T.Bs.G i) {u v : SC i gs} (p q : u ≡ v) → ap fst p ≡ ap fst q → p ≡ q
  unique i gs = L.unique i gs

  -- The level projection.
  proj : (i : ℕᵉ) (gs : T.Bs.G (suc i)) → SC (suc i) gs → SC i (T.Bs.pr i gs)
  proj i gs z = fst (fst z) , fst (fst (snd z)) , fst (snd (snd z))

  -- The projection of a relocation is a relocation.
  relocStep : (i : ℕᵉ) (gs : T.Bs.G (suc i)) {λ₁ λ₂ : T.Ts.Pc (suc i) gs} (p₁ : λ₁ ≡ λ₂) (x : Part (suc i) gs λ₁)
              (p₀ : fst λ₁ ≡ fst λ₂) → ap fst p₁ ≡ p₀
            → ap (proj i gs) (reloc (suc i) gs p₁ x) ≡ reloc i (T.Bs.pr i gs) p₀ (fst (fst x) , fst (snd x))
  relocStep i gs p₁ x p₀ e =
    unique i (T.Bs.pr i gs) (ap (proj i gs) (reloc (suc i) gs p₁ x)) (reloc i (T.Bs.pr i gs) p₀ (fst (fst x) , fst (snd x)))
      ( sym (ap-∘ (proj i gs) fst (reloc (suc i) gs p₁ x))
      ∙ ap-∘ fst fst (reloc (suc i) gs p₁ x)
      ∙ ap (ap fst) (reloc-fst (suc i) gs p₁ x)
      ∙ e
      ∙ sym (reloc-fst i (T.Bs.pr i gs) p₀ (fst (fst x) , fst (snd x))))

  -- A relation on small ∫-points, moved along a path of small contexts.
  relR : (i : ℕᵉ) (gs : T.Bs.G i) (R : T.Ms.I∫.⟦ Γₖ i ⟧C → Set) {u v : SC i gs} → u ≡ v → R (fst (snd u)) → R (fst (snd v))
  relR i gs R w = tr (λ z → R (fst (snd z))) w

  -- One level up (a Σ, as NatI's relation at Γ ▷ A is), its first
  -- component is moved along the projected path.
  relR-step : (i : ℕᵉ) (gs : T.Bs.G (suc i)) (R₀ : T.Ms.I∫.⟦ Γₖ i ⟧C → Set)
              (S : (γ : T.Ms.I∫.⟦ Γₖ i ⟧C) → T.Ms.I∫.⟦ Aₖ i ⟧T γ → R₀ γ → Set)
              {u v : SC (suc i) gs} (w : u ≡ v)
              (x : Σ (R₀ (fst (fst (snd u)))) (S (fst (fst (snd u))) (snd (fst (snd u)))))
            → fst (relR (suc i) gs (λ γ → Σ (R₀ (fst γ)) (S (fst γ) (snd γ))) w x)
              ≡ relR i (T.Bs.pr i gs) R₀ (ap (proj i gs) w) (fst x)
  relR-step i gs R₀ S refl x = refl

  ----------------------------------------------------------------------
  -- The tower's relocation.

  -- ε' of the tower's peel, named (an inline ε'ᵒ term elaborated in two
  -- places can spell its implicit arguments differently, and comparing
  -- them reduces the small points of Peel.E (suc i)).
  εT : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs)))
     → fst (CP.E i gb gs (T.r1 i gb gs)) (inv (CP.E i gb gs (T.r1 i gb gs)) μ) ≡ μ
  εT i gb gs μ = ε'ᵒ (CP.E i gb gs (T.r1 i gb gs)) μ

  -- Free-path form: the tower's small context at any big point π.
  ptF : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) → T.Tb.Pc i gb → SC i gs
  ptF i gb gs π = fst (fst (CP.E i gb gs (T.r1 i gb gs)) π) , fst (snd (T.invN i gb gs π))

  -- Free-path form: its relocation along any ζ : fst E π ≡ μ.
  relocTF : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (π : T.Tb.Pc i gb)
            (μ : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs)))
            (ζ : fst (CP.E i gb gs (T.r1 i gb gs)) π ≡ μ)
          → ptF i gb gs π ≡ (fst μ , can i gs (fst μ))
  relocTF i gb gs π μ ζ = reloc i gs (ap fst ζ) (fst (snd (T.invN i gb gs π)))

  -- CohPeel.Coh at the tower, read on small points (stb and sts are
  -- ≃-refl here, so its natP and mP are refl).
  apfst-pB : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (hr : CP.R1 (suc i) gb gs)
             {u v : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs hr)} (P : u ≡ v)
           → ap fst (ap fst P) ≡ ap fst (ap (CP.Cm.pB i gb gs (fst hr) (snd hr)) P)
  apfst-pB i gb gs hr refl = refl

  CohR : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
         (μ : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
       → ap fst (ap fst (εT (suc i) gb gs μ))
         ≡ ap fst (εT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ) , fst (snd μ)))
  CohR i gb gs μ =
      apfst-pB i gb gs (T.r1 (suc i) gb gs) (εT (suc i) gb gs μ)
    ∙ ap (ap fst) (CP.Coh i gb gs (T.r1 (suc i) gb gs) μ)

  -- The level step, in free-path form (any big point π, any ε-paths
  -- ζ₁, ζ₀ and coherence coh): the projection of the relocation at level
  -- suc i is the relocation at level i.
  relocT-stepF : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (π : T.Tb.Pc (suc i) gb)
                 (μ : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
                 (ε₁ : fst (CP.E (suc i) gb gs (T.r1 (suc i) gb gs)) π ≡ μ)
                 (ε₀ : fst (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))) (fst π) ≡ (fst (fst μ) , fst (snd μ)))
                 (coh : ap fst (ap fst ε₁) ≡ ap fst ε₀)
               → ap (proj i gs) (relocTF (suc i) gb gs π μ ε₁)
                 ≡ relocTF i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π) (fst (fst μ) , fst (snd μ)) ε₀
  relocT-stepF i gb gs π μ ε₁ ε₀ coh =
    relocStep i gs (ap fst ε₁) (fst (snd (T.invN (suc i) gb gs π))) (ap fst ε₀) coh

  -- The tower's NatI relation (small to big ∫-partner), moved to the
  -- canonical small partner: in free-path form, and at the tower.
  relNTF : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (π : T.Tb.Pc i gb)
           (μ : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs)))
           (ζ : fst (CP.E i gb gs (T.r1 i gb gs)) π ≡ μ)
         → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (can i gs (fst μ))) (fst (fst (T.invN i gb gs π)))
  relNTF i gb gs π μ ζ =
    relR i gs (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (T.invN i gb gs π)))) (relocTF i gb gs π μ ζ) (snd (snd (T.invN i gb gs π)))

  relNT : (i : ℕᵉ) (gb : T.Bb.G i) (gs : T.Bs.G i) (μ : Σ (T.Ts.Pc i gs) (CP.Tops i gb gs (T.r1 i gb gs)))
        → T.R.N.⟦ Γₖ i ⟧Cᴺ (fst (can i gs (fst μ))) (fst (fst (T.invN i gb gs (inv (CP.E i gb gs (T.r1 i gb gs)) μ))))
  relNT i gb gs μ = relNTF i gb gs (inv (CP.E i gb gs (T.r1 i gb gs)) μ) μ (εT i gb gs μ)

  -- Its first component one level up is the relation one level down: in
  -- free-path form, and at the tower.
  relNT-stepF : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i)) (π : T.Tb.Pc (suc i) gb)
                (μ : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
                (ε₁ : fst (CP.E (suc i) gb gs (T.r1 (suc i) gb gs)) π ≡ μ)
                (ε₀ : fst (CP.E i (T.Bb.pr i gb) (T.Bs.pr i gs) (T.r1 i (T.Bb.pr i gb) (T.Bs.pr i gs))) (fst π) ≡ (fst (fst μ) , fst (snd μ)))
                (coh : ap fst (ap fst ε₁) ≡ ap fst ε₀)
              → fst (relNTF (suc i) gb gs π μ ε₁) ≡ relNTF i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst π) (fst (fst μ) , fst (snd μ)) ε₀
  relNT-stepF i gb gs π μ ε₁ ε₀ coh =
      relR-step i gs
        (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (fst (T.invN (suc i) gb gs π)))))
        (λ γ a r → T.R.N.⟦ Aₖ i ⟧Tᴺ r a (snd (fst (fst (T.invN (suc i) gb gs π)))))
        (relocTF (suc i) gb gs π μ ε₁)
        (snd (snd (T.invN (suc i) gb gs π)))
    ∙ ap (λ w → relR i (T.Bs.pr i gs)
                  (λ γ → T.R.N.⟦ Γₖ i ⟧Cᴺ γ (fst (fst (fst (T.invN (suc i) gb gs π)))))
                  w (fst (snd (snd (T.invN (suc i) gb gs π)))))
         (relocT-stepF i gb gs π μ ε₁ ε₀ coh)

  relNT-step : (i : ℕᵉ) (gb : T.Bb.G (suc i)) (gs : T.Bs.G (suc i))
               (μ : Σ (T.Ts.Pc (suc i) gs) (CP.Tops (suc i) gb gs (T.r1 (suc i) gb gs)))
             → fst (relNT (suc i) gb gs μ) ≡ relNT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ) , fst (snd μ))
  relNT-step i gb gs μ =
    relNT-stepF i gb gs (inv (CP.E (suc i) gb gs (T.r1 (suc i) gb gs)) μ) μ
                (εT (suc i) gb gs μ) (εT i (T.Bb.pr i gb) (T.Bs.pr i gs) (fst (fst μ) , fst (snd μ))) (CohR i gb gs μ)
