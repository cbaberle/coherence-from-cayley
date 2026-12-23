{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The structure identity principle for pentagonators: transport along an
-- equivalence of graphs lands on a given pentagonator exactly when a
-- multiplihedron J₄ is filled.
--
--   SIPE₁ : (tr E₁ (graph-ua E) (lift m , lift α) ≡ u)
--           ≃ RHom₁ (fE E) m (m u) α (α u)
--   SIP₂  : over a base path e₁,
--           (tr PentFam e₁ (trD PentFam (graph-ua E) (lift π)) ≡ lift π')
--           ≃ J₄ (fE E) … (SIPE₁ e₁) π π'
--
-- The proof is as in Level3.IdentityPrinciple1: path induction on the graph
-- path and on the base path reduces SIP₂ to identity extension for J₄
-- (Level3.Multiplihedron.J₄-id).
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.IdentityPrinciple2 (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.Collage.HomSigma Ob using (endE)
open import Cayley.LowLevels.Level1 Ob using (Assoc ; graph-ua-idtoeqv)
open import Cayley.LowLevels.Level2.Explicit Ob using (AssocFam)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (GEquiv ; gid)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex')
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob
open import Cayley.LowLevels.Level3.Base1 Ob using (RHom₁ ; E₁)
open import Cayley.LowLevels.Level3.Multiplihedron Ob

PentFam : (G : Graph) → E₁ G → Set₁
PentFam G u = Lift₁ (Pent (lower (fst u)) (lower (snd u)))

------------------------------------------------------------------------
-- Level-2 structures.

SIPE₁ᴾ : {G H : Graph} (P : G ≡ H) (m : Comp G) (α : Assoc m) (u : E₁ H)
       → (tr E₁ P (lift m , lift α) ≡ u)
       ≃ RHom₁ (fE (gid P)) m (lower (fst u)) α (lower (snd u))
SIPE₁ᴾ P m α u =
    endE AssocFam P (lift m) (lift α) {s = fst u} {t = snd u}
  ● Σ-fib (λ q → SIP₁ᴾ P m (fst u) q α (lower (snd u)))
  ● Σ-base (SIP₀ᴾ P m (fst u)) (λ ψ → Hex' (fE (gid P)) m (lower (fst u)) ψ α (lower (snd u)))

SIPE₁ : {G H : Graph} (E : GEquiv G H) (m : Comp G) (α : Assoc m) (u : E₁ H)
      → (tr E₁ (graph-ua E) (lift m , lift α) ≡ u)
      ≃ RHom₁ (fE E) m (lower (fst u)) α (lower (snd u))
SIPE₁ E m α u =
    SIPE₁ᴾ (graph-ua E) m α u
  ● trE (λ E' → RHom₁ (fE E') m (lower (fst u)) α (lower (snd u))) (graph-ua-idtoeqv E)

------------------------------------------------------------------------
-- Level 3.

SIP₂ᴾ : {G H : Graph} (P : G ≡ H) (m : Comp G) (α : Assoc m) (u : E₁ H)
        (e₁ : tr E₁ P (lift m , lift α) ≡ u) (π : Pent m α) (π' : Pent (lower (fst u)) (lower (snd u)))
      → (tr (PentFam H) e₁ (trD PentFam P (lift π)) ≡ lift π')
      ≃ J₄ (fE (gid P)) m (lower (fst u)) (fst (fst (SIPE₁ᴾ P m α u) e₁))
           α (lower (snd u)) (snd (fst (SIPE₁ᴾ P m α u) e₁)) π π'
SIP₂ᴾ refl m α .(lift m , lift α) refl π π' = lift-pathE ● J₄-id m α π π'

SIP₂ : {G H : Graph} (E : GEquiv G H) (m : Comp G) (α : Assoc m) (u : E₁ H)
       (e₁ : tr E₁ (graph-ua E) (lift m , lift α) ≡ u)
       (π : Pent m α) (π' : Pent (lower (fst u)) (lower (snd u)))
     → (tr (PentFam H) e₁ (trD PentFam (graph-ua E) (lift π)) ≡ lift π')
     ≃ J₄ (fE E) m (lower (fst u)) (fst (fst (SIPE₁ E m α u) e₁))
          α (lower (snd u)) (snd (fst (SIPE₁ E m α u) e₁)) π π'
SIP₂ E m α u e₁ π π' =
    SIP₂ᴾ (graph-ua E) m α u e₁ π π'
  ● trE-dep (λ E' → RHom₁ (fE E') m (lower (fst u)) α (lower (snd u)))
            (λ E' ρ → J₄ (fE E') m (lower (fst u)) (fst ρ) α (lower (snd u)) (snd ρ) π π')
            (graph-ua-idtoeqv E) (fst (SIPE₁ᴾ (graph-ua E) m α u) e₁)
