{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The hypotheses of uniqueness at a face need the maps of arrows to be
-- embeddings only at that face's first edge.
--
-- This matters for the cube, where one of the maps, ι_θ, is not an
-- embedding.
--
--   fvψ, fvJ, fc0N, hypN, fcN, fcbN
--                 the arrow type HN is determined at the first vertex (FC),
--                 over every face of dimension ≤ K − 1, with no embedding
--                 hypothesis;
--   EmbAt ρ       at one edge ρ, for all objects a and b, the projection
--                 Σ u₀ u₁. S ρ a b u₀ u₁ → u₁ is an embedding;
--   embNP, emb2P  the same for NatI's homN at any object paths, and Emb∂
--                 at an edge σ and level 2, from EmbAt at σ ⊙ id;
--   embHP         Emb∂ at an edge σ at every level ≥ 3 (emb-up);
--   hypAtP        HypAt σ from EmbAt at (σ ⊙ ε₀₁) ⊙ id.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Graphs.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀ ; δ₀ ; Emb∂ ; isEmb ; coe-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv-∘ ; equiv→emb ; emb-∘ ; emb-cancelˡ ; emb-htpy ; Σ-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (dlab-equiv)
open import Cayley.Comparison.Model.Uniqueness.Step07 using (ε₀₁)
open import Cayley.Comparison.Model.Uniqueness.Step06 using (FCid)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Main using (module UCW)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Edges using (module E ; emb-up)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step01 using (module F2)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step03 using (ge1 ; ge-pred)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step02 using (Ge ; module FCO)
open import Cayley.Comparison.Model.Letters.Uniqueness.Step04
open import Cayley.Comparison.Model.Letters.Uniqueness.Step05 using (module K1)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels

module N2P {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (gid : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (x : X (σ ⊙ᵉ ν₀ m)) → g σ (ν₀ m) x ≡ᶠ x)
          (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
          (cmp : Mv.CmpTy X g)
          (Tl : Lt.Lt1.TlTy X g gc Hv mv S Sm cmp) (Tlm : Lt.Lt1.TlmTyσ X g gc Hv mv S Sm cmp Tl)
          (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
             → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b))
          (gc' : GcTy X Hv g G)
          (ψ₃ : N.Ψ3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc')
          (nat₃ : N.Nat3Ty X g gc Hv mv S Sm cmp Tl Tlm G gc' ψ₃)
          (fv₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (a b : X (σ ⊙ᵉ ν₀ m))
               → isEquiv (λ (u : Hv (σ ⊙ᵉ ν₀ m) a b)
                            → vx ₑ2 (Lt.ℍ X g gc Hv mv S Sm cmp ₑ3) (N.H3' X g gc Hv mv S Sm cmp Tl Tlm G gc') σ
                                 (N.canc X g gc Hv mv S Sm cmp Tl Tlm G gc' zero σ (a , (b , u))) (ν₀ m) (ψ₃ σ (a , (b , u)))))
          (funS : E.FunS X g gc Hv mv S Sm cmp)
          (triF : F2.TriFun X g gc Hv mv S Sm cmp Tl) where

  open Nerve X g gc cmp using (O ; φ)
  open Lt X g gc Hv mv S Sm cmp
  open N X g gc Hv mv S Sm cmp Tl Tlm G gc'
  open Up ψ₃ nat₃

  ----------------------------------------------------------------------
  -- FC0Σ above dimension 2.

  fvψ : (j : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (a b : X (σ ⊙ᵉ ν₀ m))
      → isEquiv (λ (u : Hv (σ ⊙ᵉ ν₀ m) a b)
                   → vx (suc (suc j)) (ℍ (suc (suc (suc j)))) (HN j) σ (canc j σ (a , (b , u))) (ν₀ m) (ψ j σ (a , (b , u))))
  fvψ zero    σ a b = fv₃ σ a b
  fvψ (suc j) σ a b = fvψ j σ a b

  fvJ : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d))
        (qa : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) ρ tt)
        (a : X (ρ ⊙ᵉ ν₀ (suc (suc (suc j))))) (pa : φ (suc (suc (suc j))) ρ tt a ≡ qa)
        (qb : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) ρ tt)
        (b : X (ρ ⊙ᵉ ν₀ (suc (suc (suc j))))) (pb : φ (suc (suc (suc j))) ρ tt b ≡ qb)
      → isEquiv (λ u → vx (suc (suc j)) (ℍ (suc (suc (suc j)))) (HN j) ρ ((tt , qa) , (tt , qb)) (ν₀ (suc (suc (suc j))))
                          (ψ' j ρ qa a pa qb b pb u))
  fvJ j ρ .(φ (suc (suc (suc j))) ρ tt a) a refl .(φ (suc (suc (suc j))) ρ tt b) b refl = fvψ j ρ a b

  fc0N : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d)) (s : CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) ρ)
         (l : LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) ρ s)
       → FC0Σ (suc (suc j)) (ℍ (suc (suc (suc (suc j))))) (HN (suc j)) ρ s l
  fc0N j ρ s l =
    fib-fc0 (vx (suc (suc j)) (ℍ (suc (suc (suc j)))) (HN j) ρ s (ν₀ (suc (suc (suc j)))))
            (ψ' j ρ (snd (fst s)) (fst (snd (fst l))) (snd (snd (fst l))) (snd (snd s)) (fst (snd (snd l))) (snd (snd (snd l))))
            (fvJ j ρ (snd (fst s)) (fst (snd (fst l))) (snd (snd (fst l))) (snd (snd s)) (fst (snd (snd l))) (snd (snd (snd l))))

  ----------------------------------------------------------------------
  -- HypFC0 at every level, FC.

  hypN : (j : ℕᵉ) → HypFC0 (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j)
  hypN zero    = (record {} ,ᵉ E.first-equiv X g gc Hv mv S Sm cmp funS) ,ᵉ K1.fc0T X g gc Hv mv S Sm cmp Tl Tlm F₀ funS triF
  hypN (suc j) = hypN j ,ᵉ fc0N j

  -- FC at every face σ of dimension n+1 ≤ K-1, every closure, K = 3+j.
  fcN : (j : ℕᵉ) {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) → Ge (suc n) (suc (suc j))
      → (c : CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ) → FCid (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) σ c
  fcN j σ ge c = AtFace.fcAt σ (suc (suc j)) (ℍ (suc (suc (suc j)))) (HN j) c ge (hypN j)
  ----------------------------------------------------------------------
  -- EmbS at one edge, and Emb∂ at an edge from it.

  EmbAt : Thᵉ ₑ2 (suc d) → Set
  EmbAt ρ = (a b : X (ρ ⊙ᵉ ν₀ ₑ1))
          → isEmb (λ (w : Σ (Hv (ρ ⊙ᵉ ν₀ ₑ1) a b) (λ u₀ → Σ (Hv (ρ ⊙ᵉ ν₁') (g ρ ν₁' a) (g ρ ν₁' b)) (λ u₁ → S ρ a b u₀ u₁)))
                     → fst (snd w))

  embNP : (ρ : Thᵉ ₑ2 (suc d)) → EmbAt ρ → {x₀ y₀ : X (ρ ⊙ᵉ ν₀ ₑ1)} {x₁ y₁ : X (ρ ⊙ᵉ ν₁')}
          (pa : g ρ ν₁' x₀ ≡ x₁) (pb : g ρ ν₁' y₀ ≡ y₁)
        → isEmb (λ (w : Σ (Hv (ρ ⊙ᵉ ν₀ ₑ1) x₀ y₀) (λ u₀ → Σ (Hv (ρ ⊙ᵉ ν₁') x₁ y₁)
                               (λ u₁ → NatI.homN (g ρ ν₁') (Hv (ρ ⊙ᵉ ν₀ ₑ1)) (Hv (ρ ⊙ᵉ ν₁')) (mv _) (mv _) (S ρ) (Sm ρ) pa pb u₀ u₁)))
                   → fst (snd w))
  embNP ρ eA {x₀} {y₀} refl refl = eA x₀ y₀

  emb2P : (σ : Thᵉ ₑ2 (suc d)) → EmbAt (σ ⊙ᵉ keep (keep done)) → (γ : CS ₑ2 (ℍ ₑ2) σ) → Emb∂ ₑ2 (ℍ ₑ2) H2 σ γ
  emb2P σ eA γ =
    emb-htpy (dres ₑ2 (ℍ ₑ2) H2 σ (δ₀ zero) γ) (λ w → F (μ w)) (λ w → refl)
             (emb-∘ μ F (emb-∘ Ψ pr (equiv→emb Ψ Ψ-equiv) pr-emb) (equiv→emb F F-equiv))
    where
      τ = keep (keep done)
      γ₁ = LvlR.dec (sndᵉ (ℍ ₑ2)) σ γ
      γ₀ = LvlR.dec (sndᵉ (ℍ ₑ1)) σ γ₁
      U : Thᵉ ₑ1 ₑ2 → Set
      U t = L0 (σ ⊙ᵉ t) (res zero (ℍ zero) σ t γ₀) (LvlR.lab (sndᵉ (ℍ ₑ1)) σ γ₁ t) (dres zero (ℍ zero) ttᵉ σ t γ₀ tt)
      Ltop : U (keep (skip done)) → U (skip (keep done)) → Set
      Ltop u₀ u₁ = L1 (σ ⊙ᵉ τ) (res ₑ1 (ℍ ₑ1) σ τ γ₁) (LvlR.lab (sndᵉ (ℍ ₑ2)) σ γ τ) (dres ₑ1 (ℍ ₑ1) H1 σ τ γ₁ (tt , (u₀ , (u₁ , tt))))
      T = Σ (U (keep (skip done))) (λ u₀ → Σ (U (skip (keep done))) (λ u₁ → Ltop u₀ u₁))
      Ψ : DSk ₑ2 (ℍ ₑ2) H2 σ γ → T
      Ψ w = fst (snd (fst w)) , (fst (snd (snd (fst w))) , fst (fst (snd w)))
      Ψ-equiv : isEquiv Ψ
      Ψ-equiv = qinv→isEquiv (λ z → (tt , (fst z , (fst (snd z) , tt))) , ((snd (snd z) , tt) , (tt , tt))) (λ _ → refl) (λ _ → refl)
      pr : T → U (skip (keep done))
      pr z = fst (snd z)
      μ : DSk ₑ2 (ℍ ₑ2) H2 σ γ → U (skip (keep done))
      μ w = pr (Ψ w)
      D₀ = dlab zero (ℍ ₑ1) ttᵉ L0 σ τ (keep (skip done)) γ₁ tt
      D₁ = dlab zero (ℍ ₑ1) ttᵉ L0 σ τ (skip (keep done)) γ₁ tt
      Φ-equiv : isEquiv (λ (z : T) → D₀ (fst z) , (D₁ (fst (snd z)) , snd (snd z)))
      Φ-equiv = Σ-equiv D₀ (λ u₀ z → D₁ (fst z) , snd z) (dlab-equiv zero (ℍ ₑ1) ttᵉ L0 σ τ (keep (skip done)) γ₁ tt)
                        (λ u₀ → Σ-equiv D₁ (λ u₁ h → h) (dlab-equiv zero (ℍ ₑ1) ttᵉ L0 σ τ (skip (keep done)) γ₁ tt)
                                        (λ u₁ → qinv→isEquiv (λ h → h) (λ _ → refl) (λ _ → refl)))
      pr-emb : isEmb pr
      pr-emb = emb-cancelˡ pr D₁ (dlab-equiv zero (ℍ ₑ1) ttᵉ L0 σ τ (skip (keep done)) γ₁ tt)
                           (emb-∘ (λ (z : T) → D₀ (fst z) , (D₁ (fst (snd z)) , snd (snd z))) (λ w → fst (snd w))
                                  (equiv→emb _ Φ-equiv) (embNP (σ ⊙ᵉ τ) eA _ _))
      D = dlab zero (ℍ ₑ1) ttᵉ L0 σ (δ₀ zero) (keep done) γ₁ tt
      E₁ = apᶠ (DSk ₑ1 (ℍ ₑ1) H1 (σ ⊙ᵉ δ₀ zero)) (symᶠ (LvlR.dec-res (sndᵉ (ℍ ₑ2)) σ (δ₀ zero) γ))
      F = λ u → coeᶠ E₁ (tt , (D u , tt)) , (tt , tt)
      F-equiv : isEquiv F
      F-equiv = equiv-∘ D (λ y → coeᶠ E₁ (tt , (y , tt)) , (tt , tt)) (dlab-equiv zero (ℍ ₑ1) ttᵉ L0 σ (δ₀ zero) (keep done) γ₁ tt)
                  (equiv-∘ (λ y → tt , (y , tt)) (λ z → coeᶠ E₁ z , (tt , tt))
                           (qinv→isEquiv (λ z → fst (snd z)) (λ _ → refl) (λ _ → refl))
                           (equiv-∘ (coeᶠ E₁) (λ z → z , (tt , tt)) (coe-equiv E₁) (qinv→isEquiv fst (λ _ → refl) (λ _ → refl))))

  embHP : (j : ℕᵉ) (σ : Thᵉ ₑ2 (suc d)) → EmbAt (σ ⊙ᵉ keep (keep done))
        → (γ : CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ) → Emb∂ (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) σ γ
  embHP zero    σ eA γ = emb-up zero (ℍ ₑ3) H3' σ γ (emb2P σ eA _)
  embHP (suc j) σ eA γ = emb-up (suc j) (ℍ (suc (suc (suc (suc j))))) (HN (suc j)) σ γ (embHP j σ eA _)

  ----------------------------------------------------------------------
  -- HypAt and HypCh.

  module _ (j : ℕᵉ) where

    K : ℕᵉ
    K = suc (suc (suc j))

    module _ (comp : IntM.CompTy (O K) (HN j)) (compC : IntM.CompCTy (O K) (HN j) comp)
             (compN : IntM.CompNTy (O K) (HN j) comp) (JNᴹ : IntM.JNTy (O K) (HN j)) where

      open UCW (O K) (HN j) comp compC compN JNᴹ using (HypAt ; FCb ; hypAt-FCid)

      fcbN : {m : ℕᵉ} (σ : Thᵉ (suc (suc m)) (suc d)) → Ge (suc m) (suc (suc j)) → FCb m σ
      fcbN {zero}  σ ge = record {}
      fcbN {suc m} σ ge = λ c → fcN j (σ ⊙ᵉ δ₀ (suc m)) (ge-pred ge) (res K (ℍ K) σ (δ₀ (suc m)) c)

      hypAtP : {m : ℕᵉ} (σ : Thᵉ (suc (suc m)) (suc d)) → Ge (suc m) (suc (suc j))
             → EmbAt ((σ ⊙ᵉ ε₀₁ m) ⊙ᵉ keep (keep done)) → HypAt σ
      hypAtP {m} σ ge eA =
        hypAt-FCid σ (λ c → FCO.fcO X g gc cmp gid (suc (suc j)) σ c ge) (fcN j σ ge)
                   (λ c → fcN j (σ ⊙ᵉ ε₀₁ m) (ge1 (suc j)) (res K (ℍ K) σ (ε₀₁ m) c)) (fcbN σ ge)
                   (λ c → embHP j (σ ⊙ᵉ ε₀₁ m) eA (res K (ℍ K) σ (ε₀₁ m) c))
