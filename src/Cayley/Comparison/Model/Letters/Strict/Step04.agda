{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The canonical arrow over a first letter, at triangles, with its
-- naturality and the fact that its first letter is the given one.
--
-- This is the level-3 input of Strict.HigherLevels, from the strict letter
-- data of Step03.
--
-- Over Strict.Step03.SD's data and triangle witnesses t̂ : SD.TlPTy:
--   base2    at a 2-face ρ and its own canonical index, the triangle
--            label: Strict.Step02.Br.bridge at t̂ ρ (∫g ρ ν₀ y), with the
--            ∫-paths ∫gcι (01 edge) and ∫gcι twice (02), and the
--            witnesses read as coercions of the ê's at the edges'
--            restricted first-vertex data (coeE-coe, coeC-coe, trêP; at
--            the 12 edge apdCoe along the ∫-path).  The TriO slot is the
--            nerve's own (Lt1.base), never computed; the object labels
--            of the closure (l₂) are base too (the hybrid nerve's
--            triangle labels);
--   ψ₃, nat₃ level 3 (Strict.Step01.Step), the label path TP2 from the
--            closure path, labJ2/IX2 (Strict.HigherLevels's labJ/IXl at
--            level 2) and E1.natL';
--   fv₃      the first letter of ψ₃ is G σ ν₀ after a coercion, an
--            equivalence by gid' (∫K, isEquiv-pt).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.Step04 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; ap₂ᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀ ; equiv-post)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Uniqueness.Step04 using (vx)
open import Cayley.Comparison.Model.Letters.Strict.CanonicalSections using (coe2 ; coe3)
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels
open import Cayley.Comparison.Model.Letters.Strict.Step01
open import Cayley.Comparison.Model.Letters.Strict.Step02
open import Cayley.Comparison.Model.Letters.Strict.Step03

------------------------------------------------------------------------
-- Generic lemmas.

-- An ∫-path read in the letter component.
∫K : {A : Set} (H : A → A → Set) {x y x' y' : A} {v : H x y} {v' : H x' y'}
   → _≡ᶠ_ {A = Σ A (λ x₀ → Σ A (λ y₀ → H x₀ y₀))} (x , (y , v)) (x' , (y' , v'))
   → (P : x ≡ᶠ x') (Q : y ≡ᶠ y') → coeᶠ (apᶠ (λ (w : A × A) → H (fst w) (snd w)) (ap₂ᶠ _,_ P Q)) v ≡ᶠ v'
∫K H reflᶠ reflᶠ reflᶠ = reflᶠ

-- A map pointwise equal to an equivalence.
isEquiv-pt : {A B : Set} {f f' : A → B} → ((a : A) → f a ≡ᶠ f' a) → isEquiv f → isEquiv f'
isEquiv-pt {f = f} {f'} h ((k , η) , (k' , ϵ)) =
  (k , λ a → ap k (inn (symᶠ (h a))) ∙ η a) , (k' , λ b → inn (symᶠ (h (k' b))) ∙ ϵ b)

id-equiv' : {A : Set} → isEquiv (λ (a : A) → a)
id-equiv' = qinv→isEquiv (λ a → a) (λ _ → refl) (λ _ → refl)

coe4 : {A B C D E : Set} (p : A ≡ᶠ B) (q : B ≡ᶠ C) (r : C ≡ᶠ D) (s : D ≡ᶠ E) (x : A)
     → coeᶠ s (coeᶠ r (coeᶠ q (coeᶠ p x))) ≡ᶠ coeᶠ (trᶠ (trᶠ (trᶠ p q) r) s) x
coe4 reflᶠ reflᶠ reflᶠ s x = reflᶠ

------------------------------------------------------------------------

module T3 {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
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
          (gid' : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m)) → ∫g X Hv g G σ (ν₀ m) y ≡ᶠ y)
          (ê : (σ : Thᵉ ₑ2 (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ ₑ1))
             → S σ (fst y) (fst (snd y)) (snd (snd y)) (G σ ν₁' (snd (snd y))))
          (t̂ : SD.TlPTy X g gc gid Hv mv S Sm cmp Tl Tlm G gc' gid' ê) where

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp
  open Lt1
  open N X g gc Hv mv S Sm cmp Tl Tlm G gc'
  open SD X g gc gid Hv mv S Sm cmp Tl Tlm G gc' gid' ê

  ----------------------------------------------------------------------
  -- The triangle base.

  l₂ : (ρ : Thᵉ ₑ3 (suc d)) (y : ∫L X Hv (ρ ⊙ᵉ ν₀ ₑ2)) → LvlR.CL (sndᵉ (ℍ ₑ3)) ρ (cc ₑ1 ρ y)
  l₂ ρ y = (tt , base ρ _ (fst y)) , (tt , base ρ _ (fst (snd y)))

  -- The type of an edge witness at an ∫-point.
  Ety : (ρ : Thᵉ ₑ2 (suc d)) → ∫L X Hv (ρ ⊙ᵉ ν₀ ₑ1) → Set
  Ety ρ w = S ρ (fst w) (fst (snd w)) (snd (snd w)) (G ρ ν₁' (snd (snd w)))

  -- The 12 edge's first-vertex data, moved to σ's vertex 1.
  mv12 : (ρ : Thᵉ ₑ3 (suc d)) → ∫L X Hv (ρ ⊙ᵉ (e12 ⊙ᵉ ν₀ ₑ1)) → ∫L X Hv ((ρ ⊙ᵉ e12) ⊙ᵉ ν₀ ₑ1)
  mv12 ρ w = trᵉ X (a₀ ρ e12) (fst w) , (trᵉ X (a₀ ρ e12) (fst (snd w)) , P.trH (a₀ ρ e12) reflᶠ reflᶠ (snd (snd w)))

  base2 : (ρ : Thᵉ ₑ3 (suc d)) (y : ∫L X Hv (ρ ⊙ᵉ ν₀ ₑ2))
        → Lt1.Lt2.L2 Tl Tlm (jext F₀) ρ (cc ₑ1 ρ y) (l₂ ρ y) (E1.ψ' ρ y)
  base2 ρ y =
    Br.bridge (ισ ρ e01) (ισ ρ e12) (Hv _) (Hv _) (Hv _) (mv _) (mv _) (mv _)
              (Sσ ρ e01) (Smσ ρ e01) (Sσ ρ e12) (Smσ ρ e12) (S₁₃ ρ) (Sm₁₃ ρ) (Tl ρ) (Tlm ρ)
              W1 W2 _ _ _ _ _ _ _ _ _ _ _ _ e₁ e₂ e₃ _ _ _ D₁ D₂ D₃ H01 H12 H02 reflᶠ K₂ K₃ (t̂ ρ y')
    where
      y' = ∫g X Hv g G ρ (ν₀ ₑ2) y
      u₀ = G ρ (ν₀ ₑ2) (snd (snd y))
      W1 = ∫gcι ρ e01 y
      W2 = apᶠ (∫ιc ρ e12) W1 ∙ᶠ ∫gcι ρ e12 y
      e₁ = ê (ρ ⊙ᵉ e01) (tr0' ρ e01 y)
      e₂ = ê (ρ ⊙ᵉ e12) (tr0' ρ e12 y)
      e₃ = ê (ρ ⊙ᵉ e02) (tr0' ρ e02 y)
      Pt01 = PS.trêP (a₀ ρ e01) (a₁ ρ e01) (g (ρ ⊙ᵉ e01) ν₁') (G (ρ ⊙ᵉ e01) ν₁') (S (ρ ⊙ᵉ e01)) u₀
      Pt12 = PS.trêP (a₀ ρ e12) (a₁ ρ e12) (g (ρ ⊙ᵉ e12) ν₁') (G (ρ ⊙ᵉ e12) ν₁') (S (ρ ⊙ᵉ e12)) (Gσ ρ e01 u₀)
      Pt02 = PS.trêP (a₀ ρ e02) (a₁ ρ e02) (g (ρ ⊙ᵉ e02) ν₁') (G (ρ ⊙ᵉ e02) ν₁') (S (ρ ⊙ᵉ e02)) u₀
      Wpt = apᶠ (mv12 ρ) (symᶠ W1)
      D₁ = Pt01
      D₂ = trᶠ (apᶠ (Ety (ρ ⊙ᵉ e12)) Wpt) Pt12
      D₃ = trᶠ Pt02 (TS₁₃ ρ y')
      K₂ = symᶠ (coe2 (apᶠ (Ety (ρ ⊙ᵉ e12)) Wpt) Pt12 e₂) ∙ᶠ apᶠ (coeᶠ Pt12) (apdCoe (Ety (ρ ⊙ᵉ e12)) (ê (ρ ⊙ᵉ e12)) Wpt)
      K₃ = symᶠ (coe2 Pt02 (TS₁₃ ρ y') e₃)
      H01 = symᶠ (   PS.coeE-coe (a₀ ρ e01) (a₁ ρ e01) (g (ρ ⊙ᵉ e01) ν₁') (S (ρ ⊙ᵉ e01)) (Sm (ρ ⊙ᵉ e01)) _ _ _ _ _ _ _ _
                                 (E1.canL ρ e01 y)
                  ∙ᶠ coe3 _ _ _ e₁)
      H12 = symᶠ (   PS.coeE-coe (a₀ ρ e12) (a₁ ρ e12) (g (ρ ⊙ᵉ e12) ν₁') (S (ρ ⊙ᵉ e12)) (Sm (ρ ⊙ᵉ e12)) _ _ _ _ _ _ _ _
                                 (E1.canL ρ e12 y)
                  ∙ᶠ coe3 _ _ _ e₂)
      H02 = symᶠ (   PS.coeC-coe (cmp ρ) (Sσ ρ e02) (Smσ ρ e02) _ _ _
                  ∙ᶠ apᶠ (coeᶠ _) (PS.coeE-coe (a₀ ρ e02) (a₁ ρ e02) (g (ρ ⊙ᵉ e02) ν₁') (S (ρ ⊙ᵉ e02)) (Sm (ρ ⊙ᵉ e02))
                                               _ _ _ _ _ _ _ _ (E1.canL ρ e02 y))
                  ∙ᶠ coe4 _ _ _ _ e₃)

  ----------------------------------------------------------------------
  -- Level 3: 2-faces.

  labJ2 : (ρ : Thᵉ ₑ3 (suc d)) (a b : X (ρ ⊙ᵉ ν₀ ₑ2)) {qa qb : DSk ₑ2 (ε ₑ2) (O ₑ2) ρ tt}
          (Na : φ ₑ2 ρ tt a ≡ᶠ qa) (Nb : φ ₑ2 ρ tt b ≡ᶠ qb)
        → coeᶠ (apᶠ (LvlR.CL (sndᵉ (ℍ ₑ3)) ρ) (ap₂ᶠ (λ qa' qb' → ((tt , qa') , (tt , qb'))) Na Nb))
               ((tt , base ρ tt a) , (tt , base ρ tt b))
          ≡ᶠ ((tt , coeᶠ (apᶠ (Lab ₑ2 ρ tt tt) Na) (base ρ tt a)) , (tt , coeᶠ (apᶠ (Lab ₑ2 ρ tt tt) Nb) (base ρ tt b)))
  labJ2 ρ a b reflᶠ reflᶠ = reflᶠ

  IX2 : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ ₑ3 (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → LvlR.lab (sndᵉ (ℍ ₑ3)) σ (cc ₑ2 σ y) τ ≡ᶠ ((tt , can ₑ2 σ τ (fst y)) , (tt , can ₑ2 σ τ (fst (snd y))))
  IX2 σ τ y = ap₂ᶠ (λ p q → ((tt , p) , (tt , q))) (ix-tab (λ τ' → can ₑ2 σ τ' (fst y)) τ) (ix-tab (λ τ' → can ₑ2 σ τ' (fst (snd y))) τ)

  TP2 : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ ₑ3 (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → Lt1.Lt2.L2 Tl Tlm (jext F₀) (σ ⊙ᵉ τ) (cc ₑ1 (σ ⊙ᵉ τ) (tr0' σ τ y)) (l₂ (σ ⊙ᵉ τ) (tr0' σ τ y)) (E1.ψ' (σ ⊙ᵉ τ) (tr0' σ τ y))
        ≡ᶠ Lt1.Lt2.L2 Tl Tlm (jext F₀) (σ ⊙ᵉ τ) (res ₑ2 (ℍ ₑ2) σ τ (cc ₑ1 σ y)) (LvlR.lab (sndᵉ (ℍ ₑ3)) σ (cc ₑ2 σ y) τ)
              (dres ₑ2 (ℍ ₑ2) H2 σ τ (cc ₑ1 σ y) (E1.ψ' σ y))
  TP2 σ τ y =
    TPg ₑ2 (ℍ ₑ3) H2 (Lt1.Lt2.L2 Tl Tlm (jext F₀)) (σ ⊙ᵉ τ) (Ncc ₑ1 σ τ y)
        (labJ2 (σ ⊙ᵉ τ) (tr0 σ τ (fst y)) (tr0 σ τ (fst (snd y))) (nat ₑ2 σ τ tt (fst y)) (nat ₑ2 σ τ tt (fst (snd y)))
         ∙ᶠ symᶠ (IX2 σ τ y))
        (E1.natL' σ τ y)

  module T2 = Step ₑ2 (ℍ ₑ3) H2 (Lt1.Lt2.L2 Tl Tlm (jext F₀)) (∫L X Hv) tr0' (cc ₑ2) (Ncc ₑ1) (Ncc ₑ2) E1.ψ' E1.natL'
                   {I = Thᵉ ₑ3 (suc d)} (λ i → ∫L X Hv (i ⊙ᵉ ν₀ ₑ2))
                   (λ i y → Lt1.Lt2.L2 Tl Tlm (jext F₀) i (cc ₑ1 i y) (l₂ i y) (E1.ψ' i y)) base2
                   (λ σ τ → σ ⊙ᵉ τ) tr0' (λ σ τ υ → symᵉ (⊙ᵉ-assoc σ τ υ)) pa3' TP2

  ψ₃ : Ψ3Ty
  ψ₃ = T2.ψ'

  nat₃ : Nat3Ty ψ₃
  nat₃ = T2.natL'

  ----------------------------------------------------------------------
  -- The first letter.

  G-equiv : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (a b : X (σ ⊙ᵉ ν₀ m)) → isEquiv (λ (u : Hv (σ ⊙ᵉ ν₀ m) a b) → G σ (ν₀ m) u)
  G-equiv {m} σ a b =
    equiv-post (apᶠ (λ (w : X (σ ⊙ᵉ ν₀ m) × X (σ ⊙ᵉ ν₀ m)) → Hv (σ ⊙ᵉ ν₀ m) (fst w) (snd w)) (ap₂ᶠ _,_ (gid σ a) (gid σ b)))
               (λ u → G σ (ν₀ m) u)
               (isEquiv-pt (λ u → symᶠ (∫K (Hv (σ ⊙ᵉ ν₀ m)) (gid' σ (a , (b , u))) (gid σ a) (gid σ b))) id-equiv')

  fv₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (a b : X (σ ⊙ᵉ ν₀ m))
      → isEquiv (λ (u : Hv (σ ⊙ᵉ ν₀ m) a b) → vx ₑ2 (ℍ ₑ3) H3' σ (canc zero σ (a , (b , u))) (ν₀ m) (ψ₃ σ (a , (b , u))))
  fv₃ {m} σ a b =
    ix-tab-equiv (λ τ u → V.canL σ τ (a , (b , u))) (ν₀ m)
                 (equiv-coe (TP0 σ (ν₀ m) a b) (λ u → G σ (ν₀ m) u) (G-equiv σ a b))
