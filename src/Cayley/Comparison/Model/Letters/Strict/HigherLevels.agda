{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The arrow type above dimension 2: a label at a face is a fibre of the
-- canonical boundary, and the canonical arrows are built at the same time.
--
-- An ∫-letter is an arrow together with its two ends.  From maps of letters
-- that compose strictly and a canonical 2-skeleton ψ₃ over each first
-- letter, the module builds, by one recursion on the level, the labels and
-- the canonical arrows, natural in the face.  Fibres of the canonical
-- boundary are what makes an arrow over a large face determined by its first
-- letter.
--
-- Data, over Letters.Base's (X, g, gc, Hv, mv, S, Sm, cmp, Tl, Tlm):
--   G, gc'      ∫-letter maps: at every face σ and vertex v a letter map
--               G σ v over g σ v, so that ∫g σ v (a , b , u) =
--               (g σ v a , g σ v b , G σ v u) is a nerve on the
--               ∫-letters ∫L i = Σ a b. Hv i a b (gc' : Nerve.Base's
--               condition for (∫L, ∫g); its pa3 and tr0 come from
--               Nerve.Base.NerveB, which needs no composite equation);
--   ψ₃, nat₃    the canonical letter boundary up to level 3 (vertices,
--               edges, 2-faces: Letters.Base's H3) at every face σ and
--               first-vertex ∫-letter y, over the canonical object closure
--               (φ a , φ b), and its naturality (outer, over the object
--               nerve's nat).  For d = 3 (the cube) ψ₃ alone determines
--               HN 1 (one data level).
--
-- Built (module Up):
--   HN j        the tower at level 3 + j: HN 0 = Letters.Base's H3 on the
--               nose, HN (j+1) = HN j ,ᵉ LabN j;
--   LabN j      the label at a face of dimension 3 + j: the fibre
--               Σ u. ψ' u ≡ r of the canonical boundary ψ' (ψ moved along
--               the object fibre paths of the closure, by J);
--   ψ j         the canonical letter boundary at level 3 + j;
--   canL        its labels: the base (u , refl) at the face's own
--               canonical index, coerced along TP (closure path Nc from
--               the nerve's nat, label path labJ/IXl, boundary path natL);
--   natL        naturality at every level, as Nerve.Base.nat: the lower
--               part by coe-irr from natL j, each label by agreeC2 at the
--               generators (σ ⊙ (τ ⊙ υ), …) and ((σ ⊙ τ) ⊙ υ, …), related
--               by ⊙ᵉ-assoc and pa3' (Nerve.Base.pa3 of the ∫-nerve).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.HigherLevels where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; ap₂ᶠ ; coeᶠ ; coe-irrᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; module NerveB ; module Mv)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Uniqueness.Step05 using (module K1)
open import Cayley.Comparison.Model.Letters.Strict.CanonicalSections

------------------------------------------------------------------------
-- ∫-letters.

∫L : {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set) → Thᵉ ₑ1 (suc d) → Set
∫L X Hv i = Σ (X i) (λ a → Σ (X i) (λ b → Hv i a b))

∫g : {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
     (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
     (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
        → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b))
     {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → ∫L X Hv (σ ⊙ᵉ ν₀ m) → ∫L X Hv (σ ⊙ᵉ v)
∫g X Hv g G σ v y = g σ v (fst y) , (g σ v (fst (snd y)) , G σ v (snd (snd y)))

GcTy : {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set) (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
       (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
       (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
          → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b)) → SSet
GcTy {d} X Hv g G =
  {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l)) (x : ∫L X Hv (σ ⊙ᵉ ν₀ m))
  → trᵉ (∫L X Hv) (symᵉ (⊙ᵉ-assoc σ τ v)) (∫g X Hv g G σ (τ ⊙ᵉ v) x)
    ≡ᶠ ∫g X Hv g G (σ ⊙ᵉ τ) v (trᵉ (∫L X Hv) (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (∫g X Hv g G σ (τ ⊙ᵉ ν₀ l) x))

ₑ4 : ℕᵉ
ₑ4 = suc ₑ3

module N {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
         (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
         (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
               (x : X (σ ⊙ᵉ ν₀ m))
             → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
               ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
         (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
         (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
         (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
         (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
         (cmp : Mv.CmpTy X g)
         (Tl : Lt.Lt1.TlTy X g gc Hv mv S Sm cmp) (Tlm : Lt.Lt1.TlmTyσ X g gc Hv mv S Sm cmp Tl)
         (G : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) {a b : X (σ ⊙ᵉ ν₀ m)}
            → Hv (σ ⊙ᵉ ν₀ m) a b → Hv (σ ⊙ᵉ v) (g σ v a) (g σ v b))
         (gc' : GcTy X Hv g G) where

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp
  module NL = NerveB (∫L X Hv) (∫g X Hv g G) gc'

  -- jext's data plays no role below level 4; a fixed dummy makes H3 the
  -- same term as Letters.Uniqueness.Step05's.
  F₀ : K1.FTy X g gc Hv mv S Sm cmp
  F₀ j Y σ a b r = ⊤

  H3' : DTw ₑ3 (ℍ ₑ3)
  H3' = Lt1.Lt2.H3 Tl Tlm (jext F₀)

  ----------------------------------------------------------------------
  -- ∫-letters restricted to the first vertex of a face, componentwise.

  tr0' : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
       → ∫L X Hv (σ ⊙ᵉ ν₀ m) → ∫L X Hv ((σ ⊙ᵉ τ) ⊙ᵉ ν₀ l)
  tr0' {m} {l} σ τ y =
    tr0 σ τ (fst y) , (tr0 σ τ (fst (snd y)) , P.trH (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) reflᶠ reflᶠ (G σ (τ ⊙ᵉ ν₀ l) (snd (snd y))))

  trX' : {i j : Thᵉ ₑ1 (suc d)} (e : i ≡ᵉ j) (y : ∫L X Hv i)
       → trᵉ (∫L X Hv) e y ≡ᶠ (trᵉ X e (fst y) , (trᵉ X e (fst (snd y)) , P.trH e reflᶠ reflᶠ (snd (snd y))))
  trX' reflᵉ y = reflᶠ

  pa3' : {m l n : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc n) (suc l)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
       → trᵉ (λ i → ∫L X Hv (i ⊙ᵉ ν₀ n)) (symᵉ (⊙ᵉ-assoc σ τ υ)) (tr0' σ (τ ⊙ᵉ υ) y) ≡ᶠ tr0' (σ ⊙ᵉ τ) υ (tr0' σ τ y)
  pa3' {l = l} {n} σ τ υ y =
       apᶠ (trᵉ (λ i → ∫L X Hv (i ⊙ᵉ ν₀ n)) (symᵉ (⊙ᵉ-assoc σ τ υ)))
           (symᶠ (trX' (symᵉ (⊙ᵉ-assoc σ (τ ⊙ᵉ υ) (ν₀ n))) (∫g X Hv g G σ ((τ ⊙ᵉ υ) ⊙ᵉ ν₀ n) y)))
    ∙ᶠ NL.pa3 σ τ υ y
    ∙ᶠ apᶠ (NL.tr0 (σ ⊙ᵉ τ) υ) (trX' (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (∫g X Hv g G σ (τ ⊙ᵉ ν₀ l) y))
    ∙ᶠ trX' (symᵉ (⊙ᵉ-assoc (σ ⊙ᵉ τ) υ (ν₀ n))) (∫g X Hv g G (σ ⊙ᵉ τ) (υ ⊙ᵉ ν₀ n) (tr0' σ τ y))

  ----------------------------------------------------------------------
  -- Canonical object closures at level 3 + j and their restriction.

  canc : (j : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → ∫L X Hv (σ ⊙ᵉ ν₀ m) → CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ
  canc j σ y = (tt , φ (suc (suc (suc j))) σ tt (fst y)) , (tt , φ (suc (suc (suc j))) σ tt (fst (snd y)))

  Nc : (j : ℕᵉ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
     → canc j (σ ⊙ᵉ τ) (tr0' σ τ y) ≡ᶠ res (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ τ (canc j σ y)
  Nc j σ τ y = ap₂ᶠ (λ qa qb → ((tt , qa) , (tt , qb)))
                    (nat (suc (suc (suc j))) σ τ tt (fst y)) (nat (suc (suc (suc j))) σ τ tt (fst (snd y)))

  -- The canonical object labels at a face's own closure.
  canl : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d)) (y : ∫L X Hv (ρ ⊙ᵉ ν₀ (suc (suc (suc j)))))
       → LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) ρ (canc j ρ y)
  canl j ρ y = (tt , (fst y , refl)) , (tt , (fst (snd y) , refl))

  labJ : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d)) (a b : X (ρ ⊙ᵉ ν₀ (suc (suc (suc j)))))
         {qa qb : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) ρ tt}
         (Na : φ (suc (suc (suc j))) ρ tt a ≡ᶠ qa) (Nb : φ (suc (suc (suc j))) ρ tt b ≡ᶠ qb)
       → coeᶠ (apᶠ (LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) ρ) (ap₂ᶠ (λ qa' qb' → ((tt , qa') , (tt , qb'))) Na Nb))
              ((tt , (a , refl)) , (tt , (b , refl)))
         ≡ᶠ ((tt , (a , inn Na)) , (tt , (b , inn Nb)))
  labJ j ρ a b reflᶠ reflᶠ = reflᶠ

  IXl : (j : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc (suc (suc (suc j)))) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → LvlR.lab (sndᵉ (ℍ (suc (suc (suc (suc j)))))) σ (canc (suc j) σ y) τ
        ≡ᶠ ((tt , can (suc (suc (suc j))) σ τ (fst y)) , (tt , can (suc (suc (suc j))) σ τ (fst (snd y))))
  IXl j σ τ y = ap₂ᶠ (λ p q → ((tt , p) , (tt , q)))
                     (ix-tab (λ τ' → can (suc (suc (suc j))) σ τ' (fst y)) τ)
                     (ix-tab (λ τ' → can (suc (suc (suc j))) σ τ' (fst (snd y))) τ)

  ----------------------------------------------------------------------
  -- The data at level 3.

  Ψ3Ty : SSet
  Ψ3Ty = {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m)) → DSk ₑ3 (ℍ ₑ3) H3' σ (canc zero σ y)

  Nat3Ty : Ψ3Ty → SSet
  Nat3Ty ψ₃ = {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
            → coeᶠ (apᶠ (DSk ₑ3 (ℍ ₑ3) H3' (σ ⊙ᵉ τ)) (Nc zero σ τ y)) (ψ₃ (σ ⊙ᵉ τ) (tr0' σ τ y))
              ≡ᶠ dres ₑ3 (ℍ ₑ3) H3' σ τ (canc zero σ y) (ψ₃ σ y)

  ----------------------------------------------------------------------
  -- The tower above dimension 2 and its canonical sections.

  module Up (ψ₃ : Ψ3Ty) (nat₃ : Nat3Ty ψ₃) where

    mutual
      HN : (j : ℕᵉ) → DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))
      HN zero    = H3'
      HN (suc j) = HN j ,ᵉ LabN j

      ψ' : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d))
           (qa : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) ρ tt)
           (a : X (ρ ⊙ᵉ ν₀ (suc (suc (suc j))))) → φ (suc (suc (suc j))) ρ tt a ≡ qa
         → (qb : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) ρ tt)
           (b : X (ρ ⊙ᵉ ν₀ (suc (suc (suc j))))) → φ (suc (suc (suc j))) ρ tt b ≡ qb
         → Hv (ρ ⊙ᵉ ν₀ (suc (suc (suc j)))) a b → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) ρ ((tt , qa) , (tt , qb))
      ψ' j ρ .(φ (suc (suc (suc j))) ρ tt a) a refl .(φ (suc (suc (suc j))) ρ tt b) b refl u = ψ j ρ (a , (b , u))

      LabN : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d)) (c : CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) ρ)
           → LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) ρ c → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) ρ c → Set
      LabN j ρ c l r =
        Σ (Hv (ρ ⊙ᵉ ν₀ (suc (suc (suc j)))) (fst (snd (fst l))) (fst (snd (snd l))))
          (λ u → ψ' j ρ (snd (fst c)) (fst (snd (fst l))) (snd (snd (fst l))) (snd (snd c)) (fst (snd (snd l))) (snd (snd (snd l))) u ≡ r)

      ψ : (j : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
        → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) σ (canc j σ y)
      ψ zero    σ y = ψ₃ σ y
      ψ (suc j) σ y = ψ j σ y , tab (λ τ → canL j σ τ y)

      -- The base element at a face's own canonical index.
      base : (j : ℕᵉ) (ρ : Thᵉ (suc (suc (suc (suc j)))) (suc d)) (y : ∫L X Hv (ρ ⊙ᵉ ν₀ (suc (suc (suc j)))))
           → LabN j ρ (canc j ρ y) (canl j ρ y) (ψ j ρ y)
      base j ρ y = snd (snd y) , refl

      -- The index path from the own canonical index to the restricted one.
      TP : (j : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc (suc (suc (suc j)))) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
         → LabN j (σ ⊙ᵉ τ) (canc j (σ ⊙ᵉ τ) (tr0' σ τ y)) (canl j (σ ⊙ᵉ τ) (tr0' σ τ y)) (ψ j (σ ⊙ᵉ τ) (tr0' σ τ y))
           ≡ᶠ LabN j (σ ⊙ᵉ τ) (res (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ τ (canc j σ y))
                   (LvlR.lab (sndᵉ (ℍ (suc (suc (suc (suc j)))))) σ (canc (suc j) σ y) τ)
                   (dres (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) σ τ (canc j σ y) (ψ j σ y))
      TP j σ τ y =
        apᶠ (λ (w : Σ (CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (σ ⊙ᵉ τ))
                      (λ c → LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) (σ ⊙ᵉ τ) c
                             × DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) (σ ⊙ᵉ τ) c))
               → LabN j (σ ⊙ᵉ τ) (fst w) (fst (snd w)) (snd (snd w)))
            (pairᶠ (Nc j σ τ y)
                   (pair× (LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) (σ ⊙ᵉ τ))
                          (DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) (σ ⊙ᵉ τ)) (Nc j σ τ y)
                          (labJ j (σ ⊙ᵉ τ) (tr0 σ τ (fst y)) (tr0 σ τ (fst (snd y)))
                                (nat (suc (suc (suc j))) σ τ tt (fst y)) (nat (suc (suc (suc j))) σ τ tt (fst (snd y)))
                           ∙ᶠ symᶠ (IXl j σ τ y))
                          (natL j σ τ y)))

      canL : (j : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc (suc (suc (suc j)))) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
           → LabN j (σ ⊙ᵉ τ) (res (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ τ (canc j σ y))
                  (LvlR.lab (sndᵉ (ℍ (suc (suc (suc (suc j)))))) σ (canc (suc j) σ y) τ)
                  (dres (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) σ τ (canc j σ y) (ψ j σ y))
      canL j σ τ y = coeᶠ (TP j σ τ y) (base j (σ ⊙ᵉ τ) (tr0' σ τ y))

      natL : (j : ℕᵉ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
           → coeᶠ (apᶠ (DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) (σ ⊙ᵉ τ)) (Nc j σ τ y)) (ψ j (σ ⊙ᵉ τ) (tr0' σ τ y))
             ≡ᶠ dres (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) (HN j) σ τ (canc j σ y) (ψ j σ y)
      natL zero    σ τ y = nat₃ σ τ y
      natL (suc j) {m} {l} σ τ y =
           coe-pt (suc (suc (suc j))) (ℍ (suc (suc (suc (suc j))))) (HN (suc j)) (σ ⊙ᵉ τ) (Nc (suc j) σ τ y)
                  (ψ j (σ ⊙ᵉ τ) (tr0' σ τ y)) (λ υ → canL j (σ ⊙ᵉ τ) υ (tr0' σ τ y))
        ∙ᶠ pairᶠ P₁ (coe-tab Gq P₁ _ ∙ᶠ tab-cong _ _ stp)
        where
          K₃ = suc (suc (suc j))
          y'' = tr0' σ τ y
          c₂ = res (suc K₃) (ℍ (suc K₃)) σ τ (canc (suc j) σ y)
          dc₂ = LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₂
          z = ψ j (σ ⊙ᵉ τ) y''
          Q₁ = apᶠ (λ c₀ → DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₀)) (Nc (suc j) σ τ y)
          Q₃ = apᶠ (DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ)) (Nc j σ τ y)
          Q₂ = apᶠ (DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ)) (symᶠ (LvlR.dec-res (sndᵉ (ℍ (suc K₃))) σ τ (canc (suc j) σ y)))
          P₁ : coeᶠ Q₁ z ≡ᶠ dq₁ K₃ (ℍ (suc K₃)) (HN j) σ τ (canc (suc j) σ y) (ψ j σ y)
          P₁ = coe-irrᶠ Q₁ (trᶠ Q₃ Q₂) z ∙ᶠ symᶠ (coe2 Q₃ Q₂ z) ∙ᶠ apᶠ (coeᶠ Q₂) (natL j σ τ y)
          Gq : DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) dc₂ → Thᵉ (suc K₃) (suc l) → Set
          Gq q υ = LabN j ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res K₃ (ℍ K₃) (σ ⊙ᵉ τ) υ dc₂) (LvlR.lab (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₂ υ)
                      (dres K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) υ dc₂ q)
          Fυ : (υ : Thᵉ (suc K₃) (suc l))
             → Σ (CS (suc K₃) (ℍ (suc K₃)) (σ ⊙ᵉ τ)) (λ c₀ → DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₀))
             → Set
          Fυ υ w = LabN j ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res K₃ (ℍ K₃) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) (fst w)))
                        (LvlR.lab (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) (fst w) υ)
                        (dres K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) υ (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) (fst w)) (snd w))
          stp : (υ : Thᵉ (suc K₃) (suc l))
              → coeᶠ (apᶠ (λ q → Gq q υ) P₁)
                     (coeᶠ (apᶠ (Fυ υ) (pairᶠ {B = λ c₀ → DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₀)}
                                             (Nc (suc j) σ τ y) reflᶠ))
                            (canL j (σ ⊙ᵉ τ) υ y''))
                ≡ᶠ dlab K₃ (ℍ (suc K₃)) (HN j) (LabN j) σ τ υ (canc (suc j) σ y) (ψ j σ y)
                        (ix {suc K₃} {suc m} {λ u → LabN j (σ ⊙ᵉ u) (res K₃ (ℍ K₃) σ u (canc j σ y))
                                                          (LvlR.lab (sndᵉ (ℍ (suc K₃))) σ (canc (suc j) σ y) u)
                                                          (dres K₃ (ℍ K₃) (HN j) σ u (canc j σ y) (ψ j σ y))}
                            (tab (λ τ' → canL j σ τ' y)) (τ ⊙ᵉ υ))
          stp υ = symᶠ (   apᶠ (dlab K₃ (ℍ (suc K₃)) (HN j) (LabN j) σ τ υ (canc (suc j) σ y) (ψ j σ y))
                               (ix-tab (λ τ' → canL j σ τ' y) (τ ⊙ᵉ υ))
                        ∙ᶠ agreeC2 (λ i y₀ → LabN j i (canc j i y₀) (canl j i y₀) (ψ j i y₀)) (base j)
                                   (symᵉ (⊙ᵉ-assoc σ τ υ)) (pa3' σ τ υ y)
                                   (λ w → dlab K₃ (ℍ (suc K₃)) (HN j) (LabN j) σ τ υ (canc (suc j) σ y) (ψ j σ y)
                                             (coeᶠ (TP j σ (τ ⊙ᵉ υ) y) w))
                                   (λ w → coeᶠ (apᶠ (λ q → Gq q υ) P₁)
                                               (coeᶠ (apᶠ (Fυ υ) (pairᶠ {B = λ c₀ → DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₀)}
                                                                         (Nc (suc j) σ τ y) reflᶠ))
                                                      (coeᶠ (TP j (σ ⊙ᵉ τ) υ y'') w)))
                                   _ _
                                   (λ w →    dlab-coe K₃ (ℍ (suc K₃)) (HN j) (LabN j) σ τ υ (canc (suc j) σ y) (ψ j σ y)
                                                      (coeᶠ (TP j σ (τ ⊙ᵉ υ) y) w)
                                          ∙ᶠ coe2 (TP j σ (τ ⊙ᵉ υ) y) (dlabP K₃ (ℍ (suc K₃)) (HN j) (LabN j) σ τ υ (canc (suc j) σ y) (ψ j σ y)) w)
                                   (λ w → coe3 (TP j (σ ⊙ᵉ τ) υ y'')
                                               (apᶠ (Fυ υ) (pairᶠ {B = λ c₀ → DSk K₃ (ℍ K₃) (HN j) (σ ⊙ᵉ τ) (LvlR.dec (sndᵉ (ℍ (suc K₃))) (σ ⊙ᵉ τ) c₀)}
                                                                  (Nc (suc j) σ τ y) reflᶠ))
                                               (apᶠ (λ q → Gq q υ) P₁) w))
