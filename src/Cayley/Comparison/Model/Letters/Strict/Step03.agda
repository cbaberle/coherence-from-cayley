{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The canonical arrow over a first letter, at vertices and edges, and the
-- type of the witnesses that triangles need.
--
-- Strict letter data are maps of letters that are the identity at the first
-- vertex and compose on the nose, with, at each edge, a witness that a
-- letter is related to its image.  Step04 adds the triangles.
--
-- Strict letter data (module SD), over Strict.HigherLevels.N's
-- (X, g, gc, Hv, mv, S, Sm, cmp, Tl, Tlm, G, gc') and gid
-- (Nerve.Uniqueness):
--   gid'   the ∫-form identity: ∫g σ ν₀ y ≡ᶠ y;
--   ê      at every edge ρ and first-vertex ∫-letter y = (a , b , u), an
--          edge witness S ρ a b u (G ρ ν₁' u).
--
--   cc, Ncc      the canonical object closures (φ a , φ b) at every
--                level and their naturality (Strict.HigherLevels's canc,
--                Nc);
--   V.ψ', V.natL'
--                level 1 (Strict.Step01.Step): the vertex labels are the
--                letters G σ τ u, read through ix-tab (TP0); generator
--                (σ ⊙ τ , ∫g σ τ y), related along τ ⊙ υ by gc' (through
--                trX');
--   E1.ψ', E1.natL'
--                level 2: the generator is base1 at the edge's own
--                canonical index (ê, moved along gid' by EBP), the label
--                path TP1 from the closure path, the label path (labE,
--                IX1) and V.natL';
--   Gσ, êσ       the letter maps and edge witnesses of a 2-face's
--                package (each edge's moved to the face's vertices);
--   ∫gcι, ∫cmp   gc' and gid' read at a 2-face: the moved ∫-maps after
--                the first vertex are the vertex ∫-maps, and the 02 map
--                is the composite;
--   TS₁₃         the 02 witness as a witness of S₁₃ (trSc-path, ∫cmp);
--   TlPTy        the type of the triangle witnesses t̂: Tl at the moved
--                letters and witnesses.  At a closed face every
--                transport is along reflᵉ, and t̂ is Tl at the plain
--                letters and ê's (given cmp and ∫cmp reflᶠ there).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Strict.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; ap₂ᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ix ; tab ; ix-tab)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn ; ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module Nerve ; inn-irr ; module Mv)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Base
open import Cayley.Comparison.Model.Letters.Strict.HigherLevels
open import Cayley.Comparison.Model.Letters.Strict.Step01
open import Cayley.Comparison.Model.Letters.Strict.Step02 using (module PkgS)

-- ap₂ᶠ into Set.
ap₂ᴸ : {A B : Set} (f : A → B → Set) {a a' : A} {b b' : B} → a ≡ᶠ a' → b ≡ᶠ b' → f a b ≡ᶠ f a' b'
ap₂ᴸ f reflᶠ reflᶠ = reflᶠ

tr-sym-sym' : {I : SSet} (S : I → Set) {i j : I} (e : i ≡ᵉ j) (z : S j) → trᵉ S (symᵉ (symᵉ e)) (trᵉ S (symᵉ e) z) ≡ᶠ z
tr-sym-sym' S reflᵉ z = reflᶠ

module SD {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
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
             → S σ (fst y) (fst (snd y)) (snd (snd y)) (G σ ν₁' (snd (snd y)))) where

  open Nerve X g gc cmp
  open Lt X g gc Hv mv S Sm cmp
  open Lt1
  open N X g gc Hv mv S Sm cmp Tl Tlm G gc'
  module PS = PkgS X Hv mv

  ----------------------------------------------------------------------
  -- Canonical object closures at every level.

  cc : (K : ℕᵉ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → ∫L X Hv (σ ⊙ᵉ ν₀ m) → CS (suc K) (ℍ (suc K)) σ
  cc K σ y = (tt , φ (suc K) σ tt (fst y)) , (tt , φ (suc K) σ tt (fst (snd y)))

  Ncc : (K : ℕᵉ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → cc K (σ ⊙ᵉ τ) (tr0' σ τ y) ≡ᶠ res (suc K) (ℍ (suc K)) σ τ (cc K σ y)
  Ncc K σ τ y = ap₂ᶠ (λ qa qb → ((tt , qa) , (tt , qb))) (nat (suc K) σ τ tt (fst y)) (nat (suc K) σ τ tt (fst (snd y)))

  ----------------------------------------------------------------------
  -- Level 1: vertices.

  TP0 : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ ₑ1 (suc m)) (a b : X (σ ⊙ᵉ ν₀ m))
      → Hv (σ ⊙ᵉ τ) (g σ τ a) (g σ τ b)
        ≡ᶠ Hv (σ ⊙ᵉ τ) (ix {ₑ1} {suc m} {λ t → X (σ ⊙ᵉ t)} (tab (λ τ' → g σ τ' a)) τ)
                       (ix {ₑ1} {suc m} {λ t → X (σ ⊙ᵉ t)} (tab (λ τ' → g σ τ' b)) τ)
  TP0 σ τ a b = ap₂ᴸ (Hv (σ ⊙ᵉ τ)) (symᶠ (ix-tab {P = λ t → X (σ ⊙ᵉ t)} (λ τ' → g σ τ' a) τ))
                                   (symᶠ (ix-tab {P = λ t → X (σ ⊙ᵉ t)} (λ τ' → g σ τ' b) τ))

  cw0 : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ ₑ1 (suc l)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → trᵉ (∫L X Hv) (symᵉ (⊙ᵉ-assoc σ τ υ)) (∫g X Hv g G σ (τ ⊙ᵉ υ) y) ≡ᶠ ∫g X Hv g G (σ ⊙ᵉ τ) υ (tr0' σ τ y)
  cw0 {l = l} σ τ υ y =
    gc' σ τ υ y ∙ᶠ apᶠ (∫g X Hv g G (σ ⊙ᵉ τ) υ) (trX' (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (∫g X Hv g G σ (τ ⊙ᵉ ν₀ l) y))

  module V = Step zero (ℍ ₑ1) ttᵉ L0 (∫L X Hv) tr0' (cc zero) (λ σ τ y → reflᶠ) (Ncc zero) (λ σ y → tt) (λ σ τ y → reflᶠ)
                  {I = Thᵉ ₑ1 (suc d)} (∫L X Hv) (λ i w → Hv i (fst w) (fst (snd w))) (λ i w → snd (snd w))
                  (λ σ τ → σ ⊙ᵉ τ) (λ σ τ y → ∫g X Hv g G σ τ y) (λ σ τ υ → symᵉ (⊙ᵉ-assoc σ τ υ)) cw0
                  (λ σ τ y → TP0 σ τ (fst y) (fst (snd y)))

  ----------------------------------------------------------------------
  -- Level 2: edges.

  -- The own canonical object label at an edge.
  l₁ : (ρ : Thᵉ ₑ2 (suc d)) (y : ∫L X Hv (ρ ⊙ᵉ ν₀ ₑ1)) → LvlR.CL (sndᵉ (ℍ ₑ2)) ρ (cc zero ρ y)
  l₁ ρ y = (tt , inn (apᶠ (g ρ ν₁') (gid ρ (fst y)))) , (tt , inn (apᶠ (g ρ ν₁') (gid ρ (fst (snd y)))))

  -- The edge witness, moved along gid'.
  EBP : (ρ : Thᵉ ₑ2 (suc d)) {w y : ∫L X Hv (ρ ⊙ᵉ ν₀ ₑ1)} (P : w ≡ᶠ y)
        (Ea : g ρ ν₁' (fst w) ≡ᶠ g ρ ν₁' (fst y)) (Eb : g ρ ν₁' (fst (snd w)) ≡ᶠ g ρ ν₁' (fst (snd y)))
      → S ρ (fst y) (fst (snd y)) (snd (snd y)) (G ρ ν₁' (snd (snd y)))
        ≡ᶠ NatI.homN (g ρ ν₁') (Hv (ρ ⊙ᵉ ν₀ ₑ1)) (Hv (ρ ⊙ᵉ ν₁')) (mv _) (mv _) (S ρ) (Sm ρ) (inn Ea) (inn Eb)
                     (snd (snd w)) (G ρ ν₁' (snd (snd y)))
  EBP ρ reflᶠ reflᶠ reflᶠ = reflᶠ

  base1 : (ρ : Thᵉ ₑ2 (suc d)) (y : ∫L X Hv (ρ ⊙ᵉ ν₀ ₑ1)) → L1 ρ (cc zero ρ y) (l₁ ρ y) (V.ψ' ρ y)
  base1 ρ y = coeᶠ (EBP ρ (gid' ρ y) (apᶠ (g ρ ν₁') (gid ρ (fst y))) (apᶠ (g ρ ν₁') (gid ρ (fst (snd y))))) (ê ρ y)

  labE : (ρ : Thᵉ ₑ2 (suc d)) {qa qa' qb qb' : DSk ₑ1 (ε ₑ1) (O ₑ1) ρ tt} (Na : qa ≡ᶠ qa') (Nb : qb ≡ᶠ qb')
         (ha : g ρ ν₁' (fst (snd qa)) ≡ᶠ fst (snd (snd qa))) (hb : g ρ ν₁' (fst (snd qb)) ≡ᶠ fst (snd (snd qb)))
         (ha' : g ρ ν₁' (fst (snd qa')) ≡ᶠ fst (snd (snd qa'))) (hb' : g ρ ν₁' (fst (snd qb')) ≡ᶠ fst (snd (snd qb')))
       → coeᶠ (apᶠ (LvlR.CL (sndᵉ (ℍ ₑ2)) ρ) (ap₂ᶠ (λ qa₀ qb₀ → ((tt , qa₀) , (tt , qb₀))) Na Nb)) ((tt , inn ha) , (tt , inn hb))
         ≡ᶠ ((tt , inn ha') , (tt , inn hb'))
  labE ρ reflᶠ reflᶠ ha hb ha' hb' = ap₂ᶠ (λ p q → ((tt , p) , (tt , q))) (inn-irr ha ha') (inn-irr hb hb')

  IX1 : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ ₑ2 (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → LvlR.lab (sndᵉ (ℍ ₑ2)) σ (cc ₑ1 σ y) τ ≡ᶠ ((tt , can ₑ1 σ τ (fst y)) , (tt , can ₑ1 σ τ (fst (snd y))))
  IX1 σ τ y = ap₂ᶠ (λ p q → ((tt , p) , (tt , q))) (ix-tab (λ τ' → can ₑ1 σ τ' (fst y)) τ) (ix-tab (λ τ' → can ₑ1 σ τ' (fst (snd y))) τ)

  TP1 : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ ₑ2 (suc m)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ m))
      → L1 (σ ⊙ᵉ τ) (cc zero (σ ⊙ᵉ τ) (tr0' σ τ y)) (l₁ (σ ⊙ᵉ τ) (tr0' σ τ y)) (V.ψ' (σ ⊙ᵉ τ) (tr0' σ τ y))
        ≡ᶠ L1 (σ ⊙ᵉ τ) (res ₑ1 (ℍ ₑ1) σ τ (cc zero σ y)) (LvlR.lab (sndᵉ (ℍ ₑ2)) σ (cc ₑ1 σ y) τ)
              (dres ₑ1 (ℍ ₑ1) H1 σ τ (cc zero σ y) (V.ψ' σ y))
  TP1 σ τ y =
    TPg ₑ1 (ℍ ₑ2) H1 L1 (σ ⊙ᵉ τ) (Ncc zero σ τ y)
        (labE (σ ⊙ᵉ τ) (nat ₑ1 σ τ tt (fst y)) (nat ₑ1 σ τ tt (fst (snd y)))
              (apᶠ (g (σ ⊙ᵉ τ) ν₁') (gid (σ ⊙ᵉ τ) (tr0 σ τ (fst y)))) (apᶠ (g (σ ⊙ᵉ τ) ν₁') (gid (σ ⊙ᵉ τ) (tr0 σ τ (fst (snd y)))))
              (edgeP σ τ (fst y)) (edgeP σ τ (fst (snd y)))
         ∙ᶠ symᶠ (IX1 σ τ y))
        (V.natL' σ τ y)

  module E1 = Step ₑ1 (ℍ ₑ2) H1 L1 (∫L X Hv) tr0' (cc ₑ1) (Ncc zero) (Ncc ₑ1) V.ψ' V.natL'
                   {I = Thᵉ ₑ2 (suc d)} (λ i → ∫L X Hv (i ⊙ᵉ ν₀ ₑ1)) (λ i y → L1 i (cc zero i y) (l₁ i y) (V.ψ' i y)) base1
                   (λ σ τ → σ ⊙ᵉ τ) tr0' (λ σ τ υ → symᵉ (⊙ᵉ-assoc σ τ υ)) pa3' TP1

  ----------------------------------------------------------------------
  -- A 2-face's package: letter maps and edge witnesses.

  Gσ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → PS.LMap (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)) (σ ⊙ᵉ (e ⊙ᵉ ν₁')) (ισ σ e)
  Gσ σ e = PS.trGm (a₀ σ e) (a₁ σ e) (g (σ ⊙ᵉ e) ν₁') (G (σ ⊙ᵉ e) ν₁')

  êσ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) (a b : X (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1))) (u : Hv (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)) a b)
     → Sσ σ e a b u (Gσ σ e u)
  êσ σ e = PS.trê (a₀ σ e) (a₁ σ e) (g (σ ⊙ᵉ e) ν₁') (G (σ ⊙ᵉ e) ν₁') (S (σ ⊙ᵉ e)) (λ a b u → ê (σ ⊙ᵉ e) (a , (b , u)))

  -- The moved ∫-map of an edge of σ, componentwise.
  ∫ιc : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → ∫L X Hv (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)) → ∫L X Hv (σ ⊙ᵉ (e ⊙ᵉ ν₁'))
  ∫ιc σ e w = ισ σ e (fst w) , (ισ σ e (fst (snd w)) , Gσ σ e (snd (snd w)))

  ∫ιc-eq : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) (w : ∫L X Hv (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)))
         → trᵉ (∫L X Hv) (symᵉ (a₁ σ e)) (∫g X Hv g G (σ ⊙ᵉ e) ν₁' (trᵉ (∫L X Hv) (a₀ σ e) w)) ≡ᶠ ∫ιc σ e w
  ∫ιc-eq σ e w =
       trX' (symᵉ (a₁ σ e)) (∫g X Hv g G (σ ⊙ᵉ e) ν₁' (trᵉ (∫L X Hv) (a₀ σ e) w))
    ∙ᶠ apᶠ (λ w' → trᵉ X (symᵉ (a₁ σ e)) (g (σ ⊙ᵉ e) ν₁' (fst w'))
                 , (trᵉ X (symᵉ (a₁ σ e)) (g (σ ⊙ᵉ e) ν₁' (fst (snd w')))
                 , P.trH (symᵉ (a₁ σ e)) reflᶠ reflᶠ (G (σ ⊙ᵉ e) ν₁' (snd (snd w')))))
           (trX' (a₀ σ e) w)

  -- gc' at a 2-face: the moved ∫-map after the first vertex is the vertex's.
  ∫gcι : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) (y : ∫L X Hv (σ ⊙ᵉ ν₀ ₑ2))
       → ∫ιc σ e (∫g X Hv g G σ (e ⊙ᵉ ν₀ ₑ1) y) ≡ᶠ ∫g X Hv g G σ (e ⊙ᵉ ν₁') y
  ∫gcι σ e y =
       symᶠ (∫ιc-eq σ e (∫g X Hv g G σ (e ⊙ᵉ ν₀ ₑ1) y))
    ∙ᶠ apᶠ (trᵉ (∫L X Hv) (symᵉ (a₁ σ e))) (symᶠ (gc' σ e ν₁' y))
    ∙ᶠ tr-sym-sym' (∫L X Hv) (⊙ᵉ-assoc σ e ν₁') (∫g X Hv g G σ (e ⊙ᵉ ν₁') y)

  -- The 02 ∫-map is the composite.
  ∫cmp : (σ : Thᵉ ₑ3 (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ ₑ2)) → ∫ιc σ e02 y ≡ᶠ ∫ιc σ e12 (∫ιc σ e01 y)
  ∫cmp σ y =
       apᶠ (∫ιc σ e02) (symᶠ (gid' σ y))
    ∙ᶠ ∫gcι σ e02 y
    ∙ᶠ symᶠ (∫gcι σ e12 y)
    ∙ᶠ apᶠ (∫ιc σ e12) (symᶠ (∫gcι σ e01 y))
    ∙ᶠ apᶠ (λ w → ∫ιc σ e12 (∫ιc σ e01 w)) (gid' σ y)

  TS₁₃ : (σ : Thᵉ ₑ3 (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ ₑ2))
       → Sσ σ e02 (fst y) (fst (snd y)) (snd (snd y)) (Gσ σ e02 (snd (snd y)))
         ≡ᶠ S₁₃ σ (fst y) (fst (snd y)) (snd (snd y)) (Gσ σ e12 (Gσ σ e01 (snd (snd y))))
  TS₁₃ σ y = PS.trSc-path (cmp σ) (Sσ σ e02) (snd (snd y)) (∫cmp σ y)

  -- The type of the triangle witnesses.
  TlPTy : SSet
  TlPTy = (σ : Thᵉ ₑ3 (suc d)) (y : ∫L X Hv (σ ⊙ᵉ ν₀ ₑ2))
        → Tl σ (fst y) (fst (snd y)) (snd (snd y)) (Gσ σ e01 (snd (snd y))) (Gσ σ e12 (Gσ σ e01 (snd (snd y))))
             (êσ σ e01 (fst y) (fst (snd y)) (snd (snd y)))
             (êσ σ e12 (ισ σ e01 (fst y)) (ισ σ e01 (fst (snd y))) (Gσ σ e01 (snd (snd y))))
             (coeᶠ (TS₁₃ σ y) (êσ σ e02 (fst y) (fst (snd y)) (snd (snd y))))
