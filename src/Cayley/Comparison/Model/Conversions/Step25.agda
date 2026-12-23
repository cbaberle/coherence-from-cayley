{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Π-types respect conversion of the domain and of the codomain over it, the
-- conversion ΠC.
--
--   χm dc          Syntax.Base's ⟨ wk , coe ([]≈ d) vz ⟩ : Γ ▷ A → Γ ▷ A′ in
--                  the model: pm wk A′ (coeT (rxCv wk dc) vz);
--   χS, χL         its skeleton action at a pair, s , r ↦ s , cvS dc r
--                  (pm-S, coeT-dsk, rxCv-φ, natCoe and vz-dsk; reflᶠ at
--                  zero), and its label action on a pair of labels,
--                  x , a ↦ x , (dc's label path) a, by cases (pairD,
--                  trF-fst, and one c-same at suc);
--   ΠC B B′ dc e   ΠC : Cv (Π A B) (Π A′ B′) for dc : Cv A A′ and
--                  e : Cv B (B′ [χm dc]).  Its label at a face is ΠD-cv
--                  (Conversions.Step19) along dc, with the codomains related
--                  pointwise (ΠCH: Πcong along dc's label path; ΠCc: e's
--                  label path, then trG≡ of B′ along χS, χL and the
--                  boundary lemma below);
--   ΠC-φ           the boundary lemma in app∗ form: φ χm of e's action
--                  on an application, moved along χS, is the
--                  application of the converted Π-boundary at the
--                  converted argument.  At suc: pairD with trG-tab (the
--                  skeleton path χS is abstract); the
--                  first component by one c-same against the level
--                  below; each label by one c-same, both sides read as
--                  coercions of A's application at the restricted face
--                  (left: c-trG, φL, e's cvL, app∗L-c; right: app∗L-c,
--                  ix-tab, c-ap4 along the two cvS-nat's, appD-cv and
--                  c-appΠP).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step25 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trF ; trG≡ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; ttᵉ ; trF⊤ ; pairD ; trG-tab ; trF-fst)
open import Cayley.Comparison.Model.OuterPairs using (tab-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; decΣ ; labΣ ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; c-trF ; c-trG ; LvlM ; CMap ; cmS ; rx ; φ ; φ-nat ; module RxStep)
open import Cayley.Comparison.Model.SectionMaps using (pm ; pm-S ; apd2)
open import Cayley.Comparison.Model.Substitution using (wkm ; wk-S ; vz ; vz-dsk)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; app∗ ; appD ; pairCL)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; rxCv-φ)
open import Cayley.Comparison.Model.Conversions.Step19 using (Πcong ; c-appΠ ; c-ap2 ; ΠD-cv ; appD-cv)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; app∗L-c)

------------------------------------------------------------------------
-- Generic lemmas.

-- A function of four arguments, two of them moved along paths of the
-- other two.
c-ap4 : {U Q : Set} {Fm : U → Set} {Al : Q → Set} {R : (u : U) → Fm u → (q : Q) → Al q → Set}
        (h : (u : U) (g : Fm u) (q : Q) (a : Al q) → R u g q a) {u u' : U} (pu : u ≡ᶠ u') {q q' : Q} (pq : q ≡ᶠ q')
        (g : Fm u) (a : Al q) → CoeOf (h u' (coeᶠ (apᶠ Fm pu) g) q' (coeᶠ (apᶠ Al pq) a)) (h u g q a)
c-ap4 h reflᶠ reflᶠ g a = cmk reflᶠ reflᶠ

-- Functions with related domains, related by a coercion, at related points.
c-appΠP : {X Y : Set} (P : X ≡ᶠ Y) {F : X → Set} {G : Y → Set} (h : (x : X) → F x ≡ᶠ G (coeᶠ P x))
          {G₁ : (y : Y) → G y} {G₂ : (x : X) → F x} → CoeOf G₁ G₂ → (z : X) → CoeOf (G₁ (coeᶠ P z)) (G₂ z)
c-appΠP P {F} {G} h {G₁} {G₂} c z =
  c-eq (apᶠ (λ g → g (coeᶠ P z)) (c-same c (c-co (Πcong P {F} {G} h) G₂))) (c-appΠ P {F} {G} h G₂ z)

-- The codomain of Π's label family.
ΠCod : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
       (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
       (u : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) → sndᵉ A σ s x q → Set
ΠCod k Γ A B σ s x u q a =
  sndᵉ B σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a) (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s u q)

------------------------------------------------------------------------
-- ⟨ wk , coe ([]≈ d) vz ⟩.

χm : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} → Cv k Γ A A' → CMap k (ext k Γ A) (ext k Γ A')
χm k {Γ = Γ} {A} {A'} dc =
  pm k (wkm k Γ A) A' (coeT k {Γ = ext k Γ A} {rx k (wkm k Γ A) A} {rx k (wkm k Γ A) A'} (rxCv k (wkm k Γ A) {A} {A'} dc) (vz k Γ A))

χS : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (dc : Cv k Γ A A') {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
     (s : CS k Γ σ) (r : DSk k Γ A σ s)
   → cmS k (χm k {Γ = Γ} {A} {A'} dc) σ (pairCS k Γ A σ s r) ≡ᶠ pairCS k Γ A' σ s (cvS k {Γ = Γ} {A} {A'} dc σ s r)
χS zero    dc σ s r = reflᶠ
χS (suc k) {Γ = Γ} {A} {A'} dc σ s r =
  pm-S (suc k) W A' t σ c
  ∙ᶠ symᶠ (apd2 (DSk (suc k) Γ A' σ) (pairCS (suc k) Γ A' σ) (wk-S (suc k) Γ A σ s r) X)
  ∙ᶠ apᶠ (pairCS (suc k) Γ A' σ s) P
  where
    W = wkm (suc k) Γ A
    e' = rxCv (suc k) W {A} {A'} dc
    t = coeT (suc k) {Γ = ext (suc k) Γ A} {rx (suc k) W A} {rx (suc k) W A'} e' (vz (suc k) Γ A)
    c = pairCS (suc k) Γ A σ s r
    v = dsk (suc k) (ext (suc k) Γ A) (rx (suc k) W A) (vz (suc k) Γ A) σ c
    X = φ (suc k) W A' σ c (dsk (suc k) (ext (suc k) Γ A) (rx (suc k) W A') t σ c)
    P : coeᶠ (apᶠ (DSk (suc k) Γ A' σ) (wk-S (suc k) Γ A σ s r)) X ≡ᶠ cvS (suc k) {Γ = Γ} {A} {A'} dc σ s r
    P = apᶠ (λ z → coeᶠ (apᶠ (DSk (suc k) Γ A' σ) (wk-S (suc k) Γ A σ s r)) (φ (suc k) W A' σ c z))
            (symᶠ (coeT-dsk (suc k) {Γ = ext (suc k) Γ A} {rx (suc k) W A} {rx (suc k) W A'} e' (vz (suc k) Γ A) σ c))
        ∙ᶠ apᶠ (coeᶠ (apᶠ (DSk (suc k) Γ A' σ) (wk-S (suc k) Γ A σ s r))) (symᶠ (rxCv-φ (suc k) W {A} {A'} dc σ c v))
        ∙ᶠ symᶠ (natCoe (DSk (suc k) Γ A σ) (DSk (suc k) Γ A' σ) (cvS (suc k) {Γ = Γ} {A} {A'} dc σ) (wk-S (suc k) Γ A σ s r)
                        (φ (suc k) W A σ c v))
        ∙ᶠ apᶠ (cvS (suc k) {Γ = Γ} {A} {A'} dc σ s) (vz-dsk (suc k) Γ A σ s r)

χL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A A' : DTw (suc k) Γ} (dc : Cv (suc k) Γ A A')
     (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (r : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (x : LvlR.CL (sndᵉ Γ) σ s)
     (a : sndᵉ A σ s x r)
   → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A')) i} (λ i c → CLΣ k Γ A' i c) reflᵉ
         (χS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s r)
         (LvlM.mL (sndᵉ (χm (suc k) {Γ = Γ} {A} {A'} dc)) σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s r) (pairCL k Γ A σ s r x a))
     ≡ᶠ pairCL k Γ A' σ s (cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s r) x (coeᶠ (sndᵉ dc σ s x r) a)
χL zero    dc σ s r x a = apᶠ (λ z → x , z) (c-same (c-∘ (c-co _ _) (c-co _ _)) (c-co _ _))
χL (suc k) {d} {Γ} {A} {A'} dc σ s r x a =
  pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A'₀ i)} {A = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
        {B = λ i c y → sndᵉ A' i (fst c) y (snd c)} reflᵉ p
        (trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A'₀ i c} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p reflᶠ x)
        (c-same (c-∘ (c-trG {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A'₀ i)} {T = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
                            {U = λ _ _ → ⊤} (λ i c y _ → sndᵉ A' i (fst c) y (snd c)) reflᵉ p
                            (trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A'₀ i c}
                                     (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ p reflᶠ x)
                            (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A'₀ i)} reflᵉ p) _)
                     (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _))))
                (c-co _ _))
  where
    Γ₀ = fstᵉ Γ
    A₀ = fstᵉ A
    A'₀ = fstᵉ A'
    p = χS (suc k) {Γ = Γ₀} {A₀} {A'₀} (fstᵉ dc) σ s r

------------------------------------------------------------------------
-- ΠC.

mutual
  ΠC : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (B : DTw k (ext k Γ A)) (B' : DTw k (ext k Γ A'))
       (dc : Cv k Γ A A') → Cv k (ext k Γ A) B (rx k (χm k {Γ = Γ} {A} {A'} dc) B') → Cv k Γ (ΠT k Γ A B) (ΠT k Γ A' B')

  ΠCc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A A' : DTw (suc k) Γ} (B : DTw (suc k) (ext (suc k) Γ A))
        (B' : DTw (suc k) (ext (suc k) Γ A')) (dc : Cv (suc k) Γ A A')
        (e : Cv (suc k) (ext (suc k) Γ A) B (rx (suc k) (χm (suc k) {Γ = Γ} {A} {A'} dc) B'))
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
        (u : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (a : sndᵉ A σ s x q)
      → ΠCod k Γ A B σ s x u q a
        ≡ᶠ ΠCod k Γ A' B' σ s x
                (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A') (fstᵉ B')}
                     (ΠC k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e)) σ s u)
                (cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s q) (coeᶠ (sndᵉ dc σ s x q) a)

  ΠCH : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A A' : DTw (suc k) Γ} (B : DTw (suc k) (ext (suc k) Γ A))
        (B' : DTw (suc k) (ext (suc k) Γ A')) (dc : Cv (suc k) Γ A A')
        (e : Cv (suc k) (ext (suc k) Γ A) B (rx (suc k) (χm (suc k) {Γ = Γ} {A} {A'} dc) B'))
        (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
        (u : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
      → ΠFam k Γ A B σ s x u q
        ≡ᶠ ΠFam k Γ A' B' σ s x
                (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A') (fstᵉ B')}
                     (ΠC k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e)) σ s u)
                (cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s q)

  ΠC-φ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (B : DTw k (ext k Γ A)) (B' : DTw k (ext k Γ A'))
         (dc : Cv k Γ A A') (e : Cv k (ext k Γ A) B (rx k (χm k {Γ = Γ} {A} {A'} dc) B')) {m : ℕᵉ}
         (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (u : DSk k Γ (ΠT k Γ A B) σ s) (r : DSk k Γ A σ s)
       → trF {S = λ i → CS k (ext k Γ A') i} (λ i c → DSk k (ext k Γ A') B' i c) reflᵉ (χS k {Γ = Γ} {A} {A'} dc σ s r)
             (φ k (χm k {Γ = Γ} {A} {A'} dc) B' σ (pairCS k Γ A σ s r)
                (cvS k {Γ = ext k Γ A} {B} {rx k (χm k {Γ = Γ} {A} {A'} dc) B'} e σ (pairCS k Γ A σ s r) (app∗ k Γ A B σ s u r)))
         ≡ᶠ app∗ k Γ A' B' σ s (cvS k {Γ = Γ} {ΠT k Γ A B} {ΠT k Γ A' B'} (ΠC k {Γ = Γ} {A} {A'} B B' dc e) σ s u)
                 (cvS k {Γ = Γ} {A} {A'} dc σ s r)

  ΠC zero    B B' dc e = ttᵉ
  ΠC (suc k) {Γ = Γ} {A} {A'} B B' dc e = ΠC k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e) ,ᵉ
    (λ σ s x u → ΠD-cv k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s {ΠFam k Γ A B σ s x u}
                       {ΠFam k Γ A' B' σ s x
                             (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A') (fstᵉ B')}
                                  (ΠC k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e)) σ s u)}
                       (ΠCH k B B' dc e σ s x u))

  ΠCH k {Γ = Γ} {A} {A'} B B' dc e σ s x u q =
    Πcong (sndᵉ dc σ s x q) {ΠCod k Γ A B σ s x u q}
          {ΠCod k Γ A' B' σ s x
                (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A') (fstᵉ B')}
                     (ΠC k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e)) σ s u)
                (cvS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s q)}
          (ΠCc k B B' dc e σ s x u q)

  ΠCc k {Γ = Γ} {A} {A'} B B' dc e σ s x u q a =
    sndᵉ e σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a) (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s u q)
    ∙ᶠ trG≡ {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A')) i} {T = λ i c → CLΣ k Γ A' i c}
            {U = λ i c → DSk k (ext k (fstᵉ Γ) (fstᵉ A')) (fstᵉ B') i c}
            (sndᵉ B') reflᵉ (χS k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ dc) σ s q) (χL k {Γ = Γ} {A} {A'} dc σ s q x a)
            (ΠC-φ k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e) σ s u q)

  ΠC-φ zero    B B' dc e σ s u r = reflᶠ
  ΠC-φ (suc k) {d} {Γ} {A} {A'} B B' dc e {m} σ s (u , U) (r , R) =
    pairD {S = λ i → CS (suc k) (ext (suc k) Γ A') i} {A = λ i c' → DSk k X'₀ B'₀ i (decΣ k Γ A' i c')}
          {B = λ i c' b → ΠTh (suc k) (suc m) (GB i c' b)} reflᵉ p first
          (trG-tab {S = λ i → CS (suc k) (ext (suc k) Γ A') i} {T = λ i c' → DSk k X'₀ B'₀ i (decΣ k Γ A' i c')} GB reflᵉ p first
                   (λ τ → Rχ.φL σ c w₀ τ (ix {suc k} {suc m} {Rχ.QF σ c w₀} Wt τ))
           ∙ᶠ tab-cong {suc k} {suc m} {PR} _ (λ τ → ix {suc k} {suc m} {PR} YR τ) (λ τ → c-same (Lc τ) (Rc τ))
           ∙ᶠ tab-ix {suc k} {suc m} {PR} YR)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      A'₀ = fstᵉ A'
      B₀ = fstᵉ B
      B'₀ = fstᵉ B'
      d₀ = fstᵉ dc
      e₀ = fstᵉ e
      X₀ = ext k Γ₀ A₀
      X'₀ = ext k Γ₀ A'₀
      ΠT₀ = ΠT k Γ₀ A₀ B₀
      ΠT'₀ = ΠT k Γ₀ A'₀ B'₀
      χ = χm (suc k) {Γ = Γ} {A} {A'} dc
      ΠC₁ = ΠC (suc k) {Γ = Γ} {A} {A'} B B' dc e
      ΠC₀ = ΠC k {Γ = Γ₀} {A₀} {A'₀} B₀ B'₀ d₀ e₀
      module LΓ = LvlR (sndᵉ Γ)
      module Rχ = RxStep k (rx k) (φ k) (φ-nat k) χ B'
      module CSe = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = ext (suc k) Γ A} B (rx (suc k) χ B') e₀ (sndᵉ e)
      module CSΠ = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} (ΠT (suc k) Γ A B) (ΠT (suc k) Γ A' B') (fstᵉ ΠC₁) (sndᵉ ΠC₁)
      module CSd = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A A' d₀ (sndᵉ dc)
      s₀ = LΓ.dec σ s
      c : CS (suc k) (ext (suc k) Γ A) σ
      c = s , (r , R)
      p = χS (suc k) {Γ = Γ} {A} {A'} dc σ s (r , R)
      a₀ = app∗ k Γ₀ A₀ B₀ σ s₀ u r
      Q₀ = snd (app∗ (suc k) Γ A B σ s (u , U) (r , R))
      W = cvS (suc k) {Γ = ext (suc k) Γ A} {B} {rx (suc k) χ B'} e σ c (app∗ (suc k) Γ A B σ s (u , U) (r , R))
      w₀ = fst W
      Wt = snd W
      u'₀ = cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠC₀ σ s₀ u
      U' = tab {suc k} {suc m} {CSΠ.FB' σ s u'₀} (λ τ' → CSΠ.cvL σ s u τ' (ix {suc k} {suc m} {CSΠ.FA' σ s u} U τ'))
      r'₀ = cvS k {Γ = Γ₀} {A₀} {A'₀} d₀ σ s₀ r
      R' = tab {suc k} {suc m} {CSd.FB' σ s r'₀} (λ τ' → CSd.cvL σ s r τ' (ix {suc k} {suc m} {CSd.FA' σ s r} R τ'))
      GB : (i : Thᵉ (suc m) (suc d)) (c' : CS (suc k) (ext (suc k) Γ A') i) → DSk k X'₀ B'₀ i (decΣ k Γ A' i c')
         → Thᵉ (suc k) (suc m) → Set
      GB i c' b τ = sndᵉ B' (i ⊙ᵉ τ) (res k X'₀ i τ (decΣ k Γ A' i c')) (labΣ k Γ A' i c' τ) (dres k X'₀ B'₀ i τ (decΣ k Γ A' i c') b)
      PR = GB σ (s , (r'₀ , R')) (app∗ k Γ₀ A'₀ B'₀ σ s₀ u'₀ r'₀)
      YR = snd (app∗ (suc k) Γ A' B' σ s (u'₀ , U') (r'₀ , R'))
      Xφ = φ k (fstᵉ χ) B'₀ σ (pairCS k Γ₀ A₀ σ s₀ r) w₀
      first : trF {S = λ i → CS (suc k) (ext (suc k) Γ A') i} (λ i c' → DSk k X'₀ B'₀ i (decΣ k Γ A' i c')) reflᵉ p (Rχ.φ₁ σ c w₀)
              ≡ᶠ app∗ k Γ₀ A'₀ B'₀ σ s₀ u'₀ r'₀
      first = c-same
        (c-∘ (c-trF {S = λ i → CS (suc k) (ext (suc k) Γ A') i} (λ i c' → DSk k X'₀ B'₀ i (decΣ k Γ A' i c')) reflᵉ p (Rχ.φ₁ σ c w₀))
             (c-co _ Xφ))
        (c-eq (symᶠ (ΠC-φ k {Γ = Γ₀} {A₀} {A'₀} B₀ B'₀ d₀ e₀ σ s₀ u r))
              (c-trF {S = λ i → CS k X'₀ i} (λ i c' → DSk k X'₀ B'₀ i c') reflᵉ (χS k {Γ = Γ₀} {A₀} {A'₀} d₀ σ s₀ r) Xφ))
      -- The restricted face.
      s' : (τ : Thᵉ (suc k) (suc m)) → CS k Γ₀ (σ ⊙ᵉ τ)
      s' τ = res k Γ₀ σ τ s₀
      x' : (τ : Thᵉ (suc k) (suc m)) → LΓ.CL (σ ⊙ᵉ τ) (s' τ)
      x' τ = LΓ.lab σ s τ
      u₁ : (τ : Thᵉ (suc k) (suc m)) → DSk k Γ₀ ΠT₀ (σ ⊙ᵉ τ) (s' τ)
      u₁ τ = dres k Γ₀ ΠT₀ σ τ s₀ u
      r₁ : (τ : Thᵉ (suc k) (suc m)) → DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (s' τ)
      r₁ τ = dres k Γ₀ A₀ σ τ s₀ r
      Fτ : (τ : Thᵉ (suc k) (suc m)) → CSΠ.FA' σ s u τ
      Fτ τ = ix {suc k} {suc m} {CSΠ.FA' σ s u} U τ
      aτ : (τ : Thᵉ (suc k) (suc m)) → CSd.FA' σ s r τ
      aτ τ = ix {suc k} {suc m} {CSd.FA' σ s r} R τ
      u₁' : (τ : Thᵉ (suc k) (suc m)) → DSk k Γ₀ ΠT'₀ (σ ⊙ᵉ τ) (s' τ)
      u₁' τ = cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠC₀ (σ ⊙ᵉ τ) (s' τ) (u₁ τ)
      -- The left side.
      Lc : (τ : Thᵉ (suc k) (suc m)) → CoeOf _ _
      Lc τ =
        c-∘ (c-trG {S = λ i → CS (suc k) (ext (suc k) Γ A') i} {T = λ i c' → DSk k X'₀ B'₀ i (decΣ k Γ A' i c')}
                   {U = λ _ _ → ⊤} (λ i c' b _ → GB i c' b τ) reflᵉ p first
                   (trF⊤ {S = λ i → CS (suc k) (ext (suc k) Γ A') i} reflᵉ p)
                   (Rχ.φL σ c w₀ τ (ix {suc k} {suc m} {Rχ.QF σ c w₀} Wt τ)))
            (c-∘ (Rχ.φL-c σ c w₀ τ (ix {suc k} {suc m} {Rχ.QF σ c w₀} Wt τ))
                 (c-eq (ix-tab {suc k} {suc m} {CSe.FB' σ c w₀}
                               (λ τ' → CSe.cvL σ c a₀ τ' (ix {suc k} {suc m} {CSe.FA' σ c a₀} Q₀ τ')) τ)
                       (c-∘ (CSe.cvL-c σ c a₀ τ (ix {suc k} {suc m} {CSe.FA' σ c a₀} Q₀ τ))
                            (app∗L-c k Γ A B σ s u U r R τ))))
      -- The right side.
      Rc : (τ : Thᵉ (suc k) (suc m)) → CoeOf _ _
      Rc τ =
        c-∘ (app∗L-c k Γ A' B' σ s u'₀ U' r'₀ R' τ)
            (c-∘ (c-ap2 {X = CSΠ.FB' σ s u'₀ τ} {Y = CSd.FB' σ s r'₀ τ}
                        (λ Z Z' → appD k Γ₀ A'₀ (σ ⊙ᵉ τ) (s' τ)
                                       {ΠFam k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (dres k Γ₀ ΠT'₀ σ τ s₀ u'₀)}
                                       Z (dres k Γ₀ A'₀ σ τ s₀ r'₀) Z')
                        (symᶠ (ix-tab {suc k} {suc m} {CSΠ.FB' σ s u'₀}
                                      (λ τ' → CSΠ.cvL σ s u τ' (ix {suc k} {suc m} {CSΠ.FA' σ s u} U τ')) τ))
                        (symᶠ (ix-tab {suc k} {suc m} {CSd.FB' σ s r'₀}
                                      (λ τ' → CSd.cvL σ s r τ' (ix {suc k} {suc m} {CSd.FA' σ s r} R τ')) τ)))
                 (c-∘ (c-ap4 {U = DSk k Γ₀ ΠT'₀ (σ ⊙ᵉ τ) (s' τ)} {Q = DSk k Γ₀ A'₀ (σ ⊙ᵉ τ) (s' τ)}
                             {Fm = ΠF k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ)} {Al = sndᵉ A' (σ ⊙ᵉ τ) (s' τ) (x' τ)}
                             {R = λ u'' _ q'' a'' → ΠCod k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) u'' q'' a''}
                             (λ u'' g q'' a'' → appD k Γ₀ A'₀ (σ ⊙ᵉ τ) (s' τ) {ΠFam k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) u''} g q'' a'')
                             (cvS-nat k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠC₀ σ τ s₀ u) (cvS-nat k {Γ = Γ₀} {A₀} {A'₀} d₀ σ τ s₀ r)
                             (coeᶠ (ΠD-cv k {Γ = Γ₀} {A₀} {A'₀} d₀ (σ ⊙ᵉ τ) (s' τ)
                                          {ΠFam k Γ A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)} {ΠFam k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁' τ)}
                                          (ΠCH k B B' dc e (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)))
                                   (Fτ τ))
                             (coeᶠ (sndᵉ dc (σ ⊙ᵉ τ) (s' τ) (x' τ) (r₁ τ)) (aτ τ)))
                      (c-appΠP (sndᵉ dc (σ ⊙ᵉ τ) (s' τ) (x' τ) (r₁ τ))
                               {ΠCod k Γ A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ) (r₁ τ)}
                               {ΠCod k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁' τ) (cvS k {Γ = Γ₀} {A₀} {A'₀} d₀ (σ ⊙ᵉ τ) (s' τ) (r₁ τ))}
                               (ΠCc k B B' dc e (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ) (r₁ τ))
                               (appD-cv k {Γ = Γ₀} {A₀} {A'₀} d₀ (σ ⊙ᵉ τ) (s' τ)
                                        {ΠFam k Γ A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)} {ΠFam k Γ A' B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁' τ)}
                                        (ΠCH k B B' dc e (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)) (Fτ τ) (r₁ τ))
                               (aτ τ))))
