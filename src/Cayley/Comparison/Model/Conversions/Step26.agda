{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Π-types respect conversion of the codomain over a fixed domain; over
-- objects this is the conversion ΠoC.
--
--   ΠE B B′ e      ΠoC's general form: e : Cv B B′ over Γ ▷ A gives
--                  Cv (Π A B) (Π A B′).  Its label at a face is ΠD at a
--                  path of codomain families (funextᴺ, Conversions.Step07),
--                  pointwise Πcong reflᶠ of e's label path and the
--                  boundary lemma below (ΠEH, ΠEc);
--   ΠE-φ           the boundary lemma in app∗ form: e's action on an
--                  application is the application of the converted
--                  Π-boundary.  At suc: pairᶠ; each label by one c-same,
--                  both sides read as coercions of A's application at
--                  the restricted face (left: e's cvL, app∗L-c; right:
--                  app∗L-c, ix-tab, c-ap4 along cvS-nat, appD-ap and
--                  c-appΠP at reflᶠ);
--   appD-ap        appD along a path of codomain families.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step26 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; reflᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; ttᵉ)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab ; tab-ix)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; pairCS ; labΣ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; app∗ ; ΠD ; appD ; pairCL)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; cvS-nat ; module CvStep)
open import Cayley.Comparison.Model.Conversions.Step19 using (Πcong)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; app∗L-c)
open import Cayley.Comparison.Model.Conversions.Step07 using (funextᴺ)
open import Cayley.Comparison.Model.Conversions.Step25 using (ΠCod ; c-ap4 ; c-appΠP)

appD-ap : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
          {T T' : DSk k Γ A σ s → Set} (P : T ≡ᶠ T') (F : ΠD k Γ A σ s T) (q : DSk k Γ A σ s)
        → CoeOf (appD k Γ A σ s {T'} (coeᶠ (apᶠ (ΠD k Γ A σ s) P) F) q) (appD k Γ A σ s {T} F q)
appD-ap k Γ A σ s reflᶠ F q = cmk reflᶠ reflᶠ

mutual
  ΠE : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (B B' : DTw k (ext k Γ A))
     → Cv k (ext k Γ A) B B' → Cv k Γ (ΠT k Γ A B) (ΠT k Γ A B')

  ΠEc : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (B B' : DTw (suc k) (ext (suc k) Γ A))
        (e : Cv (suc k) (ext (suc k) Γ A) B B') (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
        (u : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s) (a : sndᵉ A σ s x q)
      → ΠCod k Γ A B σ s x u q a
        ≡ᶠ ΠCod k Γ A B' σ s x
                (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B')}
                     (ΠE k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e)) σ s u) q a

  ΠEH : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (B B' : DTw (suc k) (ext (suc k) Γ A))
        (e : Cv (suc k) (ext (suc k) Γ A) B B') (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
        (u : DSk k (fstᵉ Γ) (ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)) σ s) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s)
      → ΠFam k Γ A B σ s x u q
        ≡ᶠ ΠFam k Γ A B' σ s x
                (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B')}
                     (ΠE k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e)) σ s u) q

  ΠE-φ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (B B' : DTw k (ext k Γ A)) (e : Cv k (ext k Γ A) B B') {m : ℕᵉ}
         (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (u : DSk k Γ (ΠT k Γ A B) σ s) (r : DSk k Γ A σ s)
       → cvS k {Γ = ext k Γ A} {B} {B'} e σ (pairCS k Γ A σ s r) (app∗ k Γ A B σ s u r)
         ≡ᶠ app∗ k Γ A B' σ s (cvS k {Γ = Γ} {ΠT k Γ A B} {ΠT k Γ A B'} (ΠE k {Γ = Γ} {A} B B' e) σ s u) r

  ΠE zero    B B' e = ttᵉ
  ΠE (suc k) {Γ = Γ} {A} B B' e = ΠE k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e) ,ᵉ
    (λ σ s x u → apᶠ (ΠD k (fstᵉ Γ) (fstᵉ A) σ s)
                     (funextᴺ {f = ΠFam k Γ A B σ s x u}
                              {g = ΠFam k Γ A B' σ s x
                                        (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B')}
                                             (ΠE k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e)) σ s u)}
                              (ΠEH k B B' e σ s x u)))

  ΠEH k {Γ = Γ} {A} B B' e σ s x u q =
    Πcong reflᶠ {ΠCod k Γ A B σ s x u q}
          {ΠCod k Γ A B' σ s x
                (cvS k {Γ = fstᵉ Γ} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B)} {ΠT k (fstᵉ Γ) (fstᵉ A) (fstᵉ B')}
                     (ΠE k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e)) σ s u) q}
          (ΠEc k B B' e σ s x u q)

  ΠEc k {Γ = Γ} {A} B B' e σ s x u q a =
    sndᵉ e σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a) (app∗ k (fstᵉ Γ) (fstᵉ A) (fstᵉ B) σ s u q)
    ∙ᶠ apᶠ (sndᵉ B' σ (pairCS k (fstᵉ Γ) (fstᵉ A) σ s q) (pairCL k Γ A σ s q x a))
           (ΠE-φ k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e) σ s u q)

  ΠE-φ zero    B B' e σ s u r = reflᶠ
  ΠE-φ (suc k) {d} {Γ} {A} B B' e {m} σ s (u , U) (r , R) =
    pairᶠ {B = λ b → ΠTh (suc k) (suc m) (GB b)} first
          (coe-tab GB first (λ τ → CSe.cvL σ c a₀ τ (ix {suc k} {suc m} {CSe.FA' σ c a₀} Q₀ τ))
           ∙ᶠ tab-cong {suc k} {suc m} {PR} _ (λ τ → ix {suc k} {suc m} {PR} YR τ) (λ τ → c-same (Lc τ) (Rc τ))
           ∙ᶠ tab-ix {suc k} {suc m} {PR} YR)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      B₀ = fstᵉ B
      B'₀ = fstᵉ B'
      e₀ = fstᵉ e
      X₀ = ext k Γ₀ A₀
      ΠT₀ = ΠT k Γ₀ A₀ B₀
      ΠT'₀ = ΠT k Γ₀ A₀ B'₀
      ΠE₁ = ΠE (suc k) {Γ = Γ} {A} B B' e
      ΠE₀ = ΠE k {Γ = Γ₀} {A₀} B₀ B'₀ e₀
      module LΓ = LvlR (sndᵉ Γ)
      module CSe = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = ext (suc k) Γ A} B B' e₀ (sndᵉ e)
      module CSΠ = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} (ΠT (suc k) Γ A B) (ΠT (suc k) Γ A B') (fstᵉ ΠE₁) (sndᵉ ΠE₁)
      s₀ = LΓ.dec σ s
      c : CS (suc k) (ext (suc k) Γ A) σ
      c = s , (r , R)
      c₀ = pairCS k Γ₀ A₀ σ s₀ r
      a₀ = app∗ k Γ₀ A₀ B₀ σ s₀ u r
      Q₀ = snd (app∗ (suc k) Γ A B σ s (u , U) (r , R))
      u'₀ = cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠE₀ σ s₀ u
      U' = tab {suc k} {suc m} {CSΠ.FB' σ s u'₀} (λ τ' → CSΠ.cvL σ s u τ' (ix {suc k} {suc m} {CSΠ.FA' σ s u} U τ'))
      GB : DSk k X₀ B'₀ σ c₀ → Thᵉ (suc k) (suc m) → Set
      GB b τ = sndᵉ B' (σ ⊙ᵉ τ) (res k X₀ σ τ c₀) (labΣ k Γ A σ c τ) (dres k X₀ B'₀ σ τ c₀ b)
      PR = GB (app∗ k Γ₀ A₀ B'₀ σ s₀ u'₀ r)
      YR = snd (app∗ (suc k) Γ A B' σ s (u'₀ , U') (r , R))
      first : cvS k {Γ = X₀} {B₀} {B'₀} e₀ σ c₀ a₀ ≡ᶠ app∗ k Γ₀ A₀ B'₀ σ s₀ u'₀ r
      first = ΠE-φ k {Γ = Γ₀} {A₀} B₀ B'₀ e₀ σ s₀ u r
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
      aτ : (τ : Thᵉ (suc k) (suc m)) → sndᵉ A (σ ⊙ᵉ τ) (s' τ) (x' τ) (r₁ τ)
      aτ τ = ix {suc k} {suc m} {λ τ' → sndᵉ A (σ ⊙ᵉ τ') (s' τ') (x' τ') (r₁ τ')} R τ
      u₁' : (τ : Thᵉ (suc k) (suc m)) → DSk k Γ₀ ΠT'₀ (σ ⊙ᵉ τ) (s' τ)
      u₁' τ = cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠE₀ (σ ⊙ᵉ τ) (s' τ) (u₁ τ)
      -- The left side.
      Lc : (τ : Thᵉ (suc k) (suc m)) → CoeOf _ _
      Lc τ =
        c-∘ (c-co (apᶠ (λ b → GB b τ) first) (CSe.cvL σ c a₀ τ (ix {suc k} {suc m} {CSe.FA' σ c a₀} Q₀ τ)))
            (c-∘ (CSe.cvL-c σ c a₀ τ (ix {suc k} {suc m} {CSe.FA' σ c a₀} Q₀ τ))
                 (app∗L-c k Γ A B σ s u U r R τ))
      -- The right side.
      Rc : (τ : Thᵉ (suc k) (suc m)) → CoeOf _ _
      Rc τ =
        c-∘ (app∗L-c k Γ A B' σ s u'₀ U' r R τ)
            (c-∘ (c-eq (apᶠ (λ Z → appD k Γ₀ A₀ (σ ⊙ᵉ τ) (s' τ)
                                        {ΠFam k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (dres k Γ₀ ΠT'₀ σ τ s₀ u'₀)}
                                        Z (r₁ τ) (aτ τ))
                            (ix-tab {suc k} {suc m} {CSΠ.FB' σ s u'₀}
                                    (λ τ' → CSΠ.cvL σ s u τ' (ix {suc k} {suc m} {CSΠ.FA' σ s u} U τ')) τ))
                       (cmk reflᶠ reflᶠ))
                 (c-∘ (c-ap4 {U = DSk k Γ₀ ΠT'₀ (σ ⊙ᵉ τ) (s' τ)} {Q = DSk k Γ₀ A₀ (σ ⊙ᵉ τ) (s' τ)}
                             {Fm = ΠF k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ)} {Al = sndᵉ A (σ ⊙ᵉ τ) (s' τ) (x' τ)}
                             {R = λ u'' _ q'' a'' → ΠCod k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ) u'' q'' a''}
                             (λ u'' g q'' a'' → appD k Γ₀ A₀ (σ ⊙ᵉ τ) (s' τ) {ΠFam k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ) u''} g q'' a'')
                             (cvS-nat k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠE₀ σ τ s₀ u) reflᶠ
                             (coeᶠ (sndᵉ ΠE₁ (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)) (Fτ τ)) (aτ τ))
                      (c-appΠP reflᶠ {ΠCod k Γ A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ) (r₁ τ)}
                               {ΠCod k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁' τ) (r₁ τ)}
                               (ΠEc k B B' e (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ) (r₁ τ))
                               (appD-ap k Γ₀ A₀ (σ ⊙ᵉ τ) (s' τ)
                                        {ΠFam k Γ A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)} {ΠFam k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁' τ)}
                                        (funextᴺ {f = ΠFam k Γ A B (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)}
                                                 {g = ΠFam k Γ A B' (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁' τ)}
                                                 (ΠEH k B B' e (σ ⊙ᵉ τ) (s' τ) (x' τ) (u₁ τ)))
                                        (Fτ τ) (r₁ τ))
                               (aτ τ))))
