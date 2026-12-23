{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- λ-abstraction commutes with substitution, the conversion lam[], and its
-- inverse with conversion of the codomain.
--
--   lamSub         lam[] : (lam t) [f] ≈t coe e′ (lam (t [f ↑])), for any
--                  e′ with sym≈ Π[]'s ends.  Derived, with no label work:
--                  η (lam-unlam) at coe Π[] ((lam t) [f]), unlam[]
--                  (Conversions.Step27) at lam t, β (unlam-lam) under [f ↑]
--                  (txC), lamC, and teqH-flip;
--   UE, unlamΠE    unlam (coe (ΠE e) s) ≈t coe e (unlam s), so
--                  unlamo-ΠoC at O [!]: one c-same per label, the left
--                  through appD-ap (ΠE's label) and c-appΠP at reflᶠ,
--                  the right through coeTc.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step29 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; c-same ; CMap ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (upm)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; appD ; pairCL)
open import Cayley.Comparison.Model.Lambda using (lam ; unlam ; unlamLp)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT ; coeT-dsk)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (txC ; teqH-flip)
open import Cayley.Comparison.Model.Conversions.Step07 using (funextᴺ ; unlam-lam ; lam-unlam)
open import Cayley.Comparison.Model.Conversions.Step28 using (lamC)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; ΠSub)
open import Cayley.Comparison.Model.Conversions.Step25 using (ΠCod ; c-appΠP)
open import Cayley.Comparison.Model.Conversions.Step26 using (ΠE ; ΠEc ; ΠEH ; appD-ap)
open import Cayley.Comparison.Model.Conversions.Step27 using (c-dap4 ; unlamSub)

------------------------------------------------------------------------
-- lam[].

lamSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (B : DTw k (ext k Γ A))
         (e' : Cv k Δ (ΠT k Δ (rx k f A) (rx k (upm k f A) B)) (rx k f (ΠT k Γ A B))) (t : DSec k (ext k Γ A) B)
       → Teq k {Γ = Δ} {rx k f (ΠT k Γ A B)} (tx k f (ΠT k Γ A B) (lam k Γ A B t))
              (coeT k {Γ = Δ} {ΠT k Δ (rx k f A) (rx k (upm k f A) B)} {rx k f (ΠT k Γ A B)} e'
                    (lam k Δ (rx k f A) (rx k (upm k f A) B) (tx k (upm k f A) B t)))
lamSub k {Δ = Δ} {Γ} f A B e' t =
  teqH-flip k {Γ = Δ} {rx k f Π} {ΠT k Δ A' B'} (ΠSub k f A B) e' {X} {lam k Δ A' B' tu}
    (teq-trans k {Γ = Δ} {ΠT k Δ A' B'} (teq-sym k {Γ = Δ} {ΠT k Δ A' B'} (lam-unlam k Δ A' B' Y))
       (lamC k Δ A' B'
          (teq-trans k {Γ = ext k Δ A'} {B'}
             (teq-sym k {Γ = ext k Δ A'} {B'} (unlamSub k f A B (ΠSub k f A B) (lam k Γ A B t)))
             (txC k (upm k f A) B (unlam-lam k Γ A B t)))))
  where
    Π = ΠT k Γ A B
    A' = rx k f A
    B' = rx k (upm k f A) B
    X = tx k f Π (lam k Γ A B t)
    Y = coeT k {Γ = Δ} {rx k f Π} {ΠT k Δ A' B'} (ΠSub k f A B) X
    tu = tx k (upm k f A) B t

------------------------------------------------------------------------
-- unlam (coe (ΠE e) s) ≈t coe e (unlam s).

module UE (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (B B' : DTw k (ext k Γ A)) (e : Cv k (ext k Γ A) B B')
          (S : DSec k Γ (ΠT k Γ A B)) where
  L : DSec k (ext k Γ A) B'
  L = unlam k Γ A B' (coeT k {Γ = Γ} {ΠT k Γ A B} {ΠT k Γ A B'} (ΠE k {Γ = Γ} {A} B B' e) S)
  R : DSec k (ext k Γ A) B'
  R = coeT k {Γ = ext k Γ A} {B} {B'} e (unlam k Γ A B S)

module UEL (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (B B' : DTw (suc k) (ext (suc k) Γ A))
           (e : Cv (suc k) (ext (suc k) Γ A) B B') (S : DSec (suc k) Γ (ΠT (suc k) Γ A B))
           (σ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ) (q : DSk k (fstᵉ Γ) (fstᵉ A) σ s₀)
           (x : LvlR.CL (sndᵉ Γ) σ s₀) (a : sndᵉ A σ s₀ x q) where

  open UE (suc k) {Γ = Γ} {A} B B' e S
  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  ΠT₀ = ΠT k Γ₀ A₀ (fstᵉ B)
  ΠT'₀ = ΠT k Γ₀ A₀ (fstᵉ B')
  ΠE₀ = ΠE k {Γ = Γ₀} {A₀} (fstᵉ B) (fstᵉ B') (fstᵉ e)
  S' = coeT (suc k) {Γ = Γ} {ΠT (suc k) Γ A B} {ΠT (suc k) Γ A B'} (ΠE (suc k) {Γ = Γ} {A} B B' e) S
  u₀ : DSk k Γ₀ ΠT₀ σ s₀
  u₀ = dsk k Γ₀ ΠT₀ (fstᵉ S) σ s₀
  u₁ : DSk k Γ₀ ΠT'₀ σ s₀
  u₁ = cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠE₀ σ s₀ u₀
  G : ΠF k Γ A B σ s₀ x u₀
  G = sndᵉ S σ s₀ x
  P = funextᴺ {f = ΠFam k Γ A B σ s₀ x u₀} {g = ΠFam k Γ A B' σ s₀ x u₁} (ΠEH k B B' e σ s₀ x u₀)
  W = appD k Γ₀ A₀ σ s₀ {ΠFam k Γ A B σ s₀ x u₀} G q a

  Lc : CoeOf (sndᵉ L σ (pairCS k Γ₀ A₀ σ s₀ q) (pairCL k Γ A σ s₀ q x a)) W
  Lc =
    c-∘ (unlamLp k Γ A B' S' σ s₀ q x a)
        (c-∘ (c-dap4 (λ u g q' a' → appD k Γ₀ A₀ σ s₀ {ΠFam k Γ A B' σ s₀ x u} g q' a')
                     (coeT-dsk k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠE₀ (fstᵉ S) σ s₀) (c-co _ _) reflᶠ (cmk reflᶠ reflᶠ))
             (c-appΠP reflᶠ {ΠCod k Γ A B σ s₀ x u₀ q} {ΠCod k Γ A B' σ s₀ x u₁ q} (ΠEc k B B' e σ s₀ x u₀ q)
                      (appD-ap k Γ₀ A₀ σ s₀ {ΠFam k Γ A B σ s₀ x u₀} {ΠFam k Γ A B' σ s₀ x u₁} P G q) a))

  Rc : CoeOf (sndᵉ R σ (pairCS k Γ₀ A₀ σ s₀ q) (pairCL k Γ A σ s₀ q x a)) W
  Rc = c-∘ (coeTc k {Γ = ext (suc k) Γ A} {B} {B'} e (unlam (suc k) Γ A B S) σ (pairCS k Γ₀ A₀ σ s₀ q) (pairCL k Γ A σ s₀ q x a))
           (unlamLp k Γ A B S σ s₀ q x a)

unlamΠEL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (B B' : DTw (suc k) (ext (suc k) Γ A))
           (e : Cv (suc k) (ext (suc k) Γ A) B B') (S : DSec (suc k) Γ (ΠT (suc k) Γ A B)) (σ : Thᵉ (suc k) (suc d))
           (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
         → CoeOf (sndᵉ (UE.R (suc k) {Γ = Γ} {A} B B' e S) σ c y) (sndᵉ (UE.L (suc k) {Γ = Γ} {A} B B' e S) σ c y)
unlamΠEL zero    B B' e S σ c y =
  c-∘ (UEL.Rc zero B B' e S σ tt tt (fst y) (snd y)) (c-inv (UEL.Lc zero B B' e S σ tt tt (fst y) (snd y)))
unlamΠEL (suc k) B B' e S σ c y =
  c-∘ (UEL.Rc (suc k) B B' e S σ (fst c) (snd c) (fst y) (snd y))
      (c-inv (UEL.Lc (suc k) B B' e S σ (fst c) (snd c) (fst y) (snd y)))

unlamΠE : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A : DTw k Γ} (B B' : DTw k (ext k Γ A)) (e : Cv k (ext k Γ A) B B')
          (S : DSec k Γ (ΠT k Γ A B))
        → Teq k {Γ = ext k Γ A} {B'} (UE.L k {Γ = Γ} {A} B B' e S) (UE.R k {Γ = Γ} {A} B B' e S)
unlamΠE zero    B B' e S = record {}
unlamΠE (suc k) {Γ = Γ} {A} B B' e S =
  unlamΠE k {Γ = fstᵉ Γ} {fstᵉ A} (fstᵉ B) (fstᵉ B') (fstᵉ e) (fstᵉ S) ,ᵉ
  (λ σ c y → c-same (c-co _ _) (unlamΠEL k B B' e S σ c y))
