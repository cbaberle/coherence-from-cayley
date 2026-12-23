{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The inverse of λ-abstraction commutes with conversion of the Π-type and
-- with substitution, the conversions unlam-ΠC and unlam[].
--
-- Rules between terms need no boundary lemma: each is one comparison per
-- label, with both sides read as coercions of the source term's label
-- applied at one boundary and one label.  The labels are stated over pairs,
-- and split by cases on the level only to take the extended closure apart.
--
--   c-dap4         a function of four arguments (boundary, function,
--                  point, label) at related arguments, the second and
--                  fourth coercions of each other;
--   UC, unlamΠC    unlam-ΠC : unlam (coe (ΠC d e) s) ≈t
--                  coe e′ ((unlam s) [ ⟨ wk , coe ([]≈ (sym≈ d)) vz ⟩ ]):
--                  left through appD-cv (ΠC's label) and c-appΠP, right
--                  through coeTc, txc, and c-sec along χS, χL;
--   US, unlamSub   unlam[] : (unlam t) [f ↑] ≈t unlam (coe e (t [f])), for
--                  any e with Π[]'s ends: right through appD-rx (ΠSub's
--                  label, by c-same against any e) and c-appΠP; left
--                  through txc and c-sec along up-S, upPair.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step27 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (trG≡ ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; pairCS ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; LvlM ; CMap ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk)
open import Cayley.Comparison.Model.MapComposition using (upm ; up-S)
open import Cayley.Comparison.Model.BasedPaths using (c-sec)
open import Cayley.Comparison.Model.Pi using (ΠT ; ΠF ; appD ; pairCL)
open import Cayley.Comparison.Model.Lambda using (unlam ; unlamL ; unlamLp)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT ; coeT-dsk ; cv-sym ; cvS-sym)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq)
open import Cayley.Comparison.Model.Conversions.Step03 using (cvS-irr)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc ; txc)
open import Cayley.Comparison.Model.Conversions.Step19 using (ΠD-rx ; appD-rx ; appD-cv)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠFam ; ΠSub ; TΔ ; ΠSubH ; ΠSub-φ ; upPair ; coe-sym-inv)
open import Cayley.Comparison.Model.Conversions.Step25 using (ΠCod ; c-appΠP ; χm ; χS ; χL ; ΠC ; ΠCc ; ΠCH)

------------------------------------------------------------------------
-- Generic lemmas.

private
  dap-h : {U Q : Set} {Fm : U → Set} {Al : Q → Set} {R : (u : U) → Fm u → (q : Q) → Al q → Set}
          (h : (u : U) (g : Fm u) (q : Q) (a : Al q) → R u g q a) (u : U) (q : Q) {g g' : Fm u} (pg : g' ≡ᶠ g)
          {a a' : Al q} (pa : a' ≡ᶠ a) → CoeOf (h u g' q a') (h u g q a)
  dap-h h u q reflᶠ reflᶠ = cmk reflᶠ reflᶠ

c-dap4 : {U Q : Set} {Fm : U → Set} {Al : Q → Set} {R : (u : U) → Fm u → (q : Q) → Al q → Set}
         (h : (u : U) (g : Fm u) (q : Q) (a : Al q) → R u g q a) {u u' : U} (pu : u ≡ᶠ u') {g : Fm u} {g' : Fm u'}
       → CoeOf g' g → {q q' : Q} (pq : q ≡ᶠ q') {a : Al q} {a' : Al q'} → CoeOf a' a → CoeOf (h u' g' q' a') (h u g q a)
c-dap4 h {u} reflᶠ cg {q} reflᶠ ca = dap-h h u q (c-same cg (cmk reflᶠ reflᶠ)) (c-same ca (cmk reflᶠ reflᶠ))

------------------------------------------------------------------------
-- unlam-ΠC.

module UC (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (B : DTw k (ext k Γ A)) (B' : DTw k (ext k Γ A'))
          (dc : Cv k Γ A A') (e : Cv k (ext k Γ A) B (rx k (χm k {Γ = Γ} {A} {A'} dc) B'))
          (e' : Cv k (ext k Γ A') (rx k (χm k {Γ = Γ} {A'} {A} (cv-sym k {Γ = Γ} {A} {A'} dc)) B) B')
          (S : DSec k Γ (ΠT k Γ A B)) where
  ψ : CMap k (ext k Γ A') (ext k Γ A)
  ψ = χm k {Γ = Γ} {A'} {A} (cv-sym k {Γ = Γ} {A} {A'} dc)
  S' : DSec k Γ (ΠT k Γ A' B')
  S' = coeT k {Γ = Γ} {ΠT k Γ A B} {ΠT k Γ A' B'} (ΠC k {Γ = Γ} {A} {A'} B B' dc e) S
  L : DSec k (ext k Γ A') B'
  L = unlam k Γ A' B' S'
  R : DSec k (ext k Γ A') B'
  R = coeT k {Γ = ext k Γ A'} {rx k ψ B} {B'} e' (tx k ψ B (unlam k Γ A B S))

module UCL (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A A' : DTw (suc k) Γ} (B : DTw (suc k) (ext (suc k) Γ A))
           (B' : DTw (suc k) (ext (suc k) Γ A')) (dc : Cv (suc k) Γ A A')
           (e : Cv (suc k) (ext (suc k) Γ A) B (rx (suc k) (χm (suc k) {Γ = Γ} {A} {A'} dc) B'))
           (e' : Cv (suc k) (ext (suc k) Γ A') (rx (suc k) (χm (suc k) {Γ = Γ} {A'} {A} (cv-sym (suc k) {Γ = Γ} {A} {A'} dc)) B) B')
           (S : DSec (suc k) Γ (ΠT (suc k) Γ A B))
           (σ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Γ) σ) (q' : DSk k (fstᵉ Γ) (fstᵉ A') σ s₀)
           (x : LvlR.CL (sndᵉ Γ) σ s₀) (a' : sndᵉ A' σ s₀ x q') where

  open UC (suc k) {Γ = Γ} {A} {A'} B B' dc e e' S
  Γ₀ = fstᵉ Γ
  A₀ = fstᵉ A
  A'₀ = fstᵉ A'
  B₀ = fstᵉ B
  B'₀ = fstᵉ B'
  d₀ = fstᵉ dc
  e₀ = fstᵉ e
  ΠT₀ = ΠT k Γ₀ A₀ B₀
  ΠT'₀ = ΠT k Γ₀ A'₀ B'₀
  ΠC₀ = ΠC k {Γ = Γ₀} {A₀} {A'₀} B₀ B'₀ d₀ e₀
  q* : DSk k Γ₀ A₀ σ s₀
  q* = cvS k {Γ = Γ₀} {A'₀} {A₀} (cv-sym k {Γ = Γ₀} {A₀} {A'₀} d₀) σ s₀ q'
  z* : sndᵉ A σ s₀ x q*
  z* = coeᶠ (sndᵉ (cv-sym (suc k) {Γ = Γ} {A} {A'} dc) σ s₀ x q') a'
  u₀ : DSk k Γ₀ ΠT₀ σ s₀
  u₀ = dsk k Γ₀ ΠT₀ (fstᵉ S) σ s₀
  G : ΠF k Γ A B σ s₀ x u₀
  G = sndᵉ S σ s₀ x
  W = appD k Γ₀ A₀ σ s₀ {ΠFam k Γ A B σ s₀ x u₀} G q* z*

  Lc : CoeOf (sndᵉ L σ (pairCS k Γ₀ A'₀ σ s₀ q') (pairCL k Γ A' σ s₀ q' x a')) W
  Lc =
    c-∘ (unlamLp k Γ A' B' S' σ s₀ q' x a')
        (c-∘ (c-dap4 (λ u g q a → appD k Γ₀ A'₀ σ s₀ {ΠFam k Γ A' B' σ s₀ x u} g q a)
                     (coeT-dsk k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠC₀ (fstᵉ S) σ s₀) (c-co _ _)
                     (cvS-sym k {Γ = Γ₀} {A₀} {A'₀} d₀ σ s₀ q')
                     (c-inv (c-∘ (c-co (sndᵉ dc σ s₀ x q*) z*) (c-co _ a'))))
             (c-appΠP (sndᵉ dc σ s₀ x q*) {ΠCod k Γ A B σ s₀ x u₀ q*}
                      {ΠCod k Γ A' B' σ s₀ x (cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠC₀ σ s₀ u₀) (cvS k {Γ = Γ₀} {A₀} {A'₀} d₀ σ s₀ q*)}
                      (ΠCc k B B' dc e σ s₀ x u₀ q*)
                      (appD-cv k {Γ = Γ₀} {A₀} {A'₀} d₀ σ s₀ {ΠFam k Γ A B σ s₀ x u₀}
                               {ΠFam k Γ A' B' σ s₀ x (cvS k {Γ = Γ₀} {ΠT₀} {ΠT'₀} ΠC₀ σ s₀ u₀)}
                               (ΠCH k B B' dc e σ s₀ x u₀) G q*)
                      z*))

  Rc : CoeOf (sndᵉ R σ (pairCS k Γ₀ A'₀ σ s₀ q') (pairCL k Γ A' σ s₀ q' x a')) W
  Rc =
    c-∘ (coeTc k {Γ = ext (suc k) Γ A'} {rx (suc k) ψ B} {B'} e' (tx (suc k) ψ B (unlam (suc k) Γ A B S)) σ c y)
        (c-∘ (txc k ψ B (unlam (suc k) Γ A B S) σ c y)
             (c-∘ (c-inv (c-sec {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c' → CLΣ k Γ A i c'}
                                (λ i c' y' → sndᵉ B i c' y' (dsk k (ext k Γ₀ A₀) B₀ (unlam k Γ₀ A₀ B₀ (fstᵉ S)) i c'))
                                (unlamL k Γ A B S) reflᵉ
                                (χS k {Γ = Γ₀} {A'₀} {A₀} (cv-sym k {Γ = Γ₀} {A₀} {A'₀} d₀) σ s₀ q')
                                (χL k {Γ = Γ} {A'} {A} (cv-sym (suc k) {Γ = Γ} {A} {A'} dc) σ s₀ q' x a')))
                  (unlamLp k Γ A B S σ s₀ q* x z*)))
    where
      c = pairCS k Γ₀ A'₀ σ s₀ q'
      y = pairCL k Γ A' σ s₀ q' x a'

unlamΠCL : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw (suc k) d} {A A' : DTw (suc k) Γ} (B : DTw (suc k) (ext (suc k) Γ A))
           (B' : DTw (suc k) (ext (suc k) Γ A')) (dc : Cv (suc k) Γ A A')
           (e : Cv (suc k) (ext (suc k) Γ A) B (rx (suc k) (χm (suc k) {Γ = Γ} {A} {A'} dc) B'))
           (e' : Cv (suc k) (ext (suc k) Γ A') (rx (suc k) (χm (suc k) {Γ = Γ} {A'} {A} (cv-sym (suc k) {Γ = Γ} {A} {A'} dc)) B) B')
           (S : DSec (suc k) Γ (ΠT (suc k) Γ A B)) (σ : Thᵉ (suc k) (suc d))
           (c : CS k (ext k (fstᵉ Γ) (fstᵉ A')) σ) (y : CLΣ k Γ A' σ c)
         → CoeOf (sndᵉ (UC.R (suc k) {Γ = Γ} {A} {A'} B B' dc e e' S) σ c y)
                 (sndᵉ (UC.L (suc k) {Γ = Γ} {A} {A'} B B' dc e e' S) σ c y)
unlamΠCL zero    B B' dc e e' S σ c y =
  c-∘ (UCL.Rc zero B B' dc e e' S σ tt tt (fst y) (snd y)) (c-inv (UCL.Lc zero B B' dc e e' S σ tt tt (fst y) (snd y)))
unlamΠCL (suc k) B B' dc e e' S σ c y =
  c-∘ (UCL.Rc (suc k) B B' dc e e' S σ (fst c) (snd c) (fst y) (snd y))
      (c-inv (UCL.Lc (suc k) B B' dc e e' S σ (fst c) (snd c) (fst y) (snd y)))

unlamΠC : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (B : DTw k (ext k Γ A)) (B' : DTw k (ext k Γ A'))
          (dc : Cv k Γ A A') (e : Cv k (ext k Γ A) B (rx k (χm k {Γ = Γ} {A} {A'} dc) B'))
          (e' : Cv k (ext k Γ A') (rx k (χm k {Γ = Γ} {A'} {A} (cv-sym k {Γ = Γ} {A} {A'} dc)) B) B')
          (S : DSec k Γ (ΠT k Γ A B))
        → Teq k {Γ = ext k Γ A'} {B'} (UC.L k {Γ = Γ} {A} {A'} B B' dc e e' S) (UC.R k {Γ = Γ} {A} {A'} B B' dc e e' S)
unlamΠC zero    B B' dc e e' S = record {}
unlamΠC (suc k) {Γ = Γ} {A} {A'} B B' dc e e' S =
  unlamΠC k {Γ = fstᵉ Γ} {fstᵉ A} {fstᵉ A'} (fstᵉ B) (fstᵉ B') (fstᵉ dc) (fstᵉ e) (fstᵉ e') (fstᵉ S) ,ᵉ
  (λ σ c y → c-same (c-co _ _) (unlamΠCL k B B' dc e e' S σ c y))

------------------------------------------------------------------------
-- unlam[].

module US (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (B : DTw k (ext k Γ A))
          (e : Cv k Δ (rx k f (ΠT k Γ A B)) (ΠT k Δ (rx k f A) (rx k (upm k f A) B))) (S : DSec k Γ (ΠT k Γ A B)) where
  L : DSec k (ext k Δ (rx k f A)) (rx k (upm k f A) B)
  L = tx k (upm k f A) B (unlam k Γ A B S)
  R : DSec k (ext k Δ (rx k f A)) (rx k (upm k f A) B)
  R = unlam k Δ (rx k f A) (rx k (upm k f A) B)
            (coeT k {Γ = Δ} {rx k f (ΠT k Γ A B)} {ΠT k Δ (rx k f A) (rx k (upm k f A) B)} e (tx k f (ΠT k Γ A B) S))

module USL (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
           (e : Cv (suc k) Δ (rx (suc k) f (ΠT (suc k) Γ A B)) (ΠT (suc k) Δ (rx (suc k) f A) (rx (suc k) (upm (suc k) f A) B)))
           (S : DSec (suc k) Γ (ΠT (suc k) Γ A B))
           (σ : Thᵉ (suc k) (suc d)) (s₀ : CS k (fstᵉ Δ) σ) (r : DSk k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) σ s₀)
           (x : LvlR.CL (sndᵉ Δ) σ s₀) (a : sndᵉ (rx (suc k) f A) σ s₀ x r) where

  open US (suc k) {Δ = Δ} {Γ} f A B e S
  Δ₀ = fstᵉ Δ
  Γ₀ = fstᵉ Γ
  f₀ = fstᵉ f
  A₀ = fstᵉ A
  B₀ = fstᵉ B
  ΠT₀ = ΠT k Γ₀ A₀ B₀
  A' = rx (suc k) f A
  B' = rx (suc k) (upm (suc k) f A) B
  A'₀ = rx k f₀ A₀
  B'₀ = rx k (upm k f₀ A₀) B₀
  ΠT'₀ = ΠT k Δ₀ A'₀ B'₀
  ΠSub₀ = ΠSub k f₀ A₀ B₀
  fs = cmS k f₀ σ s₀
  mx = LvlM.mL (sndᵉ f) σ s₀ x
  Tf = tx (suc k) f (ΠT (suc k) Γ A B) S
  T' = coeT (suc k) {Γ = Δ} {rx (suc k) f (ΠT (suc k) Γ A B)} {ΠT (suc k) Δ A' B'} e Tf
  u : DSk k Δ₀ (rx k f₀ ΠT₀) σ s₀
  u = dsk k Δ₀ (rx k f₀ ΠT₀) (fstᵉ Tf) σ s₀
  u' : DSk k Δ₀ ΠT'₀ σ s₀
  u' = cvS k {Γ = Δ₀} {rx k f₀ ΠT₀} {ΠT'₀} ΠSub₀ σ s₀ u
  G : ΠF k Γ A B σ fs mx (dsk k Γ₀ ΠT₀ (fstᵉ S) σ fs)
  G = sndᵉ S σ fs mx
  G'' : ΠF k Γ A B σ fs mx (φ k f₀ ΠT₀ σ s₀ u)
  G'' = sndᵉ Tf σ s₀ x
  PDR = ΠD-rx k f₀ A₀ σ s₀ {TΔ k f A B σ s₀ x u} {ΠFam k Γ A B σ fs mx (φ k f₀ ΠT₀ σ s₀ u)} (ΠSubH k f A B σ s₀ x u)
  W = appD k Γ₀ A₀ σ fs {ΠFam k Γ A B σ fs mx (dsk k Γ₀ ΠT₀ (fstᵉ S) σ fs)} G (φ k f₀ A₀ σ s₀ r) a

  Lc : CoeOf (sndᵉ L σ (pairCS k Δ₀ A'₀ σ s₀ r) (pairCL k Δ A' σ s₀ r x a)) W
  Lc =
    c-∘ (txc k (upm (suc k) f A) B (unlam (suc k) Γ A B S) σ (pairCS k Δ₀ A'₀ σ s₀ r) (pairCL k Δ A' σ s₀ r x a))
        (c-∘ (c-inv (c-sec {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c' → CLΣ k Γ A i c'}
                           (λ i c' y' → sndᵉ B i c' y' (dsk k (ext k Γ₀ A₀) B₀ (unlam k Γ₀ A₀ B₀ (fstᵉ S)) i c'))
                           (unlamL k Γ A B S) reflᵉ (up-S k f₀ A₀ σ s₀ r) (upPair k f A σ s₀ r x a)))
             (unlamLp k Γ A B S σ fs (φ k f₀ A₀ σ s₀ r) mx a))

  Rc : CoeOf (sndᵉ R σ (pairCS k Δ₀ A'₀ σ s₀ r) (pairCL k Δ A' σ s₀ r x a)) W
  Rc =
    c-∘ (unlamLp k Δ A' B' T' σ s₀ r x a)
        (c-∘ (c-dap4 (λ u₂ g q a₂ → appD k Δ₀ A'₀ σ s₀ {ΠFam k Δ A' B' σ s₀ x u₂} g q a₂)
                     (cvS-irr k {Γ = Δ₀} {rx k f₀ ΠT₀} {ΠT'₀} ΠSub₀ (fstᵉ e) σ s₀ u
                      ∙ᶠ coeT-dsk k {Γ = Δ₀} {rx k f₀ ΠT₀} {ΠT'₀} (fstᵉ e) (fstᵉ Tf) σ s₀)
                     (c-∘ (c-∘ (c-co _ _) (c-co _ G'')) (c-inv (c-co (symᶠ PDR) G'')))
                     reflᶠ (cmk reflᶠ reflᶠ))
             (c-∘ (c-appΠP reflᶠ {ΠCod k Γ A B σ fs mx (φ k f₀ ΠT₀ σ s₀ u) (φ k f₀ A₀ σ s₀ r)}
                           {ΠCod k Δ A' B' σ s₀ x u' r}
                           (λ a₂ → symᶠ (trG≡ {S = λ i → CS k (ext k Γ₀ A₀) i} {T = λ i c' → CLΣ k Γ A i c'}
                                               {U = λ i c' → DSk k (ext k Γ₀ A₀) B₀ i c'} (sndᵉ B) reflᵉ
                                               (up-S k f₀ A₀ σ s₀ r) (upPair k f A σ s₀ r x a₂)
                                               (ΠSub-φ k f₀ A₀ B₀ σ s₀ u r)))
                           (c-∘ (c-inv (appD-rx k f₀ A₀ σ s₀ {TΔ k f A B σ s₀ x u} {ΠFam k Γ A B σ fs mx (φ k f₀ ΠT₀ σ s₀ u)}
                                                (ΠSubH k f A B σ s₀ x u) (coeᶠ (symᶠ PDR) G'') r))
                                (c-eq (apᶠ (λ Z → appD k Γ₀ A₀ σ fs {ΠFam k Γ A B σ fs mx (φ k f₀ ΠT₀ σ s₀ u)} Z (φ k f₀ A₀ σ s₀ r))
                                           (coe-sym-inv PDR G''))
                                      (cmk reflᶠ reflᶠ)))
                           a)
                  (c-inv (c-dap4 (λ u₂ g q a₂ → appD k Γ₀ A₀ σ fs {ΠFam k Γ A B σ fs mx u₂} g q a₂)
                                 (tx-dsk k f₀ ΠT₀ (fstᵉ S) σ s₀) (c-inv (txc k f (ΠT (suc k) Γ A B) S σ s₀ x))
                                 reflᶠ (cmk reflᶠ reflᶠ)))))

unlamSubL : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (B : DTw (suc k) (ext (suc k) Γ A))
            (e : Cv (suc k) Δ (rx (suc k) f (ΠT (suc k) Γ A B)) (ΠT (suc k) Δ (rx (suc k) f A) (rx (suc k) (upm (suc k) f A) B)))
            (S : DSec (suc k) Γ (ΠT (suc k) Γ A B)) (σ : Thᵉ (suc k) (suc d))
            (c : CS k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ) (y : CLΣ k Δ (rx (suc k) f A) σ c)
          → CoeOf (sndᵉ (US.R (suc k) {Δ = Δ} {Γ} f A B e S) σ c y) (sndᵉ (US.L (suc k) {Δ = Δ} {Γ} f A B e S) σ c y)
unlamSubL zero    f A B e S σ c y =
  c-∘ (USL.Rc zero f A B e S σ tt tt (fst y) (snd y)) (c-inv (USL.Lc zero f A B e S σ tt tt (fst y) (snd y)))
unlamSubL (suc k) f A B e S σ c y =
  c-∘ (USL.Rc (suc k) f A B e S σ (fst c) (snd c) (fst y) (snd y))
      (c-inv (USL.Lc (suc k) f A B e S σ (fst c) (snd c) (fst y) (snd y)))

unlamSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (B : DTw k (ext k Γ A))
           (e : Cv k Δ (rx k f (ΠT k Γ A B)) (ΠT k Δ (rx k f A) (rx k (upm k f A) B))) (S : DSec k Γ (ΠT k Γ A B))
         → Teq k {Γ = ext k Δ (rx k f A)} {rx k (upm k f A) B} (US.L k {Δ = Δ} {Γ} f A B e S) (US.R k {Δ = Δ} {Γ} f A B e S)
unlamSub zero    f A B e S = record {}
unlamSub (suc k) f A B e S =
  unlamSub k (fstᵉ f) (fstᵉ A) (fstᵉ B) (fstᵉ e) (fstᵉ S) ,ᵉ
  (λ σ c y → c-same (c-co _ _) (unlamSubL k f A B e S σ c y))
