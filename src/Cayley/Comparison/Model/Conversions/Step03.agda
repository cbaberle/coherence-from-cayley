{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversion rules for substitutions into an extended context: pairing
-- with a term, its η-rule, lifting under a binder, and the empty context.
--
-- These are the conversions ,C, ,∘, η, ↑-def, ∘C, and εη of the outer
-- language.  A substitution into Γ ▷ A is compared component by component.
--
--   SndT, sndΣ     the second component of a label of Γ ▷ A (CLΣ is by
--                  cases on the level; wkL is the first component);
--   clΣ-eq         two labels of Γ ▷ A over a path of lower skeleta are
--                  related when their components are coercions of each
--                  other (pairD by cases, c-same per component);
--   seqΣ           f ≈s g for maps into Γ ▷ A from: the lower relation,
--                  a path of first skeleton components, the second
--                  components as coercions (the boundary lemma), and the
--                  label components as coercions;
--   …c             by-cases coercion witnesses for wkL / sndΣ at pmL,
--                  idL, ∘L, upL, and vzL (all cmk reflᶠ reflᶠ or c-co);
--   cvS-irr, cvS-inv
--                  the action of a conversion on boundaries depends only
--                  on its ends (outer K through c-same); inverse
--                  conversions act inversely;
--   φ∘c            φ along f ∘ g after any conversion into A [f ∘ g] is
--                  a coercion of φ f ∘ φ g (compT-φ, cvS-inv);
--   pmC            ,C : σ ≈s σ' → t ≈[ [≈s] ] t' → ⟨σ , t⟩ ≈s ⟨σ' , t'⟩;
--   pm∘            ,∘ : ⟨σ , t⟩ ∘ τ ≈s ⟨σ ∘ τ , coe e (t [τ])⟩, any e;
--   ηs             η  : id ≈s ⟨wk , vz⟩;
--   upDef          ↑-def : σ ↑ ≈s ⟨σ ∘ wk , coe e vz⟩, any e;
--   ∘C, εη         congruence of ∘, and every map into ε is !.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; ΠTh ; ix ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trF ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; CLΣ ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-inv ; c-same ; c-trF ; c-trG ; LvlM ; CMap ; cmS ;
                                    rx ; φ ; !m)
open import Cayley.Comparison.Model.SectionMaps using (pm ; pmL)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk ; wkm ; wkL ; vz ; vzL ; vz-dsk)
open import Cayley.Comparison.Model.MapComposition using (c-app ; idm ; idL ; cm∘ ; ∘-S ; ∘L ; ∘Lc ; upm ; upL)
open import Cayley.Comparison.Model.Conversions.Base
open import Cayley.Comparison.Model.Conversions.Relations using (LvlEq ; Seq ; seq-S ; teq-dsk ; TeqH ; rxEq ; rxEq-φ)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; compT-φ)
open import Cayley.Comparison.Model.Conversions.Step02 using (wkpmLc)

------------------------------------------------------------------------
-- The components of a label of Γ ▷ A.

SndT : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
       (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) → CLΣ k Γ A σ c → Set
SndT zero    Γ A σ c y = sndᵉ A σ tt (fst y) tt
SndT (suc k) Γ A σ c y = sndᵉ A σ (fst c) (fst y) (snd c)

sndΣ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
       (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c) → SndT k Γ A σ c y
sndΣ zero    Γ A σ c y = snd y
sndΣ (suc k) Γ A σ c y = snd y

clΣ-eq : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
         {c c' : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ} (p : c ≡ᶠ c') (y : CLΣ k Γ A σ c) (y' : CLΣ k Γ A σ c')
       → CoeOf (wkL k Γ A σ c' y') (wkL k Γ A σ c y) → CoeOf (sndΣ k Γ A σ c' y') (sndΣ k Γ A σ c y)
       → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) reflᵉ p y ≡ᶠ y'
clΣ-eq zero Γ A σ p y y' h₁ h₂ =
  pairD {S = λ i → ⊤} {A = λ i c → LvlR.CL (sndᵉ Γ) i tt} {B = λ i c x → sndᵉ A i tt x tt} reflᵉ p pa
        (c-same (c-trG {S = λ i → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i tt} {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ A i tt x tt)
                       reflᵉ p pa (trF⊤ {S = λ i → ⊤} reflᵉ p) (snd y))
                h₂)
  where
    pa = c-same (c-trF {S = λ i → ⊤} (λ i c → LvlR.CL (sndᵉ Γ) i tt) reflᵉ p (fst y)) h₁
clΣ-eq (suc k) Γ A σ p y y' h₁ h₂ =
  pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {A = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
        {B = λ i c x → sndᵉ A i (fst c) x (snd c)} reflᵉ p pa
        (c-same (c-trG {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {T = λ i c → LvlR.CL (sndᵉ Γ) i (fst c)}
                       {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ A i (fst c) x (snd c))
                       reflᵉ p pa (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} reflᵉ p) (snd y))
                h₂)
  where
    Γ₀ = fstᵉ Γ
    A₀ = fstᵉ A
    pa = c-same (c-trF {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} (λ i c → LvlR.CL (sndᵉ Γ) i (fst c)) reflᵉ p (fst y)) h₁

------------------------------------------------------------------------
-- Coercion witnesses for the components, by cases.

sndpmLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (t : DSec (suc k) Δ (rx (suc k) f A))
          (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → CoeOf (sndΣ k Γ A σ (cmS k (pm k (fstᵉ f) (fstᵉ A) (fstᵉ t)) σ s) (pmL k f A t σ s x)) (sndᵉ t σ s x)
sndpmLc zero    f A t σ s x = cmk reflᶠ reflᶠ
sndpmLc (suc k) f A t σ s x = cmk reflᶠ reflᶠ

wkidLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
         (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
       → CoeOf (wkL k Γ A σ (cmS k (idm k (ext k (fstᵉ Γ) (fstᵉ A))) σ c) (idL k (ext (suc k) Γ A) σ c y)) (wkL k Γ A σ c y)
wkidLc zero    Γ A σ c y = cmk reflᶠ reflᶠ
wkidLc (suc k) Γ A σ c y = cmk reflᶠ reflᶠ

sndidLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
          (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
        → CoeOf (sndΣ k Γ A σ (cmS k (idm k (ext k (fstᵉ Γ) (fstᵉ A))) σ c) (idL k (ext (suc k) Γ A) σ c y)) (sndΣ k Γ A σ c y)
sndidLc zero    Γ A σ c y = cmk reflᶠ reflᶠ
sndidLc (suc k) Γ A σ c y = cmk reflᶠ reflᶠ

wk∘Lc : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (F : CMap (suc k) Δ (ext (suc k) Γ A))
        (g : CMap (suc k) Θ Δ) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
      → CoeOf (wkL k Γ A σ (cmS k (cm∘ k (fstᵉ F) (fstᵉ g)) σ s) (∘L k F g σ s x))
              (wkL k Γ A σ (cmS k (fstᵉ F) σ (cmS k (fstᵉ g) σ s)) (LvlM.mL (sndᵉ F) σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)))
wk∘Lc zero    F g σ s x = cmk reflᶠ reflᶠ
wk∘Lc (suc k) F g σ s x = cmk reflᶠ reflᶠ

snd∘Lc : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (F : CMap (suc k) Δ (ext (suc k) Γ A))
         (g : CMap (suc k) Θ Δ) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Θ) σ) (x : LvlR.CL (sndᵉ Θ) σ s)
       → CoeOf (sndΣ k Γ A σ (cmS k (cm∘ k (fstᵉ F) (fstᵉ g)) σ s) (∘L k F g σ s x))
               (sndΣ k Γ A σ (cmS k (fstᵉ F) σ (cmS k (fstᵉ g) σ s)) (LvlM.mL (sndᵉ F) σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)))
snd∘Lc zero    F g σ s x = cmk reflᶠ reflᶠ
snd∘Lc (suc k) F g σ s x = cmk reflᶠ reflᶠ

wkupLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
         (c : CS k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ) (y : CLΣ k Δ (rx (suc k) f A) σ c)
       → CoeOf (wkL k Γ A σ (cmS k (upm k (fstᵉ f) (fstᵉ A)) σ c) (upL k f A σ c y))
               (LvlM.mL (sndᵉ f) σ (cmS k (wkm k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ c) (wkL k Δ (rx (suc k) f A) σ c y))
wkupLc zero    f A σ c y = cmk reflᶠ reflᶠ
wkupLc (suc k) f A σ c y = cmk reflᶠ reflᶠ

sndupLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
          (c : CS k (ext k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A))) σ) (y : CLΣ k Δ (rx (suc k) f A) σ c)
        → CoeOf (sndΣ k Γ A σ (cmS k (upm k (fstᵉ f) (fstᵉ A)) σ c) (upL k f A σ c y)) (sndΣ k Δ (rx (suc k) f A) σ c y)
sndupLc zero    f A σ c y = cmk reflᶠ reflᶠ
sndupLc (suc k) f A σ c y = cmk reflᶠ reflᶠ

vzLs : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
       (c : CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ) (y : CLΣ k Γ A σ c)
     → CoeOf (vzL k Γ A σ c y) (sndΣ k Γ A σ c y)
vzLs zero    Γ A σ c y = cmk reflᶠ reflᶠ
vzLs (suc k) Γ A σ c y = c-co _ _

------------------------------------------------------------------------
-- Maps into Γ ▷ A related componentwise.

seqΣ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} {A : DTw (suc k) Γ} (F G : CMap (suc k) Δ (ext (suc k) Γ A))
       (h₀ : Seq k (fstᵉ F) (fstᵉ G))
     → ({m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ) → fst (LvlM.mS (sndᵉ F) σ s) ≡ᶠ fst (LvlM.mS (sndᵉ G) σ s))
     → ({m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS (suc k) Δ σ)
        → CoeOf (snd (LvlM.mS (sndᵉ G) σ s)) (snd (LvlM.mS (sndᵉ F) σ s)))
     → ((σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → CoeOf (wkL k Γ A σ (cmS k (fstᵉ G) σ s) (LvlM.mL (sndᵉ G) σ s x))
                (wkL k Γ A σ (cmS k (fstᵉ F) σ s) (LvlM.mL (sndᵉ F) σ s x)))
     → ((σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ) (x : LvlR.CL (sndᵉ Δ) σ s)
        → CoeOf (sndΣ k Γ A σ (cmS k (fstᵉ G) σ s) (LvlM.mL (sndᵉ G) σ s x))
                (sndΣ k Γ A σ (cmS k (fstᵉ F) σ s) (LvlM.mL (sndᵉ F) σ s x)))
     → Seq (suc k) F G
seqΣ k {Γ = Γ} {A} F G h₀ p₁ p₂ l₁ l₂ = h₀ ,ᵉ record
  { mSp = λ σ s → pairᶠ {B = DSk (suc k) Γ A σ} (p₁ σ s)
                        (c-same (c-co (apᶠ (DSk (suc k) Γ A σ) (p₁ σ s)) (snd (LvlM.mS (sndᵉ F) σ s))) (p₂ σ s))
  ; mLp = λ σ s x → clΣ-eq k Γ A σ (seq-S k h₀ σ s) (LvlM.mL (sndᵉ F) σ s x) (LvlM.mL (sndᵉ G) σ s x) (l₁ σ s x) (l₂ σ s x) }

------------------------------------------------------------------------
-- The action of a conversion on boundaries depends only on its ends.

cvS-irr : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e e' : Cv k Γ A B) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
          (s : CS k Γ σ) (q : DSk k Γ A σ s) → cvS k e σ s q ≡ᶠ cvS k e' σ s q
cvS-irr zero    e e' σ s q = reflᶠ
cvS-irr (suc k) {d} {Γ} {A} {B} e e' {m} σ s (q , Q) =
  pairᶠ {B = λ r → ΠTh (suc k) (suc m) (Ce.FB' σ s r)} first
        (coe-tab (Ce.FB' σ s) first (λ τ → Ce.cvL σ s q τ (ix {suc k} {suc m} {Ce.FA' σ s q} Q τ))
         ∙ᶠ tab-cong {suc k} {suc m} {Ce.FB' σ s (cvS k (fstᵉ e') σ (L.dec σ s) q)} _
                     (λ τ → Ce'.cvL σ s q τ (ix {suc k} {suc m} {Ce'.FA' σ s q} Q τ)) pt)
  where
    module L = LvlR (sndᵉ Γ)
    module Ce = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e) (sndᵉ e)
    module Ce' = CvStep k (Cv k) (cvS k) (cvS-nat k) {Γ = Γ} A B (fstᵉ e') (sndᵉ e')
    first : cvS k (fstᵉ e) σ (L.dec σ s) q ≡ᶠ cvS k (fstᵉ e') σ (L.dec σ s) q
    first = cvS-irr k (fstᵉ e) (fstᵉ e') σ (L.dec σ s) q
    pt : (τ : Thᵉ (suc k) (suc m))
       → coeᶠ (apᶠ (λ r → Ce.FB' σ s r τ) first) (Ce.cvL σ s q τ (ix {suc k} {suc m} {Ce.FA' σ s q} Q τ))
         ≡ᶠ Ce'.cvL σ s q τ (ix {suc k} {suc m} {Ce'.FA' σ s q} Q τ)
    pt τ = c-same (c-∘ (c-co _ _) (Ce.cvL-c σ s q τ (ix {suc k} {suc m} {Ce.FA' σ s q} Q τ)))
                  (Ce'.cvL-c σ s q τ (ix {suc k} {suc m} {Ce'.FA' σ s q} Q τ))

cvS-inv : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B : DTw k Γ} (e : Cv k Γ A B) (e' : Cv k Γ B A) {m : ℕᵉ}
          (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ) (q : DSk k Γ A σ s) → cvS k e' σ s (cvS k e σ s q) ≡ᶠ q
cvS-inv k {Γ = Γ} {A} {B} e e' σ s q =
  symᶠ (cvS-trans k {Γ = Γ} {A} {B} {A} e e' σ s q)
  ∙ᶠ cvS-irr k (cv-trans k {Γ = Γ} {A} {B} {A} e e') (cv-refl k Γ A) σ s q
  ∙ᶠ cvS-refl k Γ A σ s q

------------------------------------------------------------------------
-- φ along a composite, after a conversion into A [f ∘ g].

φ∘c : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ) (A : DTw k Γ)
      (e : Cv k Θ (rx k g (rx k f A)) (rx k (cm∘ k f g) A)) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Θ σ)
      (q : DSk k Θ (rx k g (rx k f A)) σ s)
    → CoeOf (φ k (cm∘ k f g) A σ s (cvS k e σ s q)) (φ k f A σ (cmS k g σ s) (φ k g (rx k f A) σ s q))
φ∘c k {Γ = Γ} f g A e σ s q =
  c-inv (c-eq (symᶠ (compT-φ k f g A σ s (cvS k e σ s q)
                     ∙ᶠ apᶠ (λ z → φ k f A σ (cmS k g σ s) (φ k g (rx k f A) σ s z)) (cvS-inv k e (compT k f g A) σ s q)))
              (c-trF {S = λ i → CS k Γ i} (λ i c → DSk k Γ A i c) reflᵉ (∘-S k f g σ s) (φ k (cm∘ k f g) A σ s (cvS k e σ s q))))

------------------------------------------------------------------------
-- ,C : σ ≈s σ' → coe ([≈s] e) t ≈t t' → (σ , t) ≈s (σ' , t').

pmC : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} (h : Seq k f g) (A : DTw k Γ)
      {t : DSec k Δ (rx k f A)} {t' : DSec k Δ (rx k g A)}
    → TeqH k (rxEq k h A) t t' → Seq k (pm k f A t) (pm k g A t')
pmC zero    h A ht = record {}
pmC (suc k) {Δ = Δ} {Γ} {f} {g} h A {t} {t'} ht =
  seqΣ k (pm (suc k) f A t) (pm (suc k) g A t') (pmC k (fstᵉ h) (fstᵉ A) (fstᵉ ht))
    (λ σ s → LvlEq.mSp (sndᵉ h) σ s)
    (λ σ s → c-eq (apᶠ (φ (suc k) g A σ s) (symᶠ (coeT-dsk (suc k) e t σ s ∙ᶠ teq-dsk (suc k) ht σ s))
                   ∙ᶠ symᶠ (rxEq-φ (suc k) h A σ s (dsk (suc k) Δ (rx (suc k) f A) t σ s)))
                  (c-trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk (suc k) Γ A i c) reflᵉ (seq-S (suc k) h σ s)
                         (φ (suc k) f A σ s (dsk (suc k) Δ (rx (suc k) f A) t σ s))))
    (λ σ s x → c-∘ (wkpmLc k g A t' σ s x)
                   (c-∘ (c-eq (symᶠ (LvlEq.mLp (sndᵉ h) σ s x))
                              (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ (seq-S k (fstᵉ h) σ s)
                                     (LvlM.mL (sndᵉ f) σ s x)))
                        (c-inv (wkpmLc k f A t σ s x))))
    (λ σ s x → c-∘ (sndpmLc k g A t' σ s x)
                   (c-∘ (c-eq (symᶠ (sndᵉ ht σ s x)) (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _))))
                        (c-inv (sndpmLc k f A t σ s x))))
  where
    e = rxEq (suc k) {Δ = Δ} {Γ} {f} {g} h A

------------------------------------------------------------------------
-- ,∘ : (σ , t) ∘ τ ≈s (σ ∘ τ , coe e (t [ τ ]t)), along any conversion e.

pm∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (t : DSec k Δ (rx k f A)) (g : CMap k Θ Δ)
      (e : Cv k Θ (rx k g (rx k f A)) (rx k (cm∘ k f g) A))
    → Seq k (cm∘ k (pm k f A t) g) (pm k (cm∘ k f g) A (coeT k e (tx k g (rx k f A) t)))
pm∘ zero    f A t g e = record {}
pm∘ (suc k) {Θ = Θ} {Δ} {Γ} f A t g e =
  seqΣ k (cm∘ (suc k) (pm (suc k) f A t) g) (pm (suc k) (cm∘ (suc k) f g) A (coeT (suc k) {Γ = Θ} {rx (suc k) g (rx (suc k) f A)} {rx (suc k) (cm∘ (suc k) f g) A} e T))
    (pm∘ k (fstᵉ f) (fstᵉ A) (fstᵉ t) (fstᵉ g) (fstᵉ e))
    (λ σ s → reflᶠ)
    (λ σ s → c-eq (apᶠ (φ (suc k) (cm∘ (suc k) f g) A σ s) (symᶠ (coeT-dsk (suc k) e T σ s)))
                  (c-∘ (φ∘c (suc k) f g A e σ s (dsk (suc k) Θ (rx (suc k) g (rx (suc k) f A)) T σ s))
                       (c-eq (apᶠ (φ (suc k) f A σ (cmS (suc k) g σ s)) (tx-dsk (suc k) g (rx (suc k) f A) t σ s))
                             (cmk reflᶠ reflᶠ))))
    (λ σ s x → c-∘ (c-∘ (wkpmLc k (cm∘ (suc k) f g) A (coeT (suc k) {Γ = Θ} {rx (suc k) g (rx (suc k) f A)} {rx (suc k) (cm∘ (suc k) f g) A} e T) σ s x) (∘Lc k f g σ s x))
                   (c-inv (c-∘ (wk∘Lc k (pm (suc k) f A t) g σ s x)
                               (wkpmLc k f A t σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)))))
    (λ σ s x → c-∘ (c-∘ (sndpmLc k (cm∘ (suc k) f g) A (coeT (suc k) {Γ = Θ} {rx (suc k) g (rx (suc k) f A)} {rx (suc k) (cm∘ (suc k) f g) A} e T) σ s x)
                        (c-∘ (c-co _ _) (c-∘ (c-co _ _) (c-co _ _))))
                   (c-inv (c-∘ (snd∘Lc k (pm (suc k) f A t) g σ s x)
                               (sndpmLc k f A t σ (cmS k (fstᵉ g) σ s) (LvlM.mL (sndᵉ g) σ s x)))))
  where
    T = tx (suc k) g (rx (suc k) f A) t

------------------------------------------------------------------------
-- η : id ≈s (wk , vz).

ηs : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → Seq k (idm k (ext k Γ A)) (pm k (wkm k Γ A) A (vz k Γ A))
ηs zero    Γ A = record {}
ηs (suc k) Γ A =
  seqΣ k (idm (suc k) (ext (suc k) Γ A)) (pm (suc k) (wkm (suc k) Γ A) A (vz (suc k) Γ A)) (ηs k (fstᵉ Γ) (fstᵉ A))
    (λ σ sq → reflᶠ)
    (λ σ sq → c-inv (c-eq (symᶠ (vz-dsk (suc k) Γ A σ (fst sq) (snd sq))) (c-co _ _)))
    (λ σ c y → c-∘ (wkpmLc k (wkm (suc k) Γ A) A (vz (suc k) Γ A) σ c y) (c-inv (wkidLc k Γ A σ c y)))
    (λ σ c y → c-∘ (sndpmLc k (wkm (suc k) Γ A) A (vz (suc k) Γ A) σ c y)
                   (c-∘ (vzLs k Γ A σ c y) (c-inv (sndidLc k Γ A σ c y))))

------------------------------------------------------------------------
-- ↑-def : σ ↑ ≈s (σ ∘ wk , coe e vz), along any conversion e.

upDef : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ)
        (e : Cv k (ext k Δ (rx k f A)) (rx k (wkm k Δ (rx k f A)) (rx k f A)) (rx k (cm∘ k f (wkm k Δ (rx k f A))) A))
      → Seq k (upm k f A) (pm k (cm∘ k f (wkm k Δ (rx k f A))) A (coeT k e (vz k Δ (rx k f A))))
upDef zero    f A e = record {}
upDef (suc k) {Δ = Δ} {Γ} f A e =
  seqΣ k (upm (suc k) f A) (pm (suc k) (cm∘ (suc k) f W) A (coeT (suc k) {Γ = ext (suc k) Δ B} {rx (suc k) W B} {rx (suc k) (cm∘ (suc k) f W) A} e V)) (upDef k (fstᵉ f) (fstᵉ A) (fstᵉ e))
    (λ σ sq → reflᶠ)
    (λ σ sq → c-eq (apᶠ (φ (suc k) (cm∘ (suc k) f W) A σ sq) (symᶠ (coeT-dsk (suc k) e V σ sq)))
                   (c-∘ (φ∘c (suc k) f W A e σ sq (dsk (suc k) (ext (suc k) Δ B) (rx (suc k) W B) V σ sq))
                        (c-eq (apᶠ (φ (suc k) f A σ (fst sq)) (vz-dsk (suc k) Δ B σ (fst sq) (snd sq)))
                              (cmk reflᶠ reflᶠ))))
    (λ σ c y → c-∘ (c-∘ (wkpmLc k (cm∘ (suc k) f W) A (coeT (suc k) {Γ = ext (suc k) Δ B} {rx (suc k) W B} {rx (suc k) (cm∘ (suc k) f W) A} e V) σ c y) (∘Lc k f W σ c y))
                   (c-inv (wkupLc k f A σ c y)))
    (λ σ c y → c-∘ (c-∘ (sndpmLc k (cm∘ (suc k) f W) A (coeT (suc k) {Γ = ext (suc k) Δ B} {rx (suc k) W B} {rx (suc k) (cm∘ (suc k) f W) A} e V) σ c y)
                        (c-∘ (c-co _ _) (c-∘ (c-co _ _) (vzLs k Δ B σ c y))))
                   (c-inv (sndupLc k f A σ c y)))
  where
    B = rx (suc k) f A
    W = wkm (suc k) Δ B
    V = vz (suc k) Δ B

------------------------------------------------------------------------
-- ∘C and εη.

∘C : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} {f f' : CMap k Δ Γ} {g g' : CMap k Θ Δ}
   → Seq k f f' → Seq k g g' → Seq k (cm∘ k f g) (cm∘ k f' g')
∘C zero    hf hg = record {}
∘C (suc k) {Θ = Θ} {Δ} {Γ} {f} {f'} {g} {g'} hf hg = ∘C k (fstᵉ hf) (fstᵉ hg) ,ᵉ record
  { mSp = λ σ s → apᶠ (LvlM.mS (sndᵉ f) σ) (LvlEq.mSp (sndᵉ hg) σ s) ∙ᶠ LvlEq.mSp (sndᵉ hf) σ (LvlM.mS (sndᵉ g') σ s)
  ; mLp = λ σ s x →
      c-same (c-∘ (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ _ _) (∘Lc k f g σ s x))
             (c-∘ (∘Lc k f' g' σ s x)
                  (c-∘ (c-eq (symᶠ (LvlEq.mLp (sndᵉ hf) σ (cmS k (fstᵉ g') σ s) (LvlM.mL (sndᵉ g') σ s x)))
                             (c-trF {S = λ i → CS k (fstᵉ Γ) i} (λ i c → LvlR.CL (sndᵉ Γ) i c) reflᵉ
                                    (seq-S k (fstᵉ hf) σ (cmS k (fstᵉ g') σ s)) _))
                       (c-eq (apᶠ (LvlM.mL (sndᵉ f) σ (cmS k (fstᵉ g') σ s)) (symᶠ (LvlEq.mLp (sndᵉ hg) σ s x)))
                             (c-app {S = λ i → CS k (fstᵉ Δ) i} (λ i c → LvlR.CL (sndᵉ Δ) i c)
                                    (λ i c → LvlR.CL (sndᵉ Γ) i (cmS k (fstᵉ f) i c)) (LvlM.mL (sndᵉ f) σ)
                                    (seq-S k (fstᵉ hg) σ s) (LvlM.mL (sndᵉ g) σ s x))))) }

εη : (k : ℕᵉ) {d : ℕᵉ} {Δ : CTw k d} (f : CMap k Δ (ε k)) → Seq k f (!m k Δ)
εη zero    f = record {}
εη (suc k) f = εη k (fstᵉ f) ,ᵉ record { mSp = λ σ s → reflᶠ ; mLp = λ σ s x → reflᶠ }
