{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The empty context, context extension, and terms in the simplicial model.
--
--   ε              the terminal context tower (every skeleton and label ⊤);
--   ext, _▷_       context extension Γ ▷ A for A : DTw K Γ.  Its
--                  (k+1)-skeleton is, judgmentally and at every level k,
--                    CS (suc k) (Γ ▷ A) σ = Σ (CS (suc k) Γ σ) (DSk (suc k)
--                    Γ A σ),
--                  and its labels at k-faces are pairs (CLΣ, by cases on
--                  k: at a variable level the lower skeleton is stuck, at
--                  zero and suc it is ⊤ or a pair; pairCS builds it);
--   DSec, dsk, dres-dsk
--                  terms of A over Γ: a label at every face over every
--                  closure of Γ, over the term's own boundary dsk; the
--                  boundary restricts to the boundary (dres-dsk), by outer
--                  K (agreeD).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Terms where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; trᶠ ; apᶠ ; coeᶠ ; coe-irrᶠ ;
                               Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ ; trF ; trG ; trG≡ ; trG-coe ; _∙ᶠ_ ; coe-trᶠ ; pairE)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; Σᵉ ; _,ᵉ_ ; fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trF-fst)
open import Cayley.Comparison.Model.OuterPairs using (pairᶠ ; coe-tab)
open import Cayley.Comparison.Model.Contexts

record ⊤ₒ : SSet where

------------------------------------------------------------------------
-- Generic outer lemmas.

fstP : {I : SSet} {S₁ : I → Set} {S₂ : (i : I) → S₁ i → Set} {i j : I} (e : i ≡ᵉ j)
       {a : Σ (S₁ i) (S₂ i)} {b : Σ (S₁ j) (S₂ j)} → trᵉ (λ i → Σ (S₁ i) (S₂ i)) e a ≡ᶠ b → trᵉ S₁ e (fst a) ≡ᶠ fst b
fstP reflᵉ reflᶠ = reflᶠ

-- trG over pairs of points, read componentwise.
trG-split : {I : SSet} {S₁ : I → Set} {S₂ : (i : I) → S₁ i → Set} {T₁ : (i : I) → S₁ i → Set}
            (G : (i : I) (c : S₁ i) → T₁ i c → S₂ i c → Set) {i j : I} (e : i ≡ᵉ j)
            {a : Σ (S₁ i) (S₂ i)} {b : Σ (S₁ j) (S₂ j)} (p : trᵉ (λ i → Σ (S₁ i) (S₂ i)) e a ≡ᶠ b)
            {x : T₁ i (fst a)} {x' : T₁ j (fst b)} (px : trF {S = λ i → Σ (S₁ i) (S₂ i)} (λ i c → T₁ i (fst c)) e p x ≡ᶠ x')
            (pu : trF {S = λ i → Σ (S₁ i) (S₂ i)} (λ _ _ → ⊤) e p tt ≡ᶠ tt)
            (p₁ : trᵉ S₁ e (fst a) ≡ᶠ fst b) (px₁ : trF {S = S₁} T₁ e p₁ x ≡ᶠ x') (pu₁ : trF {S = S₁} S₂ e p₁ (snd a) ≡ᶠ snd b)
            (g : G i (fst a) x (snd a))
          → trG {S = λ i → Σ (S₁ i) (S₂ i)} {T = λ i c → T₁ i (fst c)} {U = λ _ _ → ⊤} (λ i c y _ → G i (fst c) y (snd c)) e p px pu g
            ≡ᶠ trG {S = S₁} {T = T₁} {U = S₂} G e p₁ px₁ pu₁ g
trG-split G reflᵉ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ reflᶠ g = reflᶠ

-- Two coercions of a family of values at related (index, point, label)
-- triples agree (outer K).
agreeD : {I : SSet} {S : I → Set} {T : (i : I) → S i → Set} (F : (i : I) (c : S i) → T i c → Set)
         (x : (i : I) (c : S i) (y : T i c) → F i c y) {i₁ i₂ : I} (e : i₁ ≡ᵉ i₂) {c₁ : S i₁} {c₂ : S i₂}
         (p : trᵉ S e c₁ ≡ᶠ c₂) {y₁ : T i₁ c₁} {y₂ : T i₂ c₂} (py : trF T e p y₁ ≡ᶠ y₂) {Z : Set}
         (cf : F i₁ c₁ y₁ ≡ᶠ Z) (cg : F i₂ c₂ y₂ ≡ᶠ Z) → coeᶠ cf (x i₁ c₁ y₁) ≡ᶠ coeᶠ cg (x i₂ c₂ y₂)
agreeD F x reflᵉ reflᶠ reflᶠ cf cg = coe-irrᶠ cf cg _

------------------------------------------------------------------------
-- The empty context.

mutual
  ε : (k : ℕᵉ) {d : ℕᵉ} → CTw k d
  εpt : (k : ℕᵉ) {d m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) → CS k (ε k {d}) σ
  εdr : (k : ℕᵉ) {d m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m))
      → εpt k (σ ⊙ᵉ τ) ≡ᶠ res k (ε k) σ τ (εpt k σ)

  ε zero    = ttᵉ
  ε (suc k) = ε k ,ᵉ record
    { CL      = λ _ _ → ⊤
    ; CS'     = λ _ → ⊤
    ; res'    = λ _ _ _ → tt
    ; res'-⊙  = λ σ τ υ _ → trT (symᵉ (⊙ᵉ-assoc σ τ υ))
    ; dec     = λ σ _ → εpt k σ
    ; dec-res = λ σ τ _ → εdr k σ τ
    ; lab     = λ _ _ _ → tt
    ; lab-res = λ σ τ υ _ p → trF⊤ {S = λ i → CS k (ε k) i} (symᵉ (⊙ᵉ-assoc σ τ υ)) p }

  εpt zero    σ = tt
  εpt (suc k) σ = tt

  εdr zero    σ τ = reflᶠ
  εdr (suc k) σ τ = reflᶠ

------------------------------------------------------------------------
-- Context extension.

mutual
  ext : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) → DTw k Γ → CTw k d
  SigL : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ)
       → LvlR k (CS k (ext k (fstᵉ Γ) (fstᵉ A))) (res k (ext k (fstᵉ Γ) (fstᵉ A)))
  CLΣ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (σ : Thᵉ (suc k) (suc d))
      → CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ → Set
  pairCS : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
         → DSk k Γ A σ s → CS k (ext k Γ A) σ
  decΣ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
       → Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ) → CS k (ext k (fstᵉ Γ) (fstᵉ A)) σ
  decresΣ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
            (τ : Thᵉ (suc l) (suc m)) (sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ))
          → decΣ k Γ A (σ ⊙ᵉ τ) (res (suc k) Γ σ τ (fst sq) , dres (suc k) Γ A σ τ (fst sq) (snd sq))
            ≡ᶠ res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq)
  labΣ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
         (sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)) (τ : Thᵉ (suc k) (suc m))
       → CLΣ k Γ A (σ ⊙ᵉ τ) (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ τ (decΣ k Γ A σ sq))
  labresΣ : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
            (τ : Thᵉ (suc l) (suc m)) (υ : Thᵉ (suc k) (suc l)) (sq : Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ))
            (p : trᵉ (λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i) (symᵉ (⊙ᵉ-assoc σ τ υ))
                     (res k (ext k (fstᵉ Γ) (fstᵉ A)) σ (τ ⊙ᵉ υ) (decΣ k Γ A σ sq))
                 ≡ᶠ res k (ext k (fstᵉ Γ) (fstᵉ A)) (σ ⊙ᵉ τ) υ
                      (decΣ k Γ A (σ ⊙ᵉ τ) (res (suc k) Γ σ τ (fst sq) , dres (suc k) Γ A σ τ (fst sq) (snd sq))))
          → trF {S = λ i → CS k (ext k (fstᵉ Γ) (fstᵉ A)) i} (λ i c → CLΣ k Γ A i c) (symᵉ (⊙ᵉ-assoc σ τ υ)) p
                (labΣ k Γ A σ sq (τ ⊙ᵉ υ))
            ≡ᶠ labΣ k Γ A (σ ⊙ᵉ τ) (res (suc k) Γ σ τ (fst sq) , dres (suc k) Γ A σ τ (fst sq) (snd sq)) υ

  ext zero    Γ A = ttᵉ
  ext (suc k) Γ A = ext k (fstᵉ Γ) (fstᵉ A) ,ᵉ SigL k Γ A

  SigL k Γ A = record
    { CL      = CLΣ k Γ A
    ; CS'     = λ σ → Σ (CS (suc k) Γ σ) (DSk (suc k) Γ A σ)
    ; res'    = λ σ τ sq → res (suc k) Γ σ τ (fst sq) , dres (suc k) Γ A σ τ (fst sq) (snd sq)
    ; res'-⊙  = λ σ τ υ sq → pairE {A = λ i → CS (suc k) Γ i} {B = λ i c → DSk (suc k) Γ A i c} (symᵉ (⊙ᵉ-assoc σ τ υ))
                                    (res-⊙ (suc k) Γ σ τ υ (fst sq)) (dres-⊙ (suc k) Γ A σ τ υ (fst sq) (snd sq))
    ; dec     = decΣ k Γ A
    ; dec-res = decresΣ k Γ A
    ; lab     = labΣ k Γ A
    ; lab-res = labresΣ k Γ A }

  CLΣ zero    Γ A σ s' = Σ (LvlR.CL (sndᵉ Γ) σ tt) (λ x → sndᵉ A σ tt x tt)
  CLΣ (suc k) Γ A σ s' = Σ (LvlR.CL (sndᵉ Γ) σ (fst s')) (λ x → sndᵉ A σ (fst s') x (snd s'))

  pairCS zero    Γ A σ s q = tt
  pairCS (suc k) Γ A σ s q = s , q

  -- One clause, so that at a variable level it is the pairCS Π uses.
  decΣ k Γ A σ sq = pairCS k (fstᵉ Γ) (fstᵉ A) σ (LvlR.dec (sndᵉ Γ) σ (fst sq)) (fst (snd sq))

  decresΣ zero    Γ A σ τ sq = reflᶠ
  decresΣ (suc k) Γ A σ τ sq =
    pairᶠ {B = DSk (suc k) (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ)} (LvlR.dec-res (sndᵉ Γ) σ τ (fst sq))
          (coe-cancel (DSk (suc k) (fstᵉ Γ) (fstᵉ A) (σ ⊙ᵉ τ)) (LvlR.dec-res (sndᵉ Γ) σ τ (fst sq))
                      (dres (suc k) (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ (fst sq)) (fst (snd sq))))

  labΣ zero    Γ A {m} σ sq τ =
    LvlR.lab (sndᵉ Γ) σ (fst sq) τ ,
    ix {suc zero} {suc m} {λ u → sndᵉ A (σ ⊙ᵉ u) tt (LvlR.lab (sndᵉ Γ) σ (fst sq) u) tt} (snd (snd sq)) τ
  labΣ (suc k) Γ A {m} σ sq τ =
    LvlR.lab (sndᵉ Γ) σ (fst sq) τ ,
    ix {suc (suc k)} {suc m}
       {λ u → sndᵉ A (σ ⊙ᵉ u) (res (suc k) (fstᵉ Γ) σ u (LvlR.dec (sndᵉ Γ) σ (fst sq))) (LvlR.lab (sndᵉ Γ) σ (fst sq) u)
                     (dres (suc k) (fstᵉ Γ) (fstᵉ A) σ u (LvlR.dec (sndᵉ Γ) σ (fst sq)) (fst (snd sq)))}
       (snd (snd sq)) τ

  labresΣ zero    Γ A {m} {l} σ τ υ sq p =
    pairD {S = λ i → ⊤} {A = λ i c → LvlR.CL (sndᵉ Γ) i tt} {B = λ i c x → sndᵉ A i tt x tt} (symᵉ (⊙ᵉ-assoc σ τ υ)) p
          (LvlR.lab-res (sndᵉ Γ) σ τ υ (fst sq) p)
          (trG-irr {S = λ i → ⊤} {T = λ i c → LvlR.CL (sndᵉ Γ) i tt} {U = λ _ _ → ⊤} (λ i c x _ → sndᵉ A i tt x tt)
                   (symᵉ (⊙ᵉ-assoc σ τ υ)) p (Pth zero Γ σ τ υ (fst sq))
                   (LvlR.lab-res (sndᵉ Γ) σ τ υ (fst sq) p) (LvlR.lab-res (sndᵉ Γ) σ τ υ (fst sq) (Pth zero Γ σ τ υ (fst sq)))
                   (trF⊤ {S = λ i → ⊤} (symᵉ (⊙ᵉ-assoc σ τ υ)) p) (dpu zero Γ (fstᵉ A) σ τ υ (fst sq) (fst (snd sq)))
                   (ix {suc zero} {suc m} {λ u → sndᵉ A (σ ⊙ᵉ u) tt (LvlR.lab (sndᵉ Γ) σ (fst sq) u) tt} (snd (snd sq)) (τ ⊙ᵉ υ))
           ∙ᶠ symᶠ (ix-tab {suc zero} {suc l}
                           {λ u → sndᵉ A ((σ ⊙ᵉ τ) ⊙ᵉ u) tt (LvlR.lab (sndᵉ Γ) (σ ⊙ᵉ τ) (LvlR.res' (sndᵉ Γ) σ τ (fst sq)) u) tt}
                           (λ u → dlab zero Γ (fstᵉ A) (sndᵉ A) σ τ u (fst sq) (fst (snd sq))
                                    (ix {suc zero} {suc m} {λ u' → sndᵉ A (σ ⊙ᵉ u') tt (LvlR.lab (sndᵉ Γ) σ (fst sq) u') tt}
                                        (snd (snd sq)) (τ ⊙ᵉ u)))
                           υ))
  labresΣ (suc k) Γ A {m} {l} σ τ υ sq p =
    pairD {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} {A = λ i c → CL i (fst c)}
          {B = λ i c x → sndᵉ A i (fst c) x (snd c)} e p pa
          (trG-split {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} {T₁ = λ i c → CL i c} (sndᵉ A) e p pa
                     (trF⊤ {S = λ i → Σ (CS (suc k) Γ₀ i) (DSk (suc k) Γ₀ A₀ i)} e p)
                     (Pth (suc k) Γ σ τ υ (fst sq)) (lab-res σ τ υ (fst sq) (Pth (suc k) Γ σ τ υ (fst sq)))
                     (dpu (suc k) Γ A₀ σ τ υ (fst sq) (fst (snd sq)))
                     (ix {suc (suc k)} {suc m} {F₀} (snd (snd sq)) (τ ⊙ᵉ υ))
           ∙ᶠ symᶠ (ix-tab {suc (suc k)} {suc l} {F₁}
                           (λ u → dlab (suc k) Γ A₀ (sndᵉ A) σ τ u (fst sq) (fst (snd sq)) (ix {suc (suc k)} {suc m} {F₀} (snd (snd sq)) (τ ⊙ᵉ u)))
                           υ))
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      open LvlR (sndᵉ Γ)
      e = symᵉ (⊙ᵉ-assoc σ τ υ)
      p₁ = fstP {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} e p
      pa = trF-fst {S₁ = λ i → CS (suc k) Γ₀ i} {S₂ = λ i c → DSk (suc k) Γ₀ A₀ i c} (λ i c → CL i c) e p p₁ (lab σ (fst sq) (τ ⊙ᵉ υ))
           ∙ᶠ lab-res σ τ υ (fst sq) p₁
      F₀ : Thᵉ (suc (suc k)) (suc m) → Set
      F₀ u = sndᵉ A (σ ⊙ᵉ u) (res (suc k) Γ₀ σ u (dec σ (fst sq))) (lab σ (fst sq) u) (dres (suc k) Γ₀ A₀ σ u (dec σ (fst sq)) (fst (snd sq)))
      F₁ : Thᵉ (suc (suc k)) (suc l) → Set
      F₁ u = sndᵉ A ((σ ⊙ᵉ τ) ⊙ᵉ u) (res (suc k) Γ₀ (σ ⊙ᵉ τ) u (dec (σ ⊙ᵉ τ) (res' σ τ (fst sq)))) (lab (σ ⊙ᵉ τ) (res' σ τ (fst sq)) u)
                    (dres (suc k) Γ₀ A₀ (σ ⊙ᵉ τ) u (dec (σ ⊙ᵉ τ) (res' σ τ (fst sq))) (dq₁ (suc k) Γ A₀ σ τ (fst sq) (fst (snd sq))))

------------------------------------------------------------------------
-- Terms: dependent sections.

mutual
  DSec : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) → DTw k Γ → SSet
  dsk : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) → DSec k Γ A → {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (s : CS k Γ σ)
      → DSk k Γ A σ s
  dres-dsk : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (t : DSec k Γ A) {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d))
             (τ : Thᵉ (suc l) (suc m)) (s : CS k Γ σ)
           → dres k Γ A σ τ s (dsk k Γ A t σ s) ≡ᶠ dsk k Γ A t (σ ⊙ᵉ τ) (res k Γ σ τ s)

  DSec zero    Γ A = ⊤ₒ
  DSec (suc k) {d} Γ A =
    Σᵉ (DSec k (fstᵉ Γ) (fstᵉ A)) (λ t → (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
                                       → sndᵉ A σ s x (dsk k (fstᵉ Γ) (fstᵉ A) t σ s))

  dsk zero    Γ A t σ s = tt
  dsk (suc k) Γ A t {m} σ s =
      dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ (LvlR.dec (sndᵉ Γ) σ s)
    , tab {suc k} {suc m}
          {λ τ → sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)
                        (dres k (fstᵉ Γ) (fstᵉ A) σ τ (LvlR.dec (sndᵉ Γ) σ s) (dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ (LvlR.dec (sndᵉ Γ) σ s)))}
          (λ τ → coeᶠ (apᶠ (sndᵉ A (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ))
                           (symᶠ (dres-dsk k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) σ τ (LvlR.dec (sndᵉ Γ) σ s))))
                      (sndᵉ t (σ ⊙ᵉ τ) (res k (fstᵉ Γ) σ τ (LvlR.dec (sndᵉ Γ) σ s)) (LvlR.lab (sndᵉ Γ) σ s τ)))

  dres-dsk zero    Γ A t σ τ s = reflᶠ
  dres-dsk (suc k) {d} Γ A t {m} {l} σ τ s =
    pairᶠ {B = λ q₀ → ΠTh (suc k) (suc l) (λ υ → Ak ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ)
                                                     (dres k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ q₀))}
          pfst
          (coe-tab (λ q₀ υ → Ak ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ) (dres k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ q₀))
                   pfst (λ υ → dlab k Γ A₀ Ak σ τ υ s D (ix {suc k} {suc m} {F₀} (tab {suc k} {suc m} {F₀} h) (τ ⊙ᵉ υ)))
           ∙ᶠ tab-cong {suc k} {suc l} {λ υ → G (dsk k Γ₀ A₀ t₀ (σ ⊙ᵉ τ) s₁) υ} _ _ pt)
    where
      Γ₀ = fstᵉ Γ
      A₀ = fstᵉ A
      Ak = sndᵉ A
      t₀ = fstᵉ t
      open LvlR (sndᵉ Γ)
      s₀ = dec σ s
      s₁ = dec (σ ⊙ᵉ τ) (res' σ τ s)
      D = dsk k Γ₀ A₀ t₀ σ s₀
      F₀ : Thᵉ (suc k) (suc m) → Set
      F₀ u = Ak (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (lab σ s u) (dres k Γ₀ A₀ σ u s₀ D)
      c₀ : (u : Thᵉ (suc k) (suc m)) → Ak (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (lab σ s u) (dsk k Γ₀ A₀ t₀ (σ ⊙ᵉ u) (res k Γ₀ σ u s₀)) ≡ᶠ F₀ u
      c₀ u = apᶠ (Ak (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (lab σ s u)) (symᶠ (dres-dsk k Γ₀ A₀ t₀ σ u s₀))
      h : (u : Thᵉ (suc k) (suc m)) → F₀ u
      h u = coeᶠ (c₀ u) (sndᵉ t (σ ⊙ᵉ u) (res k Γ₀ σ u s₀) (lab σ s u))
      pfst : dq₁ k Γ A₀ σ τ s D ≡ᶠ dsk k Γ₀ A₀ t₀ (σ ⊙ᵉ τ) s₁
      pfst = apᶠ (coeᶠ (apᶠ (DSk k Γ₀ A₀ (σ ⊙ᵉ τ)) (symᶠ (dec-res σ τ s)))) (dres-dsk k Γ₀ A₀ t₀ σ τ s₀)
             ∙ᶠ apdCoe (DSk k Γ₀ A₀ (σ ⊙ᵉ τ)) (λ c → dsk k Γ₀ A₀ t₀ (σ ⊙ᵉ τ) c) (symᶠ (dec-res σ τ s))
      G : DSk k Γ₀ A₀ (σ ⊙ᵉ τ) s₁ → Thᵉ (suc k) (suc l) → Set
      G q₀ υ = Ak ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ) (dres k Γ₀ A₀ (σ ⊙ᵉ τ) υ s₁ q₀)
      dl≡ : (υ : Thᵉ (suc k) (suc l)) → F₀ (τ ⊙ᵉ υ) ≡ᶠ G (dq₁ k Γ A₀ σ τ s D) υ
      dl≡ υ = trG≡ {S = λ i → CS k Γ₀ i} {T = λ i c → CL i c} {U = λ i c → DSk k Γ₀ A₀ i c} Ak (symᵉ (⊙ᵉ-assoc σ τ υ))
                   (Pth k Γ σ τ υ s) (lab-res σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ A₀ σ τ υ s D)
      pt : (υ : Thᵉ (suc k) (suc l))
         → coeᶠ (apᶠ (λ q₀ → G q₀ υ) pfst) (dlab k Γ A₀ Ak σ τ υ s D (ix {suc k} {suc m} {F₀} (tab {suc k} {suc m} {F₀} h) (τ ⊙ᵉ υ)))
           ≡ᶠ coeᶠ (apᶠ (Ak ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ))
                        (symᶠ (dres-dsk k Γ₀ A₀ t₀ (σ ⊙ᵉ τ) υ s₁)))
                   (sndᵉ t ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ))
      pt υ =
           apᶠ (coeᶠ (apᶠ (λ q₀ → G q₀ υ) pfst))
               (apᶠ (dlab k Γ A₀ Ak σ τ υ s D) (ix-tab {suc k} {suc m} {F₀} h (τ ⊙ᵉ υ))
                ∙ᶠ trG-coe {S = λ i → CS k Γ₀ i} {T = λ i c → CL i c} {U = λ i c → DSk k Γ₀ A₀ i c} Ak (symᵉ (⊙ᵉ-assoc σ τ υ))
                           (Pth k Γ σ τ υ s) (lab-res σ τ υ s (Pth k Γ σ τ υ s)) (dpu k Γ A₀ σ τ υ s D) (h (τ ⊙ᵉ υ))
                ∙ᶠ coe-trᶠ (c₀ (τ ⊙ᵉ υ)) (dl≡ υ) _)
        ∙ᶠ coe-trᶠ (trᶠ (c₀ (τ ⊙ᵉ υ)) (dl≡ υ)) (apᶠ (λ q₀ → G q₀ υ) pfst) _
        ∙ᶠ agreeD {S = λ i → CS k Γ₀ i} {T = λ i c → CL i c} (λ i c y → Ak i c y (dsk k Γ₀ A₀ t₀ i c)) (sndᵉ t)
                  (symᵉ (⊙ᵉ-assoc σ τ υ)) (Pth k Γ σ τ υ s) (lab-res σ τ υ s (Pth k Γ σ τ υ s))
                  (trᶠ (trᶠ (c₀ (τ ⊙ᵉ υ)) (dl≡ υ)) (apᶠ (λ q₀ → G q₀ υ) pfst))
                  (apᶠ (Ak ((σ ⊙ᵉ τ) ⊙ᵉ υ) (res k Γ₀ (σ ⊙ᵉ τ) υ s₁) (lab (σ ⊙ᵉ τ) (res' σ τ s) υ))
                       (symᶠ (dres-dsk k Γ₀ A₀ t₀ (σ ⊙ᵉ τ) υ s₁)))
