{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The data through a face θ keep labels: a cone related to c by them has at
-- σ the label that c has at θ ⊙ σ.
--
-- This is Keep at the faces that carry the labels of the next level.
--
-- At level i = j + 1, (C)'s family at a label face θ
-- (Relations.Hypotheses.DGat, Assembly.LayeredRelationWhole.DG) is Σ (q : Qθ
-- θ' t tz). Θ, with θ' = thΔ ⌜ θ ⌝, t the top data of the small cone coneE
-- c, and tz the label cone z's.  Its label part (the top degree, c = fzero
-- in Qθ) says that the labels of z are c's at θ ∘ −.  Read through level j's
-- split, that is Keep:
--
--   coneLab    coneE (opaque in Assembly.ConeStepBase.Lvl.Asm.AtA) keeps the
--              top data, up to the degree transport along numP: its three
--              transports are along ρp (a Σ with a constant first factor),
--              along pairLt numB (the degree; the letters move back), and
--              along refl;
--   letter     the composite letter Δ₊-comp (thΔ ⌜ θ ⌝) (thΔ ⌜ σ ⌝),
--              moved back along numP, is thΔ ⌜ θ ⊙ σ ⌝ (ΔE-comp, ThD-⊙,
--              ⌜⊙⌝; the degree paths by ℕ-isSet);
--   keepDG     q's label part ⟹ level j's split label of z at σ is c's
--              at θ ⊙ σ (Keep.Step02.splitLab at both ends).
--
-- The level-j step is Assembly.ConeStep.LvlS j at the next level's (R1)s
-- (ρ₊ := hρ hp₁, ρN₊ := ρN₁), as Assembly.Tower.Inputs builds it, so its CS'
-- is level j+1's CS on the nose.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Keep.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (trE)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
import Cayley.Comparison.DependentSide.Tower as DepN
open DepN using (zero ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ⌜⊙⌝)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊ ; Δ₊-comp ; <-trans)
open import Cayley.Instances.SimplexStructure using (Dec ; yes ; no ; hedberg)
open import Cayley.Comparison.DependentSide.Thinnings using (Th ; ΔE ; ΔE-comp ; _⊙_)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p)
import Cayley.Comparison.Assembly.PeelingHypotheses as H
open import Cayley.Comparison.Assembly.TowerHypotheses using (HypP ; hρ)
open import Cayley.Comparison.Assembly.ConeStepBase using (R1N ; num ; nP ; numP ; ThE ; ltA ; pairLt ; ρp ; module Lvl)
open import Cayley.Comparison.Assembly.ConeStep using (module LvlS)
import Cayley.Comparison.Coherence.Lower.Step09 as R1
import Cayley.Comparison.Coherence.Keep.Step02 as Kp1

------------------------------------------------------------------------
-- Generic lemmas.

tr-ap : {I J : Set} (g : I → J) (G : J → Set) {i i' : I} (p : i ≡ i') (f : G (g i)) → tr (λ i → G (g i)) p f ≡ tr G (ap g p) f
tr-ap g G refl f = refl

-- ℕ is a set.
ℕ-dec : (a b : ℕ) → Dec (a ≡ b)
ℕ-dec zero    zero    = yes refl
ℕ-dec zero    (suc b) = no (λ ())
ℕ-dec (suc a) zero    = no (λ ())
ℕ-dec (suc a) (suc b) with ℕ-dec a b
... | yes p = yes (ap suc p)
... | no n  = no (λ q → n (ap pred q))
  where
    pred : ℕ → ℕ
    pred zero    = zero
    pred (suc m) = m

ℕ-isSet : (a b : ℕ) (p q : a ≡ b) → p ≡ q
ℕ-isSet = hedberg ℕ-dec

-- Degree transports of thinnings.
ThE-irr : {a a' b b' : ℕ} (e e' : a ≡ a') (f f' : b ≡ b') (s : Th a b) → fst (ThE e f) s ≡ fst (ThE e' f') s
ThE-irr e e' f f' s = ap (λ ef → fst (ThE (fst ef) (snd ef)) s) (Σ-path (ℕ-isSet _ _ e e') (ℕ-isSet _ _ _ f'))

ThE-∘ : {a a' b b' b'' : ℕ} (e : a ≡ a') (f : b ≡ b') (g : b' ≡ b'') (s : Th a b)
      → fst (ThE refl g) (fst (ThE e f) s) ≡ fst (ThE e (f ∙ g)) s
ThE-∘ refl refl refl s = refl

-- transport of a face inclusion along its top degree
trΔ : {d c c' : ℕ} (p : c ≡ c') (s : Th (suc d) (suc c)) (q : d < c) (q' : d < c')
    → tr (λ c → Δ₊ d c) p (fst ΔE (s , q)) ≡ fst ΔE (fst (ThE refl (ap suc p)) s , q')
trΔ refl s q q' = R1.ΔE-irr s q q'

-- Two transports of a family over a Σ, along the second and then the
-- first component, read at the first component's letters.
coneJ : {MH Z : Set} (R : MH → Set) (Q : Σ MH R → Set) (G : MH → Set) (fr : (x : Σ MH R) → Q x → G (fst x) → Z)
        (ρ' : (mh : MH) → R mh) {mh₀ mh₁ : MH} {r₀ : R mh₀} (e1 : r₀ ≡ ρ' mh₀) (e2 : mh₀ ≡ mh₁) (c : Q (mh₀ , r₀)) (f : G mh₁)
      → fr (mh₁ , ρ' mh₁) (fst (trE (λ r → Q (mh₀ , r)) e1 ● trE (λ mh → Q (mh , ρ' mh)) e2) c) f ≡ fr (mh₀ , r₀) c (tr G (sym e2) f)
coneJ R Q G fr ρ' refl refl c f = refl

------------------------------------------------------------------------
-- coneE keeps the top data, up to the degree transport.

module AtLvl (i : ℕᵉ) (hp : HypP i) (ρN : R1N i) (ρ₊ : H.R1cone (suc i)) (ρN₊ : R1N (suc i))
             (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M i)) (sh : Lvl.SplitHyp i hp ρN ρ₊ ρN₊ K eK)
             {n : DepN.ℕᵉ} (h : suc K ≤ᵉ n) (L' : LvlS.C' i hp ρN ρ₊ ρN₊ K eK) where

  private
    X₀ = fst (LvlS.pL i hp ρN ρ₊ ρN₊ K eK L')
    F₀ = fst (snd (LvlS.pL i hp ρN ρ₊ ρN₊ K eK L'))
    φ₀ = fst (snd (snd (LvlS.pL i hp ρN ρ₊ ρN₊ K eK L')))

    MH : Set
    MH = Σ ℕ (λ m' → H.M i < m')

    R : MH → Set
    R mh = (t : H.CN.AtL.Ftop i (fst mh) (snd mh) X₀ F₀ φ₀) (p : H.CN.AtL.φtop i (fst mh) (snd mh) X₀ F₀ φ₀ t)
         → H.CN.AtL.AtTop.R1c i (fst mh) (snd mh) X₀ F₀ φ₀ t p

    Q : Σ MH R → Set
    Q x = Lvl.Asm.AtA.RF i hp ρN ρ₊ ρN₊ K eK sh n h L' (Lvl.At.lowP i hp ρN ρ₊ ρN₊ K eK n h L' (fst (fst x)) (snd (fst x)) , fst x , snd x)

    G : MH → Set
    G mh = Δ₊ (H.M i) (fst mh)

    fr : (x : Σ MH R) → Q x → G (fst x) → X₀ fzero
    fr x c f = fst c fzero f

    ρ' : (mh : MH) → R mh
    ρ' mh = ρN (fst mh) (snd mh) X₀ F₀ φ₀

    e2 : _≡_ {A = MH} (num (suc (H.M i)) (≤p h) , ltA i (≤p h)) (num (suc (H.M (suc i))) h , Lvl.At.B2.hn i hp ρN ρ₊ ρN₊ K eK n h L')
    e2 = pairLt (numP (H.M i) h) (ltA i (≤p h)) (Lvl.At.B2.hn i hp ρN ρ₊ ρN₊ K eK n h L')

  opaque
    unfolding Lvl.Asm.AtA.coneE

    coneLab : (c : LvlS.CS i hp ρN ρ₊ ρN₊ K eK (LvlS.pL i hp ρN ρ₊ ρN₊ K eK L') n (≤p h)) (f : Δ₊ (H.M i) (num (suc (H.M (suc i))) h))
            → fst (fst (LvlS.AtS.coneE i hp ρN ρ₊ ρN₊ K eK sh n h L') c) fzero f
            ≡ fst c fzero (tr (λ c' → Δ₊ (H.M i) c') (sym (numP (H.M i) h)) f)
    coneLab c f =
        coneJ R Q G fr ρ' (ρp i (hρ hp) ρN h X₀ F₀ φ₀) e2 c f
      ∙ ap (fst c fzero) (tr-ap fst (λ c' → Δ₊ (H.M i) c') (sym e2) f
                          ∙ ap (λ p → tr (λ c' → Δ₊ (H.M i) c') p f) (ℕ-isSet _ _ _ _))

------------------------------------------------------------------------
-- The composite letter, moved back along numP.

module Letter (j : ℕᵉ) (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) (eK₁ : DepN.⌈ suc K ⌉ ≡ suc (H.M (suc j)))
              {n : DepN.ℕᵉ} (h : suc (suc K) ≤ᵉ n) (θ : Thᵉ (suc (suc K)) (suc n)) (σ : Thᵉ (suc K) (suc (suc K))) where

  letter : tr (λ c' → Δ₊ (H.M (suc j)) c') (sym (numP (H.M (suc j)) h))
              (Δ₊-comp (fst ΔE (fst (ThE (ap suc eK₁) (ap suc (nP (H.M (suc j)) eK₁ h))) ⌜ θ ⌝ , ltA (suc (suc j)) h))
                       (fst ΔE (fst (ThE (ap suc eK) (ap suc (nP (H.M j) eK ≤r))) ⌜ σ ⌝ , ltA (suc j) {suc K} ≤r)))
         ≡ fst ΔE (fst (ThE (ap suc eK) (ap suc (nP (H.M j) eK (≤p h)))) ⌜ θ ⊙ᵉ σ ⌝ , ltA (suc j) (≤p h))
  letter =
      ap (tr (λ c' → Δ₊ (H.M (suc j)) c') (sym (numP (H.M (suc j)) h)))
         (sym (ΔE-comp s₁ (ltA (suc (suc j)) h) s₂ (ltA (suc j) {suc K} ≤r)))
    ∙ trΔ (sym (numP (H.M (suc j)) h)) (s₁ ⊙ s₂) (<-trans (ltA (suc j) {suc K} ≤r) (ltA (suc (suc j)) h)) (ltA (suc j) (≤p h))
    ∙ ap (λ s → fst ΔE (s , ltA (suc j) (≤p h))) th
    where
      s₁ = fst (ThE (ap suc eK₁) (ap suc (nP (H.M (suc j)) eK₁ h))) ⌜ θ ⌝
      s₂ = fst (ThE (ap suc eK) (ap suc (nP (H.M j) eK ≤r))) ⌜ σ ⌝

      th : fst (ThE refl (ap suc (sym (numP (H.M (suc j)) h)))) (s₁ ⊙ s₂)
         ≡ fst (ThE (ap suc eK) (ap suc (nP (H.M j) eK (≤p h)))) ⌜ θ ⊙ᵉ σ ⌝
      th =
          ap (λ u → fst (ThE refl (ap suc (sym (numP (H.M (suc j)) h)))) (s₁ ⊙ u))
             (ThE-irr (ap suc eK) (ap suc eK) (ap suc (nP (H.M j) eK ≤r)) (ap suc eK₁) ⌜ σ ⌝)
        ∙ ap (fst (ThE refl (ap suc (sym (numP (H.M (suc j)) h)))))
             (R1.ThD-⊙ (ap suc eK) (ap suc eK₁) (ap suc (nP (H.M (suc j)) eK₁ h)) ⌜ θ ⌝ ⌜ σ ⌝)
        ∙ ThE-∘ (ap suc eK) (ap suc (nP (H.M (suc j)) eK₁ h)) (ap suc (sym (numP (H.M (suc j)) h))) (⌜ θ ⌝ ⊙ ⌜ σ ⌝)
        ∙ ap (fst (ThE (ap suc eK) (ap suc (nP (H.M (suc j)) eK₁ h) ∙ ap suc (sym (numP (H.M (suc j)) h))))) (sym (⌜⊙⌝ θ σ))
        ∙ ThE-irr (ap suc eK) (ap suc eK) (ap suc (nP (H.M (suc j)) eK₁ h) ∙ ap suc (sym (numP (H.M (suc j)) h)))
                  (ap suc (nP (H.M j) eK (≤p h))) ⌜ θ ⊙ᵉ σ ⌝

------------------------------------------------------------------------
-- Keep at the label faces of level j+1, from q's label part.

module AtDG (j : ℕᵉ) (hp : HypP j) (ρN : R1N j) (hp₁ : HypP (suc j)) (ρN₁ : R1N (suc j))
            (ρ₂ : H.R1cone (suc (suc j))) (ρN₂ : R1N (suc (suc j)))
            (K : DepN.ℕᵉ) (eK : DepN.⌈ K ⌉ ≡ suc (H.M j)) (eK₁ : DepN.⌈ suc K ⌉ ≡ suc (H.M (suc j)))
            (sh : Lvl.SplitHyp j hp ρN (hρ hp₁) ρN₁ K eK) (sh₁ : Lvl.SplitHyp (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁)
            (L₂ : LvlS.C' (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁)
            {n : DepN.ℕᵉ} (h : suc (suc K) ≤ᵉ n) (θ : Thᵉ (suc (suc K)) (suc n)) where

  private
    L' = LvlS.pL (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ L₂

  -- level j's split label (StepS.split of Assembly.ConeStep.LvlS j)
  labS : {m : DepN.ℕᵉ} (hm : suc K ≤ᵉ m) → LvlS.CS' j hp ρN (hρ hp₁) ρN₁ K eK L' m hm → Thᵉ (suc K) (suc m) → fst L' fzero
  labS {m} hm cw σ = fst (snd (fst (LvlS.AtS.split j hp ρN (hρ hp₁) ρN₁ K eK sh m hm L') cw) ⌜ σ ⌝)

  keepDG : (c : LvlS.CS (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ L' n (≤p h)) (z : LvlS.CS (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ L' (suc K) ≤r)
         → ((g : Δ₊ (H.M (suc j)) (suc (H.M (suc j))))
            → fst (fst (LvlS.AtS.coneE (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ sh₁ n h L₂) c) fzero
                  (Δ₊-comp (fst (LvlS.AtS.thΔ (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ sh₁ n h L₂) ⌜ θ ⌝) g)
            ≡ fst z fzero g)
         → (σ : Thᵉ (suc K) (suc (suc K)))
         → labS ≤r z σ ≡ labS (≤p h) c (θ ⊙ᵉ σ)
  keepDG c z qf σ =
      Kp1.AtS.splitLab j hp ρN (hρ hp₁) ρN₁ K eK sh (suc K) ≤r L' z ⌜ σ ⌝
    ∙ ap (fst z fzero) (Kp1.AtS.thΔ-β j hp ρN (hρ hp₁) ρN₁ K eK sh (suc K) ≤r L' ⌜ σ ⌝)
    ∙ sym (qf gσ)
    ∙ AtLvl.coneLab (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ sh₁ h L₂ c
                    (Δ₊-comp (fst (LvlS.AtS.thΔ (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ sh₁ n h L₂) ⌜ θ ⌝) gσ)
    ∙ ap (λ θ' → fst c fzero (tr (λ c' → Δ₊ (H.M (suc j)) c') (sym (numP (H.M (suc j)) h)) (Δ₊-comp θ' gσ)))
         (Kp1.AtS.thΔ-β (suc j) hp₁ ρN₁ ρ₂ ρN₂ (suc K) eK₁ sh₁ n h L₂ ⌜ θ ⌝)
    ∙ ap (fst c fzero) (Letter.letter j K eK eK₁ h θ σ)
    ∙ sym (ap (fst c fzero) (Kp1.AtS.thΔ-β j hp ρN (hρ hp₁) ρN₁ K eK sh n (≤p h) L' ⌜ θ ⊙ᵉ σ ⌝))
    ∙ sym (Kp1.AtS.splitLab j hp ρN (hρ hp₁) ρN₁ K eK sh n (≤p h) L' c ⌜ θ ⊙ᵉ σ ⌝)
    where
      gσ : Δ₊ (H.M (suc j)) (suc (H.M (suc j)))
      gσ = fst ΔE (fst (ThE (ap suc eK) (ap suc (nP (H.M j) eK ≤r))) ⌜ σ ⌝ , ltA (suc j) {suc K} ≤r)
