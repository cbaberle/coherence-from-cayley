{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the cones of the assembly are equivalent to table cones,
-- whose restriction to faces is strictly functorial, compatibly with the
-- comparison with the dependent side.
--
-- A table cone is a cone of the previous level with one entry for each face.
-- The equivalence, with the restriction read back along it, is a record
-- State that passes from one level to the next, whatever instance of (C) the
-- level uses.  The rest of the proof of (C) runs on the table cones.
--
-- State k T, at a level k of a tower T (Assembly.Interface): table cones CSt
-- with a comparison eT, a strict restriction restrT whose naturality
-- (compatTᶠ) and functoriality (RTᶠ) are outer (Joint.Step02.OStep's
-- inputs), and an equivalence toA from the tower's cones with
--
--   brA      eSk k T ≡ eT ∘ toA                      (pointwise, inner).
--
-- Ph1 (no step yet):
--   restrA   the tables' restriction read back on the tower's cones;
--   compatA  res θ ∘ eSk ≡ eSk ∘ restrA, from brA and compatTᶠ;
--   pth      restrA θ c ≡ inv eSk (res θ (eSk c)), the cone at which CentreO
--            states (C) (pick at compatA), so R(j, 1) at restrA is (C).
--
-- Ph2 (given the step S at level k, with any centre):
--   OStep at Q := the tower's new family (Face.Qf), Y z := Σ t. z ≡ toA
--   (pC t), Φ z r π (t, q) := (t, π ∙ ap eT q ∙ sym (brA (pC t)));
--   wPE      per face, the data through θ as a table path: dE, then fundE
--            at the step's centre, pth, ap toA (FaceFund's form);
--   toA'     the next level's cones ≃ OStep's tables (split, ΠE, wPE);
--   brA'     eSk (k+1) ≡ O.eS' ∘ toA': at each face, Relations.Step05's
--            face-fund and the path algebra ALG (pick's property);
--   next     the State at k + 1.
--
-- So State iterates along the tower, whatever the instances of (C) are; (C)
-- at a level is R(j, 1) at restrA moved along pth (Relations.Hypotheses).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step06 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ε' ; tr-ap ; Σ-base ; Σ-fib ; apE)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝ ; ΠE ; ΠE-ix)
open import Cayley.Comparison.Assembly.Interface using (StepP ; StepS ; module Face ; Tower ; StepSᵀ ; Cᵀ ; CSᵀ ; e< ; eSk ; _≤ᵉ_ ; ≤r ; ≤p ;
                                    ≡ᶠ→≡ ; ΠTh-fib ; ix-ΠTh-fib ; ΠTh-ext ; _,ᵉ_)
open import Cayley.Comparison.Assembly.Joint.Step02 using (module OStep)
open import Cayley.Comparison.Coherence.Relations.Step01 using (fundE ; pick ; pre∙)
open import Cayley.Comparison.Coherence.Relations.Step05 using (module FaceS ; module FaceFund ; tr-Qf)
open import Cayley.Comparison.DependentSide.Layers using (Rel)
open import Cayley.Comparison.DependentSide.Thinnings using (Th)

------------------------------------------------------------------------
-- Generic lemmas.

pre∙-β : {A : Set} {a b : A} (p : a ≡ b) (x : A) (q : b ≡ x) → fst (pre∙ p x) q ≡ p ∙ q
pre∙-β refl x q = refl

ix-tr : {S : Set} {a b : ℕᵉ} (P : S → Thᵉ a b → Set) (θ : Thᵉ a b) {s s' : S} (p : s ≡ s') (t : ΠTh a b (P s))
      → ix {a} {b} {P s'} (tr (λ s → ΠTh a b (P s)) p t) θ ≡ tr (λ s → P s θ) p (ix {a} {b} {P s} t θ)
ix-tr P θ refl t = refl

-- The face's path algebra: the transported face step is Φ at the table
-- path, given pick's property pk.
ALG : {Bc Bk Ct : Set} (fA : Bc → Bk) (eT : Ct → Bk) (tA : Bc → Ct) (bA : (u : Bc) → fA u ≡ eT (tA u))
      {r r₂ : Bk} {y : Ct} {ra z₀ w : Bc}
      (a : r ≡ r₂) (π : r₂ ≡ eT y) (s : y ≡ tA ra) (ε₀ : r ≡ fA z₀) (pth : ra ≡ z₀) (γ : z₀ ≡ w)
      (pk : ε₀ ∙ ap fA (sym pth) ≡ a ∙ π ∙ ap eT s ∙ sym (bA ra))
    → sym a ∙ ε₀ ∙ ap fA γ ≡ π ∙ ap eT (s ∙ ap tA (pth ∙ γ)) ∙ sym (bA w)
ALG fA eT tA bA refl refl refl ε₀ refl refl pk = pk

------------------------------------------------------------------------
-- The state at a level.

record State (k : ℕᵉ) (T : Tower k) : SSet₂ where
  field
    CSt      : Cᵀ k T → (n : ℕᵉ) → k ≤ᵉ n → Set
    eT       : (L : Cᵀ k T) (n : ℕᵉ) (h : k ≤ᵉ n) → CSt L n h → Sk k (fst (e< k T) L) n
    restrT   : (L : Cᵀ k T) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CSt L n hn → CSt L m hm
    compatTᶠ : (L : Cᵀ k T) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CSt L n hn)
             → res k (fst (e< k T) L) θ (eT L n hn c) ≡ᶠ eT L m hm (restrT L θ hm hn c)
    RTᶠ      : (L : Cᵀ k T) {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m))
               (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CSt L n hn)
             → restrT L (θ ⊙ᵉ υ) hl hn c ≡ᶠ restrT L υ hl hm (restrT L θ hm hn c)
    toA      : (L : Cᵀ k T) (n : ℕᵉ) (h : k ≤ᵉ n) → CSᵀ k T L n h ≃ CSt L n h
    brA      : (L : Cᵀ k T) (n : ℕᵉ) (h : k ≤ᵉ n) (c : CSᵀ k T L n h)
             → fst (eSk k T L n h) c ≡ eT L n h (fst (toA L n h) c)

------------------------------------------------------------------------
-- Ph1: the tables' restriction on the tower's cones.

module Ph1 (k : ℕᵉ) (T : Tower k) (st : State k T) where

  open State st

  restrA : (L : Cᵀ k T) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CSᵀ k T L n hn → CSᵀ k T L m hm
  restrA L {m} {n} θ hm hn c = inv (toA L m hm) (restrT L θ hm hn (fst (toA L n hn) c))

  compatA : (L : Cᵀ k T) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CSᵀ k T L n hn)
          → res k (fst (e< k T) L) θ (fst (eSk k T L n hn) c) ≡ fst (eSk k T L m hm) (restrA L θ hm hn c)
  compatA L {m} {n} θ hm hn c =
      ap (res k (fst (e< k T) L) θ) (brA L n hn c)
    ∙ ≡ᶠ→≡ (compatTᶠ L θ hm hn (fst (toA L n hn) c))
    ∙ ap (eT L m hm) (sym (inv-ε (toA L m hm) (restrT L θ hm hn (fst (toA L n hn) c))))
    ∙ sym (brA L m hm (restrA L θ hm hn c))

  pth : (L : Cᵀ k T) {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CSᵀ k T L n hn)
      → restrA L θ hm hn c ≡ inv (eSk k T L m hm) (res k (fst (e< k T) L) θ (fst (eSk k T L n hn) c))
  pth L {m} {n} θ hm hn c =
    fst (pick (eSk k T L m hm) (restrA L θ hm hn c) (res k (fst (e< k T) L) θ (fst (eSk k T L n hn) c)) (compatA L θ hm hn c))

------------------------------------------------------------------------
-- Ph2: the next level, over the step S.

module Ph2 (k : ℕᵉ) (T : Tower k) (P : StepP k (Cᵀ k T) (CSᵀ k T)) (S : StepSᵀ k (T ,ᵉ P)) (st : State k T) where

  open State st
  open Ph1 k T st

  -- The tower's new family, the tables' per-face data, and the face map.
  Qf : (L' : StepP.C' P) → Sk k (fst (e< k T) (StepP.pL P L')) k → Set
  Qf = Face.Qf k (e< k T) (eSk k T) (StepP.pL P) (StepP.pX P) (StepP.pC P) S

  Y : (L' : StepP.C' P) → CSt (StepP.pL P L') k ≤r → Set
  Y L' z = Σ (StepP.pX P L') (λ t → z ≡ fst (toA (StepP.pL P L') k ≤r) (StepP.pC P L' t))

  Φ : (L' : StepP.C' P) (z : CSt (StepP.pL P L') k ≤r) (r : Sk k (fst (e< k T) (StepP.pL P L')) k)
    → r ≡ eT (StepP.pL P L') k ≤r z → Y L' z → Qf L' r
  Φ L' z r π (t , q) = t , (π ∙ ap (eT (StepP.pL P L') k ≤r) q ∙ sym (brA (StepP.pL P L') k ≤r (StepP.pC P L' t)))

  module O (L' : StepP.C' P) =
    OStep k (fst (e< k T) (StepP.pL P L')) (Qf L') (CSt (StepP.pL P L')) (eT (StepP.pL P L')) (restrT (StepP.pL P L'))
          (Y L') (Φ L') (compatTᶠ (StepP.pL P L')) (RTᶠ (StepP.pL P L'))

  -- The layered relation through a face, and its contractible total.
  RelF : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
       → CSᵀ k T (StepP.pL P L') k ≤r → Set
  RelF L' n h θ c z = Rel (StepS.nL S (StepP.pL P L')) (StepS.TL S (StepP.pL P L')) (StepS.K S L' n h ⌜ θ ⌝ c) (fst (StepS.lay S (StepP.pL P L')) z)

  icP : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
      → isContr (Σ (CSᵀ k T (StepP.pL P L') k ≤r) (RelF L' n h θ c))
  icP L' n h θ c =
    FaceFund.icP (StepS.nL S (StepP.pL P L')) (StepS.TL S (StepP.pL P L')) {X = StepP.pX P L'} (eSk k T (StepP.pL P L') k ≤r)
                 (StepS.lay S (StepP.pL P L')) (StepS.K S L' n h ⌜ θ ⌝ c) (StepS.ffl S L' n h ⌜ θ ⌝ c) (StepP.pC P L')
                 (res k (fst (e< k T) (StepP.pL P L')) θ (fst (eSk k T (StepP.pL P L') n (≤p h)) c)) (StepS.centre S L' n h θ c)

  -- The restricted table cone at a face.
  yT : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
     → CSt (StepP.pL P L') k ≤r
  yT L' n h θ c = restrT (StepP.pL P L') θ ≤r (≤p h) (fst (toA (StepP.pL P L') n (≤p h)) c)

  -- The data through θ at a label, as a table path: dE, fundE at the
  -- step's centre, pth, ap toA.
  F : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
      (t : StepP.pX P L')
    → StepS.D S L' n h ⌜ θ ⌝ c t ≃ (yT L' n h θ c ≡ fst (toA (StepP.pL P L') k ≤r) (StepP.pC P L' t))
  F L' n h θ c t =
      StepS.dE S L' n h ⌜ θ ⌝ c t
    ● fundE (StepS.centre S L' n h θ c) (icP L' n h θ c) (StepP.pC P L' t)
    ● pre∙ (pth (StepP.pL P L') θ ≤r (≤p h) c) (StepP.pC P L' t)
    ● apE (toA (StepP.pL P L') k ≤r)
    ● pre∙ (sym (inv-ε (toA (StepP.pL P L') k ≤r) (yT L' n h θ c))) (fst (toA (StepP.pL P L') k ≤r) (StepP.pC P L' t))

  γ : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
      (t : StepP.pX P L') (d : StepS.D S L' n h ⌜ θ ⌝ c t)
    → inv (eSk k T (StepP.pL P L') k ≤r) (res k (fst (e< k T) (StepP.pL P L')) θ (fst (eSk k T (StepP.pL P L') n (≤p h)) c)) ≡ StepP.pC P L' t
  γ L' n h θ c t d = fst (fundE (StepS.centre S L' n h θ c) (icP L' n h θ c) (StepP.pC P L' t)) (fst (StepS.dE S L' n h ⌜ θ ⌝ c t) d)

  F-β : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
        (t : StepP.pX P L') (d : StepS.D S L' n h ⌜ θ ⌝ c t)
      → fst (F L' n h θ c t) d
      ≡ sym (inv-ε (toA (StepP.pL P L') k ≤r) (yT L' n h θ c)) ∙ ap (fst (toA (StepP.pL P L') k ≤r)) (pth (StepP.pL P L') θ ≤r (≤p h) c ∙ γ L' n h θ c t d)
  F-β L' n h θ c t d =
      pre∙-β (sym (inv-ε (toA (StepP.pL P L') k ≤r) (yT L' n h θ c))) _ _
    ∙ ap (λ u → sym (inv-ε (toA (StepP.pL P L') k ≤r) (yT L' n h θ c)) ∙ ap (fst (toA (StepP.pL P L') k ≤r)) u)
         (pre∙-β (pth (StepP.pL P L') θ ≤r (≤p h) c) (StepP.pC P L' t) (γ L' n h θ c t d))

  wPE : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
      → Σ (StepP.pX P L') (StepS.D S L' n h ⌜ θ ⌝ c) ≃ Y L' (yT L' n h θ c)
  wPE L' n h θ c = Σ-fib (F L' n h θ c)

  -- The next level's cones as OStep's tables.
  toA' : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) → StepS.CS' S L' n h ≃ O.CS' L' n h
  toA' L' n h =
      StepS.split S L' n h
    ● Σ-fib (λ c → ΠE (suc k) (suc n) (λ θ → Σ (StepP.pX P L') (StepS.D S L' n h θ c))
                 ● ΠTh-fib (suc k) (suc n) {λ θ → Σ (StepP.pX P L') (StepS.D S L' n h ⌜ θ ⌝ c)} {λ θ → Y L' (yT L' n h θ c)}
                           (λ θ → wPE L' n h θ c))
    ● Σ-base (toA (StepP.pL P L') n (≤p h)) (λ x → ΠTh (suc k) (suc n) (λ θ → Y L' (restrT (StepP.pL P L') θ ≤r (≤p h) x)))

  -- The bridge, on split cones.
  bridgeSp : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (c : CSᵀ k T (StepP.pL P L') n (≤p h))
             (w : (θ : Th ⌈ suc k ⌉ ⌈ suc n ⌉) → Σ (StepP.pX P L') (StepS.D S L' n h θ c))
           → _≡_ {A = Sk (suc k) (O.D' L') n}
                 (fst (eSk k T (StepP.pL P L') n (≤p h)) c ,
                  fst (Face.coneE k (e< k T) (eSk k T) (StepP.pL P) (StepP.pX P) (StepP.pC P) S L' n h c) w)
                 (O.eS' L' n h (fst (toA (StepP.pL P L') n (≤p h)) c ,
                                fst (ΠTh-fib (suc k) (suc n) {λ θ → Σ (StepP.pX P L') (StepS.D S L' n h ⌜ θ ⌝ c)} {λ θ → Y L' (yT L' n h θ c)}
                                             (λ θ → wPE L' n h θ c))
                                    (fst (ΠE (suc k) (suc n) (λ θ → Σ (StepP.pX P L') (StepS.D S L' n h θ c))) w)))
  bridgeSp L' n h c w =
    Σ-path (brA L n (≤p h) c)
      (ΠTh-ext (suc k) (suc n) {λ θ → Qf L' (res k D θ (eT L n (≤p h) x))} _ _ (λ θ →
          ix-tr (λ ℓ θ → Qf L' (res k D θ ℓ)) θ (brA L n (≤p h) c) _
        ∙ tr-ap (Qf L') (res k D θ) (brA L n (≤p h) c) _
        ∙ ap (tr (Qf L') (ap (res k D θ) (brA L n (≤p h) c)))
             (Face.coneE-ix k (e< k T) (eSk k T) (StepP.pL P) (StepP.pX P) (StepP.pC P) S L' n h c w θ
              ∙ FaceS.face-fund k (e< k T) (eSk k T) (StepP.pL P) (StepP.pX P) (StepP.pC P) S L' n h θ c (fst (w ⌜ θ ⌝)) (snd (w ⌜ θ ⌝)))
        ∙ tr-Qf (λ t → fst (eSk k T L k ≤r) (StepP.pC P L' t)) (ap (res k D θ) (brA L n (≤p h) c)) (fst (w ⌜ θ ⌝)) _
        ∙ ap (λ u → fst (w ⌜ θ ⌝) , u)
             (ALG (fst (eSk k T L k ≤r)) (eT L k ≤r) (fst (toA L k ≤r)) (brA L k ≤r)
                  (ap (res k D θ) (brA L n (≤p h) c)) (≡ᶠ→≡ (compatTᶠ L θ ≤r (≤p h) x))
                  (sym (inv-ε (toA L k ≤r) (yT L' n h θ c))) (sym (ε' (eSk k T L k ≤r) (res k D θ (fst (eSk k T L n (≤p h)) c))))
                  (pth L θ ≤r (≤p h) c) (γ L' n h θ c (fst (w ⌜ θ ⌝)) (snd (w ⌜ θ ⌝)))
                  (snd (pick (eSk k T L k ≤r) (restrA L θ ≤r (≤p h) c) (res k D θ (fst (eSk k T L n (≤p h)) c)) (compatA L θ ≤r (≤p h) c)))
              ∙ ap (λ u → ≡ᶠ→≡ (compatTᶠ L θ ≤r (≤p h) x) ∙ ap (eT L k ≤r) u ∙ sym (brA L k ≤r (StepP.pC P L' (fst (w ⌜ θ ⌝)))))
                   (sym (F-β L' n h θ c (fst (w ⌜ θ ⌝)) (snd (w ⌜ θ ⌝)))))
        ∙ sym (ap (Φ L' (yT L' n h θ c) (res k D θ (eT L n (≤p h) x)) (≡ᶠ→≡ (compatTᶠ L θ ≤r (≤p h) x)))
                  (ix-ΠTh-fib (suc k) (suc n) {λ θ → Σ (StepP.pX P L') (StepS.D S L' n h ⌜ θ ⌝ c)} {λ θ → Y L' (yT L' n h θ c)}
                              (λ θ → wPE L' n h θ c) (fst (ΠE (suc k) (suc n) (λ θ → Σ (StepP.pX P L') (StepS.D S L' n h θ c))) w) θ
                   ∙ ap (fst (wPE L' n h θ c)) (ΠE-ix (suc k) (suc n) (λ θ → Σ (StepP.pX P L') (StepS.D S L' n h θ c)) w θ)))
        ∙ sym (≡ᶠ→≡ (ix-tab {suc k} {suc n} {λ θ → Qf L' (res k D θ (eT L n (≤p h) x))} (O.Φs L' n h (x , tw) ) θ))))
    where
      L : Cᵀ k T
      L = StepP.pL P L'
      D : Dep< k
      D = fst (e< k T) L
      x : CSt L n (≤p h)
      x = fst (toA L n (≤p h)) c
      tw : ΠTh (suc k) (suc n) (λ θ → Y L' (restrT L θ ≤r (≤p h) x))
      tw = fst (ΠTh-fib (suc k) (suc n) {λ θ → Σ (StepP.pX P L') (StepS.D S L' n h ⌜ θ ⌝ c)} {λ θ → Y L' (yT L' n h θ c)}
                        (λ θ → wPE L' n h θ c))
               (fst (ΠE (suc k) (suc n) (λ θ → Σ (StepP.pX P L') (StepS.D S L' n h θ c))) w)

  brA' : (L' : StepP.C' P) (n : ℕᵉ) (h : suc k ≤ᵉ n) (cw : StepS.CS' S L' n h)
       → fst (eSk (suc k) ((T ,ᵉ P) ,ᵉ S) L' n h) cw ≡ O.eS' L' n h (fst (toA' L' n h) cw)
  brA' L' n h cw = bridgeSp L' n h (fst (fst (StepS.split S L' n h) cw)) (snd (fst (StepS.split S L' n h) cw))

  -- The state at level k + 1.
  next : State (suc k) ((T ,ᵉ P) ,ᵉ S)
  next = record
    { CSt      = λ L' → O.CS' L'
    ; eT       = λ L' → O.eS' L'
    ; restrT   = λ L' → O.restr' L'
    ; compatTᶠ = λ L' → O.compat'ᶠ L'
    ; RTᶠ      = λ L' → O.R'ᶠ L'
    ; toA      = toA'
    ; brA      = brA' }
