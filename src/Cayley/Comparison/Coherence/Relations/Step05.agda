{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The comparison of a cone with the dependent side at a new face, written as
-- the path that the contractibility of the data through the face provides.
--
-- The induction step of the assembly computes this value by a chain of
-- transports (Assembly.FaceStep.faceAt).  Step06 needs it in the form below,
-- to compare the result with the table cones.
--
-- Assembly.Interface.Face.face ends with Assembly.FaceStep.faceAt, whose
-- last step is the transport Assembly.FaceStep.faceAtTrE (trE'ᶠ here, at
-- faceAt's parameters), whose computation rule trE'-β is refl.  Then:
--
--   faceAt-β   faceAt's forward map as three transports;
--   FaceFund   at a boundary r with centre ρ, the face step's value at a
--              label t is (t , sym (ε' eS r) ∙ ap eS γ), where
--              γ = fundE ρ icP (pC t) x is the path from inv eS r to the
--              label's cone that contractibility of the layered relation
--              gives (Lev.Next.face's form); by contrJ over the
--              contractible total, from the value at the centre, where it
--              is ε' eS r (half-adjoint algebra, G1);
--   face-fund  the same for Face.face over a generic StepS (refl to
--              FaceFund.val, so instances are substitutions).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Step05 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘ ; ap-∙ ; ε' ; tr-ap ; tr-sym-cancel ; trE ; Σ-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.DependentSide.Layers using (Tel ; Pt ; RelT ; Rel ; FFL ; layers)
open import Cayley.Comparison.Assembly.FaceStep using (faceAt ; faceAtTrE)
open import Cayley.Comparison.Assembly.Interface using (StepS ; module Face ; _≤ᵉ_ ; ≤r ; ≤p)
open import Cayley.Comparison.Coherence.Relations.Step01 using (fundE ; fundE-at ; contrJ ; contr-path ; ∙-assoc)

------------------------------------------------------------------------
-- faceAt's last transport, at faceAt's parameters.

trE'ᶠ : (n : ℕ) (T : Tel n) {B : Set} (e : B ≃ Pt n T) (Q : B → Set) (K : RelT n T) (h : FFL n T K)
        (c₀ : Pt n T) (r₀ : Rel n T K c₀) {A : Set} (P : A → Set) {x y : A} → x ≡ y → P x ≃ P y
trE'ᶠ n T e Q K h c₀ r₀ = faceAtTrE

trE'-β : (n : ℕ) (T : Tel n) {B : Set} (e : B ≃ Pt n T) (Q : B → Set) (K : RelT n T) (h : FFL n T K)
         (c₀ : Pt n T) (r₀ : Rel n T K c₀) {A : Set} (P : A → Set) {x y : A} (p : x ≡ y) (u : P x)
       → fst (trE'ᶠ n T e Q K h c₀ r₀ P p) u ≡ tr P p u
trE'-β n T e Q K h c₀ r₀ P refl u = refl

trE-β : {A : Set} (P : A → Set) {x y : A} (p : x ≡ y) (u : P x) → fst (trE P p) u ≡ tr P p u
trE-β P refl u = refl

------------------------------------------------------------------------
-- Generic path lemmas.

trC : {A : Set} (P : A → Set) {x y z : A} (q : x ≡ y) (p : y ≡ z) (u : P x) → tr P p (tr P q u) ≡ tr P (q ∙ p) u
trC P refl p u = refl

ap-fst-Σ : {A : Set} {B : A → Set} {u v : Σ A B} (p : fst u ≡ fst v) (q : tr B p (snd u) ≡ snd v)
         → ap fst (Σ-path {B = B} {u = u} {v = v} p q) ≡ p
ap-fst-Σ {u = a , b} {v = .a , .b} refl refl = refl

G2 : {B : Set} {s t w₁ w₂ : B} (a : s ≡ t) (E : t ≡ w₁) (F : t ≡ w₂) → sym (a ∙ E) ∙ a ∙ F ≡ sym E ∙ F
G2 refl E F = refl

G1 : {A B : Set} (f : A → B) (h : A → A) (H : (z : A) → h z ≡ z) {u v : A} (p : u ≡ v) {w₁ w₂ : B}
     (E : f u ≡ w₁) (F : f v ≡ w₂)
   → sym (ap f (H u) ∙ E) ∙ ap (λ z → f (h z)) p ∙ ap f (H v) ∙ F ≡ sym E ∙ ap f p ∙ F
G1 f h H {u} refl E F = G2 (ap f (H u)) E F

sym-sym-unit : {A : Set} {x y : A} (p : x ≡ y) → sym (sym p ∙ refl) ≡ p
sym-sym-unit refl = refl

tr-Qf : {X B : Set} (g : X → B) {w w' : B} (p : w ≡ w') (t : X) (q : w ≡ g t)
      → tr (λ v → Σ X (λ x → v ≡ g x)) p (t , q) ≡ (t , sym p ∙ q)
tr-Qf g refl t q = refl

------------------------------------------------------------------------
-- faceAt's forward map.

faceAt-β : (n : ℕ) (T : Tel n) {B : Set} (e : B ≃ Pt n T) (Q : B → Set) (K : RelT n T) (h : FFL n T K)
           (c₀ : Pt n T) (r₀ : Rel n T K c₀) (b : B) (q : Q b) (r : Rel n T K (fst e b))
         → fst (faceAt n T e Q K h c₀ r₀) ((b , q) , r)
         ≡ tr (λ c → Q (inv e c)) (ap fst (isContr→isProp (layers n T K h) (fst (layers n T K h)) (c₀ , r₀)))
              (tr (λ cr → Q (inv e (fst cr))) (sym (snd (layers n T K h) (fst e b , r)))
                  (fst (trE Q (sym (inv-η e b))) q))
faceAt-β n T e Q K h c₀ r₀ b q r =
  trE'-β n T e Q K h c₀ r₀ (λ c → Q (inv e c)) (ap fst (isContr→isProp (layers n T K h) (fst (layers n T K h)) (c₀ , r₀))) _

------------------------------------------------------------------------
-- The face step at a boundary, in fundE form.

module FaceFund (n : ℕ) (T : Tel n) {Bc Bk X : Set} (eA : Bc ≃ Bk) (lay : Bc ≃ Pt n T)
                (K : RelT n T) (ff : FFL n T K) (pC : X → Bc) (r : Bk)
                (ρ : Rel n T K (fst lay (inv eA r))) where

  Qf : Bk → Set
  Qf w = Σ X (λ x → w ≡ fst eA (pC x))

  e' : Bk ≃ Pt n T
  e' = ≃-sym eA ● lay

  P : Bc → Set
  P z = Rel n T K (fst lay z)

  icP : isContr (Σ Bc P)
  icP = contr-≃ (Σ-base lay (Rel n T K)) (layers n T K ff)

  c₀ : Pt n T
  c₀ = fst lay (inv eA r)

  FP : fst eA (inv lay c₀) ≡ r
  FP = ap (fst eA) (inv-η lay (inv eA r)) ∙ inv-ε eA r

  -- Face.face's last three steps, at the boundary of a cone z.
  val : (z : Bc) (x : P z) (qq : Qf (fst eA z)) → Qf r
  val z x qq = fst (trE Qf FP) (fst (faceAt n T e' Qf K ff c₀ ρ) ((fst eA z , qq) , fst (trE P (sym (inv-η eA z))) x))

  Gp : (z : Bc) (x : P z) → r ≡ fst eA z
  Gp z x = sym (ε' eA r) ∙ ap (fst eA) (fst (fundE ρ icP z) x)

  private
    z₀ : Bc
    z₀ = inv eA r

    L = layers n T K ff

    d₂ : P (inv eA (fst eA z₀))
    d₂ = fst (trE P (sym (inv-η eA z₀))) ρ

    x₁ : Σ (Pt n T) (Rel n T K)
    x₁ = fst e' (fst eA z₀) , d₂

    α : fst (fst L) ≡ c₀
    α = ap fst (isContr→isProp L (fst L) (c₀ , ρ))

    m : Σ Bc P → Σ (Pt n T) (Rel n T K)
    m zx = fst lay (fst zx) , snd zx

    σ : _≡_ {A = Σ Bc P} (inv eA (fst eA z₀) , d₂) (z₀ , ρ)
    σ = Σ-path {B = P} (inv-η eA z₀) (ap (tr P (inv-η eA z₀)) (trE-β P (sym (inv-η eA z₀)) ρ) ∙ tr-sym-cancel P (inv-η eA z₀) ρ)

    -- The path of faceAt's transports, through the canonical one.
    mid : ap (λ cr → inv e' (fst cr)) (sym (snd L x₁)) ∙ ap (inv e') α
        ≡ ap (λ z → fst eA (inv lay (fst lay z))) (inv-η eA z₀)
    mid =
        ap (λ u → ap (λ cr → inv e' (fst cr)) (sym (snd L x₁)) ∙ u) (sym (ap-∘ fst (inv e') (isContr→isProp L (fst L) (c₀ , ρ))))
      ∙ sym (ap-∙ (λ cr → inv e' (fst cr)) (sym (snd L x₁)) (isContr→isProp L (fst L) (c₀ , ρ)))
      ∙ ap (ap (λ cr → inv e' (fst cr))) (contr-path L (sym (snd L x₁) ∙ isContr→isProp L (fst L) (c₀ , ρ)) (ap m σ))
      ∙ sym (ap-∘ m (λ cr → inv e' (fst cr)) σ)
      ∙ ap-∘ fst (λ z → fst eA (inv lay (fst lay z))) σ
      ∙ ap (ap (λ z → fst eA (inv lay (fst lay z)))) (ap-fst-Σ {B = P} (inv-η eA z₀) _)

    Γ : fst eA z₀ ≡ r
    Γ = sym (inv-η e' (fst eA z₀)) ∙ ap (λ cr → inv e' (fst cr)) (sym (snd L x₁)) ∙ ap (inv e') α ∙ FP

    Γ-ε : Γ ≡ ε' eA r
    Γ-ε =
        ap (λ u → sym (inv-η e' (fst eA z₀)) ∙ u)
           (sym (∙-assoc (ap (λ cr → inv e' (fst cr)) (sym (snd L x₁))) (ap (inv e') α) FP)
            ∙ ap (λ u → u ∙ FP) mid)
      ∙ G1 (fst eA) (λ z → inv lay (fst lay z)) (inv-η lay) (inv-η eA z₀) (inv-ε eA (fst eA z₀)) (inv-ε eA r)

    base : (qq : Qf (fst eA z₀)) → val z₀ ρ qq ≡ tr Qf (sym (Gp z₀ ρ)) qq
    base qq =
        trE-β Qf FP _
      ∙ ap (tr Qf FP) (faceAt-β n T e' Qf K ff c₀ ρ (fst eA z₀) qq d₂)
      ∙ ap (λ u → tr Qf FP (tr (λ c → Qf (inv e' c)) α (tr (λ cr → Qf (inv e' (fst cr))) (sym (snd L x₁)) u)))
           (trE-β Qf (sym (inv-η e' (fst eA z₀))) qq)
      ∙ ap (λ u → tr Qf FP (tr (λ c → Qf (inv e' c)) α u)) (tr-ap Qf (λ cr → inv e' (fst cr)) (sym (snd L x₁)) _)
      ∙ ap (tr Qf FP) (tr-ap Qf (inv e') α _)
      ∙ ap (λ u → tr Qf FP (tr Qf (ap (inv e') α) u)) (trC Qf (sym (inv-η e' (fst eA z₀))) (ap (λ cr → inv e' (fst cr)) (sym (snd L x₁))) qq)
      ∙ ap (tr Qf FP) (trC Qf _ (ap (inv e') α) qq)
      ∙ trC Qf _ FP qq
      ∙ ap (λ u → tr Qf u qq)
           (∙-assoc (sym (inv-η e' (fst eA z₀)) ∙ ap (λ cr → inv e' (fst cr)) (sym (snd L x₁))) (ap (inv e') α) FP
            ∙ ∙-assoc (sym (inv-η e' (fst eA z₀))) (ap (λ cr → inv e' (fst cr)) (sym (snd L x₁))) (ap (inv e') α ∙ FP)
            ∙ Γ-ε
            ∙ sym (sym-sym-unit (ε' eA r))
            ∙ ap (λ u → sym (sym (ε' eA r) ∙ ap (fst eA) u)) (sym (fundE-at ρ icP)))

  -- The value at every cone, by contrJ from the centre.
  val-fund : (z : Bc) (x : P z) (qq : Qf (fst eA z)) → val z x qq ≡ tr Qf (sym (Gp z x)) qq
  val-fund z x = contrJ icP (λ z x → (qq : Qf (fst eA z)) → val z x qq ≡ tr Qf (sym (Gp z x)) qq) {z₀} {ρ} base z x

  -- At a label's cone.
  val-label : (t : X) (x : P (pC t)) → val (pC t) x (t , refl) ≡ (t , Gp (pC t) x)
  val-label t x =
      val-fund (pC t) x (t , refl)
    ∙ tr-Qf (λ y → fst eA (pC y)) (sym (Gp (pC t) x)) t refl
    ∙ ap (λ u → t , u) (∙-unitʳ (sym (sym (Gp (pC t) x))) ∙ sym-sym' (Gp (pC t) x))
    where
      sym-sym' : {A : Set} {a b : A} (p : a ≡ b) → sym (sym p) ≡ p
      sym-sym' refl = refl

------------------------------------------------------------------------
-- Face.face over a generic step.

module FaceS (k : ℕᵉ) {C : Set₁} {CS : C → (n : ℕᵉ) → k ≤ᵉ n → Set} (e : C ≃ Dep< k)
             (eS : (L : C) (n : ℕᵉ) (h : k ≤ᵉ n) → CS L n h ≃ Sk k (fst e L) n)
             {C' : Set₁} (pL : C' → C) (pX : C' → Set) (pC : (L' : C') → pX L' → CS (pL L') k ≤r)
             (S : StepS k C CS e eS C' pL pX pC) where

  -- The path the face step gives at a label (FaceFund.Gp at the step's readings).
  Gpf : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS (pL L') n (≤p h)) (z : CS (pL L') k ≤r)
      → Rel (StepS.nL S (pL L')) (StepS.TL S (pL L')) (StepS.K S L' n h ⌜ θ ⌝ c) (fst (StepS.lay S (pL L')) z)
      → res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c) ≡ fst (eS (pL L') k ≤r) z
  Gpf L' n h θ c =
    FaceFund.Gp (StepS.nL S (pL L')) (StepS.TL S (pL L')) {X = pX L'} (eS (pL L') k ≤r) (StepS.lay S (pL L'))
                (StepS.K S L' n h ⌜ θ ⌝ c) (StepS.ffl S L' n h ⌜ θ ⌝ c) (pC L')
                (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c)) (StepS.centre S L' n h θ c)

  face-fund : (L' : C') (n : ℕᵉ) (h : suc k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS (pL L') n (≤p h))
              (t : pX L') (d : StepS.D S L' n h ⌜ θ ⌝ c t)
            → fst (Face.face k e eS pL pX pC S L' n h θ c) (t , d)
            ≡ (t , Gpf L' n h θ c (pC L' t) (fst (StepS.dE S L' n h ⌜ θ ⌝ c t) d))
  face-fund L' n h θ c t d =
    FaceFund.val-label (StepS.nL S (pL L')) (StepS.TL S (pL L')) {X = pX L'} (eS (pL L') k ≤r) (StepS.lay S (pL L'))
                       (StepS.K S L' n h ⌜ θ ⌝ c) (StepS.ffl S L' n h ⌜ θ ⌝ c) (pC L')
                       (res k (fst e (pL L')) θ (fst (eS (pL L') n (≤p h)) c)) (StepS.centre S L' n h θ c)
                       t (fst (StepS.dE S L' n h ⌜ θ ⌝ c t) d)
