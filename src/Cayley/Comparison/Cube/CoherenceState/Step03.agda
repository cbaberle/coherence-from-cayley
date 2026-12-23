{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The coherence condition for arbitrary data: a third face equal to the
-- canonical one along a path κ of lower data stays so at the next level.
--
-- Lower data consist of the base edge and the L-horn.  The path one level up
-- is the pair of κ with a path κ′ of cells, and the step is by path
-- induction.
--
-- A face boundary (Readings.Step16.G.Bdy, thirteen components) splits, by
-- η, into
--
--   BC Γ       the lower data at the context level: the base (γ₂, γ₃,
--              γ₂₃) and the L-horn (γ₁, γ₁₂, γ₁₃);
--   YC Γ w     the third face γᵀ over it;
--   BA A w     the cell lower data over it: the cell base (b₂, b₃, b₂₃)
--              and the cell L-horn (b₁, b₁₂, b₁₃);
--   bdy w y v  the boundary, with lowB and cellB for its parts;
--   canLow, canY   the canonical side: a context closure's self-read
--              lower data and third face (Readings.Step16.G.bdyS's, by
--              refl).
--
-- At a lower-data agreement ω : w₀ ≡ w₁ (the path κ, with the base):
--
--   Coh ω y₀ y₁   tr (YC Γ) ω y₀ ≡ y₁, the coherence condition: the third
--              face is the canonical one moved along ω;
--   datum ω c ω′  from Coh and a cell agreement ω′ over ω (the path κ′, with
--              the cell base), a path of boundaries;
--   pack       one level up (Γ ▷ˢ A), the lower data are pairs, and the
--              third faces over a pair are pairs of a third face and a top
--              label over the boundary;
--   ωNext      the next level's agreement: the Σ-path of ω and ω′;
--   stepCoh    the next level's Coh, at the pair of the old third face
--              and the top label moved along the datum (J);
--   along      Coh carried along the given L-edges' paths (the tower's
--              pL2, pL3) to the step's edges (J);
--   tetWG      Coh one level up at any identifications of the canonical
--              and given lower data with pairs, and of the agreement with
--              ωNext: the three facts that the level step of the cube asks
--              for (N1, N2, N3 in Step12).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.CoherenceState.Step03 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.Model.Contexts using (CS)
open import Cayley.Comparison.Model.Nerve.Base using (module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Triangle.Model using (σ₂)
open import Cayley.Comparison.Cube.Readings.Step02 using (module Rd)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Statement using (module FL2)
import Cayley.Comparison.Cube.Readings.Step16 as TS0

------------------------------------------------------------------------
-- Generic path lemmas.

ap2 : {A B C : Set} (f : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → f a b ≡ f a' b'
ap2 f refl refl = refl

-- carrying a pinned third face along paths of two edges of the given
-- lower data (the cube: the state's L-edges against the step's)
along : {E₂ E₃ W : Set} {Y : W → Set} {T : E₂ → E₃ → Set}
        (gv : E₂ → E₃ → W) (rd : (e₂ : E₂) (e₃ : E₃) → T e₂ e₃ → Y (gv e₂ e₃))
        (trT : {e₂ e₂' : E₂} {e₃ e₃' : E₃} → e₂ ≡ e₂' → e₃ ≡ e₃' → T e₂ e₃ → T e₂' e₃')
        (trT-refl : {e₂ : E₂} {e₃ : E₃} (t : T e₂ e₃) → trT refl refl t ≡ t)
        {w₀ : W} {y₀ : Y w₀} {e₂ e₂' : E₂} {e₃ e₃' : E₃} (p₂ : e₂ ≡ e₂') (p₃ : e₃ ≡ e₃')
        (ω : w₀ ≡ gv e₂ e₃) (t : T e₂ e₃)
      → tr Y ω y₀ ≡ rd e₂ e₃ t
      → tr Y (ω ∙ ap2 gv p₂ p₃) y₀ ≡ rd e₂' e₃' (trT p₂ p₃ t)
along gv rd trT trT-refl refl refl refl t c = c ∙ sym (ap (rd _ _) (trT-refl t))

-- the agreement one level up, rewritten
lem∙r : {A : Set} {x y : A} (q : x ≡ y) → refl ∙ (q ∙ refl) ≡ q
lem∙r refl = refl

tetWG : {W : Set} {Y : W → Set} {U₀ U₁ u₀ u₁ : Σ W Y}
        (N1 : U₀ ≡ u₀) (N2 : U₁ ≡ u₁) (ω₊ : fst u₀ ≡ fst u₁) (Ω : fst U₀ ≡ fst U₁)
      → Ω ≡ ap fst N1 ∙ (ω₊ ∙ sym (ap fst N2))
      → tr Y ω₊ (snd u₀) ≡ snd u₁
      → tr Y Ω (snd U₀) ≡ snd U₁
tetWG {Y = Y} {U₀ = U₀} refl refl ω₊ Ω N3 c = ap (λ p → tr Y p (snd U₀)) (N3 ∙ lem∙r ω₊) ∙ c

------------------------------------------------------------------------
-- In FL₂'s spelling.

module G {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
         (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
         (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
         (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
         (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
         (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
              → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
         (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
         (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
              → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
         (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
         (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
               → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
         (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
         (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl) where

  open FL2 ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm
  open TS0.G ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (Bdy ; TopF)
  open Rd ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm using (module Self)

  ----------------------------------------------------------------------
  -- The parts of a boundary.

  BC : Cx → Set
  BC Γ = Σ (c₂ Γ) λ γ₂ → Σ (c₃ Γ) λ γ₃ → Σ (c₂₃ Γ γ₂ γ₃) λ γ₂₃ →
         Σ (c₁ Γ) λ γ₁ → Σ (c₁₂ Γ γ₁ γ₂) λ γ₁₂ → c₁₃ Γ γ₁ γ₃

  YC : (Γ : Cx) → BC Γ → Set
  YC Γ (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) = cT Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃

  BA : {Γ : Cx} (A : TyS Γ) → BC Γ → Set
  BA A (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) =
    Σ (t₂ A γ₂) λ b₂ → Σ (t₃ A γ₃) λ b₃ → Σ (t₂₃ A γ₂ γ₃ γ₂₃ b₂ b₃) λ b₂₃ →
    Σ (t₁ A γ₁) λ b₁ → Σ (t₁₂ A γ₁ γ₂ γ₁₂ b₁ b₂) λ b₁₂ → t₁₃ A γ₁ γ₃ γ₁₃ b₁ b₃

  bdy : {Γ : Cx} {A : TyS Γ} (w : BC Γ) → YC Γ w → BA A w → Bdy A
  bdy (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) y (b₂ , b₃ , b₂₃ , b₁ , b₁₂ , b₁₃) =
    (γ₁ , γ₂ , γ₃ , γ₁₂ , γ₂₃ , γ₁₃ , y , b₁ , b₂ , b₃ , b₁₂ , b₂₃ , b₁₃)

  lowB : {Γ : Cx} {A : TyS Γ} → Bdy A → BC Γ
  lowB (γ₁ , γ₂ , γ₃ , γ₁₂ , γ₂₃ , γ₁₃ , _) = (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃)

  cellB : {Γ : Cx} {A : TyS Γ} (u : Bdy A) → BA A (lowB {A = A} u)
  cellB (_ , _ , _ , _ , _ , _ , _ , b₁ , b₂ , b₃ , b₁₂ , b₂₃ , b₁₃) = (b₂ , b₃ , b₂₃ , b₁ , b₁₂ , b₁₃)

  -- the canonical side: the self-read lower data and third face of a
  -- context closure (Readings.Step16.G.bdyS's first seven components)
  canLow : {Γ : Cx} (C : FLC Γ) (sc : CS ₑ3 (cM Γ) σ₂) → BC Γ
  canLow {Γ} C sc = (Self.g₂ {Γ} C sc , Self.g₃ {Γ} C sc , Self.g₂₃ {Γ} C sc , Self.g₁ {Γ} C sc , Self.g₁₂ {Γ} C sc , Self.g₁₃ {Γ} C sc)

  canY : {Γ : Cx} (C : FLC Γ) (sc : CS ₑ3 (cM Γ) σ₂) → YC Γ (canLow C sc)
  canY {Γ} C sc = Self.gᵀ {Γ} C sc

  ----------------------------------------------------------------------
  -- The coherence predicate, and the datum.

  Coh : (Γ : Cx) {w₀ w₁ : BC Γ} → w₀ ≡ w₁ → YC Γ w₀ → YC Γ w₁ → Set
  Coh Γ ω y₀ y₁ = tr (YC Γ) ω y₀ ≡ y₁

  datum : {Γ : Cx} {A : TyS Γ} {w₀ w₁ : BC Γ} {y₀ : YC Γ w₀} {y₁ : YC Γ w₁} {v₀ : BA A w₀} {v₁ : BA A w₁}
          (ω : w₀ ≡ w₁) → Coh Γ ω y₀ y₁ → tr (BA A) ω v₀ ≡ v₁ → bdy {A = A} w₀ y₀ v₀ ≡ bdy {A = A} w₁ y₁ v₁
  datum refl refl refl = refl

  ----------------------------------------------------------------------
  -- One level up.

  pack : {Γ : Cx} (A : TyS Γ) (w : BC Γ) → BA A w → BC (Γ ▷ˢ A)
  pack A (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) (b₂ , b₃ , b₂₃ , b₁ , b₁₂ , b₁₃) =
    ((γ₂ , b₂) , (γ₃ , b₃) , (γ₂₃ , b₂₃) , (γ₁ , b₁) , (γ₁₂ , b₁₂) , (γ₁₃ , b₁₃))

  ωNext : {Γ : Cx} (A : TyS Γ) {w₀ w₁ : BC Γ} {v₀ : BA A w₀} {v₁ : BA A w₁}
          (ω : w₀ ≡ w₁) → tr (BA A) ω v₀ ≡ v₁ → pack A w₀ v₀ ≡ pack A w₁ v₁
  ωNext A refl refl = refl

  -- it is the Σ-path of ω and ω′, repackaged
  ωNext-Σ : {Γ : Cx} (A : TyS Γ) {w₀ w₁ : BC Γ} {v₀ : BA A w₀} {v₁ : BA A w₁}
            (ω : w₀ ≡ w₁) (ω′ : tr (BA A) ω v₀ ≡ v₁)
          → ωNext A ω ω′ ≡ ap (λ wv → pack A (fst wv) (snd wv)) (Σ-path {B = BA A} {u = w₀ , v₀} {v = w₁ , v₁} ω ω′)
  ωNext-Σ A refl refl = refl

  stepCoh : {Γ : Cx} (A : TyS Γ) {w₀ w₁ : BC Γ} {y₀ : YC Γ w₀} {y₁ : YC Γ w₁} {v₀ : BA A w₀} {v₁ : BA A w₁}
            (ω : w₀ ≡ w₁) (c : Coh Γ ω y₀ y₁) (ω′ : tr (BA A) ω v₀ ≡ v₁) (t₀ : TopF A (bdy {A = A} w₀ y₀ v₀))
          → Coh (Γ ▷ˢ A) {pack A w₀ v₀} {pack A w₁ v₁} (ωNext A ω ω′) (y₀ , t₀) (y₁ , tr (TopF A) (datum {A = A} ω c ω′) t₀)
  stepCoh A refl refl refl t₀ = refl
