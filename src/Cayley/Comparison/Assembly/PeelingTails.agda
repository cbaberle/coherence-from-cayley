{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A telescope peeled against a smaller one that is one level shorter, with
-- its last two levels treated separately, as the cells of a cone require.
--
-- The cones of Assembly.Cones have one level more in their top telescopes
-- (Tops, left-nested by level) than the data below them, and the last one is
-- given separately.  In the split of a cone, the big cone (data of degrees
-- ≤ M + 1) is peeled against the small cone (degrees ≤ M) through the
-- second-object split (Assembly.SecondObject): the big cone's levels 0 … k -
-- 1 against the small cone's (Peel), its level k against the small cone's
-- last level (not a level of a peelable telescope), and its level k + 1,
-- whose rest is contractible (words from the top to the lower objects are
-- too short).  So both sides are written with each level's family over the
-- base at that level ("shifted"): the last level of a cone at base g is Ab k
-- g, with no base at level k + 1 needed.
--
--   Tail.E1  : Σ (Pb k) (Ab k) ≃ Σ (Σ (Ps k) (As k)) (Last k)
--              (rest at level k ≃ the small side's last level);
--   Tail.E2  : Σ (Pb (k+1)) (Ab (k+1))
--                ≃ Σ (Σ (Ps k) (As k)) (λ μ → Σ (Last k μ) (Top (k+1) …))
--              (and the rest at level k + 1 contractible);
--   EvalTail : the same with the top parts evaluated
--              (Assembly.PeelingPerIndex.EvalI), given (R2) at every level
--              including the two of the tail:
--                Σ (Pb (k+1)) (Ab (k+1))
--                  ≃ Σ (Σ (Ps k) (As k)) (λ μ → (x : I) → Θ x μ).
--
-- Plain HoTT over outer levels; generic in every type.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.PeelingTails where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Σ-fib ; Σ-base ; trE ; ×-equiv)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Comparison.Assembly.Peeling using (module Peel ; reassoc ; ΠΣ)
open import Cayley.Comparison.Assembly.PeelingPerIndex using (module EvalI)

contr⊤ : {A : Set} → isContr A → A ≃ ⊤
contr⊤ (a , p) = (λ _ → tt) , qinv→isEquiv (λ _ → a) p (λ _ → refl)

×⊤ : {A : Set} → (A × ⊤) ≃ A
×⊤ = fst , qinv→isEquiv (λ a → a , tt) (λ _ → refl) (λ _ → refl)

Σassoc : {A : Set} {B : A → Set} {C : (a : A) → B a → Set}
       → Σ (Σ A B) (λ μ → C (fst μ) (snd μ)) ≃ Σ A (λ a → Σ (B a) (C a))
Σassoc = (λ { ((a , b) , c) → a , b , c }) , qinv→isEquiv (λ { (a , b , c) → (a , b) , c }) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------
-- A shifted telescope peeled against a smaller one, with its tail.

module Tail
  (Gb : ℕᵉ → Set) (prb : (i : ℕᵉ) → Gb (suc i) → Gb i)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Pb : (i : ℕᵉ) → Gb i → Set) (Ab : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
  (stb : (i : ℕᵉ) (g : Gb (suc i)) → Pb (suc i) g ≃ Σ (Pb i (prb i g)) (Ab i (prb i g)))
  (zb : (g : Gb zero) → Pb zero g ≃ ⊤)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs i) → Ps i g → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i (prs i g)))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  (Top Rest : (i : ℕᵉ) (g : Gb i) → Pb i g → Set)
  (spl : (i : ℕᵉ) (g : Gb i) (π : Pb i g) → Ab i g π ≃ (Top i g π × Rest i g π))
  where

  open Peel Gb prb Gs prs Pb (λ i g → Ab i (prb i g)) stb zb Ps (λ i g → As i (prs i g)) sts zs
            (λ i g → Top i (prb i g)) (λ i g → Rest i (prb i g)) (λ i g → spl i (prb i g)) public

  -- (R1) at the last small level: the rest part is that level.
  RL : (k : ℕᵉ) (gb : Gb k) (gs : Gs k) → R1 k gb gs → Set
  RL k gb gs h = (π : Pb k gb) → Rest k gb π ≃ As k gs (fst (fst (E k gb gs h) π))

  -- The top parts over a point of the small side with its last level.
  Last : (k : ℕᵉ) (gb : Gb k) (gs : Gs k) (h : R1 k gb gs) → Σ (Ps k gs) (As k gs) → Set
  Last k gb gs h μ = Σ (Tops k gb gs h (fst μ)) (λ τ → Top k gb (inv (E k gb gs h) (fst μ , τ)))

  E1 : (k : ℕᵉ) (gb : Gb k) (gs : Gs k) (h : R1 k gb gs) → RL k gb gs h
     → Σ (Pb k gb) (Ab k gb) ≃ Σ (Σ (Ps k gs) (As k gs)) (Last k gb gs h)
  E1 k gb gs h r =
      Σ-fib (λ π → spl k gb π ● ×-equiv (trE (Top k gb) (sym (inv-η (E k gb gs h) π))) (r π))
    ● Σ-base (E k gb gs h) (λ μ → Top k gb (inv (E k gb gs h) μ) × As k gs (fst μ))
    ● reassoc

  E1' : (k : ℕᵉ) (gb : Gb (suc k)) (gs : Gs k) (h : R1 k (prb k gb) gs) → RL k (prb k gb) gs h
      → Pb (suc k) gb ≃ Σ (Σ (Ps k gs) (As k gs)) (Last k (prb k gb) gs h)
  E1' k gb gs h r = stb k gb ● E1 k (prb k gb) gs h r

  -- The last big level, whose rest is contractible.
  Final : (k : ℕᵉ) (gb : Gb (suc k)) (gs : Gs k) (h : R1 k (prb k gb) gs) → RL k (prb k gb) gs h
        → Σ (Ps k gs) (As k gs) → Set
  Final k gb gs h r μ = Σ (Last k (prb k gb) gs h μ) (λ w → Top (suc k) gb (inv (E1' k gb gs h r) (μ , w)))

  E2 : (k : ℕᵉ) (gb : Gb (suc k)) (gs : Gs k) (h : R1 k (prb k gb) gs) (r : RL k (prb k gb) gs h)
     → ((π : Pb (suc k) gb) → isContr (Rest (suc k) gb π))
     → Σ (Pb (suc k) gb) (Ab (suc k) gb) ≃ Σ (Σ (Ps k gs) (As k gs)) (Final k gb gs h r)
  E2 k gb gs h r c =
      Σ-fib (λ π → spl (suc k) gb π
                 ● ×-equiv (trE (Top (suc k) gb) (sym (inv-η (E1' k gb gs h r) π))) (contr⊤ (c π))
                 ● ×⊤)
    ● Σ-base (E1' k gb gs h r) (λ w → Top (suc k) gb (inv (E1' k gb gs h r) w))
    ● Σassoc

------------------------------------------------------------------------
-- The tail with the top parts evaluated: an X-model and, for each index
-- x, an x-model on its own base, all shifted and peeled against the same
-- small side (Assembly.PeelingPerIndex.EvalI), with (R2) at the two tail levels.

module EvalTail
  (I : Set)
  (Gs : ℕᵉ → Set) (prs : (i : ℕᵉ) → Gs (suc i) → Gs i)
  (Ps : (i : ℕᵉ) → Gs i → Set) (As : (i : ℕᵉ) (g : Gs i) → Ps i g → Set)
  (sts : (i : ℕᵉ) (g : Gs (suc i)) → Ps (suc i) g ≃ Σ (Ps i (prs i g)) (As i (prs i g)))
  (zs : (g : Gs zero) → Ps zero g ≃ ⊤)
  -- The X-model.
  (GX : ℕᵉ → Set) (prX : (i : ℕᵉ) → GX (suc i) → GX i)
  (PX : (i : ℕᵉ) → GX i → Set) (AX : (i : ℕᵉ) (g : GX i) → PX i g → Set)
  (stX : (i : ℕᵉ) (g : GX (suc i)) → PX (suc i) g ≃ Σ (PX i (prX i g)) (AX i (prX i g)))
  (zX : (g : GX zero) → PX zero g ≃ ⊤)
  (TopX RestX : (i : ℕᵉ) (g : GX i) → PX i g → Set)
  (splX : (i : ℕᵉ) (g : GX i) (π : PX i g) → AX i g π ≃ (TopX i g π × RestX i g π))
  -- The x-models.
  (G⊤ : I → ℕᵉ → Set) (pr⊤ : (x : I) (i : ℕᵉ) → G⊤ x (suc i) → G⊤ x i)
  (P⊤ : (x : I) (i : ℕᵉ) → G⊤ x i → Set) (A⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x i) → P⊤ x i g → Set)
  (st⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x (suc i)) → P⊤ x (suc i) g ≃ Σ (P⊤ x i (pr⊤ x i g)) (A⊤ x i (pr⊤ x i g)))
  (z⊤ : (x : I) (g : G⊤ x zero) → P⊤ x zero g ≃ ⊤)
  (Top⊤ Rest⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x i) → P⊤ x i g → Set)
  (spl⊤ : (x : I) (i : ℕᵉ) (g : G⊤ x i) (π : P⊤ x i g) → A⊤ x i g π ≃ (Top⊤ x i g π × Rest⊤ x i g π))
  where

  module TX = Tail GX prX Gs prs PX AX stX zX Ps As sts zs TopX RestX splX
  module T⊤ (x : I) = Tail (G⊤ x) (pr⊤ x) Gs prs (P⊤ x) (A⊤ x) (st⊤ x) (z⊤ x) Ps As sts zs (Top⊤ x) (Rest⊤ x) (spl⊤ x)
  module EI = EvalI I Gs prs Ps (λ i g → As i (prs i g)) sts zs
                    GX prX PX (λ i g → AX i (prX i g)) stX zX
                    (λ i g → TopX i (prX i g)) (λ i g → RestX i (prX i g)) (λ i g → splX i (prX i g))
                    G⊤ pr⊤ P⊤ (λ x i g → A⊤ x i (pr⊤ x i g)) st⊤ z⊤
                    (λ x i g → Top⊤ x i (pr⊤ x i g)) (λ x i g → Rest⊤ x i (pr⊤ x i g)) (λ x i g → spl⊤ x i (pr⊤ x i g))

  -- (R2) at the last small level.
  R2L : (k : ℕᵉ) (gX : GX k) (g⊤ : (x : I) → G⊤ x k) (gs : Gs k) (hX : TX.R1 k gX gs)
        (h⊤ : (x : I) → T⊤.R1 x k (g⊤ x) gs) → EI.R2 k gX g⊤ gs hX h⊤ → Set
  R2L k gX g⊤ gs hX h⊤ g =
    (λ' : Ps k gs) (τ : TX.Tops k gX gs hX λ')
    → TopX k gX (inv (TX.E k gX gs hX) (λ' , τ))
    ≃ ((x : I) → Top⊤ x k (g⊤ x) (inv (T⊤.E x k (g⊤ x) gs (h⊤ x)) (λ' , fst (EI.EvE k gX g⊤ gs hX h⊤ g λ') τ x)))

  LastE : (k : ℕᵉ) (gX : GX k) (g⊤ : (x : I) → G⊤ x k) (gs : Gs k) (hX : TX.R1 k gX gs)
          (h⊤ : (x : I) → T⊤.R1 x k (g⊤ x) gs) (g : EI.R2 k gX g⊤ gs hX h⊤) → R2L k gX g⊤ gs hX h⊤ g
        → (μ : Σ (Ps k gs) (As k gs)) → TX.Last k gX gs hX μ ≃ ((x : I) → T⊤.Last x k (g⊤ x) gs (h⊤ x) μ)
  LastE k gX g⊤ gs hX h⊤ g q μ =
      Σ-fib (λ τ → q (fst μ) τ)
    ● Σ-base (EI.EvE k gX g⊤ gs hX h⊤ g (fst μ))
             (λ f → (x : I) → Top⊤ x k (g⊤ x) (inv (T⊤.E x k (g⊤ x) gs (h⊤ x)) (fst μ , f x)))
    ● ΠΣ

  -- (R2) at the last big level.  Opaque, with its application lemma
  -- R2F-ap: compared at an instance, its unfolding ran to 30 s.
  opaque
    R2F : (k : ℕᵉ) (gX : GX (suc k)) (g⊤ : (x : I) → G⊤ x (suc k)) (gs : Gs k)
          (hX : TX.R1 k (prX k gX) gs) (h⊤ : (x : I) → T⊤.R1 x k (pr⊤ x k (g⊤ x)) gs)
          (rX : TX.RL k (prX k gX) gs hX) (r⊤ : (x : I) → T⊤.RL x k (pr⊤ x k (g⊤ x)) gs (h⊤ x))
          (g : EI.R2 k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤)
        → R2L k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g → Set
    R2F k gX g⊤ gs hX h⊤ rX r⊤ g q =
      (μ : Σ (Ps k gs) (As k gs)) (w : TX.Last k (prX k gX) gs hX μ)
      → TopX (suc k) gX (inv (TX.E1' k gX gs hX rX) (μ , w))
      ≃ ((x : I) → Top⊤ x (suc k) (g⊤ x)
                     (inv (T⊤.E1' x k (g⊤ x) gs (h⊤ x) (r⊤ x))
                          (μ , fst (LastE k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g q μ) w x)))

    R2F-ap : (k : ℕᵉ) (gX : GX (suc k)) (g⊤ : (x : I) → G⊤ x (suc k)) (gs : Gs k)
             (hX : TX.R1 k (prX k gX) gs) (h⊤ : (x : I) → T⊤.R1 x k (pr⊤ x k (g⊤ x)) gs)
             (rX : TX.RL k (prX k gX) gs hX) (r⊤ : (x : I) → T⊤.RL x k (pr⊤ x k (g⊤ x)) gs (h⊤ x))
             (g : EI.R2 k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤)
             (q : R2L k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g)
           → R2F k gX g⊤ gs hX h⊤ rX r⊤ g q
           → (μ : Σ (Ps k gs) (As k gs)) (w : TX.Last k (prX k gX) gs hX μ)
           → TopX (suc k) gX (inv (TX.E1' k gX gs hX rX) (μ , w))
           ≃ ((x : I) → Top⊤ x (suc k) (g⊤ x)
                          (inv (T⊤.E1' x k (g⊤ x) gs (h⊤ x) (r⊤ x))
                               (μ , fst (LastE k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g q μ) w x)))
    R2F-ap k gX g⊤ gs hX h⊤ rX r⊤ g q f = f

  FinalE : (k : ℕᵉ) (gX : GX (suc k)) (g⊤ : (x : I) → G⊤ x (suc k)) (gs : Gs k)
           (hX : TX.R1 k (prX k gX) gs) (h⊤ : (x : I) → T⊤.R1 x k (pr⊤ x k (g⊤ x)) gs)
           (rX : TX.RL k (prX k gX) gs hX) (r⊤ : (x : I) → T⊤.RL x k (pr⊤ x k (g⊤ x)) gs (h⊤ x))
           (g : EI.R2 k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤)
           (q : R2L k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g)
         → R2F k gX g⊤ gs hX h⊤ rX r⊤ g q
         → (μ : Σ (Ps k gs) (As k gs))
         → TX.Final k gX gs hX rX μ ≃ ((x : I) → T⊤.Final x k (g⊤ x) gs (h⊤ x) (r⊤ x) μ)
  FinalE k gX g⊤ gs hX h⊤ rX r⊤ g q f μ =
      Σ-fib (λ w → R2F-ap k gX g⊤ gs hX h⊤ rX r⊤ g q f μ w)
    ● Σ-base (LastE k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g q μ)
             (λ w → (x : I) → Top⊤ x (suc k) (g⊤ x) (inv (T⊤.E1' x k (g⊤ x) gs (h⊤ x) (r⊤ x)) (μ , w x)))
    ● ΠΣ

  -- The X-model's cells with their last level: the small side's, with a
  -- function from the indices to the x-models' tails over them.
  B1T : (k : ℕᵉ) (gX : GX (suc k)) (g⊤ : (x : I) → G⊤ x (suc k)) (gs : Gs k)
        (hX : TX.R1 k (prX k gX) gs) (h⊤ : (x : I) → T⊤.R1 x k (pr⊤ x k (g⊤ x)) gs)
        (rX : TX.RL k (prX k gX) gs hX) (r⊤ : (x : I) → T⊤.RL x k (pr⊤ x k (g⊤ x)) gs (h⊤ x))
        (cX : (π : PX (suc k) gX) → isContr (RestX (suc k) gX π))
        (g : EI.R2 k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤)
        (q : R2L k (prX k gX) (λ x → pr⊤ x k (g⊤ x)) gs hX h⊤ g)
      → R2F k gX g⊤ gs hX h⊤ rX r⊤ g q
      → Σ (PX (suc k) gX) (AX (suc k) gX)
      ≃ Σ (Σ (Ps k gs) (As k gs)) (λ μ → (x : I) → T⊤.Final x k (g⊤ x) gs (h⊤ x) (r⊤ x) μ)
  B1T k gX g⊤ gs hX h⊤ rX r⊤ cX g q f =
    TX.E2 k gX gs hX rX cX ● Σ-fib (FinalE k gX g⊤ gs hX h⊤ rX r⊤ g q f)
