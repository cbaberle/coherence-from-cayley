{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The level step of the third face's lower data, as algebra of paths: it
-- follows from the level steps of the three pieces E₃, κC, and Ξ.
--
--   Asm.step    the read lower data's path E ∙ ap L κ ∙ Ξ (a face y read,
--               its horn path κ, the given wedge's horn read) steps, from
--                 eS   the end E's step at any face,
--                 sq   the tower square of the horn path,
--                 xS   Ξ's step;
--   fin, split   the same through a map n of lower data whose level
--               step is β (the bridge into chain 2's edge spelling);
--   Dn.lowπ     lower data (Chain3.Step41.LowG) one level down;
--   Dn.cellN, unStep   the unread triangle's lower data (LowG.unLow, legs
--               e₁ e₂ e₃) step when the read ones do: J on the legs;
--   Dn.low-mvΣ  Chain3.Step29.Unrd.mvΣ on lower data;
--   Dn.over     from the step of the lower data to the triangle's step over
--               any path st of its edges, given a 2-cell to st.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Chain3.Step52 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax using (Con ; Ty ; _▷_)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Cube.GivenTriangles.Step01 using (module FaceG)
open import Cayley.Comparison.Cube.Chain3.Step29 using (module Unrd)
import Cayley.Comparison.Cube.Chain3.Step41 as Q8

------------------------------------------------------------------------

module Asm {Y⁺ Y H⁺ H B⁺ B : Set} (π : Y⁺ → Y) (pH : H⁺ → H) (lw : B⁺ → B) (hy⁺ : Y⁺ → H⁺) (hy : Y → H)
           (L⁺ : H⁺ → B⁺) (L : H → B) (Lπ : (h : H⁺) → lw (L⁺ h) ≡ L (pH h)) (rl⁺ : Y⁺ → B⁺) (rl : Y → B)
           (E⁺ : (y : Y⁺) → rl⁺ y ≡ L⁺ (hy⁺ y)) (E : (y : Y) → rl y ≡ L (hy y))
           (ρ : (y : Y⁺) → lw (rl⁺ y) ≡ rl (π y)) (chy : (y : Y⁺) → pH (hy⁺ y) ≡ hy (π y)) where

  step : (y⁺ : Y⁺) {w⁺ : H⁺} (κ⁺ : hy⁺ y⁺ ≡ w⁺) {g⁺ : B⁺} (Ξ⁺ : L⁺ w⁺ ≡ g⁺) {y : Y} {w : H} (κ : hy y ≡ w) {g : B} (Ξ : L w ≡ g)
         (fS : π y⁺ ≡ y) (cw : pH w⁺ ≡ w) (n : lw g⁺ ≡ g)
       → ap lw (E⁺ y⁺) ∙ Lπ (hy⁺ y⁺) ∙ ap L (chy y⁺) ≡ ρ y⁺ ∙ E (π y⁺)
       → ap pH κ⁺ ∙ cw ≡ chy y⁺ ∙ ap hy fS ∙ κ
       → ap lw Ξ⁺ ∙ n ≡ (Lπ w⁺ ∙ ap L cw) ∙ Ξ
       → ap lw (E⁺ y⁺ ∙ ap L⁺ κ⁺ ∙ Ξ⁺) ∙ n ≡ (ρ y⁺ ∙ ap rl fS) ∙ (E y ∙ ap L κ ∙ Ξ)
  step y⁺ refl refl κ refl refl .(chy y⁺ ∙ κ) n eS refl xS = go κ (E⁺ y⁺) (Lπ (hy⁺ y⁺)) (chy y⁺) (ρ y⁺) (E (π y⁺)) n eS xS
    where
      go : {a⁺ b⁺ : B⁺} {h h₀ w : H} (κ : h₀ ≡ w) (e : a⁺ ≡ b⁺) (l : lw b⁺ ≡ L h) (c : h ≡ h₀) {r : B} (ρ : lw a⁺ ≡ r) (e₀ : r ≡ L h₀)
           (n : lw b⁺ ≡ L w) → ap lw e ∙ l ∙ ap L c ≡ ρ ∙ e₀ → n ≡ (l ∙ ap L (c ∙ κ)) ∙ refl
         → ap lw (e ∙ refl) ∙ n ≡ (ρ ∙ refl) ∙ (e₀ ∙ ap L κ ∙ refl)
      go refl refl l refl refl e₀ _ eS refl = ap (λ r → r ∙ refl) eS

------------------------------------------------------------------------

fin : {LA⁺ LA LB⁺ LB : Set} (πA : LA⁺ → LA) (πB : LB⁺ → LB) (n⁺ : LA⁺ → LB⁺) (n : LA → LB) (β : (l : LA⁺) → πB (n⁺ l) ≡ n (πA l))
      {a⁺ g⁺ : LA⁺} (u⁺ : a⁺ ≡ g⁺) {a : LA} (d : πA a⁺ ≡ a) (u : a ≡ πA g⁺) → ap πA u⁺ ≡ d ∙ u
    → sym (ap πB (ap n⁺ u⁺)) ∙ (β a⁺ ∙ ap n d) ∙ ap n u ≡ β g⁺
fin πA πB n⁺ n β {a⁺} refl d u q = go (β a⁺) d u q
  where
    go : {x : _} {y a : _} (b : x ≡ n y) (d : y ≡ a) (u : a ≡ y) → refl ≡ d ∙ u → (b ∙ ap n d) ∙ ap n u ≡ b
    go refl refl u q = ap (ap n) (sym q)

∙cong : {A : Set} {a b c : A} {p p' : a ≡ b} → p ≡ p' → {q q' : b ≡ c} → q ≡ q' → p ∙ q ≡ p' ∙ q'
∙cong refl refl = refl

-- three pieces of H's shape, each replaced (the pieces' types are compared
-- one at a time)
mid : {A : Set} {a b c d : A} (p : a ≡ b) {q q' : b ≡ c} (r : c ≡ d) → q ≡ q' → p ∙ q ∙ r ≡ p ∙ q' ∙ r
mid p r refl = refl

-- the step of a moved triangle (mf, then the map m along its level step g
-- and a face step f), read as lower data; e compares the readings
split : {GA GB LA LB Y : Set} (lA : GA → LA) (lB : GB → LB) (m : GA → GB) (n : LA → LB) (e : (X : GA) → lB (m X) ≡ n (lA X)) (gv : Y → GA)
        {z : GB} {a : GA} (mf : z ≡ m a) {y y' : Y} (g : a ≡ gv y) (f : y ≡ y')
      → ap lB ((mf ∙ ap m g) ∙ ap (λ y → m (gv y)) f) ∙ e (gv y') ≡ ap lB mf ∙ (e a ∙ ap n (ap lA (g ∙ ap gv f)))
split lA lB m n e gv {a = a} refl refl refl = sym (∙-unitʳ (e a))

------------------------------------------------------------------------

module Dn {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c) where

  open FaceG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (module Q₁ ; module Q₂ ; module Q₃ ; Side3 ; trSide3 ; TriAt)
  open Unrd ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ using (GT ; projT ; unrdT ; unrd-fib ; mvΣ)
  module L = Q8.LowG ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃

  lowπ : {P₁ : Q₁.Pkg} {P₂ : Q₂.Pkg} {P₃ : Q₃.Pkg} (Γ : Con) (A : Ty Γ) → L.Low {P₁} {P₂} {P₃} (Γ ▷ A) → L.Low {P₁} {P₂} {P₃} Γ
  lowπ Γ A (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) = fst γ₂ , fst γ₃ , fst γ₂₃ , fst γ₁ , fst γ₁₂ , fst γ₁₃

  -- lower data moved along the three legs
  mvLeg : (Γ : Con) {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg} (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
        → L.Low {P₁} {P₂} {P₃} Γ → L.Low {P₁'} {P₂'} {P₃'} Γ
  mvLeg Γ e₁ e₂ e₃ (γ₂ , γ₃ , γ₂₃ , γ₁ , γ₁₂ , γ₁₃) = γ₂ , γ₃ , Q₂.cellTr Γ e₂ γ₂₃ , γ₁ , Q₁.cellTr Γ e₁ γ₁₂ , Q₃.cellTr Γ e₃ γ₁₃

  cellN : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg} (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
          (l : L.Low {P₁} {P₂} {P₃} (Γ ▷ A)) → lowπ Γ A (mvLeg (Γ ▷ A) e₁ e₂ e₃ l) ≡ mvLeg Γ e₁ e₂ e₃ (lowπ Γ A l)
  cellN Γ A refl refl refl l = refl

  -- the read triangle's step is r, then a path f of what is read
  unStep : (Γ : Con) (A : Ty Γ) {P₁ P₁' : Q₁.Pkg} {P₂ P₂' : Q₂.Pkg} {P₃ P₃' : Q₃.Pkg} (e₁ : P₁ ≡ P₁') (e₂ : P₂ ≡ P₂') (e₃ : P₃ ≡ P₃')
           {D : Side3 P₁ P₂ P₃} {D' D'' : Side3 P₁' P₂' P₃'} (σ : trSide3 e₁ e₂ e₃ D ≡ D') (κ : D'' ≡ D')
           (r⁺ : GT P₁' P₂' P₃' D'' (Γ ▷ A)) (l⁺ : L.Low {P₁} {P₂} {P₃} (Γ ▷ A)) (q⁺ : L.low r⁺ ≡ mvLeg (Γ ▷ A) e₁ e₂ e₃ l⁺)
           {Y : Set} (rd : Y → GT P₁' P₂' P₃' D'' Γ) {y y' : Y} (r : projT Γ A r⁺ ≡ rd y) (f : y ≡ y') (q : L.low (rd y') ≡ mvLeg Γ e₁ e₂ e₃ (lowπ Γ A l⁺))
         → ap (lowπ Γ A) q⁺ ∙ cellN Γ A e₁ e₂ e₃ l⁺ ≡ ap L.low (r ∙ ap rd f) ∙ q
         → ap (lowπ Γ A) (L.unLow (Γ ▷ A) e₁ e₂ e₃ σ κ r⁺ q⁺)
           ≡ ap L.low ((unrd-fib Γ A e₁ e₂ e₃ σ κ r⁺ ∙ ap (unrdT e₁ e₂ e₃ σ κ Γ) r) ∙ ap (λ y → unrdT e₁ e₂ e₃ σ κ Γ (rd y)) f)
             ∙ L.unLow Γ e₁ e₂ e₃ σ κ (rd y') q
  unStep Γ A refl refl refl refl refl r⁺ l⁺ q⁺ rd r refl q K = go r q K
    where
      go : {z : _} (r : projT Γ A r⁺ ≡ z) (q : L.low z ≡ lowπ Γ A l⁺) → ap (lowπ Γ A) q⁺ ∙ refl ≡ ap L.low (r ∙ refl) ∙ q
         → ap (lowπ Γ A) q⁺ ≡ ap L.low (ap (λ r → r) r ∙ refl) ∙ q
      go refl q K = sym (∙-unitʳ _) ∙ K

  low-mvΣ : {P₁ : Q₁.Pkg} {P₂ : Q₂.Pkg} {P₃ : Q₃.Pkg} {D : Side3 P₁ P₂ P₃} (Γ : Con)
        {γ₁ : Interp.⟦_⟧C H₁ m₁ Γ} {γ₂ : Interp.⟦_⟧C H₂ m₂ Γ} {γ₃ : Interp.⟦_⟧C H₃ m₃ Γ}
        {γ₁₂ : NatI.⟦_⟧Cᴺ ι₁ H₁ H₂ m₁ m₂ (fst P₁) (snd P₁) Γ γ₁ γ₂}
        {γ₂₃ γ₂₃' : NatI.⟦_⟧Cᴺ ι₂ H₂ H₃ m₂ m₃ (fst P₂) (snd P₂) Γ γ₂ γ₃}
        {γ₁₃ : NatI.⟦_⟧Cᴺ (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ (fst P₃) (snd P₃) Γ γ₁ γ₃}
        (p : γ₂₃ ≡ γ₂₃') {t : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃ γ₁₃} {t' : TriAt P₁ P₂ P₃ D Γ γ₁ γ₂ γ₃ γ₁₂ γ₂₃' γ₁₃} (r : _)
      → ap (L.low {D = D}) (mvΣ {P₁} {P₂} {P₃} {D} Γ {γ₁} {γ₂} {γ₃} {γ₁₂} {γ₂₃} {γ₂₃'} {γ₁₃} p {t} {t'} r)
        ≡ ap (λ x → γ₂ , γ₃ , x , γ₁ , γ₁₂ , γ₁₃) p
  low-mvΣ Γ refl refl = refl

  -- a triangle's step over any path st of its lower data
  over : (Γ : Con) (A : Ty Γ) {P₁ : Q₁.Pkg} {P₂ : Q₂.Pkg} {P₃ : Q₃.Pkg} {D : Side3 P₁ P₂ P₃}
         (r⁺ : GT P₁ P₂ P₃ D (Γ ▷ A)) {l⁺ : L.Low (Γ ▷ A)} (q⁺ : L.low r⁺ ≡ l⁺) {r : GT P₁ P₂ P₃ D Γ} (s : projT Γ A r⁺ ≡ r) {l : L.Low Γ} (q : L.low r ≡ l)
         {c st : lowπ Γ A l⁺ ≡ l} → sym (ap (lowπ Γ A) q⁺) ∙ ap L.low s ∙ q ≡ c → c ≡ st
       → tr (L.TL D Γ) st (fst (L.at r⁺ q⁺)) ≡ L.at r q
  over Γ A r⁺ refl refl refl refl refl = refl
