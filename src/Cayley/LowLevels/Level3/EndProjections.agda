{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The projections from the two ends of a collage to the domain and to the
-- codomain are compatible with composing and whiskering paths, component by
-- component.
--
-- At the ⊤-end of a collage a hom-set is Σ c (⊤ → fib f c) and the
-- projection is to x = fst (snd x tt); at the ⊥-end it is Σ c (⊥ → fib f c)
-- and the projection is fst.  On the components of a path (Level3.GluePaths)
-- these act by toC (q , k) = trfib q _ ∙ ap fst (k tt) and btC (q , k) = q,
-- and ap of a projection factors through them (apProj).  The point of this
-- module is that this factorisation is compatible with composites (Ω-comp)
-- and with whiskering by normal-form maps (Ω-wh): the identification of the
-- image of a composite under a projection with the composite of the images
-- of the components is the evident one.  There is also the generic algebra
-- (pasteE, whRE, finE) that reduces the relational cell J₄ along a strict
-- projection to an equation of 2-paths.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.EndProjections (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.LowLevels.Level2.Base Ob using (post∙)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (trfib ; ap-fst-Σ≡ ; ap-ev-happly)
open import Cayley.LowLevels.Level3.GluePaths
open import Cayley.LowLevels.Level3.Pentagonators Ob using (ap₂')
open import Cayley.LowLevels.Level3.Multiplihedron Ob using (paste ; whR)
open import Cayley.LowLevels.Level3.FibrePoints Ob using (cong∙ ; ap-id-λ ; Ωc)

------------------------------------------------------------------------
-- Generic path algebra.

∙-invʳ : {A : Set ℓ} {x y : A} (p : x ≡ y) → p ∙ sym p ≡ refl
∙-invʳ refl = refl

natH : {A : Set ℓ} {B : Set ℓ'} {f g : A → B} (H : (a : A) → f a ≡ g a)
       {a a' : A} (Θ : a ≡ a') → ap f Θ ≡ H a ∙ ap g Θ ∙ sym (H a')
natH H {a} refl = sym (∙-invʳ (H a))

inv-pre∙ : {A : Set ℓ} {x y z : A} (p : x ≡ y) (Y : x ≡ z) → inv (pre∙ p) Y ≡ sym p ∙ Y
inv-pre∙ refl Y = refl

inv-post∙ : {A : Set ℓ} {x y z : A} (r : y ≡ z) (Y : x ≡ z) → inv (post∙ r) Y ≡ Y ∙ sym r
inv-post∙ refl Y = sym (∙-unitʳ Y)

conjE : {A : Set ℓ} {u u' v v' BL BR : A} (αL : u ≡ u') (αR : v ≡ v') (X : u' ≡ v')
        (EL : u ≡ BL) (π : BL ≡ BR) (ER : v ≡ BR)
      → (αL ∙ X ∙ sym αR ≡ EL ∙ π ∙ sym ER) ≃ (X ≡ (sym αL ∙ EL) ∙ π ∙ sym (sym αR ∙ ER))
conjE refl refl X EL π ER = pre∙ (sym (∙-unitʳ X))

cancelΩ : {A : Set ℓ} {u v w z : A} (a : u ≡ v) (b : v ≡ w) (t : w ≡ z)
        → sym (a ∙ b) ∙ (a ∙ b ∙ t) ≡ t
cancelΩ refl refl t = refl

private
  apLZR : {A : Set ℓ} {B : Set ℓ'} (g : A → B) {a b c d : A}
          (Lp : a ≡ b) (Z : b ≡ c) (Rp : d ≡ c)
        → ap g (sym (sym Lp) ∙ (Z ∙ sym Rp)) ≡ ap g Lp ∙ (ap g Z ∙ sym (ap g Rp))
  apLZR g refl refl refl = refl

  assoc5 : {A : Set ℓ} {u u₁ u₂ v v₁ v₂ : A}
           (a : u ≡ u₁) (l : u₁ ≡ u₂) (z : u₂ ≡ v₂) (r : v₁ ≡ v₂) (b : v ≡ v₁)
         → a ∙ ((l ∙ (z ∙ sym r)) ∙ sym b) ≡ (a ∙ l) ∙ (z ∙ sym (b ∙ r))
  assoc5 refl refl refl refl refl = refl

------------------------------------------------------------------------
-- Projections out of the inverse of a pointwise pentagon equivalence of
-- the shape apE PE ● pre∙ (sym Lp) ● post∙ Rp ● E' (Level3.Pentagonators.PentPt).

module InvPt {T Xt Cp : Set} {x₁ x₂ : T}
             (to : T → Xt) (PE : (x₁ ≡ x₂) ≃ Cp) (toC : Cp → to x₁ ≡ to x₂)
             (apProj : (P : x₁ ≡ x₂) → ap to P ≡ toC (fst PE P))
             {P Q : x₁ ≡ x₂} {RL RR : Cp} (Lp : fst PE P ≡ RL) (Rp : fst PE Q ≡ RR)
             {G : Set} (E' : (RL ≡ RR) ≃ G) where

  apInvPt : (X : G)
          → ap (ap to) (inv (apE PE ● pre∙ (sym Lp) ● post∙ Rp ● E') X)
          ≡ (apProj P ∙ ap toC Lp) ∙ (ap toC (inv E' X) ∙ sym (apProj Q ∙ ap toC Rp))
  apInvPt X =
      natH apProj Θ
    ∙ ap (λ W → apProj P ∙ W ∙ sym (apProj Q))
         ( ap-∘ (fst PE) toC Θ
         ∙ ap (ap toC)
              ( inv-ε (apE PE) Y
              ∙ inv-pre∙ (sym Lp) (inv (post∙ Rp) Z)
              ∙ ap (λ W → sym (sym Lp) ∙ W) (inv-post∙ Rp Z))
         ∙ apLZR toC Lp Z Rp)
    ∙ assoc5 (apProj P) (ap toC Lp) (ap toC Z) (ap toC Rp) (apProj Q)
    where
      Z = inv E' X
      Y = inv (pre∙ (sym Lp)) (inv (post∙ Rp) Z)
      Θ = inv (apE PE) Y

------------------------------------------------------------------------
-- The ⊤-projection.

module Top {X C₀ : Set} (f : X → C₀) where

  B : C₀ → ⊤ → Set
  B c _ = fib f c

  open PathSig B public

  to : Tot → X
  to x = fst (snd x tt)

  toC : {x₁ x₂ : Tot} → Comps x₁ x₂ → to x₁ ≡ to x₂
  toC {x₁} (q , k) = trfib f q (snd x₁ tt) ∙ ap fst (k tt)

  apProj : {x₁ x₂ : Tot} (P : x₁ ≡ x₂) → ap to P ≡ toC (fst PE P)
  apProj refl = refl

  toC-comp : {x₁ x₂ x₃ : Tot} (U : Comps x₁ x₂) (V : Comps x₂ x₃)
           → toC (comp U V) ≡ toC U ∙ toC V
  toC-comp {c , φ₁} {.c , φ₂} {.c , φ₃} (refl , k₁) (refl , k₂) = Ωc f (k₁ tt) (k₂ tt)

  -- The identification of a component path under the projection.
  Ωof : {x₁ x₂ : Tot} (P : x₁ ≡ x₂) {R : Comps x₁ x₂} (e : fst PE P ≡ R)
        {α : to x₁ ≡ to x₂} (E : ap to P ≡ α) → toC R ≡ α
  Ωof P e E = sym (apProj P ∙ ap toC e) ∙ E

  Ω-comp : {x₁ x₂ x₃ : Tot} (P₁ : x₁ ≡ x₂) (P₂ : x₂ ≡ x₃)
           {R₁ : Comps x₁ x₂} {R₂ : Comps x₂ x₃} (e₁ : fst PE P₁ ≡ R₁) (e₂ : fst PE P₂ ≡ R₂)
           {α₁ : to x₁ ≡ to x₂} {α₂ : to x₂ ≡ to x₃} (E₁ : ap to P₁ ≡ α₁) (E₂ : ap to P₂ ≡ α₂)
         → Ωof (P₁ ∙ P₂) (PE-∙ P₁ P₂ ∙ ap₂' comp e₁ e₂) (ap-∙ to P₁ P₂ ∙ cong∙ E₁ E₂)
         ≡ toC-comp R₁ R₂ ∙ cong∙ (Ωof P₁ e₁ E₁) (Ωof P₂ e₂ E₂)
  Ω-comp refl refl refl refl refl refl = refl

  -- The components of an identity-glue 2-path over a fixed codomain path.
  apToC-Σ≡ : {c₁ c₂ : C₀} {φ₁ : ⊤ → fib f c₁} {φ₂ : ⊤ → fib f c₂} (q : c₁ ≡ c₂)
             {k₁ k₂ : (π : ⊤) → tr (λ c → B c π) q (φ₁ π) ≡ φ₂ π} (r : (π : ⊤) → k₁ π ≡ k₂ π)
           → ap (toC {x₁ = c₁ , φ₁} {x₂ = c₂ , φ₂})
                (Σ≡-from {u = q , k₁} {v = q , k₂} (refl , funext r))
           ≡ ap (λ e → trfib f q (φ₁ tt) ∙ ap fst e) (r tt)
  apToC-Σ≡ {φ₁ = φ₁} q {k₁} {k₂} r =
      lemA (funext r)
    ∙ ap-∘ (λ k → k tt) (λ e → trfib f q (φ₁ tt) ∙ ap fst e) (funext r)
    ∙ ap (ap (λ e → trfib f q (φ₁ tt) ∙ ap fst e))
         (ap-ev-happly (funext r) tt ∙ happly (happly-funext r) tt)
    where
      lemA : {k₂' : (π : ⊤) → tr (λ c → B c π) q (φ₁ π) ≡ _} (w : k₁ ≡ k₂')
           → ap toC (Σ≡-from {u = q , k₁} {v = q , k₂'} (refl , w))
           ≡ ap (λ k → toC {x₁ = _ , φ₁} (q , k)) w
      lemA refl = refl

------------------------------------------------------------------------
-- Whiskering at the ⊤-end by a normal-form map.

module TopMap {X₀ X₁ C₀ C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (G : C₀ → C₁) (w : X₀ → X₁)
              (Mw : (c : C₀) (ε : fib f₀ c) → f₁ (w (fst ε)) ≡ G c) where

  M : (c : C₀) (π : ⊤) → fib f₀ c → fib f₁ (G c)
  M c π ε = w (fst ε) , Mw c ε

  module T₀ = Top f₀
  module T₁ = Top f₁

  open PathMap T₀.B T₁.B G M public

  Wh : {x x' : T₀.Tot} (A : x ≡ x') → ap T₁.to (ap W A) ≡ ap w (ap T₀.to A)
  Wh refl = refl

  WfstM : {c : C₀} {ε₁ ε₂ : fib f₀ c} (d : ε₁ ≡ ε₂) → ap fst (ap (M c tt) d) ≡ ap w (ap fst d)
  WfstM refl = refl

  toC-apComp : {x₁ x₂ : T₀.Tot} (U : T₀.Comps x₁ x₂) → T₁.toC (apComp U) ≡ ap w (T₀.toC U)
  toC-apComp {c , φ₁} {.c , φ₂} (refl , k) = WfstM (k tt)

  Ω-wh : {x x' : T₀.Tot} (A : x ≡ x') {R : T₀.Comps x x'} (e : fst T₀.PE A ≡ R)
         {α : T₀.to x ≡ T₀.to x'} (E : ap T₀.to A ≡ α)
       → T₁.Ωof (ap W A) (PE-ap A ∙ ap apComp e) (Wh A ∙ ap (ap w) E)
       ≡ toC-apComp R ∙ ap (ap w) (T₀.Ωof A e E)
  Ω-wh refl refl refl = refl

  whRE : {x x' : T₀.Tot} (A : x ≡ x') {B' : T₀.to x ≡ T₀.to x'} (E : ap T₀.to A ≡ B')
       → whR T₀.to T₁.to W w (λ _ → refl) refl B' A refl (sym (∙-unitʳ (ap T₀.to A) ∙ E)) ∙ refl
       ≡ sym (∙-unitʳ (ap T₁.to (ap W A)) ∙ (Wh A ∙ ap (ap w) E))
  whRE refl refl = refl

------------------------------------------------------------------------
-- The ⊥-projection.

module Bot {X C₀ : Set} (f : X → C₀) where

  B : C₀ → ⊥ → Set
  B c _ = fib f c

  open PathSig B public

  bt : Tot → C₀
  bt x = fst x

  btC : {x₁ x₂ : Tot} → Comps x₁ x₂ → bt x₁ ≡ bt x₂
  btC (q , k) = q

  apProj : {x₁ x₂ : Tot} (P : x₁ ≡ x₂) → ap bt P ≡ btC (fst PE P)
  apProj refl = refl

  Ωof : {x₁ x₂ : Tot} (P : x₁ ≡ x₂) {R : Comps x₁ x₂} (e : fst PE P ≡ R)
        {α : bt x₁ ≡ bt x₂} (E : ap bt P ≡ α) → btC R ≡ α
  Ωof P e E = sym (apProj P ∙ ap btC e) ∙ E

  Ω-comp : {x₁ x₂ x₃ : Tot} (P₁ : x₁ ≡ x₂) (P₂ : x₂ ≡ x₃)
           {R₁ : Comps x₁ x₂} {R₂ : Comps x₂ x₃} (e₁ : fst PE P₁ ≡ R₁) (e₂ : fst PE P₂ ≡ R₂)
           {α₁ : bt x₁ ≡ bt x₂} {α₂ : bt x₂ ≡ bt x₃} (E₁ : ap bt P₁ ≡ α₁) (E₂ : ap bt P₂ ≡ α₂)
         → Ωof (P₁ ∙ P₂) (PE-∙ P₁ P₂ ∙ ap₂' comp e₁ e₂) (ap-∙ bt P₁ P₂ ∙ cong∙ E₁ E₂)
         ≡ cong∙ (Ωof P₁ e₁ E₁) (Ωof P₂ e₂ E₂)
  Ω-comp refl refl refl refl refl refl = refl

  -- The codomain component of an identity-glue 2-path.
  apBtC-Σ≡ : {x₁ x₂ : Tot} {U V : Comps x₁ x₂} (z : Σ (fst U ≡ fst V) (λ c → tr _ c (snd U) ≡ snd V))
           → ap btC (Σ≡-from {u = U} {v = V} z) ≡ fst z
  apBtC-Σ≡ z = ap-fst-Σ≡ z

module BotMap {X₀ X₁ C₀ C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (G : C₀ → C₁) (w : X₀ → X₁)
              (Mw : (c : C₀) (ε : fib f₀ c) → f₁ (w (fst ε)) ≡ G c) where

  M : (c : C₀) (π : ⊥) → fib f₀ c → fib f₁ (G c)
  M c π ε = w (fst ε) , Mw c ε

  module B₀ = Bot f₀
  module B₁ = Bot f₁

  open PathMap B₀.B B₁.B G M public

  Wh : {x x' : B₀.Tot} (A : x ≡ x') → ap B₁.bt (ap W A) ≡ ap G (ap B₀.bt A)
  Wh refl = refl

  Ω-wh : {x x' : B₀.Tot} (A : x ≡ x') {R : B₀.Comps x x'} (e : fst B₀.PE A ≡ R)
         {α : B₀.bt x ≡ B₀.bt x'} (E : ap B₀.bt A ≡ α)
       → B₁.Ωof (ap W A) (PE-ap A ∙ ap apComp e) (Wh A ∙ ap (ap G) E)
       ≡ ap (ap G) (B₀.Ωof A e E)
  Ω-wh refl refl refl = refl

  whRE : {x x' : B₀.Tot} (A : x ≡ x') {B' : B₀.bt x ≡ B₀.bt x'} (E : ap B₀.bt A ≡ B')
       → whR B₀.bt B₁.bt W G (λ _ → refl) refl B' A refl (sym (∙-unitʳ (ap B₀.bt A) ∙ E)) ∙ refl
       ≡ sym (∙-unitʳ (ap B₁.bt (ap W A)) ∙ (Wh A ∙ ap (ap G) E))
  whRE refl refl = refl

------------------------------------------------------------------------
-- The relational cell along a strict projection, pointwise.

module _ {X Y : Set} (F' : X → Y) where

  pasteE : {xa xb xc : X} (A₁ : xa ≡ xb) (A₂ : xb ≡ xc) {B₁ : F' xa ≡ F' xb} {B₂ : F' xb ≡ F' xc}
           (E₁ : ap F' A₁ ≡ B₁) (E₂ : ap F' A₂ ≡ B₂)
         → paste F' {Φa = refl} {Φb = refl} {Φc = refl} {A₁ = A₁} {A₂ = A₂} {B₁ = B₁} {B₂ = B₂}
                 (sym (∙-unitʳ (ap F' A₁) ∙ E₁)) (sym (∙-unitʳ (ap F' A₂) ∙ E₂))
         ≡ sym (∙-unitʳ (ap F' (A₁ ∙ A₂)) ∙ (ap-∙ F' A₁ A₂ ∙ cong∙ E₁ E₂))
  pasteE refl refl refl refl = refl

  -- With the two pastings in unit form, the relational cell is an
  -- equation of 2-paths under the projection.
  finE : {x y : X} {P Q : x ≡ y} (Θ : P ≡ Q) {BL BR : F' x ≡ F' y}
         (EL : ap F' P ≡ BL) (ER : ap F' Q ≡ BR) (π : BL ≡ BR)
       → ( sym (∙-unitʳ (ap F' P) ∙ EL) ∙ ap (λ P' → ap F' P' ∙ refl) Θ
         ≡ ap (λ Q' → Q') π ∙ sym (∙-unitʳ (ap F' Q) ∙ ER))
       ≃ (ap (ap F') Θ ≡ EL ∙ π ∙ sym ER)
  finE {P = P} refl refl refl π = lem P π
    where
      lem : {x y : X} (P : x ≡ y) (π : ap F' P ≡ ap F' P)
          → (sym (∙-unitʳ (ap F' P) ∙ refl) ∙ refl ≡ ap (λ Q' → Q') π ∙ sym (∙-unitʳ (ap F' P) ∙ refl))
          ≃ (refl ≡ refl ∙ π ∙ refl)
      lem refl π = post∙ (ap (λ t → t ∙ refl) (ap-id-λ π))

-- Rewriting the two pastings.
rw2 : {A : Set ℓ} {a b c d : A} {CL CL' : a ≡ b} {CR CR' : c ≡ d} {X : b ≡ d} {Y : a ≡ c}
    → CL ≡ CL' → CR ≡ CR' → (CL ∙ X ≡ Y ∙ CR) ≃ (CL' ∙ X ≡ Y ∙ CR')
rw2 refl refl = ≃-refl
