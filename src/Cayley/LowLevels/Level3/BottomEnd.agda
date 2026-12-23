{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The condition at the end ⊥ of a homomorphism between pentagonators says
-- that the codomain part of its normal form is trivial.
--
-- It is the easier of the two ends; Level3.TopEnd treats the other.
--
-- Over the explicit base Θ₁ˣ (φ , h) the ⊥-end condition on a section of
-- pentagonators with normal data ν'' is the relational cell J₄ along the
-- codomain projection, at the explicit level-2 end hx⊥ h, towards the strict
-- pentagonator.  It says exactly that the codomain component of ν'' is
-- trivial:
--
--   A⊥ : J₄-pointwise  ≃  ( fst ν'' y ≡ refl )
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.BottomEnd (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (nφ ; post∙ ; ap₂)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃ ; module Sides ; ap-fst-Σ≡)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; N' ; c'₀)
open import Cayley.LowLevels.Level3.CollageAssociators Ob using (PEαᵒ)
open import Cayley.LowLevels.Level3.GluePaths
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Eᴮ)
open import Cayley.LowLevels.Level3.Multiplihedron Ob
open import Cayley.LowLevels.Level3.Pentagonators Ob
open import Cayley.LowLevels.Level3.FibrePoints Ob using (cong∙)
open import Cayley.LowLevels.Level3.EndProjections Ob
open import Cayley.LowLevels.Level3.TopEnd Ob using (reflA ; reflP)

-- Whiskering at the ⊥-end by an arbitrary fibrewise map (only the
-- codomain components are seen at ⊥).
module BotMap' {X₀ X₁ C₀ C₁ : Set} (f₀ : X₀ → C₀) (f₁ : X₁ → C₁) (G : C₀ → C₁)
               (M : (c : C₀) (π : ⊥) → fib f₀ c → fib f₁ (G c)) where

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

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m) where

  private
    n = famcomp P
    α' = reflA P
    n' = nφ F m n φ
    dd = snd n'

  open Sides F n'

  module _ (d' : (y : Y₃ F) (e : Φ₃ F y) → D' y (c'₀ F m n φ α α' y) e) where

   ν : N' F m n φ α α'
   ν = c'₀ F m n φ α α' , d'

   module Q = P2 F m n φ α α' ν

   N₂ : Set
   N₂ = GlueSHP.N (Φ₄ F m n φ α α') Q.C' Q.D'

   μ⊥ : Comp (GIG F ⊥ₚ)
   μ⊥ = mp F m n φ α α' ⊥ₚ

   β⊥ : Assoc μ⊥
   β⊥ = αp F m n φ α α' ν ⊥ₚ

   bt : {a b : Ob} → GI (F a b) ⊥ₚ → Fam P a b
   bt {a} {b} = fE (Eᴮ F) a b

   -- The ⊥-datum of the collage associator: trivial, at the strict target.
   Eᵇ : (a b d : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (x : Ob) (h : GI (F x a) ⊥ₚ)
      → ap bt (β⊥ a b d g f x h) ≡ α' a b d (bt g) (bt f) x (bt h)
   Eᵇ a b d g f x h =
       Bot.apProj (F x d) (β⊥ a b d g f x h)
     ∙ ap (Bot.btC (F x d)) (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f x h)
     ∙ refl

   Θ⊥ : (ν'' : N₂) (a b d x : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (h : GI (F x a) ⊥ₚ)
        (z : Ob) (k : GI (F z x) ⊥ₚ)
      → β⊥ x a d (μ⊥ a b d g f) h z k ∙ β⊥ a b d g f z (μ⊥ z x a h k)
      ≡ ap (λ u → μ⊥ z x d u k) (β⊥ a b d g f x h) ∙ β⊥ x b d g (μ⊥ x a b f h) z k
        ∙ ap (μ⊥ z b d g) (β⊥ x a b f h z k)
   Θ⊥ ν'' a b d x g f h z k =
     inv (PentPt F m n φ α α' ν ⊥ₚ a b d x g f h z k)
         (GlueSHP.rec (Φ₄ F m n φ α α') Q.C' Q.D' ν'' ⊥ₚ
            (a , b , d , x , z , fst g , fst f , fst h , fst k)
            (λ π → snd g π , snd f π , snd h π , snd k π))

   module _ (hx : Hex' (fE (Eᴮ F)) μ⊥ n (λ a b c g f → refl) β⊥ α')
            (hxE : (a b d x : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (h : GI (F x a) ⊥ₚ)
                 → hx a b d x g f h ≡ sym (∙-unitʳ (ap bt (β⊥ a b d g f x h)) ∙ Eᵇ a b d g f x h))
            (ν'' : N₂)
            (a b d x : Ob) (g : GI (F b d) ⊥ₚ) (f : GI (F a b) ⊥ₚ) (h : GI (F x a) ⊥ₚ)
            (z : Ob) (k : GI (F z x) ⊥ₚ) where

    open Args (fE (Eᴮ F)) μ⊥ n (λ a b c g f → refl) β⊥ α' hx a b d x z g f h k
    module D = PtD F m n φ α α' ν ⊥ₚ a b d x g f h z k

    G₃ : Fam P x d → Fam P z d
    G₃ v = n z x d v (bt k)
    G₅ : Fam P z b → Fam P z d
    G₅ v = n z b d (bt g) v

    module T = Bot (F z d)
    module W₃ = BotMap' (F x d) (F z d) G₃ (λ c π ε → dd (z , x , d , c , fst k) (ε , snd k π))
    module W₅ = BotMap' (F z b) (F z d) G₅ (λ c π ε → dd (z , b , d , fst g , c) (snd g π , ε))

    E₁ = Eᵇ x a d gf h z k
    E₂ = Eᵇ a b d g f z hk
    E₃ = Eᵇ a b d g f x h
    E₄ = Eᵇ x b d g fh z k
    E₅ = Eᵇ x a b f h z k

    EL : ap bt (A1 ∙ A2) ≡ B1 ∙ B2
    EL = ap-∙ bt A1 A2 ∙ cong∙ E₁ E₂

    ER' : ap bt (A4 ∙ ap W₅.W A5) ≡ B4 ∙ ap G₅ B5
    ER' = ap-∙ bt A4 (ap W₅.W A5) ∙ cong∙ E₄ (W₅.Wh A5 ∙ ap (ap G₅) E₅)

    ER : ap bt (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5)) ≡ ap G₃ B3 ∙ (B4 ∙ ap G₅ B5)
    ER = ap-∙ bt (ap W₃.W A3) (A4 ∙ ap W₅.W A5) ∙ cong∙ (W₃.Wh A3 ∙ ap (ap G₃) E₃) ER'

    CLeq : CL ≡ sym (∙-unitʳ (ap bt (A1 ∙ A2)) ∙ EL)
    CLeq =
        CL-β
      ∙ ap₂ (λ s₁ s₂ → paste bt {Φa = refl} {Φb = refl} {Φc = refl} {A₁ = A1} {A₂ = A2}
                             {B₁ = B1} {B₂ = B2} s₁ s₂)
            (hxE x a d z gf h k) (hxE a b d z g f hk)
      ∙ pasteE bt A1 A2 E₁ E₂

    CReq : CR ≡ sym (∙-unitʳ (ap bt (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5))) ∙ ER)
    CReq =
        CR-β
      ∙ ap₂ (λ s₁ s₂ → paste bt {Φa = refl} {Φb = refl} {Φc = refl}
                             {A₁ = ap W₃.W A3} {A₂ = A4 ∙ ap W₅.W A5}
                             {B₁ = ap G₃ B3} {B₂ = B4 ∙ ap G₅ B5} s₁ s₂)
            ( ap (λ s → whR bt bt W₃.W G₃ (λ _ → refl) refl B3 A3 refl s ∙ refl) (hxE a b d x g f h)
            ∙ W₃.whRE A3 E₃)
            ( ap₂ (λ s₁ s₂ → paste bt {Φa = refl} {Φb = refl} {Φc = refl}
                                   {A₁ = A4} {A₂ = ap W₅.W A5} {B₁ = B4} {B₂ = ap G₅ B5} s₁ s₂)
                  (hxE x b d z g fh k)
                  ( ap (λ s → whR bt bt W₅.W G₅ (λ _ → refl) refl B5 A5 refl s ∙ refl) (hxE x a b z f h k)
                  ∙ W₅.whRE A5 E₅)
            ∙ pasteE bt A4 (ap W₅.W A5) E₄ (W₅.Wh A5 ∙ ap (ap G₅) E₅))
      ∙ pasteE bt (ap W₃.W A3) (A4 ∙ ap W₅.W A5) (W₃.Wh A3 ∙ ap (ap G₃) E₃) ER'

    X : GlueSHP.Gl (Φ₄ F m n φ α α') Q.C' Q.D' ⊥ₚ D.y D.u
    X = GlueSHP.rec (Φ₄ F m n φ α α') Q.C' Q.D' ν'' ⊥ₚ D.y D.u

    Z = inv (Q.pathE ⊥ₚ D.y D.u) X

    αL = T.apProj (A1 ∙ A2) ∙ ap T.btC D.Lp
    αR = T.apProj (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5)) ∙ ap T.btC D.Rp

    Θ = Θ⊥ ν'' a b d x g f h z k

    J₄pt : Set
    J₄pt = CL ∙ ap (λ P' → ap (fE (Eᴮ F) z d) P' ∙ ΦV3) Θ ≡ ap (λ Q' → ΦV1 ∙ Q') (reflP P a b d x (bt g) (bt f) (bt h) z (bt k)) ∙ CR

    st1 : J₄pt ≃ ( sym (∙-unitʳ (ap bt (A1 ∙ A2)) ∙ EL) ∙ ap (λ P' → ap bt P' ∙ refl) Θ
                 ≡ ap (λ Q' → Q') refl ∙ sym (∙-unitʳ (ap bt (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5))) ∙ ER))
    st1 = rw2 CLeq CReq

    st2 = finE bt Θ EL ER refl

    apΘ : ap (ap bt) Θ ≡ αL ∙ (ap T.btC Z ∙ sym αR)
    apΘ = InvPt.apInvPt bt (PathSig.PE D.B) T.btC T.apProj D.Lp D.Rp (Q.pathE ⊥ₚ D.y D.u) X

    st3 : (ap (ap bt) Θ ≡ EL ∙ refl ∙ sym ER) ≃ (αL ∙ (ap T.btC Z ∙ sym αR) ≡ EL ∙ refl ∙ sym ER)
    st3 = pre∙ (sym apΘ)

    st4 = conjE αL αR (ap T.btC Z) EL refl ER

    -- The identifications are trivial at ⊥.
    ΩLeq : sym αL ∙ EL ≡ refl
    ΩLeq =
        T.Ω-comp A1 A2 (PEαᵒ F m n φ α α' ν ⊥ₚ x a d gf h z k) (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f z hk) E₁ E₂
      ∙ ap₂ cong∙
            (cancelΩ (T.apProj A1) (ap T.btC (PEαᵒ F m n φ α α' ν ⊥ₚ x a d gf h z k)) refl)
            (cancelΩ (T.apProj A2) (ap T.btC (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f z hk)) refl)

    ΩReq : sym αR ∙ ER ≡ refl
    ΩReq =
        T.Ω-comp (ap W₃.W A3) (A4 ∙ ap W₅.W A5)
                 (W₃.PE-ap A3 ∙ ap W₃.apComp (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f x h))
                 (T.PE-∙ A4 (ap W₅.W A5)
                  ∙ ap₂' T.comp (PEαᵒ F m n φ α α' ν ⊥ₚ x b d g fh z k)
                                (W₅.PE-ap A5 ∙ ap W₅.apComp (PEαᵒ F m n φ α α' ν ⊥ₚ x a b f h z k)))
                 (W₃.Wh A3 ∙ ap (ap G₃) E₃) ER'
      ∙ ap₂ cong∙
            ( W₃.Ω-wh A3 (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f x h) E₃
            ∙ ap (ap (ap G₃))
                 (cancelΩ (Bot.apProj (F x d) A3) (ap (Bot.btC (F x d)) (PEαᵒ F m n φ α α' ν ⊥ₚ a b d g f x h)) refl))
            ( T.Ω-comp A4 (ap W₅.W A5) (PEαᵒ F m n φ α α' ν ⊥ₚ x b d g fh z k)
                       (W₅.PE-ap A5 ∙ ap W₅.apComp (PEαᵒ F m n φ α α' ν ⊥ₚ x a b f h z k))
                       E₄ (W₅.Wh A5 ∙ ap (ap G₅) E₅)
            ∙ ap₂ cong∙
                  (cancelΩ (T.apProj A4) (ap T.btC (PEαᵒ F m n φ α α' ν ⊥ₚ x b d g fh z k)) refl)
                  ( W₅.Ω-wh A5 (PEαᵒ F m n φ α α' ν ⊥ₚ x a b f h z k) E₅
                  ∙ ap (ap (ap G₅))
                       (cancelΩ (Bot.apProj (F z b) A5)
                                (ap (Bot.btC (F z b)) (PEαᵒ F m n φ α α' ν ⊥ₚ x a b f h z k)) refl)))

    -- The codomain component of the 2-path carried by ν''.
    cZ : ap T.btC Z ≡ fst ν'' D.y
    cZ = ap-fst-Σ≡ _

    A⊥ : J₄pt ≃ (fst ν'' D.y ≡ refl)
    A⊥ = st1 ● st2 ● st3 ● st4
       ● post∙ (ap₂ (λ L R → L ∙ refl ∙ sym R) ΩLeq ΩReq)
       ● pre∙ (sym cZ)
