{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- The condition at the end ⊤ of a homomorphism between pentagonators is,
-- pointwise, an equation between 2-paths in the domain.
--
-- It is the end where the given pentagonator π enters.
--
-- Over the explicit base Θ₁ˣ (φ , h), the ⊤-end condition on a section
-- of pentagonators with normal data ν'' is (by SIP₂) the relational cell
-- J₄ along the domain projection, at the explicit level-2 end hx⊤ h.
-- Here it is reduced, pointwise, to an equation of 2-paths between path
-- components at the collage:
--
--   A⊤pt : J₄-pointwise  ≃  ( ap toC Z  ≡  ΩL ∙ π ∙ sym ΩR )
--
-- where Z is the path of components carried by ν'' at the point, and ΩL, ΩR
-- identify the projections of the two sides of the pentagon with the two
-- sides of π, in terms of the ⊤-data of h (tx in Level3.Base2).
--
-- The target is strict: K = Fam P with its composition and the identity
-- associator.
------------------------------------------------------------------------

module Cayley.LowLevels.Level3.TopEnd (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; Assoc)
open import Cayley.Collage.Glue
open import Cayley.LowLevels.Level2.Base Ob using (nφ ; post∙ ; ap₂)
open import Cayley.LowLevels.Level2.GlueAssociators Ob using (Y₃ ; Φ₃ ; module Sides)
open import Cayley.LowLevels.Level2.CoreLemma Ob using (Hex' ; N' ; c'₀ ; TopY)
open import Cayley.LowLevels.Level3.CollageAssociators Ob using (PEαᵒ)
open import Cayley.LowLevels.Level2.Correctness Ob using (Pent)
open import Cayley.LowLevels.Level3.GluePaths
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Eᵀ)
open import Cayley.LowLevels.Level3.Multiplihedron Ob
open import Cayley.LowLevels.Level3.Pentagonators Ob
open import Cayley.LowLevels.Level3.FibrePoints Ob using (cong∙)
open import Cayley.LowLevels.Level3.EndProjections Ob

-- The strict structure on a family of function types.
reflA : {Ob' : Set} (P : Ob → Ob' → Set) → Assoc (famcomp P)
reflA P a b d g f x h = refl

reflP : {Ob' : Set} (P : Ob → Ob' → Set) → Pent (famcomp P) (reflA P)
reflP P a b d x g f h z k = refl

module _ {H : Graph} {Ob' : Set} (P : Ob → Ob' → Set) (F : GMap H (Fam P)) (m : Comp H)
         (φ : isFunctor F m (famcomp P)) (α : Assoc m) where

  private
    n = famcomp P
    α' = reflA P
    n' = nφ F m n φ
    cc = fst n'
    dd = snd n'

  open Sides F n'

  -- Generic in the fibre part of the level-2 normal data (its codomain
  -- part is c'₀, judgmentally), in its ⊤-data, and in the level-2 end
  -- hexagon along the projection with its unit form: so that all
  -- conversions below are syntactic, and the instance is plugged in once.
  module _ (d' : (y : Y₃ F) (e : Φ₃ F y) → D' y (c'₀ F m n φ α α' y) e)
           (tt' : TopY F m n φ α α' (c'₀ F m n φ α α') d') where

   ν : N' F m n φ α α'
   ν = c'₀ F m n φ α α' , d'

   module Q = P2 F m n φ α α' ν

   N₂ : Set
   N₂ = GlueSHP.N (Φ₄ F m n φ α α') Q.C' Q.D'

   μ⊤ : Comp (GIG F ⊤ₚ)
   μ⊤ = mp F m n φ α α' ⊤ₚ

   β⊤ : Assoc μ⊤
   β⊤ = αp F m n φ α α' ν ⊤ₚ

   to : {a b : Ob} → GI (F a b) ⊤ₚ → H a b
   to {a} {b} = fE (Eᵀ F) a b

   -- The ⊤-datum of the collage associator, as a path under the projection.
   Eᵗ : (a b d : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (x : Ob) (h : GI (F x a) ⊤ₚ)
      → ap to (β⊤ a b d g f x h) ≡ α a b d (to g) (to f) x (to h)
   Eᵗ a b d g f x h =
       Top.apProj (F x d) (β⊤ a b d g f x h)
     ∙ ap (Top.toC (F x d)) (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f x h)
     ∙ tt' (a , b , d , x , fst g , fst f , fst h) (snd g tt , snd f tt , snd h tt)

   -- The section of pentagonators at ⊤ carried by normal data ν''.
   Θ⊤ : (ν'' : N₂) (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
        (z : Ob) (k : GI (F z x) ⊤ₚ)
      → β⊤ x a d (μ⊤ a b d g f) h z k ∙ β⊤ a b d g f z (μ⊤ z x a h k)
      ≡ ap (λ u → μ⊤ z x d u k) (β⊤ a b d g f x h) ∙ β⊤ x b d g (μ⊤ x a b f h) z k
        ∙ ap (μ⊤ z b d g) (β⊤ x a b f h z k)
   Θ⊤ ν'' a b d x g f h z k =
     inv (PentPt F m n φ α α' ν ⊤ₚ a b d x g f h z k)
         (GlueSHP.rec (Φ₄ F m n φ α α') Q.C' Q.D' ν'' ⊤ₚ
            (a , b , d , x , z , fst g , fst f , fst h , fst k)
            (λ π → snd g π , snd f π , snd h π , snd k π))

   module _ (hx : Hex' (fE (Eᵀ F)) μ⊤ m (λ a b c g f → refl) β⊤ α)
            (hxE : (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
                 → hx a b d x g f h ≡ sym (∙-unitʳ (ap to (β⊤ a b d g f x h)) ∙ Eᵗ a b d g f x h))
            (ν'' : N₂) (π : Pent m α)
            (a b d x : Ob) (g : GI (F b d) ⊤ₚ) (f : GI (F a b) ⊤ₚ) (h : GI (F x a) ⊤ₚ)
            (z : Ob) (k : GI (F z x) ⊤ₚ) where

    open Args (fE (Eᵀ F)) μ⊤ m (λ a b c g f → refl) β⊤ α hx a b d x z g f h k
    module D = PtD F m n φ α α' ν ⊤ₚ a b d x g f h z k

    w₃ : H x d → H z d
    w₃ v = m z x d v (to k)
    w₅ : H z b → H z d
    w₅ v = m z b d (to g) v

    module T = Top (F z d)
    module W₃ = TopMap (F x d) (F z d) (λ c → cc (z , x , d , c , fst k)) w₃
                       (λ c ε → snd (dd (z , x , d , c , fst k) (ε , snd k tt)))
    module W₅ = TopMap (F z b) (F z d) (λ c → cc (z , b , d , fst g , c)) w₅
                       (λ c ε → snd (dd (z , b , d , fst g , c) (snd g tt , ε)))

    E₁ = Eᵗ x a d gf h z k
    E₂ = Eᵗ a b d g f z hk
    E₃ = Eᵗ a b d g f x h
    E₄ = Eᵗ x b d g fh z k
    E₅ = Eᵗ x a b f h z k

    EL : ap to (A1 ∙ A2) ≡ B1 ∙ B2
    EL = ap-∙ to A1 A2 ∙ cong∙ E₁ E₂

    ER' : ap to (A4 ∙ ap W₅.W A5) ≡ B4 ∙ ap w₅ B5
    ER' = ap-∙ to A4 (ap W₅.W A5) ∙ cong∙ E₄ (W₅.Wh A5 ∙ ap (ap w₅) E₅)

    ER : ap to (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5)) ≡ ap w₃ B3 ∙ (B4 ∙ ap w₅ B5)
    ER = ap-∙ to (ap W₃.W A3) (A4 ∙ ap W₅.W A5) ∙ cong∙ (W₃.Wh A3 ∙ ap (ap w₃) E₃) ER'

    CLeq : CL ≡ sym (∙-unitʳ (ap to (A1 ∙ A2)) ∙ EL)
    CLeq =
        CL-β
      ∙ ap₂ (λ s₁ s₂ → paste to {Φa = refl} {Φb = refl} {Φc = refl} {A₁ = A1} {A₂ = A2}
                             {B₁ = B1} {B₂ = B2} s₁ s₂)
            (hxE x a d z gf h k) (hxE a b d z g f hk)
      ∙ pasteE to A1 A2 E₁ E₂

    CReq : CR ≡ sym (∙-unitʳ (ap to (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5))) ∙ ER)
    CReq =
        CR-β
      ∙ ap₂ (λ s₁ s₂ → paste to {Φa = refl} {Φb = refl} {Φc = refl}
                             {A₁ = ap W₃.W A3} {A₂ = A4 ∙ ap W₅.W A5}
                             {B₁ = ap w₃ B3} {B₂ = B4 ∙ ap w₅ B5} s₁ s₂)
            ( ap (λ s → whR to to W₃.W w₃ (λ _ → refl) refl B3 A3 refl s ∙ refl) (hxE a b d x g f h)
            ∙ W₃.whRE A3 E₃)
            ( ap₂ (λ s₁ s₂ → paste to {Φa = refl} {Φb = refl} {Φc = refl}
                                   {A₁ = A4} {A₂ = ap W₅.W A5} {B₁ = B4} {B₂ = ap w₅ B5} s₁ s₂)
                  (hxE x b d z g fh k)
                  ( ap (λ s → whR to to W₅.W w₅ (λ _ → refl) refl B5 A5 refl s ∙ refl) (hxE x a b z f h k)
                  ∙ W₅.whRE A5 E₅)
            ∙ pasteE to A4 (ap W₅.W A5) E₄ (W₅.Wh A5 ∙ ap (ap w₅) E₅))
      ∙ pasteE to (ap W₃.W A3) (A4 ∙ ap W₅.W A5) (W₃.Wh A3 ∙ ap (ap w₃) E₃) ER'

    -- The components of the pentagon point carried by ν''.
    X : GlueSHP.Gl (Φ₄ F m n φ α α') Q.C' Q.D' ⊤ₚ D.y D.u
    X = GlueSHP.rec (Φ₄ F m n φ α α') Q.C' Q.D' ν'' ⊤ₚ D.y D.u

    Z = inv (Q.pathE ⊤ₚ D.y D.u) X

    αL = T.apProj (A1 ∙ A2) ∙ ap T.toC D.Lp
    αR = T.apProj (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5)) ∙ ap T.toC D.Rp

    πt = π a b d x (to g) (to f) (to h) z (to k)

    Θ = Θ⊤ ν'' a b d x g f h z k

    J₄pt : Set
    J₄pt = CL ∙ ap (λ P' → ap (fE (Eᵀ F) z d) P' ∙ ΦV3) Θ ≡ ap (λ Q' → ΦV1 ∙ Q') πt ∙ CR

    st1 : J₄pt ≃ ( sym (∙-unitʳ (ap to (A1 ∙ A2)) ∙ EL) ∙ ap (λ P' → ap to P' ∙ refl) Θ
                 ≡ ap (λ Q' → Q') πt ∙ sym (∙-unitʳ (ap to (ap W₃.W A3 ∙ (A4 ∙ ap W₅.W A5))) ∙ ER))
    st1 = rw2 CLeq CReq

    st2 = finE to Θ EL ER πt

    apΘ : ap (ap to) Θ ≡ αL ∙ (ap T.toC Z ∙ sym αR)
    apΘ = InvPt.apInvPt to (PathSig.PE D.B) T.toC T.apProj D.Lp D.Rp (Q.pathE ⊤ₚ D.y D.u) X

    st3 : (ap (ap to) Θ ≡ EL ∙ πt ∙ sym ER) ≃ (αL ∙ (ap T.toC Z ∙ sym αR) ≡ EL ∙ πt ∙ sym ER)
    st3 = pre∙ (sym apΘ)

    st4 = conjE αL αR (ap T.toC Z) EL πt ER

    A⊤pt : J₄pt ≃ (ap T.toC Z ≡ (sym αL ∙ EL) ∙ πt ∙ sym (sym αR ∙ ER))
    A⊤pt = st1 ● st2 ● st3 ● st4

    ------------------------------------------------------------------
    -- The two identifications, in terms of the ⊤-data.

    R₁ = GlueSHP.rec (Φ₃ F) C' D' ν ⊤ₚ (x , a , d , z , fst gf , fst h , fst k) (λ π → snd gf π , snd h π , snd k π)
    R₂ = GlueSHP.rec (Φ₃ F) C' D' ν ⊤ₚ (a , b , d , z , fst g , fst f , fst hk) (λ π → snd g π , snd f π , snd hk π)
    R₃ = GlueSHP.rec (Φ₃ F) C' D' ν ⊤ₚ (a , b , d , x , fst g , fst f , fst h) (λ π → snd g π , snd f π , snd h π)
    R₄ = GlueSHP.rec (Φ₃ F) C' D' ν ⊤ₚ (x , b , d , z , fst g , fst fh , fst k) (λ π → snd g π , snd fh π , snd k π)
    R₅ = GlueSHP.rec (Φ₃ F) C' D' ν ⊤ₚ (x , a , b , z , fst f , fst h , fst k) (λ π → snd f π , snd h π , snd k π)

    t₁ = tt' (x , a , d , z , fst gf , fst h , fst k) (snd gf tt , snd h tt , snd k tt)
    t₂ = tt' (a , b , d , z , fst g , fst f , fst hk) (snd g tt , snd f tt , snd hk tt)
    t₃ = tt' (a , b , d , x , fst g , fst f , fst h) (snd g tt , snd f tt , snd h tt)
    t₄ = tt' (x , b , d , z , fst g , fst fh , fst k) (snd g tt , snd fh tt , snd k tt)
    t₅ = tt' (x , a , b , z , fst f , fst h , fst k) (snd f tt , snd h tt , snd k tt)

    ΩL' = T.toC-comp R₁ R₂ ∙ cong∙ t₁ t₂

    ΩR' = T.toC-comp (W₃.apComp R₃) (T.comp R₄ (W₅.apComp R₅))
        ∙ cong∙ (W₃.toC-apComp R₃ ∙ ap (ap w₃) t₃)
                (T.toC-comp R₄ (W₅.apComp R₅) ∙ cong∙ t₄ (W₅.toC-apComp R₅ ∙ ap (ap w₅) t₅))

    ΩLeq : sym αL ∙ EL ≡ ΩL'
    ΩLeq =
        T.Ω-comp A1 A2 (PEαᵒ F m n φ α α' ν ⊤ₚ x a d gf h z k) (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f z hk) E₁ E₂
      ∙ ap₂ (λ u v → T.toC-comp R₁ R₂ ∙ cong∙ u v)
            (cancelΩ (T.apProj A1) (ap T.toC (PEαᵒ F m n φ α α' ν ⊤ₚ x a d gf h z k)) t₁)
            (cancelΩ (T.apProj A2) (ap T.toC (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f z hk)) t₂)

    ΩReq : sym αR ∙ ER ≡ ΩR'
    ΩReq =
        T.Ω-comp (ap W₃.W A3) (A4 ∙ ap W₅.W A5)
                 (W₃.PE-ap A3 ∙ ap W₃.apComp (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f x h))
                 (T.PE-∙ A4 (ap W₅.W A5)
                  ∙ ap₂' T.comp (PEαᵒ F m n φ α α' ν ⊤ₚ x b d g fh z k)
                                (W₅.PE-ap A5 ∙ ap W₅.apComp (PEαᵒ F m n φ α α' ν ⊤ₚ x a b f h z k)))
                 (W₃.Wh A3 ∙ ap (ap w₃) E₃) ER'
      ∙ ap₂ (λ u v → T.toC-comp (W₃.apComp R₃) (T.comp R₄ (W₅.apComp R₅)) ∙ cong∙ u v)
            ( W₃.Ω-wh A3 (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f x h) E₃
            ∙ ap (λ t → W₃.toC-apComp R₃ ∙ ap (ap w₃) t)
                 (cancelΩ (Top.apProj (F x d) A3) (ap (Top.toC (F x d)) (PEαᵒ F m n φ α α' ν ⊤ₚ a b d g f x h)) t₃))
            ( T.Ω-comp A4 (ap W₅.W A5) (PEαᵒ F m n φ α α' ν ⊤ₚ x b d g fh z k)
                       (W₅.PE-ap A5 ∙ ap W₅.apComp (PEαᵒ F m n φ α α' ν ⊤ₚ x a b f h z k))
                       E₄ (W₅.Wh A5 ∙ ap (ap w₅) E₅)
            ∙ ap₂ (λ u v → T.toC-comp R₄ (W₅.apComp R₅) ∙ cong∙ u v)
                  (cancelΩ (T.apProj A4) (ap T.toC (PEαᵒ F m n φ α α' ν ⊤ₚ x b d g fh z k)) t₄)
                  ( W₅.Ω-wh A5 (PEαᵒ F m n φ α α' ν ⊤ₚ x a b f h z k) E₅
                  ∙ ap (λ t → W₅.toC-apComp R₅ ∙ ap (ap w₅) t)
                       (cancelΩ (Top.apProj (F z b) A5)
                                (ap (Top.toC (F z b)) (PEαᵒ F m n φ α α' ν ⊤ₚ x a b f h z k)) t₅)))

    -- The ⊤-end condition at a point, in terms of the components.
    A⊤ : J₄pt ≃ (ap T.toC Z ≡ ΩL' ∙ πt ∙ sym ΩR')
    A⊤ = A⊤pt ● post∙ (ap₂ (λ L R → L ∙ πt ∙ sym R) ΩLeq ΩReq)
