{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The point where the free face is read, and the equivalence that carries
-- the cell's value there; neither depends on the cell.
--
-- In the terms of Generic.Step08's KCore, these are the point a of
-- Assembly.SupportForms's Arg and the equivalence e.  They are built over a
-- value ρ of the restriction R of Support.Factorisation, in the relational
-- reading.  Word.Step07 shows that at an actual cell this ρ does not depend
-- on the free face.
--
-- At a level ℓ (spelled tower ℓ, and the next level tower (suc ℓ), as
-- the instance spells them), a point ξ of
-- Next.Ξ (tower ℓ) in the four readings, the source and target cells c₁,
-- c₂, č of the next level, the source cell π₁ one level up, and a word
-- ι = (wd , h) through sec:
--
--   ŷ⁰ ρ      the point of Support.Factorisation's Ŷ = Ξ ▷o ▷ R over ξ and
--             the root top, its R-component ρ in the relational reading and
--             the cell's restriction rᵢ in the others (free of the
--             relational cell);
--   ψ̂ ρ       the point of Support.CanonicalSubstitution's Ψ̂: the
--             canonical word through sec over ŷ⁰ ρ, and the letter top → sec
--             (θ₀), moved to Ψ̂'s world (ℓ̂, via wkO and yl);
--   δa ρ      ⟦ K̂ ⟧ at ψ̂ ρ (all four readings);
--   echain    ⟦ 𝒞p ⟧ (δa ρ) is the canonical word over ξ (Generic.Step09's
--             Kproj, liftW, θ̂proj, and the root label: eLab);
--   u₁, π̂     the source components of Arg: the cell c₁ at the word,
--             and π₁ at the chain top → sec → wd (through the one-model
--             words of Word.Step02, I₁ ⟦ κfact ⟧, S⁰ and L⁰: free of the
--             relational cell; π̂ ρ = coeᶠ (PE ρ) (ap⁰K …));
--   Qe, aOf, eOf, Fam
--             the outer equality of (SLn's word, c₁ there) with (⟦ 𝒞p ⟧ (δa
--             ρ) , u₁ ρ); the point a of Arg (ArgL, Arg spelled at a level),
--             e ρ = coeE (apᶠ GL.PtQ (Qe ρ)), and Fam t Z ρ, the lifts at
--             aOf ρ of e's image of Z (LAt, Assembly.SupportForms's LiftA
--             spelled at a level, opaque, with LAtβ);
--   rv        the R-component ⟦ r ⟧ᴿ at a relational cell;
--   Out cᵣ    at a relational cell cᵣ (the Cayley side's cR c): the chain
--             word wc over (ξ , cᵣ), ρ⁰ = rv cᵣ, σc (⟦ σ̂ ⟧ wc ≡ᶠ ψ̂ ρ⁰), D
--             (κfact), Zc's Cmp-point x and u′'s point ≅ᶠ x, z₁≅, l₁≅, and
--             outerF : CLs-form PtTw ≃ Fam t (Zc's point) ρ⁰ (Word.Step01's
--             cellG ● GL.out, composed generically in the level: outG).
--
-- Generic in the level (no closed spelling meets another): atP, l₁G,
-- outG, cellG′, ap⁰K, apK₁, B′L, LB, UL, Let.  LAt and π̂ are opaque:
-- compared with their bodies at a closed next level, the checker
-- unfolds Lift and the coercions' types.
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.Word.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Syntax.Base using (module Syntax ; _≡ᶠ_ ; reflᶠ ; coeᶠ ; apᶠ ; symᶠ ; trᶠ ; hap)
open Syntax
open import Cayley.Correctness.Syntax.Base using (module Check)
open Check using (vh)
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_ ; reflˢ ; symˢ ; _∙s_ ; []sq)
open import Cayley.Correctness.Translation.ConversionLemmas using (homˢ)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW ; liftW)
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.Application using (appL)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Comparison.Support.CanonicalSubstitution using (sw)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞T ; 𝒞p ; 𝒞y)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel ; hap5)
open import Cayley.Correctness.Evaluation.StrictLifts using (hapΩ)
open import Cayley.Correctness.Evaluation.Generic using (_≅ᶠ_ ; hᶠ ; coe≅ᶠ ; ≡→≅ᶠ ; ≅ᶠ-sym)
open import Cayley.Correctness.Evaluation.Restriction using (pairᶠ ; apˢᶠ)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Comparison.Support.FreeFaceProperty using (coeE)
import Cayley.Comparison.Support.FreeFaceProperty as FFG
open import Cayley.Comparison.FreeFace.Generic.Step01 using (module Wd)
open import Cayley.Comparison.FreeFace.Generic.Step03 using (_≅∙_)
import Cayley.Comparison.Support.Factorisation as HF
import Cayley.Comparison.Support.CanonicalSubstitution as HK
import Cayley.Comparison.FreeFace.Generic.Step09 as GS
open import Cayley.Comparison.FreeFace.Word.Step01 using (module KPt)
open import Cayley.Comparison.FreeFace.Word.Step02 using (module W0)
open import Cayley.Comparison.FreeFace.Generic.Step04 using (module Ap)

-- An outer equality of syntax, read by a dependent map.
apˢ≅ : {A : SSet} {B : A → Set} (f : (x : A) → B x) {x y : A} → x ≡ˢ y → f x ≅ᶠ f y
apˢ≅ f reflˢ = hᶠ reflᶠ reflᶠ

module KPsi {Ob : Set} (H : Ob → Ob → Set) (m : (a b c : Ob) → H b c → H a b → H a c)
            (Q : Ob → ⊤ → Set)
            (F : (a b : Ob) → H a b → RCo.Fam Ob Q a b)
            (φ : (a b c : Ob) (g : H b c) (f : H a b)
               → F a c (m a b c g f) ≡ RCo.famcomp Ob Q a b c (F b c g) (F a b f))
            (top sec : Ob) (ŵt : Q top tt) (θ₀ : H top sec) (ŵs : Q sec tt) (eLab : F top sec θ₀ tt ŵt ≡ᶠ ŵs) where

  open RelModel H (RCo.Fam Ob Q) m (RCo.famcomp Ob Q) F φ
  open Pointwise H m Q F φ using (module Ω ; PtTw ; CmpTw ; Cmp)
  open Ω using (ΩC ; ΩT ; ΩS ; Ωt ; Ωo ; Ω≈)
  open Wd H m Q F φ using (Wrd ; fstWrd)
  open KPt H m Q F φ
  open W0 H m Q F φ using (module G₁ ; module Ind)

  ----------------------------------------------------------------------
  -- The base object through wkW, at a canonical word, in four readings.

  module WkO {Γ : Con} (γ : Pt Γ) (y : Obj Γ) where

    private
      module A = WA {Γ} {p₁ γ} {p₂ γ} (pᵣ γ) (pω γ)

    o₁ : (j : ℕᵉ) (wd : Wrd j) → I₁.⟦ y [ wkW j ]o ⟧o (A.W₁ j wd) ≡ᶠ I₁.⟦ y ⟧o (p₁ γ)
    o₁ zero    (a , b , c , g , f) = reflᶠ
    o₁ (suc j) (wd , x , h)        = o₁ j wd

    o₂ : (j : ℕᵉ) (wd : Wrd j) → I₂.⟦ y [ wkW j ]o ⟧o (A.W₂ j wd) ≡ᶠ I₂.⟦ y ⟧o (p₂ γ)
    o₂ zero    (a , b , c , g , f) = reflᶠ
    o₂ (suc j) (wd , x , h)        = o₂ j wd

    oᵣ : (j : ℕᵉ) (wd : Wrd j) → ⟦ y [ wkW j ]o ⟧oᴿ {A.W₁ j wd} {A.W₂ j wd} (A.Wᵣ j wd) ≅ᶠ ⟦ y ⟧oᴿ {p₁ γ} {p₂ γ} (pᵣ γ)
    oᵣ zero    (a , b , c , g , f) = hᶠ reflᶠ reflᶠ
    oᵣ (suc j) (wd , x , h)        = oᵣ j wd

    oω : (j : ℕᵉ) (wd : Wrd j) (ŵ : Q (I₂.⟦ fstW j ⟧o (A.W₂ j wd)) tt)
       → Ωo (y [ wkW j ]o) {A.W₂ j wd} (A.Wω j wd ŵ) ≅ᶠ Ωo y {p₂ γ} (pω γ)
    oω zero    (a , b , c , g , f) ŵ = hᶠ reflᶠ reflᶠ
    oω (suc j) (wd , x , h)        ŵ = oω j wd _

  -- The letter's types, as the root moves.
  homRc : {x₁ x₂ x₁' x₂' y₁ y₂ : Ob} {p : x₁ ≡ x₂} {p' : x₁' ≡ x₂'} {q : y₁ ≡ y₂}
          {u : H x₁ y₁} {u' : H x₁' y₁} {v : RCo.Fam Ob Q x₂ y₂} {v' : RCo.Fam Ob Q x₂' y₂}
        → x₁ ≡ᶠ x₁' → x₂ ≡ᶠ x₂' → p ≅ᶠ p' → u ≅ᶠ u' → v ≅ᶠ v' → homR p q u v ≡ᶠ homR p' q u' v'
  homRc reflᶠ reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  actc : {x x' y : Ob} {u : RCo.Fam Ob Q x y} {u' : RCo.Fam Ob Q x' y} {ŵ : Q x tt} {ŵ' : Q x' tt} {z : Q y tt}
       → x ≡ᶠ x' → u ≅ᶠ u' → ŵ ≅ᶠ ŵ' → (u tt ŵ ≡ z) ≡ᶠ (u' tt ŵ' ≡ z)
  actc reflᶠ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) = reflᶠ

  -- The root label at sec, as the chain's lift carries it.
  ŵs' : Q sec tt
  ŵs' = F top sec θ₀ tt ŵt

  -- The letter of Kappa's σ̂, read at a point: the point's last letter
  -- (generic in the factorisation, where the coercions' sides are
  -- inferred).
  module Let (L₀ : Lvl) {Ŷ₀ : Con} (θ₀' : Sub Ŷ₀ (𝒞C (Lvl.Γ L₀))) (rst₀ : Sub (Next.Ξ L₀ ▷o) Ŷ₀)
             (eπ : Syntax._∘_ θ₀' rst₀ ≈s Syntax._∘_ (Lvl.θ L₀) Syntax.id) where

    private
      Eσ = HK.KF.Fact.Eσ L₀ θ₀' rst₀ eπ
      Ew = homˢ {Γ = Next.Ξ L₀ ▷W suc (Lvl.m L₀)} (symˢ (HK.KF.ey L₀)) (symˢ (HK.KF.ef L₀))
      Eh = hom[] {Γ = Next.Ξ L₀ ▷W Lvl.m L₀ ▷o} {a = oz} {b = oso (fstW (Lvl.m L₀))} {σ = wk {A = hom oz (oso (fstW (Lvl.m L₀)))}}
      w = HK.KF.w L₀
      v = vh {Γ = Next.Ξ L₀ ▷W Lvl.m L₀ ▷o} {a = oz} {b = oso (fstW (Lvl.m L₀))}
      σ̂ = HK.KF.Fact.σ̂ L₀ θ₀' rst₀ eπ

    l₁ : (pt : I₁.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C) → snd (I₁.⟦ σ̂ ⟧S pt) ≅ᶠ snd pt
    l₁ pt = coe≅ᶠ (hap I₁.⟦ Eσ ⟧≈ pt) (I₁.⟦ w ⟧t pt) ≅∙ coe≅ᶠ (hap I₁.⟦ Ew ⟧≈ pt) (I₁.⟦ v ⟧t pt)
          ≅∙ coe≅ᶠ (hap I₁.⟦ Eh ⟧≈ pt) (snd pt)

    l₂ : (pt : I₂.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C) → snd (I₂.⟦ σ̂ ⟧S pt) ≅ᶠ snd pt
    l₂ pt = coe≅ᶠ (hap I₂.⟦ Eσ ⟧≈ pt) (I₂.⟦ w ⟧t pt) ≅∙ coe≅ᶠ (hap I₂.⟦ Ew ⟧≈ pt) (I₂.⟦ v ⟧t pt)
          ≅∙ coe≅ᶠ (hap I₂.⟦ Eh ⟧≈ pt) (snd pt)

    lᵣ : {pt₁ : I₁.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C} {pt₂ : I₂.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C}
         (ptᵣ : ⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧Cᴿ pt₁ pt₂) → snd (⟦ σ̂ ⟧Sᴿ ptᵣ) ≅ᶠ snd ptᵣ
    lᵣ {pt₁} {pt₂} ptᵣ =
         coe≅ᶠ (hap5 ⟦ Eσ ⟧≈ᴿ pt₁ pt₂ ptᵣ (I₁.⟦ w ⟧t pt₁) (I₂.⟦ w ⟧t pt₂)) (⟦ w ⟧tᴿ ptᵣ)
      ≅∙ coe≅ᶠ (hap5 ⟦ Ew ⟧≈ᴿ pt₁ pt₂ ptᵣ (I₁.⟦ v ⟧t pt₁) (I₂.⟦ v ⟧t pt₂)) (⟦ v ⟧tᴿ ptᵣ)
      ≅∙ coe≅ᶠ (hap5 ⟦ Eh ⟧≈ᴿ pt₁ pt₂ ptᵣ (snd pt₁) (snd pt₂)) (snd ptᵣ)

    lω : {pt₂ : I₂.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C} (ptω : ΩC (Next.Ξ L₀ ▷W suc (Lvl.m L₀)) pt₂)
       → snd (ΩS σ̂ ptω) ≅ᶠ snd ptω
    lω {pt₂} ptω =
         coe≅ᶠ (hapΩ (Ω≈ Eσ) pt₂ ptω (I₂.⟦ w ⟧t pt₂)) (Ωt w ptω)
      ≅∙ coe≅ᶠ (hapΩ (Ω≈ Ew) pt₂ ptω (I₂.⟦ v ⟧t pt₂)) (Ωt v ptω)
      ≅∙ coe≅ᶠ (hapΩ (Ω≈ Eh) pt₂ ptω (snd pt₂)) (snd ptω)

  -- The point of u (Translation.Tower.Next.u): the cell at the shorter word, in
  -- the four readings.
  module UL (L₀ : Lvl) where

    Eu : _
    Eu = []sq {A = Lvl.B L₀} (sym≈s (SC.NatK.natκ (Lvl.θ L₀) (Lvl.yl L₀) wk (Lvl.nθ L₀) (Lvl.m L₀)))

    aV : Tm (Next.Ξ L₀ ▷W Lvl.m L₀) (Lvl.B L₀ [ liftW (Lvl.m L₀) wk ]T)
    aV = appL (Lvl.m L₀) {B = Lvl.B L₀} (wk {A = ΠW (Lvl.m L₀) (Lvl.B L₀)}) vz

    ww : Sub (Next.Ξ L₀ ▷W suc (Lvl.m L₀)) (Next.Ξ L₀ ▷W Lvl.m L₀)
    ww = Syntax._∘_ wko (wk {A = hom oz (oso (fstW (Lvl.m L₀)))})

    u₁L : (pt : I₁.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C) → I₁.⟦ Next.u L₀ ⟧t pt ≅ᶠ I₁.⟦ aV ⟧t (I₁.⟦ ww ⟧S pt)
    u₁L pt = coe≅ᶠ (hap I₁.⟦ Eu ⟧≈ pt) (I₁.⟦ aV ⟧t (I₁.⟦ ww ⟧S pt))

    u₂L : (pt : I₂.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C) → I₂.⟦ Next.u L₀ ⟧t pt ≅ᶠ I₂.⟦ aV ⟧t (I₂.⟦ ww ⟧S pt)
    u₂L pt = coe≅ᶠ (hap I₂.⟦ Eu ⟧≈ pt) (I₂.⟦ aV ⟧t (I₂.⟦ ww ⟧S pt))

    uᵣL : {pt₁ : I₁.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C} {pt₂ : I₂.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C}
          (ptᵣ : ⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧Cᴿ pt₁ pt₂)
        → ⟦ Next.u L₀ ⟧tᴿ ptᵣ ≅ᶠ ⟦ aV ⟧tᴿ (⟦ ww ⟧Sᴿ ptᵣ)
    uᵣL {pt₁} {pt₂} ptᵣ =
      coe≅ᶠ (hap5 ⟦ Eu ⟧≈ᴿ pt₁ pt₂ ptᵣ (I₁.⟦ aV ⟧t (I₁.⟦ ww ⟧S pt₁)) (I₂.⟦ aV ⟧t (I₂.⟦ ww ⟧S pt₂))) (⟦ aV ⟧tᴿ (⟦ ww ⟧Sᴿ ptᵣ))

    uωL : {pt₂ : I₂.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C} (ptω : ΩC (Next.Ξ L₀ ▷W suc (Lvl.m L₀)) pt₂)
        → Ωt (Next.u L₀) ptω ≅ᶠ Ωt aV (ΩS ww ptω)
    uωL {pt₂} ptω = coe≅ᶠ (hapΩ (Ω≈ Eu) pt₂ ptω (I₂.⟦ aV ⟧t (I₂.⟦ ww ⟧S pt₂))) (Ωt aV (ΩS ww ptω))

  uL : (L₀ : Lvl) (pt : I₁.⟦ Next.Ξ L₀ ▷W suc (Lvl.m L₀) ⟧C) → _
  uL L₀ = UL.u₁L L₀

  -- Two spellings of the next length, at the canonical words (generic
  -- in the level, where they compare at once).
  module LB (ℓ : ℕᵉ) {Γ : Con} (δ : Pt Γ) (wd : Wrd (suc (Lvl.m (tower ℓ)))) where

    private
      module A = WA {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ)
      module FA = FG.AtF {Γ} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ)

    lb₂ : (B : Ty (Γ ▷W Lvl.m (tower (suc ℓ)))) (c : I₂.⟦ ΠW (Lvl.m (tower (suc ℓ))) B ⟧T (p₂ δ))
        → A.ap₂ (Lvl.m (tower (suc ℓ))) B c wd ≅ᶠ A.ap₂ (suc (Lvl.m (tower ℓ))) B c wd
    lb₂ B c = hᶠ reflᶠ reflᶠ

    lbᵣ : (B : Ty (Γ ▷W Lvl.m (tower (suc ℓ)))) {c₁ : I₁.⟦ ΠW (Lvl.m (tower (suc ℓ))) B ⟧T (p₁ δ)}
          {c₂ : I₂.⟦ ΠW (Lvl.m (tower (suc ℓ))) B ⟧T (p₂ δ)} (cᵣ : ⟦ ΠW (Lvl.m (tower (suc ℓ))) B ⟧Tᴿ {p₁ δ} {p₂ δ} (pᵣ δ) c₁ c₂)
        → FA.apᴿ (Lvl.m (tower (suc ℓ))) B cᵣ wd ≅ᶠ FA.apᴿ (suc (Lvl.m (tower ℓ))) B cᵣ wd
    lbᵣ B cᵣ = hᶠ reflᶠ reflᶠ

    lbω : (B : Ty (Γ ▷W Lvl.m (tower (suc ℓ)))) {c₂ : I₂.⟦ ΠW (Lvl.m (tower (suc ℓ))) B ⟧T (p₂ δ)}
          (č : ΩT (ΠW (Lvl.m (tower (suc ℓ))) B) {p₂ δ} (pω δ) c₂) (ŵ : Q (fst (snd wd)) tt)
        → FA.ď (Lvl.m (tower (suc ℓ))) B (λ _ → č) wd (A.l⁰ (Lvl.m (tower (suc ℓ))) wd ŵ)
        ≅ᶠ FA.ď (suc (Lvl.m (tower ℓ))) B (λ _ → č) wd (A.l⁰ (suc (Lvl.m (tower ℓ))) wd ŵ)
    lbω B č ŵ = hᶠ reflᶠ reflᶠ

  -- A cell of a level, at a word (generic in the level, where K′ and
  -- its unfolding compare at once; at a closed next level they do not).
  ap⁰K : (L₁ : Lvl) (γ : I₁.⟦ Next.Ξ L₁ ⟧C) → I₁.⟦ Next.K' L₁ ⟧T γ → (wd : Wrd (suc (Lvl.m L₁)))
       → I₁.⟦ Next.B' L₁ ⟧T (G₁.W⁰ {Next.Ξ L₁} γ (suc (Lvl.m L₁)) wd)
  ap⁰K L₁ γ π wd = G₁.ap⁰ {Next.Ξ L₁} γ (suc (Lvl.m L₁)) (Next.B' L₁) π wd

  -- The next cell's type, read at a point (generic in the level).
  B'L : (L₁ : Lvl) (w : I₁.⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧C)
      → I₁.⟦ Next.B' L₁ ⟧T w ≡ᶠ I₁.⟦ 𝒞T (Lvl.B L₁) ⟧T (I₁.⟦ Next.κ L₁ ⟧S w , I₁.⟦ Next.u L₁ ⟧t w)
  B'L L₁ w = reflᶠ

  -- cellL, with the source cell moved to Lift's spelling of its type.
  cellG' : (L₁ : Lvl) {r : Obj (Next.Ξ L₁ ▷W suc (Lvl.m L₁))} (t' : Tw r (Next.B' L₁))
           {w₁ : I₁.⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧C} {w₂ : I₂.⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧C}
           (wᵣ : ⟦ Next.Ξ L₁ ▷W suc (Lvl.m L₁) ⟧Cᴿ w₁ w₂) (ω : ΩC (Next.Ξ L₁ ▷W suc (Lvl.m L₁)) w₂)
           (π : I₁.⟦ Next.B' L₁ ⟧T w₁)
         → PtTw t' wᵣ ω π
         ≃ FFG.FF.Lift H m Q F φ (Lvl.B L₁) (⟦ Next.κ L₁ ⟧Sᴿ wᵣ) (ΩS (Next.κ L₁) ω) (I₁.⟦ Next.u L₁ ⟧t w₁) (coeᶠ (B'L L₁ w₁) π)
                (I₂.⟦ Next.u L₁ ⟧t w₂ , ⟦ Next.u L₁ ⟧tᴿ wᵣ , Ωt (Next.u L₁) ω)
  cellG' L₁ t' wᵣ ω π = cellG L₁ t' wᵣ ω π

  -- π₁ at the chain, read without the relational point.
  -- Moving the base point of ap⁰K (a junction through K′, whose reading
  -- is neutral at once).
  ap⁰K≅ : (L₁ : Lvl) {γ γ' : I₁.⟦ Next.Ξ L₁ ⟧C} → γ ≡ᶠ γ' → (π : I₁.⟦ Next.K' L₁ ⟧T γ) (π' : I₁.⟦ Next.K' L₁ ⟧T γ')
        → π ≅ᶠ π' → (wd : Wrd (suc (Lvl.m L₁))) → ap⁰K L₁ γ π wd ≅ᶠ ap⁰K L₁ γ' π' wd
  ap⁰K≅ L₁ reflᶠ π .π (hᶠ reflᶠ reflᶠ) wd = hᶠ reflᶠ reflᶠ

  apK₁ : (L₁ : Lvl) (δ : Pt (Next.Ξ L₁)) (π : I₁.⟦ Next.K' L₁ ⟧T (p₁ δ)) (wd : Wrd (suc (Lvl.m L₁)))
       → I₁.⟦ Next.B' L₁ ⟧T (WA.W₁ {Next.Ξ L₁} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) (suc (Lvl.m L₁)) wd)
  apK₁ L₁ δ π wd = WA.ap₁ {Next.Ξ L₁} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) (suc (Lvl.m L₁)) (Next.B' L₁) π wd

  ap₁K : (L₁ : Lvl) (δ : Pt (Next.Ξ L₁)) (π : I₁.⟦ Next.K' L₁ ⟧T (p₁ δ)) (wd : Wrd (suc (Lvl.m L₁)))
       → apK₁ L₁ δ π wd ≅ᶠ ap⁰K L₁ (p₁ δ) π wd
  ap₁K L₁ δ π wd = Ind.ap₁≅ (pᵣ δ) (pω δ) (suc (Lvl.m L₁)) (Next.B' L₁) π wd

  -- Assembly.SupportForms's Arg, spelled at a level L₁ (LiftF.AtLevel spells it
  -- through a local L = tower n; the instance bridges the two generically
  -- in n, where they compare at once).
  ArgL : Lvl → Set
  ArgL L₁ = Σ (I₁.⟦ 𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧C) (λ δ₁ → Σ (I₂.⟦ 𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧C) (λ δ₂ →
              Σ (⟦ 𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧Cᴿ δ₁ δ₂) (λ δᵣ → Σ (ΩC (𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁)) δ₂) (λ δω →
                Σ (I₁.⟦ Lvl.B L₁ [ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ]T ⟧T δ₁) (λ u₁ → I₁.⟦ 𝒞T (Lvl.B L₁) ⟧T (δ₁ , u₁))))))

  -- A value at a point, moved to another spelling of the point (the
  -- caller's: a junction at a big type must be syntactic; at the point's own
  -- type it is cheap).
  atP : (L₁ : Lvl) (p q : Pt (Next.Ξ L₁ ▷W suc (Lvl.m L₁))) → p ≡ᶠ q
      → I₁.⟦ Next.B' L₁ ⟧T (p₁ q) → I₁.⟦ Next.B' L₁ ⟧T (p₁ p)
  atP L₁ p .p reflᶠ v = v

  -- The source lift against π̂, composed generically in the level
  -- (composed at a closed next level it ran past 9 minutes).
  l₁G : (L₁ : Lvl) (p : Pt (Next.Ξ L₁ ▷W suc (Lvl.m L₁))) (δ : Pt (Next.Ξ L₁)) (wd : Wrd (suc (Lvl.m L₁)))
        (ŵ : Q (I₂.⟦ fstW (suc (Lvl.m L₁)) ⟧o (WA.W₂ {Next.Ξ L₁} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) (suc (Lvl.m L₁)) wd)) tt)
        (e : p ≡ᶠ WP δ (suc (Lvl.m L₁)) wd ŵ) (γ : I₁.⟦ Next.Ξ L₁ ⟧C) → p₁ δ ≡ᶠ γ
      → (π : I₁.⟦ Next.K' L₁ ⟧T (p₁ δ)) (π' : I₁.⟦ Next.K' L₁ ⟧T γ) → π ≅ᶠ π'
      → {T : Set} (P : I₁.⟦ Next.B' L₁ ⟧T (G₁.W⁰ {Next.Ξ L₁} γ (suc (Lvl.m L₁)) wd) ≡ᶠ T)
      → coeᶠ (B'L L₁ (p₁ p)) (atP L₁ p (WP δ (suc (Lvl.m L₁)) wd ŵ) e (apK₁ L₁ δ π wd)) ≅ᶠ coeᶠ P (ap⁰K L₁ γ π' wd)
  l₁G L₁ .(WP δ (suc (Lvl.m L₁)) wd ŵ) δ wd ŵ reflᶠ γ e π π' eπ P =
       coe≅ᶠ (B'L L₁ (WA.W₁ {Next.Ξ L₁} {p₁ δ} {p₂ δ} (pᵣ δ) (pω δ) (suc (Lvl.m L₁)) wd)) (apK₁ L₁ δ π wd)
    ≅∙ ap₁K L₁ δ π wd ≅∙ ap⁰K≅ L₁ e π π' eπ wd ≅∙ ≅ᶠ-sym (coe≅ᶠ P (ap⁰K L₁ γ π' wd))

  -- Assembly.SupportForms's LiftA, spelled at a level.
  -- (Opaque: two spellings of it at a closed next level are compared by
  -- unfolding Lift, even when their arguments agree.)
  opaque
    LAt : (L₁ : Lvl) (t : Tw (fstW (Lvl.m L₁)) (Lvl.B L₁)) (δa : Pt (𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁)))
          (u₁ : I₁.⟦ Lvl.B L₁ [ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ]T ⟧T (p₁ δa)) (π̂ : I₁.⟦ 𝒞T (Lvl.B L₁) ⟧T (p₁ δa , u₁))
        → GL.PtQ (Lvl.B L₁) t (⟦ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧P δa , u₁) → Set
    LAt L₁ t δa u₁ π̂ Z =
      FFG.FF.Lift H m Q F φ (Lvl.B L₁) (pᵣ δa) (pω δa) u₁ π̂
        (inv (CmpTw t (⟦ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧Sᴿ (pᵣ δa)) (ΩS (𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁)) (pω δa)) u₁) Z)

    LAtβ : (L₁ : Lvl) (t : Tw (fstW (Lvl.m L₁)) (Lvl.B L₁)) (δa : Pt (𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁)))
           (u₁ : I₁.⟦ Lvl.B L₁ [ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ]T ⟧T (p₁ δa)) (π̂ : I₁.⟦ 𝒞T (Lvl.B L₁) ⟧T (p₁ δa , u₁))
           (Z : GL.PtQ (Lvl.B L₁) t (⟦ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧P δa , u₁))
         → FFG.FF.Lift H m Q F φ (Lvl.B L₁) (pᵣ δa) (pω δa) u₁ π̂
             (inv (CmpTw t (⟦ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧Sᴿ (pᵣ δa)) (ΩS (𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁)) (pω δa)) u₁) Z)
         ≡ᶠ LAt L₁ t δa u₁ π̂ Z
    LAtβ L₁ t δa u₁ π̂ Z = reflᶠ

  -- The chain leaf, moved to a K̂-point: cellL and GL.out composed
  -- generically in the level.
  outG : (L₁ : Lvl) (t : Tw (fstW (Lvl.m L₁)) (Lvl.B L₁)) {r : Obj (Next.Ξ L₁ ▷W suc (Lvl.m L₁))} (t' : Tw r (Next.B' L₁))
         (p : Pt (Next.Ξ L₁ ▷W suc (Lvl.m L₁))) (π : I₁.⟦ Next.B' L₁ ⟧T (p₁ p))
         (δa : Pt (𝒞C (Lvl.Γ L₁ ▷W Lvl.m L₁))) → ⟦ Next.κ L₁ ⟧P p ≡ᶠ δa
       → (u₁ : I₁.⟦ Lvl.B L₁ [ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ]T ⟧T (p₁ δa)) → I₁.⟦ Next.u L₁ ⟧t (p₁ p) ≅ᶠ u₁
       → (π̂ : I₁.⟦ 𝒞T (Lvl.B L₁) ⟧T (p₁ δa , u₁)) → coeᶠ (B'L L₁ (p₁ p)) π ≅ᶠ π̂
       → (q : Pt (Lvl.Γ L₁ ▷W Lvl.m L₁)) (πq : I₁.⟦ Lvl.B L₁ ⟧T (p₁ q))
         (Qe : _≡ᶠ_ {A = Σ (Pt (Lvl.Γ L₁ ▷W Lvl.m L₁)) (λ q → I₁.⟦ Lvl.B L₁ ⟧T (p₁ q))} (q , πq) (⟦ 𝒞p (Lvl.Γ L₁ ▷W Lvl.m L₁) ⟧P δa , u₁))
         (x : Cmp (Lvl.B L₁) (pᵣ q) (pω q) πq)
       → I₂.⟦ Next.u L₁ ⟧t (p₂ p) ≅ᶠ fst x → ⟦ Next.u L₁ ⟧tᴿ (pᵣ p) ≅ᶠ fst (snd x) → Ωt (Next.u L₁) (pω p) ≅ᶠ snd (snd x)
       → PtTw t' (pᵣ p) (pω p) π
       ≃ LAt L₁ t δa u₁ π̂ (coeᶠ (apᶠ (GL.PtQ (Lvl.B L₁) t) Qe) (fst (CmpTw t (pᵣ q) (pω q) πq) x))
  outG L₁ t t' p π δa D u₁ ez₁ π̂ el₁ q πq Qe x ez₂ ezᵣ ež =
      cellG' L₁ t' (pᵣ p) (pω p) π
    ● GL.out (Lvl.B L₁) t (⟦ Next.κ L₁ ⟧P p) δa D (I₁.⟦ Next.u L₁ ⟧t (p₁ p)) u₁ ez₁ (coeᶠ (B'L L₁ (p₁ p)) π) π̂ el₁
             q πq Qe x (I₂.⟦ Next.u L₁ ⟧t (p₂ p)) (⟦ Next.u L₁ ⟧tᴿ (pᵣ p)) (Ωt (Next.u L₁) (pω p)) ez₂ ezᵣ ež
    ● coeE (LAtβ L₁ t δa u₁ π̂ (coeᶠ (apᶠ (GL.PtQ (Lvl.B L₁) t) Qe) (fst (CmpTw t (pᵣ q) (pω q) πq) x)))

  ----------------------------------------------------------------------
  -- At a level.

  module AtLev (ℓ : ℕᵉ) where

    -- (No module applications of the syntax modules: they are copied in
    -- full; their definitions are used as functions of (tower ℓ).)

    -- Kappa's factorisation, read as functions of their module
    -- parameters (no module applications), with one spelling of its
    -- proof eπ throughout: GSyn's Kproj and Kappa's κfact at
    -- HK.AtL's own instance compare two spellings of eπ (past 60 s and
    -- 16 GB).
    kpE : Syntax._∘_ (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) ≈s Syntax._∘_ (Lvl.θ (tower (suc ℓ))) Syntax.id
    kpE = sym≈s (HF.AtL.θfact (tower ℓ)) ∙s sym≈s ∘id

    kproj : _
    kproj = GS.KP.Kproj (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE

    κfact : _
    κfact = HK.KF.Fact.κfact (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE

    -- The base object of Ŷ, and its word's world.
    yŶ : Obj (HF.AtL.Ŷ (tower ℓ))
    yŶ = 𝒞y (Next.Ξ (tower ℓ)) [ HF.AtL.θ̂ (tower ℓ) ]o

    LT : Ty (HF.AtL.Ŷ (tower ℓ) ▷W suc (Lvl.m (tower ℓ)))
    LT = hom (yŶ [ wkW (suc (Lvl.m (tower ℓ))) ]o) (fstW (suc (Lvl.m (tower ℓ))))

    module AtX (ξ : Pt (Next.Ξ (tower ℓ))) (c₁ : I₁.⟦ Next.K' (tower ℓ) ⟧T (p₁ ξ)) (c₂ : I₂.⟦ Next.K' (tower ℓ) ⟧T (p₂ ξ))
               (č : ΩT (Next.K' (tower ℓ)) (pω ξ) c₂) (π₁ : I₁.⟦ Next.K' (tower (suc ℓ)) ⟧T (p₁ ξ , c₁))
               (ι : Σ (Wrd (Lvl.m (tower ℓ))) (λ wd → H sec (fstWrd (Lvl.m (tower ℓ)) wd))) where

      sw'ι : Wrd (suc (Lvl.m (tower ℓ)))
      sw'ι = fst ι , sec , snd ι

      chι : Wrd (suc (Lvl.m (tower (suc ℓ))))
      chι = sw'ι , top , θ₀

      -- The cell's restriction, in the readings that do not see the
      -- relational cell.
      r₁⁰ : I₁.⟦ HF.AtL.R (tower ℓ) ⟧T (p₁ ξ , top)
      r₁⁰ = I₁.⟦ HF.AtL.r (tower ℓ) ⟧t ((p₁ ξ , c₁) , top)

      r₂⁰ : I₂.⟦ HF.AtL.R (tower ℓ) ⟧T (p₂ ξ , top)
      r₂⁰ = I₂.⟦ HF.AtL.r (tower ℓ) ⟧t ((p₂ ξ , c₂) , top)

      rω⁰ : ΩT (HF.AtL.R (tower ℓ)) {p₂ ξ , top} (pω ξ , ŵt) r₂⁰
      rω⁰ = Ωt (HF.AtL.r (tower ℓ)) {(p₂ ξ , c₂) , top} ((pω ξ , č) , ŵt)

      RT : Set
      RT = ⟦ HF.AtL.R (tower ℓ) ⟧Tᴿ {p₁ ξ , top} {p₂ ξ , top} (pᵣ ξ , refl) r₁⁰ r₂⁰

      ŷ⁰ : RT → Pt (HF.AtL.Ŷ (tower ℓ))
      ŷ⁰ ρ = mkP ((p₁ ξ , top) , r₁⁰) ((p₂ ξ , top) , r₂⁰) ((pᵣ ξ , refl) , ρ) ((pω ξ , ŵt) , rω⁰)

      base : RT → Pt (HF.AtL.Ŷ (tower ℓ) ▷W suc (Lvl.m (tower ℓ)))
      base ρ = WP (ŷ⁰ ρ) (suc (Lvl.m (tower ℓ))) sw'ι ŵs'

      -- The base object is top, in the four readings.
      module Y (ρ : RT) where

        Y₁ : I₁.⟦ yŶ [ wkW (suc (Lvl.m (tower ℓ))) ]o ⟧o (p₁ (base ρ)) ≡ᶠ top
        Y₁ = trᶠ (WkO.o₁ (ŷ⁰ ρ) yŶ (suc (Lvl.m (tower ℓ))) sw'ι) (apˢᶠ (λ o → I₁.⟦ o ⟧o (p₁ ξ , top)) (Lvl.yl (tower ℓ)))

        Y₂ : I₂.⟦ yŶ [ wkW (suc (Lvl.m (tower ℓ))) ]o ⟧o (p₂ (base ρ)) ≡ᶠ top
        Y₂ = trᶠ (WkO.o₂ (ŷ⁰ ρ) yŶ (suc (Lvl.m (tower ℓ))) sw'ι) (apˢᶠ (λ o → I₂.⟦ o ⟧o (p₂ ξ , top)) (Lvl.yl (tower ℓ)))

        Yω : Ωo (yŶ [ wkW (suc (Lvl.m (tower ℓ))) ]o) {p₂ (base ρ)} (pω (base ρ)) ≅ᶠ ŵt
        Yω = WkO.oω (ŷ⁰ ρ) yŶ (suc (Lvl.m (tower ℓ))) sw'ι ŵs'
             ≅∙ apˢ≅ {B = λ o → Q (I₂.⟦ o ⟧o (p₂ ξ , top)) tt} (λ o → Ωo o {p₂ ξ , top} (pω ξ , ŵt)) (Lvl.yl (tower ℓ))

        Yᵣ : ⟦ yŶ [ wkW (suc (Lvl.m (tower ℓ))) ]o ⟧oᴿ {p₁ (base ρ)} {p₂ (base ρ)} (pᵣ (base ρ)) ≅ᶠ refl {x = top}
        Yᵣ = WkO.oᵣ (ŷ⁰ ρ) yŶ (suc (Lvl.m (tower ℓ))) sw'ι
             ≅∙ apˢ≅ {B = λ o → I₁.⟦ o ⟧o (p₁ ξ , top) ≡ I₂.⟦ o ⟧o (p₂ ξ , top)} (λ o → ⟦ o ⟧oᴿ {p₁ ξ , top} {p₂ ξ , top} (pᵣ ξ , refl)) (Lvl.yl (tower ℓ))

        T₁ : H top sec ≡ᶠ I₁.⟦ LT ⟧T (p₁ (base ρ))
        T₁ = apᶠ (λ o → H o sec) (symᶠ Y₁)

        ℓ̂₁ : I₁.⟦ LT ⟧T (p₁ (base ρ))
        ℓ̂₁ = coeᶠ T₁ θ₀

        T₂ : RCo.Fam Ob Q top sec ≡ᶠ I₂.⟦ LT ⟧T (p₂ (base ρ))
        T₂ = apᶠ (λ o → RCo.Fam Ob Q o sec) (symᶠ Y₂)

        ℓ̂₂ : I₂.⟦ LT ⟧T (p₂ (base ρ))
        ℓ̂₂ = coeᶠ T₂ (F top sec θ₀)

        Tᵣ : homR {top} {top} {sec} {sec} refl refl θ₀ (F top sec θ₀) ≡ᶠ ⟦ LT ⟧Tᴿ {p₁ (base ρ)} {p₂ (base ρ)} (pᵣ (base ρ)) ℓ̂₁ ℓ̂₂
        Tᵣ = homRc (symᶠ Y₁) (symᶠ Y₂) (≅ᶠ-sym Yᵣ) (≅ᶠ-sym (coe≅ᶠ T₁ θ₀)) (≅ᶠ-sym (coe≅ᶠ T₂ (F top sec θ₀)))

        ℓ̂ᵣ : ⟦ LT ⟧Tᴿ {p₁ (base ρ)} {p₂ (base ρ)} (pᵣ (base ρ)) ℓ̂₁ ℓ̂₂
        ℓ̂ᵣ = coeᶠ Tᵣ refl

        Tω : (F top sec θ₀ tt ŵt ≡ ŵs') ≡ᶠ ΩT LT {p₂ (base ρ)} (pω (base ρ)) ℓ̂₂
        Tω = actc (symᶠ Y₂) (≅ᶠ-sym (coe≅ᶠ T₂ (F top sec θ₀))) (≅ᶠ-sym Yω)

        ℓ̂ω : ΩT LT {p₂ (base ρ)} (pω (base ρ)) ℓ̂₂
        ℓ̂ω = coeᶠ Tω refl

      -- The point of Ψ̂.
      ψ̂ : RT → Pt (HK.KF.Fact.Ψ̂ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE)
      ψ̂ ρ = mkP (p₁ (base ρ) , Y.ℓ̂₁ ρ) (p₂ (base ρ) , Y.ℓ̂₂ ρ) (pᵣ (base ρ) , Y.ℓ̂ᵣ ρ) (pω (base ρ) , Y.ℓ̂ω ρ)

      δa : RT → Pt (𝒞C (Lvl.Γ (tower (suc ℓ)) ▷W Lvl.m (tower (suc ℓ))))
      δa ρ = ⟦ (HK.KF.Fact.K̂ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE) ⟧P (ψ̂ ρ)

      -- The projected point is the canonical word over ξ.
      e1 : (ρ : RT) → _
      e1 ρ = ≈sP kproj (ψ̂ ρ)

      opaque
        echain : (ρ : RT) → ⟦ 𝒞p (Lvl.Γ (tower (suc ℓ)) ▷W Lvl.m (tower (suc ℓ))) ⟧P (δa ρ) ≡ᶠ WP ξ (suc (Lvl.m (tower ℓ))) sw'ι ŵs
        echain ρ =
          trᶠ (e1 ρ)
              (trᶠ (liftP (Syntax._∘_ (𝒞p (Lvl.Γ (tower (suc ℓ)))) (HF.AtL.θ̂ (tower ℓ))) (ŷ⁰ ρ) (suc (Lvl.m (tower ℓ))) sw'ι ŵs' ŵs' (hᶠ reflᶠ reflᶠ))
                   (trᶠ (apᶠ (λ γ → WP γ (suc (Lvl.m (tower ℓ))) sw'ι ŵs') (≈sP (GS.AtL.θ̂proj (tower ℓ)) (ŷ⁰ ρ)))
                        (apᶠ (WP ξ (suc (Lvl.m (tower ℓ))) sw'ι) eLab)))

      -- The source cell at the word.
      apc₁ : I₁.⟦ Lvl.B (tower (suc ℓ)) ⟧T (p₁ (WP ξ (suc (Lvl.m (tower ℓ))) sw'ι ŵs))
      apc₁ = WA.ap₁ {Next.Ξ (tower ℓ)} {p₁ ξ} {p₂ ξ} (pᵣ ξ) (pω ξ) (suc (Lvl.m (tower ℓ))) (Lvl.B (tower (suc ℓ))) c₁ sw'ι

      u₁ : (ρ : RT) → I₁.⟦ Lvl.B (tower (suc ℓ)) [ 𝒞p (Lvl.Γ (tower (suc ℓ)) ▷W Lvl.m (tower (suc ℓ))) ]T ⟧T (p₁ (δa ρ))
      u₁ ρ = coeᶠ (apᶠ I₁.⟦ Lvl.B (tower (suc ℓ)) ⟧T (symᶠ (apᶠ p₁ (echain ρ)))) apc₁

      Qe : (ρ : RT) → _≡ᶠ_ {A = Σ (Pt (Lvl.Γ (tower (suc ℓ)) ▷W Lvl.m (tower (suc ℓ)))) (λ q → I₁.⟦ Lvl.B (tower (suc ℓ)) ⟧T (p₁ q))}
                           (WP ξ (suc (Lvl.m (tower ℓ))) sw'ι ŵs , apc₁) (⟦ 𝒞p (Lvl.Γ (tower (suc ℓ)) ▷W Lvl.m (tower (suc ℓ))) ⟧P (δa ρ) , u₁ ρ)
      Qe ρ = pairᶠ (symᶠ (echain ρ)) (≅ᶠ-sym (coe≅ᶠ (apᶠ I₁.⟦ Lvl.B (tower (suc ℓ)) ⟧T (symᶠ (apᶠ p₁ (echain ρ)))) apc₁))

      -- The chain top → sec → wd, read in I₁ only (free of the relational
      -- cell), and π₁ there.

      σ₁ : (ρ : RT) → I₁.⟦ (HK.KF.Fact.σ̂ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE) ⟧S (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι) ≡ᶠ p₁ (ψ̂ ρ)
      σ₁ ρ = pairᶠ (trᶠ (apᶠ I₁.⟦ liftW (suc (Lvl.m (tower ℓ))) (HF.AtL.rst (tower ℓ)) ⟧S (G₁.S⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) top (suc (Lvl.m (tower ℓ))) sw'ι))
                        (trᶠ (G₁.L⁰ (HF.AtL.rst (tower ℓ)) ((p₁ ξ , c₁) , top) (suc (Lvl.m (tower ℓ))) sw'ι)
                             (symᶠ (Ind.ind₁ (pᵣ (ŷ⁰ ρ)) (pω (ŷ⁰ ρ)) (suc (Lvl.m (tower ℓ))) sw'ι))))
                   (Let.l₁ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι) ≅∙ ≅ᶠ-sym (coe≅ᶠ (Y.T₁ ρ) θ₀))

      opaque
        K₁ : (ρ : RT) → I₁.⟦ Next.κ (tower (suc ℓ)) ⟧S (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι) ≡ᶠ p₁ (δa ρ)
        K₁ ρ = trᶠ (apᶠ (λ f → f (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι)) I₁.⟦ κfact ⟧≈s) (apᶠ I₁.⟦ (HK.KF.Fact.K̂ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE) ⟧S (σ₁ ρ))

      opaque
        U₁ : (ρ : RT) → I₁.⟦ Next.u (tower (suc ℓ)) ⟧t (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι) ≅ᶠ u₁ ρ
        U₁ ρ = uL (tower (suc ℓ)) (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι)
             ≅∙ G₁.AL⁰ wk (p₁ ξ , c₁) (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) vz sw'ι
             ≅∙ G₁.ap⁰≅ (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) c₁ c₁ sw'ι reflᶠ (hᶠ reflᶠ reflᶠ)
             ≅∙ ≅ᶠ-sym (Ind.ap₁≅ (pᵣ ξ) (pω ξ) (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) c₁ sw'ι)
             ≅∙ ≅ᶠ-sym (coe≅ᶠ (apᶠ I₁.⟦ Lvl.B (tower (suc ℓ)) ⟧T (symᶠ (apᶠ p₁ (echain ρ)))) apc₁)

      PE : (ρ : RT) → I₁.⟦ Next.B' (tower (suc ℓ)) ⟧T (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι) ≡ᶠ I₁.⟦ 𝒞T (Lvl.B (tower (suc ℓ))) ⟧T (p₁ (δa ρ) , u₁ ρ)
      PE ρ = trᶠ (B'L (tower (suc ℓ)) (G₁.W⁰ {Next.Ξ (tower (suc ℓ))} (p₁ ξ , c₁) (suc (Lvl.m (tower (suc ℓ)))) chι)) (apᶠ I₁.⟦ 𝒞T (Lvl.B (tower (suc ℓ))) ⟧T (pairᶠ (K₁ ρ) (U₁ ρ)))

      -- (Opaque: compared against its body at a closed next level, the
      -- checker unfolds the coercion's types.)
      opaque
        π̂ : (ρ : RT) → I₁.⟦ 𝒞T (Lvl.B (tower (suc ℓ))) ⟧T (p₁ (δa ρ) , u₁ ρ)
        π̂ ρ = coeᶠ (PE ρ) (ap⁰K (tower (suc ℓ)) (p₁ ξ , c₁) π₁ chι)

        π̂β : (ρ : RT) → π̂ ρ ≡ᶠ coeᶠ (PE ρ) (ap⁰K (tower (suc ℓ)) (p₁ ξ , c₁) π₁ chι)
        π̂β ρ = reflᶠ

      -- The point a of Assembly.SupportForms's Arg, and e.
      aOf : RT → ArgL (tower (suc ℓ))
      aOf ρ = p₁ (δa ρ) , p₂ (δa ρ) , pᵣ (δa ρ) , pω (δa ρ) , u₁ ρ , π̂ ρ

      eOf : (t : Tw (fstW (Lvl.m (tower (suc ℓ)))) (Lvl.B (tower (suc ℓ)))) (ρ : RT) → _
      eOf t ρ = coeE (apᶠ (GL.PtQ (Lvl.B (tower (suc ℓ))) t) (Qe ρ))

      -- The lifts at aOf ρ of a point of the free face at the canonical
      -- word, moved by e.
      Fam : (t : Tw (fstW (Lvl.m (tower (suc ℓ)))) (Lvl.B (tower (suc ℓ))))
          → GL.PtQ (Lvl.B (tower (suc ℓ))) t (WP ξ (suc (Lvl.m (tower ℓ))) sw'ι ŵs , apc₁) → RT → Set
      Fam t Z₀ ρ = LAt (tower (suc ℓ)) t (δa ρ) (u₁ ρ) (π̂ ρ) (coeᶠ (apᶠ (GL.PtQ (Lvl.B (tower (suc ℓ))) t) (Qe ρ)) Z₀)

      -- The R-component of the point of Ŷ at a relational cell.
      rv : ⟦ Next.K' (tower ℓ) ⟧Tᴿ {p₁ ξ} {p₂ ξ} (pᵣ ξ) c₁ c₂ → RT
      rv cᵣ = ⟦ HF.AtL.r (tower ℓ) ⟧tᴿ {(p₁ ξ , c₁) , top} {(p₂ ξ , c₂) , top} ((pᵣ ξ , cᵣ) , refl)

      ------------------------------------------------------------------
      -- The chain leaf at a relational cell cᵣ: cellL's Lift at the
      -- canonical chain top → sec → wd, moved to aOf (ρ⁰ cᵣ).

      module Out (t : Tw (fstW (Lvl.m (tower (suc ℓ)))) (Lvl.B (tower (suc ℓ))))
                 {r' : Obj (Next.Ξ (tower (suc ℓ)) ▷W suc (Lvl.m (tower (suc ℓ))))} (t' : Tw r' (Next.B' (tower (suc ℓ))))
                 (cᵣ : ⟦ Next.K' (tower ℓ) ⟧Tᴿ {p₁ ξ} {p₂ ξ} (pᵣ ξ) c₁ c₂) where

        ξ' : Pt (Next.Ξ (tower (suc ℓ)))
        ξ' = mkP (p₁ ξ , c₁) (p₂ ξ , c₂) (pᵣ ξ , cᵣ) (pω ξ , č)

        wc : Pt (Next.Ξ (tower (suc ℓ)) ▷W suc (Lvl.m (tower (suc ℓ))))
        wc = WP ξ' (suc (Lvl.m (tower (suc ℓ)))) chι ŵt

        ρ⁰ : RT
        ρ⁰ = rv cᵣ

        bc : ⟦ liftW (Lvl.m (tower (suc ℓ))) (HF.AtL.rst (tower ℓ)) ⟧P
               (⟦ sw (Lvl.m (tower (suc ℓ))) ⟧P (⟦ wk {A = hom oz (oso (fstW (Lvl.m (tower (suc ℓ)))))} ⟧P wc))
           ≡ᶠ base ρ⁰
        bc = trᶠ (apᶠ ⟦ liftW (Lvl.m (tower (suc ℓ))) (HF.AtL.rst (tower ℓ)) ⟧P
                      (swP ξ' top ŵt (Lvl.m (tower (suc ℓ))) sw'ι ŵs' ŵs' (hᶠ reflᶠ reflᶠ)))
                 (liftP (HF.AtL.rst (tower ℓ)) (ξ' ,oP (top , ŵt)) (Lvl.m (tower (suc ℓ))) sw'ι ŵs' ŵs' (hᶠ reflᶠ reflᶠ))

        σc : ⟦ (HK.KF.Fact.σ̂ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE) ⟧P wc ≡ᶠ ψ̂ ρ⁰
        σc = extP bc (Let.l₁ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE (p₁ wc) ≅∙ ≅ᶠ-sym (coe≅ᶠ (Y.T₁ ρ⁰) θ₀))
                     (Let.l₂ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE (p₂ wc) ≅∙ ≅ᶠ-sym (coe≅ᶠ (Y.T₂ ρ⁰) (F top sec θ₀)))
                     (Let.lᵣ (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE (pᵣ wc) ≅∙ ≅ᶠ-sym (coe≅ᶠ (Y.Tᵣ ρ⁰) refl))
                     (Let.lω (tower (suc ℓ)) (HF.AtL.θ̂ (tower ℓ)) (HF.AtL.rst (tower ℓ)) kpE (pω wc) ≅∙ ≅ᶠ-sym (coe≅ᶠ (Y.Tω ρ⁰) refl))

        D : _
        D = factP _ _ _ κfact wc (ψ̂ ρ⁰) σc

        -- The Cmp-point of the free face at the sec-rooted word (Zc's).
        q₀ : Pt (Next.Ξ (tower ℓ) ▷W suc (Lvl.m (tower ℓ)))
        q₀ = WP ξ (suc (Lvl.m (tower ℓ))) sw'ι ŵs

        x : Cmp (Lvl.B (tower (suc ℓ))) (pᵣ q₀) (pω q₀) apc₁
        x = WA.ap₂ {Next.Ξ (tower ℓ)} {p₁ ξ} {p₂ ξ} (pᵣ ξ) (pω ξ) (suc (Lvl.m (tower ℓ))) (Lvl.B (tower (suc ℓ))) c₂ sw'ι
          , FG.AtF.apᴿ {Next.Ξ (tower ℓ)} {p₁ ξ} {p₂ ξ} (pᵣ ξ) (pω ξ) (suc (Lvl.m (tower ℓ))) (Lvl.B (tower (suc ℓ))) cᵣ sw'ι
          , FG.AtF.ď {Next.Ξ (tower ℓ)} {p₁ ξ} {p₂ ξ} (pᵣ ξ) (pω ξ) (suc (Lvl.m (tower ℓ))) (Lvl.B (tower (suc ℓ))) (λ _ → č) sw'ι
                     (WA.l⁰ {Next.Ξ (tower ℓ)} {p₁ ξ} {p₂ ξ} (pᵣ ξ) (pω ξ) (suc (Lvl.m (tower ℓ))) sw'ι ŵs)

        z₂≅ : I₂.⟦ Next.u (tower (suc ℓ)) ⟧t (p₂ wc) ≅ᶠ fst x
        z₂≅ = UL.u₂L (tower (suc ℓ)) (p₂ wc)
            ≅∙ Ap.AL.AL₂ H m Q F φ (wk {A = ΠW (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ)))}) (pᵣ ξ') (pω ξ')
                         (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) vz sw'ι
            ≅∙ br₂ {δ = ⟦ wk {A = ΠW (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ)))} ⟧P ξ'} {δ' = ξ} reflᶠ
                   (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) c₂ c₂ (hᶠ reflᶠ reflᶠ) sw'ι
            ≅∙ LB.lb₂ ℓ ξ sw'ι (Lvl.B (tower (suc ℓ))) c₂

        zᵣ≅ : ⟦ Next.u (tower (suc ℓ)) ⟧tᴿ (pᵣ wc) ≅ᶠ fst (snd x)
        zᵣ≅ = UL.uᵣL (tower (suc ℓ)) (pᵣ wc)
            ≅∙ Ap.AL.ALᵣ H m Q F φ (wk {A = ΠW (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ)))}) (pᵣ ξ') (pω ξ')
                         (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) vz sw'ι
            ≅∙ brᴿ {δ = ⟦ wk {A = ΠW (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ)))} ⟧P ξ'} {δ' = ξ} reflᶠ
                   (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) cᵣ cᵣ (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) sw'ι
            ≅∙ LB.lbᵣ ℓ ξ sw'ι (Lvl.B (tower (suc ℓ))) cᵣ

        ž≅ : Ωt (Next.u (tower (suc ℓ))) (pω wc) ≅ᶠ snd (snd x)
        ž≅ = UL.uωL (tower (suc ℓ)) (pω wc)
           ≅∙ Ap.AL.ALω H m Q F φ (wk {A = ΠW (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ)))}) (pᵣ ξ') (pω ξ')
                        (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) vz sw'ι ŵs' ŵs' (hᶠ reflᶠ reflᶠ)
           ≅∙ brω {δ = ⟦ wk {A = ΠW (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ)))} ⟧P ξ'} {δ' = ξ} reflᶠ
                  (Lvl.m (tower (suc ℓ))) (Lvl.B (tower (suc ℓ))) č č (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ) sw'ι ŵs' ŵs' (hᶠ reflᶠ reflᶠ)
           ≅∙ LB.lbω ℓ ξ sw'ι (Lvl.B (tower (suc ℓ))) č ŵs'
           ≅∙ brω {δ = ξ} {δ' = ξ} reflᶠ (suc (Lvl.m (tower ℓ))) (Lvl.B (tower (suc ℓ))) č č (hᶠ reflᶠ reflᶠ) (hᶠ reflᶠ reflᶠ)
                  sw'ι ŵs' ŵs (≡→≅ᶠ eLab)

        z₁≅ : I₁.⟦ Next.u (tower (suc ℓ)) ⟧t (p₁ wc) ≅ᶠ u₁ ρ⁰
        z₁≅ = apd≅ I₁.⟦ Next.u (tower (suc ℓ)) ⟧t (Ind.ind₁ (pᵣ ξ') (pω ξ') (suc (Lvl.m (tower (suc ℓ)))) chι) ≅∙ U₁ ρ⁰

        π₁w : I₁.⟦ Next.B' (tower (suc ℓ)) ⟧T (p₁ wc)
        π₁w = atP (tower (suc ℓ)) wc (WP ξ' (suc (Lvl.m (tower (suc ℓ)))) chι ŵt) reflᶠ (apK₁ (tower (suc ℓ)) ξ' π₁ chι)

        l₁≅ : coeᶠ (B'L (tower (suc ℓ)) (p₁ wc)) π₁w ≅ᶠ π̂ ρ⁰
        l₁≅ = l₁G (tower (suc ℓ)) wc ξ' chι ŵt reflᶠ (p₁ ξ , c₁) reflᶠ π₁ π₁ (hᶠ reflᶠ reflᶠ) (PE ρ⁰)
            ≅∙ ≡→≅ᶠ (symᶠ (π̂β ρ⁰))

        outer : _
        outer = outG (tower (suc ℓ)) t t' wc π₁w (δa ρ⁰) D (u₁ ρ⁰) z₁≅ (π̂ ρ⁰) l₁≅ q₀ apc₁ (Qe ρ⁰) x z₂≅ zᵣ≅ ž≅

        outerF : PtTw t' (pᵣ wc) (pω wc) π₁w ≃ Fam t (fst (CmpTw t (pᵣ q₀) (pω q₀) apc₁) x) ρ⁰
        outerF = outer
