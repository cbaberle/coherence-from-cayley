{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Every section of a cell type over all collages is the normal form of
-- exactly one datum on the codomain and the fibres of the map.
--
-- This is where the parametricity axiom enters the induction.
--
-- Fix F : H → K, compositions m, m' and a functoriality witness φ.  A
-- cylinder over a context Γ (Cyl Γ) is a family of normal-form points of Γ
-- over the cylinder of partial elements of a family Φ over Y: a target point
-- γ₂ y, a source point with relational point (γ₁ , γᵣ) y x for every x : Φ
-- y, and, at every p : hProp and partial element u : ⟨ p ⟩ → Φ y, a collage
-- point γp p y u with normal-form evidence (NFC in NormalForms.Main) over γ₂
-- y and the partial data λ π → (γ₁ , γᵣ) y (u π).  For a type A of Γ:
--
--   N C A    normal data: a target value c₂ y at every y, and a source
--            value with a relational value over c₂ y at every (y , x);
--   Sec C A  sections over the cylinder: a collage value at every
--            (p , y , u);
--   nfS      the normal forms: at (p , y , u), the centre of the
--            right-contractibility of the evidence (Good in
--            NormalForms.Main) at the glue value (c₂ y , λ π → d y (u π)).
--
-- CylOK A gA: nfS is an equivalence, at every cylinder.  This is where PA is
-- used (GlueE in Collage.Glue), once, at the identity towers over hom
-- (cylTw).  It is closed under Π over hom (cylΠhom) and Πo (cylΠo): a
-- collage argument is a glue argument (oto at hom, read through its
-- inverse), so sections of a Π-type over the cylinder are sections of its
-- codomain over the cylinder extended by the argument (Sec-step), and normal
-- data of a Π-type are normal data of its codomain over the extended
-- cylinder, since the relational argument over a source argument is a
-- singleton (N-step); the two readings of the normal forms agree by NFT-Π
-- (resp. NFT-Πo) and the uniqueness of normal forms of the codomain (the
-- homotopy, β).  Hence through ΠW (cylΠW, as Good-ΠW in NormalForms.Main),
-- and at the cell types Aₖ k (cellCyl), with cellContr of NormalForms.Main
-- as the normal forms.
--
-- So every section over p : hProp of the collage cell type over a
-- normal-form point is the normal form of a unique cell-level glue value
-- (Induction.CoreLemma).  The paper's "the level-n cell at the collage is a
-- section of an identity glue type" is cylTw at the body; the Π-steps carry
-- it through the word.
------------------------------------------------------------------------

module Cayley.Correctness.Induction.CylinderLemma where

open import Cayley.Foundations.Prelude hiding (zero ; suc)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; Π-base ; Π-contr)
open import Cayley.Collage.Base using (module Graphs)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1
import Cayley.Correctness.Evaluation.ExplicitTower as T
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (reflˢ)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Aₖ)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom)
open import Cayley.Correctness.Syntax.IdentityExtensionStatements using (isOTO)
open import Cayley.Collage.Glue using (module GlueSHP)
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)
import Cayley.Correctness.NormalForms.Main as NC

------------------------------------------------------------------------
-- Generic equivalences.

-- A one-to-one relation is the graph of an equivalence (as
-- Evaluation.NextLevel.OTO).
module OTOE {A B : Set} {C : A → B → Set} (o : isOTO C) where

  to : A → B
  to a = fst (fst (fst o a))

  from : B → A
  from b = fst (fst (snd o b))

  equiv : A ≃ B
  equiv = to , qinv→isEquiv from (λ a → ap fst (snd (snd o (to a)) (a , snd (fst (fst o a)))))
                                 (λ b → ap fst (snd (fst o (from b)) (b , snd (fst (snd o b)))))

-- Π over a contractible type commutes with Σ over a constant base.
module _ {Z B : Set} (R : B → Z → Set) (cz : isContr Z) where

  ΣΠfun : Σ B (λ b → (z : Z) → R b z) → (z : Z) → Σ B (λ b → R b z)
  ΣΠfun w z = fst w , snd w z

  ΣΠ-isEquiv : isEquiv ΣΠfun
  ΣΠ-isEquiv = ≃-htpy (Σ-fib (λ b → Π-contr {D = R b} cz) ● ≃-sym (Π-contr {D = λ z → Σ B (λ b → R b z)} cz))
                      (λ w → inv-η (Π-contr {D = λ z → Σ B (λ b → R b z)} cz) (ΣΠfun w))

-- A map is an equivalence if, composed with an equivalence, it is one.
-- (Stated over variables: at a use, the composite is never compared
-- with the inverse of the second equivalence, whose unfolding reaches
-- the contractibility proofs behind it.)
equiv-via : {A : Set ℓ} {B : Set ℓ'} {C : Set ℓ''} (e₁ : A ≃ B) (e₂ : C ≃ B) (f : A → C)
          → ((a : A) → fst e₂ (f a) ≡ fst e₁ a) → isEquiv f
equiv-via e₁ e₂ f h = ≃-htpy (e₁ ● ≃-sym e₂) (λ a → ap (inv e₂) (sym (h a)) ∙ inv-η e₂ (f a))

-- Σ over Π, as Π over Σ.
ΠΣE : {K : Set} {S : K → Set} (R : (k : K) → S k → Set)
    → Σ ((k : K) → S k) (λ s → (k : K) → R k (s k)) ≃ ((k : K) → Σ (S k) (R k))
ΠΣE R = (λ s k → fst s k , snd s k) , qinv→isEquiv (λ t → (λ k → fst (t k)) , (λ k → snd (t k))) (λ _ → refl) (λ _ → refl)

------------------------------------------------------------------------

module _ {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
         (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') where

  open RelModel H K m m' F φ

  -- The collage interpretation at p (NormalForms.Main.Assembly's Ip).
  IC : hProp → Con → Set
  IC p Γ = Interp.⟦_⟧C (Graphs.GIG Ob F p) (T.μ Ob F m m' φ p) Γ

  IT : (p : hProp) {Γ : Con} → Ty Γ → IC p Γ → Set
  IT p A γ = Interp.⟦_⟧T (Graphs.GIG Ob F p) (T.μ Ob F m m' φ p) A γ

  ----------------------------------------------------------------------
  -- Cylinders.

  record Cyl (Γ : Con) : SSet₁ where
    constructor cyl
    field
      Y  : Set
      Φ  : Y → Set
      γ₂ : Y → I₂.⟦ Γ ⟧C
      γ₁ : (y : Y) → Φ y → I₁.⟦ Γ ⟧C
      γᵣ : (y : Y) (x : Φ y) → ⟦ Γ ⟧Cᴿ (γ₁ y x) (γ₂ y)
      γp : (p : hProp) (y : Y) → (⟨ p ⟩ → Φ y) → IC p Γ
      ev : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y)
         → NC.Assembly.NFC F m m' φ p Γ (γp p y u) (γ₂ y) (λ π → γ₁ y (u π) , γᵣ y (u π))

  -- Normal data, and sections over the cylinder.
  N : {Γ : Con} → Cyl Γ → Ty Γ → Set
  N C A = Σ ((y : Y) → I₂.⟦ A ⟧T (γ₂ y))
            (λ c₂ → (y : Y) (x : Φ y) → Σ (I₁.⟦ A ⟧T (γ₁ y x)) (λ c₁ → ⟦ A ⟧Tᴿ (γᵣ y x) c₁ (c₂ y)))
    where open Cyl C

  Sec : {Γ : Con} → Cyl Γ → Ty Γ → Set₁
  Sec C A = (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → IT p A (γp p y u)
    where open Cyl C

  -- Right-contractibility of the evidence, at every p.
  Good∀ : {Γ : Con} → Ty Γ → Set₁
  Good∀ A = (p : hProp) → NC.Assembly.Good F m m' φ p A

  -- The normal forms of normal data.
  nfS : {Γ : Con} (C : Cyl Γ) {A : Ty Γ} → Good∀ A → N C A → Sec C A
  nfS C gA n p y u = fst (fst (gA p (Cyl.ev C p y u) (fst n y) (λ π → snd n y (u π))))

  -- nfS is an equivalence, at every cylinder and for every proof of
  -- right-contractibility.  (Quantifying over the proof means that no
  -- two proofs are ever compared: comparing them unfolds the
  -- contractions, NormalForms.GlueEvidence.GoodΠ, down to their centres.)
  CylOK : {Γ : Con} (A : Ty Γ) → SSet₁
  CylOK {Γ} A = (gA : Good∀ A) (C : Cyl Γ) → isEquiv (nfS C {A} gA)

  ----------------------------------------------------------------------
  -- The identity towers over hom: GlueE (PA) and oto.

  module _ {Γ : Con} {r : Obj Γ} {B : Ty Γ} (tB : Tw r B) (gB : Good∀ B) (C : Cyl Γ) where

    open Cyl C

    private
      Cc : Y → Set
      Cc y = I₂.⟦ B ⟧T (γ₂ y)

      Dc : (y : Y) → Cc y → Φ y → Set
      Dc y c₂ x = Σ (I₁.⟦ B ⟧T (γ₁ y x)) (λ c₁ → ⟦ B ⟧Tᴿ (γᵣ y x) c₁ c₂)

      o : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y)
        → isOTO (λ (bp : IT p B (γp p y u)) (g : GlueSHP.Gl Φ Cc Dc p y u)
                   → NC.Assembly.NFT F m m' φ p B (ev p y u) bp (fst g) (snd g))
      o p y u = NC.Assembly.oto F m m' φ p tB (ev p y u)

      chain : N C B ≃ Sec C B
      chain = GlueSHP.GlueE Φ Cc Dc ● Π-fib (λ p → Π-fib (λ y → Π-fib (λ u → ≃-sym (OTOE.equiv (o p y u)))))

      -- Any two normal forms agree.
      htpy : (n : N C B) → fst chain n ≡ nfS C {B} gB n
      htpy n = funext λ p → funext λ y → funext λ u →
        ap fst (isContr→isProp (gB p (ev p y u) (fst n y) (λ π → snd n y (u π)))
                               (fst (snd (o p y u) (fst n y , λ π → snd n y (u π))))
                               (fst (gB p (ev p y u) (fst n y) (λ π → snd n y (u π)))))

    cylTw : isEquiv (nfS C {B} gB)
    cylTw = ≃-htpy chain htpy

  cylTwOK : {Γ : Con} {r : Obj Γ} {B : Ty Γ} → Tw r B → CylOK B
  cylTwOK {Γ} {r} {B} tB gB C = cylTw {Γ} {r} {B} tB gB C

  ----------------------------------------------------------------------
  -- Π over hom.

  module _ {Γ : Con} {a b : Obj Γ} {B : Ty (Γ ▷ hom a b)} (g₀ : Good∀ B) (cB : CylOK B)
           (gΠ : Good∀ (Π (hom a b) B)) (C : Cyl Γ) where

    open Cyl C

    private
      -- Glue arguments, and the collage argument of one (the centre of
      -- the evidence at hom), with its evidence.
      GA : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → Set
      GA p y u = Σ (I₂.⟦ hom a b ⟧T (γ₂ y))
                   (λ a₂ → (π : ⟨ p ⟩) → Σ (I₁.⟦ hom a b ⟧T (γ₁ y (u π))) (λ a₁ → ⟦ hom a b ⟧Tᴿ (γᵣ y (u π)) a₁ a₂))

      oH : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y)
         → isOTO (λ (ap : IT p (hom a b) (γp p y u)) (g : GA p y u)
                    → NC.Assembly.NFT F m m' φ p (hom a b) (ev p y u) ap (fst g) (snd g))
      oH p y u = NC.Assembly.oto F m m' φ p (twHom a b reflˢ) (ev p y u)

      frm : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → GA p y u → IT p (hom a b) (γp p y u)
      frm p y u g = OTOE.from (oH p y u) g

      frmE : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) → GA p y u ≃ IT p (hom a b) (γp p y u)
      frmE p y u = ≃-sym (OTOE.equiv (oH p y u))

      evH : (p : hProp) (y : Y) (u : ⟨ p ⟩ → Φ y) (g : GA p y u)
          → NC.Assembly.NFT F m m' φ p (hom a b) (ev p y u) (frm p y u g) (fst g) (snd g)
      evH p y u g = snd (fst (snd (oH p y u) g))

    -- The cylinder extended by the argument.
    Y' : Set
    Y' = Σ Y (λ y → I₂.⟦ hom a b ⟧T (γ₂ y))

    Φ' : Y' → Set
    Φ' y' = Σ (Φ (fst y')) (λ x → Σ (I₁.⟦ hom a b ⟧T (γ₁ (fst y') x)) (λ a₁ → ⟦ hom a b ⟧Tᴿ (γᵣ (fst y') x) a₁ (snd y')))

    extH : Cyl (Γ ▷ hom a b)
    extH = cyl Y' Φ'
               (λ y' → γ₂ (fst y') , snd y')
               (λ y' x' → γ₁ (fst y') (fst x') , fst (snd x'))
               (λ y' x' → γᵣ (fst y') (fst x') , snd (snd x'))
               (λ p y' u' → γp p (fst y') (λ π → fst (u' π))
                          , frm p (fst y') (λ π → fst (u' π)) (snd y' , λ π → snd (u' π)))
               (λ p y' u' → inv (NC.Assembly.NFC-▷ F m m' φ p {Γ} {hom a b}
                                   {γp p (fst y') (λ π → fst (u' π))}
                                   {frm p (fst y') (λ π → fst (u' π)) (snd y' , λ π → snd (u' π))}
                                   {γ₂ (fst y')} {snd y'}
                                   {λ π → (γ₁ (fst y') (fst (u' π)) , fst (snd (u' π)))
                                        , (γᵣ (fst y') (fst (u' π)) , snd (snd (u' π)))})
                                (ev p (fst y') (λ π → fst (u' π)) , evH p (fst y') (λ π → fst (u' π)) (snd y' , λ π → snd (u' π))))

    -- Sections: a collage argument is a glue argument.
    SecE : Sec C (Π (hom a b) B) ≃ Sec extH B
    SecE = Π-fib (λ p → Π-fib (λ y → Π-fib (λ u → Π-base (frmE p y u) (λ ap → IT p B (γp p y u , ap)))))
         ● ( (λ s p y' u' → s p (fst y') (λ π → fst (u' π)) (snd y' , λ π → snd (u' π)))
           , qinv→isEquiv (λ s p y u g → s p (y , fst g) (λ π → u π , snd g π)) (λ _ → refl) (λ _ → refl))

    -- Normal data: the relational argument over a source argument is a
    -- singleton.
    private
      homR-contr : {A₁ A₂ B₁ B₂ : Ob} (pa : A₁ ≡ A₂) (pb : B₁ ≡ B₂) (x : H A₁ B₁)
                 → isContr (Σ (K A₂ B₂) (homR pa pb x))
      homR-contr refl refl x = singl-contr (F _ _ x)

    NEf : N C (Π (hom a b) B) → N extH B
    NEf n = (λ y' → fst n (fst y') (snd y'))
          , (λ y' x' → fst (snd n (fst y') (fst x')) (fst (snd x'))
                     , snd (snd n (fst y') (fst x')) (fst (snd x')) (snd y') (snd (snd x')))

    private
      Bx : (y : Y) (x : Φ y) → I₁.⟦ hom a b ⟧T (γ₁ y x) → Set
      Bx y x a₁ = I₁.⟦ B ⟧T (γ₁ y x , a₁)

      Zx : (y : Y) (x : Φ y) → I₁.⟦ hom a b ⟧T (γ₁ y x) → Set
      Zx y x a₁ = Σ (I₂.⟦ hom a b ⟧T (γ₂ y)) (λ a₂ → ⟦ hom a b ⟧Tᴿ (γᵣ y x) a₁ a₂)

      Rx : (f₂ : (y : Y) → I₂.⟦ Π (hom a b) B ⟧T (γ₂ y)) (y : Y) (x : Φ y) (a₁ : I₁.⟦ hom a b ⟧T (γ₁ y x))
         → Bx y x a₁ → Zx y x a₁ → Set
      Rx f₂ y x a₁ b₁ z = ⟦ B ⟧Tᴿ (γᵣ y x , snd z) b₁ (f₂ y (fst z))

      step1 : (f₂ : (y : Y) → I₂.⟦ Π (hom a b) B ⟧T (γ₂ y)) (y : Y) (x : Φ y)
            → Σ (I₁.⟦ Π (hom a b) B ⟧T (γ₁ y x)) (λ f₁ → ⟦ Π (hom a b) B ⟧Tᴿ (γᵣ y x) f₁ (f₂ y))
            ≃ ((a₁ : I₁.⟦ hom a b ⟧T (γ₁ y x)) (z : Zx y x a₁) → Σ (Bx y x a₁) (λ b₁ → Rx f₂ y x a₁ b₁ z))
      step1 f₂ y x =
          Σ-fib (λ f₁ → Π-fib (λ a₁ → ( (λ k z → k (fst z) (snd z))
                                      , qinv→isEquiv (λ k a₂ aᵣ → k (a₂ , aᵣ)) (λ _ → refl) (λ _ → refl))))
        ● ΠΣE (λ a₁ b₁ → (z : Zx y x a₁) → Rx f₂ y x a₁ b₁ z)
        ● Π-fib (λ a₁ → ΣΠfun (Rx f₂ y x a₁) (homR-contr (⟦ a ⟧oᴿ (γᵣ y x)) (⟦ b ⟧oᴿ (γᵣ y x)) a₁)
                      , ΣΠ-isEquiv (Rx f₂ y x a₁) (homR-contr (⟦ a ⟧oᴿ (γᵣ y x)) (⟦ b ⟧oᴿ (γᵣ y x)) a₁))

      chainN : N C (Π (hom a b) B) ≃ N extH B
      chainN =
          Σ-fib (λ f₂ → Π-fib (λ y → Π-fib (λ x → step1 f₂ y x)))
        ● ( (λ n → (λ y' → fst n (fst y') (snd y'))
                 , (λ y' x' → snd n (fst y') (fst x') (fst (snd x')) (snd y' , snd (snd x'))))
          , qinv→isEquiv (λ n → (λ y a₂ → fst n (y , a₂)) , (λ y x a₁ z → snd n (y , fst z) (x , a₁ , snd z)))
                         (λ _ → refl) (λ _ → refl))

    NE : N C (Π (hom a b) B) ≃ N extH B
    NE = NEf , ≃-htpy chainN (λ _ → refl)

    -- The two readings of the normal forms agree: by NFT-Π, the normal
    -- form of the Π-type applied to a glue argument is a normal form of
    -- the codomain (unique by g₀).
    private
      β : (n : N C (Π (hom a b) B)) → fst SecE (nfS C {Π (hom a b) B} gΠ n) ≡ nfS extH {B} g₀ (NEf n)
      β n = funext λ p → funext λ y' → funext λ u' →
              let y  = fst y'
                  u  = λ π → fst (u' π)
                  g  = (snd y' , λ π → snd (u' π))
                  cΠ = gΠ p (ev p y u) (fst n y) (λ π → snd n y (u π))
                  cB = g₀ p (Cyl.ev extH p y' u') (fst (NEf n) y') (λ π → snd (NEf n) y' (u' π))
              in sym (ap fst (snd cB ( fst (fst cΠ) (frm p y u g)
                                     , NC.Assembly.NFT-Π F m m' φ p {Γ} {hom a b} {B} (ev p y u) (snd (fst cΠ))
                                                         (frm p y u g) (snd y') (λ π → snd (u' π)) (evH p y u g))))

    cylΠhom : isEquiv (nfS C {Π (hom a b) B} gΠ)
    cylΠhom = equiv-via (NE ● (nfS extH {B} g₀ , cB g₀ extH)) SecE (nfS C {Π (hom a b) B} gΠ) β

  cylΠhomOK : {Γ : Con} {a b : Obj Γ} {B : Ty (Γ ▷ hom a b)} → Good∀ B → CylOK B → CylOK (Π (hom a b) B)
  cylΠhomOK {Γ} {a} {b} {B} g₀ cB gΠ C = cylΠhom {Γ} {a} {b} {B} g₀ cB gΠ C

  ----------------------------------------------------------------------
  -- Πo.

  module _ {Γ : Con} {B : Ty (Γ ▷o)} (g₀ : Good∀ B) (cB : CylOK B) (gΠo : Good∀ (Πo B)) (C : Cyl Γ) where

    open Cyl C

    extO : Cyl (Γ ▷o)
    extO = cyl (Σ Y (λ _ → Ob)) (λ y' → Φ (fst y'))
               (λ y' → γ₂ (fst y') , snd y')
               (λ y' x → γ₁ (fst y') x , snd y')
               (λ y' x → γᵣ (fst y') x , refl)
               (λ p y' u → γp p (fst y') u , snd y')
               (λ p y' u → inv (NC.Assembly.NFC-▷o F m m' φ p {Γ} {γp p (fst y') u} {snd y'} {γ₂ (fst y')} {snd y'}
                                  {λ π → (γ₁ (fst y') (u π) , snd y') , (γᵣ (fst y') (u π) , refl)})
                               (ev p (fst y') u , refl))

    SecO : Sec C (Πo B) ≃ Sec extO B
    SecO = (λ s p y' u → s p (fst y') u (snd y'))
         , qinv→isEquiv (λ s p y u o → s p (y , o) u) (λ _ → refl) (λ _ → refl)

    NOf : N C (Πo B) → N extO B
    NOf n = (λ y' → fst n (fst y') (snd y'))
          , (λ y' x → fst (snd n (fst y') x) (snd y') , snd (snd n (fst y') x) (snd y') (snd y') refl)

    private
      stepO : (f₂ : (y : Y) → I₂.⟦ Πo B ⟧T (γ₂ y)) (y : Y) (x : Φ y)
            → Σ (I₁.⟦ Πo B ⟧T (γ₁ y x)) (λ f₁ → ⟦ Πo B ⟧Tᴿ (γᵣ y x) f₁ (f₂ y))
            ≃ ((o : Ob) → Σ (I₁.⟦ B ⟧T (γ₁ y x , o)) (λ b₁ → ⟦ B ⟧Tᴿ (γᵣ y x , refl) b₁ (f₂ y o)))
      stepO f₂ y x =
          Σ-fib (λ f₁ → Π-fib (λ o₁ →
              ( (λ k z → k (fst z) (snd z))
              , qinv→isEquiv (λ k o₂ q → k (o₂ , q)) (λ _ → refl) (λ _ → refl))
            ● Π-contr {D = λ z → ⟦ B ⟧Tᴿ (γᵣ y x , snd z) (f₁ o₁) (f₂ y (fst z))} (singl-contr o₁)))
        ● ΠΣE (λ o b₁ → ⟦ B ⟧Tᴿ (γᵣ y x , refl) b₁ (f₂ y o))

      chainO : N C (Πo B) ≃ N extO B
      chainO =
          Σ-fib (λ f₂ → Π-fib (λ y → Π-fib (λ x → stepO f₂ y x)))
        ● ( (λ n → (λ y' → fst n (fst y') (snd y')) , (λ y' x → snd n (fst y') x (snd y')))
          , qinv→isEquiv (λ n → (λ y o → fst n (y , o)) , (λ y x o → snd n (y , o) x)) (λ _ → refl) (λ _ → refl))

    NO : N C (Πo B) ≃ N extO B
    NO = NOf , ≃-htpy chainO (λ _ → refl)

    private
      βo : (n : N C (Πo B)) → fst SecO (nfS C {Πo B} gΠo n) ≡ nfS extO {B} g₀ (NOf n)
      βo n = funext λ p → funext λ y' → funext λ u →
               let y  = fst y'
                   cΠ = gΠo p (ev p y u) (fst n y) (λ π → snd n y (u π))
                   cB = g₀ p (Cyl.ev extO p y' u) (fst (NOf n) y') (λ π → snd (NOf n) y' (u π))
               in sym (ap fst (snd cB ( fst (fst cΠ) (snd y')
                                      , NC.Assembly.NFT-Πo F m m' φ p {Γ} {B} (ev p y u) (snd (fst cΠ)) (snd y'))))

    cylΠo : isEquiv (nfS C {Πo B} gΠo)
    cylΠo = equiv-via (NO ● (nfS extO {B} g₀ , cB g₀ extO)) SecO (nfS C {Πo B} gΠo) βo

  cylΠoOK : {Γ : Con} {B : Ty (Γ ▷o)} → Good∀ B → CylOK B → CylOK (Πo B)
  cylΠoOK {Γ} {B} g₀ cB gΠo C = cylΠo {Γ} {B} g₀ cB gΠo C

  ----------------------------------------------------------------------
  -- Through the word, as NormalForms.Main.Good-ΠW (the proofs of
  -- right-contractibility of the intermediate types are passed along,
  -- never compared).

  cylΠW : {Γ : Con} (n : ℕᵉ) {B : Ty (Γ ▷W n)} → Good∀ B → CylOK B → CylOK (ΠW n B)
  cylΠW {Γ} zero {B} g₀ cB =
    cylΠoOK {B = Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)))} g₃
      (cylΠoOK {B = Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))} g₂
        (cylΠoOK {B = Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)} g₁
          (cylΠhomOK {a = oso oz} {b = oz} {B = Π (hom (os (oso (oso oz))) (os (oso oz))) B} gf
            (cylΠhomOK {a = os (oso (oso oz))} {b = os (oso oz)} {B = B} g₀ cB))))
    where
      gf : Good∀ (Π (hom (os (oso (oso oz))) (os (oso oz))) B)
      gf p = NC.Assembly.Good-Πhom F m m' φ p {a = os (oso (oso oz))} {b = os (oso oz)} {B = B} (g₀ p)
      g₁ : Good∀ (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))
      g₁ p = NC.Assembly.Good-Πhom F m m' φ p {a = oso oz} {b = oz} {B = Π (hom (os (oso (oso oz))) (os (oso oz))) B} (gf p)
      g₂ : Good∀ (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)))
      g₂ p = NC.Assembly.Good-Πo F m m' φ p {B = Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)} (g₁ p)
      g₃ : Good∀ (Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))))
      g₃ p = NC.Assembly.Good-Πo F m m' φ p {B = Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))} (g₂ p)
  cylΠW {Γ} (suc n) {B} g₀ cB =
    cylΠW n {B = Πo (Π (hom oz (oso (fstW n))) B)} g₂
      (cylΠoOK {B = Π (hom oz (oso (fstW n))) B} g₁ (cylΠhomOK {a = oz} {b = oso (fstW n)} {B = B} g₀ cB))
    where
      g₁ : Good∀ (Π (hom oz (oso (fstW n))) B)
      g₁ p = NC.Assembly.Good-Πhom F m m' φ p {a = oz} {b = oso (fstW n)} {B = B} (g₀ p)
      g₂ : Good∀ (Πo (Π (hom oz (oso (fstW n))) B))
      g₂ p = NC.Assembly.Good-Πo F m m' φ p {B = Π (hom oz (oso (fstW n))) B} (g₁ p)

  -- At the cell types: every section over the cylinder is the normal form
  -- of unique normal data, read through any proof of right-contractibility
  -- (in particular NormalForms.Main's cellContr).
  cellCyl : (k : ℕᵉ) → CylOK (Aₖ k)
  cellCyl k = cylΠW (Lvl.m (tower k)) (λ p → NC.Assembly.Good-Tw F m m' φ p (NC.bodyTw k)) (cylTwOK (NC.bodyTw k))
