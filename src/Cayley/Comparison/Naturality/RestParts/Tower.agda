{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- (R1) at every level: the part of a cell at words that do not start at the
-- top object is the cell of the smaller model.
--
-- The big model is a family graph on Fin (suc (suc n)) with nothing mapping
-- into fzero, the top object; the small one is its restriction to fsuc.  At
-- any base points of the two models:
--
--   r1 i gb gs : Peel.R1 i gb gs.
--
-- We carry an invariant (invN) along the levels.  The ∫-partner of a cell is
-- the related cell over the category of elements (Elements.Main).  The
-- invariant says that the ∫-partners of the big telescope and of its peeled
-- small one are related by NatI along the inclusion of the categories of
-- elements (RestParts.Words.Res).  At each level (Lev, generic in the word
-- length suc j):
--
--   r       the rest part (words with a root over fsuc; Split.Off) is
--           the small cell: OffFin, SrcL-Π⁻¹ (the roots under the
--           words), SI⁻¹ (to ∫-words), ResI (the restriction along
--           ι∫), SI (the small model's);
--   nrel    the ∫-partners (RestParts.PointwiseCells.partT) of a big cell
--           and of the small cell r gives its rest part are NatI-related:
--           ResN, with RS and SrcL-Π-fwd for the rest part, and partT-β in
--           Full's spelling (RestParts.Spelling).
--
-- The tower is stated generically in the level: at
-- level zero everything computes, so the step InvStep has one clause, in
-- which Aₖ i stays stuck.  Only R1lev and nrelK case on the level, and
-- nrelK reaches Lev through nrelM, stated for any word length k (the case
-- k = suc j is Lev), so that at level zero its type is the tower's on
-- the nose (NatS at k = Lvl.m (tower i)).
--
-- The rest part at the last level (contractible) is RestParts.LastLevel's.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.Tower where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.CayleySide.RestrictionLemmas using (isSet)
open import Cayley.Comparison.CayleySide.SetValuedCoordinates using (TwProp ; IdTop ; bodyIdTop)
open import Cayley.Comparison.Support.RootedWords using (module Split)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (OffFin ; Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; finDec)
open import Cayley.Comparison.Assembly.Peeling using (module Peel)
open import Cayley.Comparison.Naturality.IdentityTowers using (module NatTw)
open import Cayley.Comparison.Naturality.RestParts.Words using (module Res)
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
open import Cayley.Comparison.Naturality.RestParts.Spelling using (module PartF)

module Tower {n : ℕ} (H : Fin (suc (suc n)) → Fin (suc (suc n)) → Set) (m : (a b c : Fin (suc (suc n))) → H b c → H a b → H a c)
             (hH : (a b : Fin (suc (suc n))) → isSet (H a b))
             (Q : Fin (suc (suc n)) → ⊤ → Set)
             (F : (a b : Fin (suc (suc n))) → H a b → RCo.Fam (Fin (suc (suc n))) Q a b)
             (φ : (a b c : Fin (suc (suc n))) (g : H b c) (f : H a b)
                → F a c (m a b c g f) ≡ RCo.famcomp (Fin (suc (suc n))) Q a b c (F b c g) (F a b f))
             (noIn : (a : Fin (suc (suc n))) → H a fzero → ⊥) where

  -- The small model: the restriction to fsuc.
  H' : Fin (suc n) → Fin (suc n) → Set
  H' a b = H (fsuc a) (fsuc b)

  m' : (a b c : Fin (suc n)) → H' b c → H' a b → H' a c
  m' a b c = m (fsuc a) (fsuc b) (fsuc c)

  Q' : Fin (suc n) → ⊤ → Set
  Q' a = Q (fsuc a)

  F' : (a b : Fin (suc n)) → H' a b → RCo.Fam (Fin (suc n)) Q' a b
  F' a b = F (fsuc a) (fsuc b)

  φ' : (a b c : Fin (suc n)) (g : H' b c) (f : H' a b)
     → F' a c (m' a b c g f) ≡ RCo.famcomp (Fin (suc n)) Q' a b c (F' b c g) (F' a b f)
  φ' a b c = φ (fsuc a) (fsuc b) (fsuc c)

  module Bb = Base (Fin (suc (suc n))) H m Q
  module Bs = Base (Fin (suc n)) H' m' Q'
  module Tb = Tele (Fin (suc (suc n))) H m Q F φ finDec fzero
  module Ts = Tele (Fin (suc n)) H' m' Q' F' φ' finDec fzero
  module P = Peel Bb.G Bb.pr Bs.G Bs.pr Tb.Pc Tb.Ac Tb.stc Tb.zc Ts.Pc Ts.Ac Ts.stc Ts.zc Tb.Top Tb.Rest Tb.spl

  module Mb = AtModel H m Q F φ
  module Ms = AtModel H' m' Q' F' φ'
  module PFb = PartF H m Q F φ
  module PFs = PartF H' m' Q' F' φ'

  noIn∫ : (x d : Mb.∫Ob) → fst d ≡ fzero → Mb.∫H x d → ⊥
  noIn∫ x d t h = noIn (fst x) (tr (H (fst x)) t (fst h))

  module R = Res {suc n} (λ a → Q a tt) Mb.∫H Mb.∫m Ms.∫H Ms.∫m (λ x y → ≃-refl) (λ x y z g f → refl) noIn∫
  module NT = NatTw R.ι Ms.∫H Mb.∫H Ms.∫m Mb.∫m R.S R.Sm (λ x y → ≃-refl) (λ x y u' u → ≃-refl)

  ----------------------------------------------------------------------
  -- The bodies are propositions (opaque: only passed along, and at a
  -- closed level comparing two spellings of them would unfold TwProp).

  abstract
    hPbT : {Γ : Con} {k : ℕᵉ} {B : Ty (Γ ▷W k)} (t : Tw (fstW k) B) → IdTop t
         → (w : Mb.I₁.⟦ Γ ▷W k ⟧C) → isProp (Mb.I₁.⟦ B ⟧T w)
    hPbT t it = TwProp H m hH t it

    hPsT : {Γ : Con} {k : ℕᵉ} {B : Ty (Γ ▷W k)} (t : Tw (fstW k) B) → IdTop t
         → (w : Ms.I₁.⟦ Γ ▷W k ⟧C) → isProp (Ms.I₁.⟦ B ⟧T w)
    hPsT t it = TwProp H' m' (λ a b → hH (fsuc a) (fsuc b)) t it

  ----------------------------------------------------------------------
  -- One level: cells of words of length suc j over Γ, with body t.

  module Lev {Γ : Con} (j : ℕᵉ) (B' : Ty (Γ ▷W suc j)) (t : Tw (fstW (suc j)) B') (it : IdTop t) where

    hPb : (w : Mb.I₁.⟦ Γ ▷W suc j ⟧C) → isProp (Mb.I₁.⟦ B' ⟧T w)
    hPb = hPbT {Γ} {suc j} {B'} t it

    hPs : (w : Ms.I₁.⟦ Γ ▷W suc j ⟧C) → isProp (Ms.I₁.⟦ B' ⟧T w)
    hPs = hPsT {Γ} {suc j} {B'} t it

    -- Big: the full cell and the rest part (roots over fsuc), spelled
    -- by RestParts.PointwiseCells's Full; small: the full cell.
    module F  = Mb.Full j B' t hPb {Fin (suc n)} fsuc
    module Fs = Ms.Full j B' t hPs {Fin (suc n)} (λ y → y)
    open F using (Bₒ ; Kr ; K∫r ; κ ; κ∫)

    PLb = Mb.PtLeaf (suc j) t
    PLs = Ms.PtLeaf (suc j) t

    Kf : Mb.Leaf j Bₒ
    Kf = Mb.sucLeaf j B' PLb

    K∫fs : Ms.I∫.⟦ Γ ▷W j ⟧C → Set
    K∫fs = Ms.sucK∫ j Ms.I∫.⟦ B' ⟧T

    -- The restriction along ι∫, at the leaves.
    cK : R.Cond {Γ} j K∫r
    cK δ tz = Π-isContr λ y' → Π-isContr λ ŵ → Π⊥-contr (λ h∫ → noIn (fsuc y') (tr (H (fsuc y')) tz (fst h∫)))

    eK : R.LeafE {Γ} j K∫r K∫fs
    eK δ' δ δᴺ =
        ((λ k x' h → k (fst x') (snd x') h) , qinv→isEquiv (λ k y' ŵ h → k (y' , ŵ) h) (λ _ → refl) (λ _ → refl))
      ● Π-fib (λ x' → R.homTr (R.N.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Mb.I∫.⟦ B' ⟧T ((δ , R.ι x') , h))
                                (λ h' → Ms.I∫.⟦ B' ⟧T ((δ' , x') , h'))
                                (λ h' h hᴺ → ≃-sym (fst (NT.NTw t {(δ' , x') , h'} {(δ , R.ι x') , h} ((δᴺ , refl) , hᴺ)))))

    hypN : (δ' : Ms.I∫.⟦ Γ ▷W j ⟧C) (δ : Mb.I∫.⟦ Γ ▷W j ⟧C) (δᴺ : R.N.⟦ Γ ▷W j ⟧Cᴺ δ' δ)
           (b' : Ms.I∫.⟦ Bₒ ⟧T δ') (b : Mb.I∫.⟦ Bₒ ⟧T δ) → fst (eK δ' δ δᴺ) (κ∫ δ b) ≡ b' → R.N.⟦ Bₒ ⟧Tᴺ δᴺ b' b
    hypN δ' δ δᴺ b' b e x' .(R.ι x') refl h' h hᴺ =
      inv (snd (NT.NTw t {(δ' , x') , h'} {(δ , R.ι x') , h} ((δᴺ , refl) , hᴺ)) (b' x' h') (b (R.ι x') h))
          ( ap (fst (fst (NT.NTw t {(δ' , x') , h'} {(δ , R.ι x') , h} ((δᴺ , refl) , hᴺ))))
               (sym (happly (happly e x') h')
                ∙ R.homTr-β (R.N.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Mb.I∫.⟦ B' ⟧T ((δ , R.ι x') , h))
                            (λ h' → Ms.I∫.⟦ B' ⟧T ((δ' , x') , h'))
                            (λ h' h hᴺ → ≃-sym (fst (NT.NTw t {(δ' , x') , h'} {(δ , R.ι x') , h} ((δᴺ , refl) , hᴺ))))
                            (λ h → b (R.ι x') h) h' h hᴺ)
          ∙ inv-ε (fst (NT.NTw t {(δ' , x') , h'} {(δ , R.ι x') , h} ((δᴺ , refl) , hᴺ))) (b (R.ι x') h))

    -- At related points.
    module AtPts {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
                 (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
                 {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
                 {ω' : Ms.Ω.ΩC Γ γ₂'}
                 (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
                 (c₁ : Mb.I₁.⟦ ΠW (suc j) B' ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW (suc j) B' ⟧T γ₁') where

      SΠ : Mb.SrcL j Bₒ Kr γᵣ ⊤ (λ _ → ω) c₁ ≃ ((y' : Fin (suc n)) → Mb.SrcL j Bₒ (Mb.RootLeaf j B' PLb (fsuc y')) γᵣ ⊤ (λ _ → ω) c₁)
      SΠ = Mb.SrcL-Π j Bₒ (Fin (suc n)) (λ y' → Mb.RootLeaf j B' PLb (fsuc y')) γᵣ ⊤ (λ _ → ω) c₁

      SIr  = F.SIr g c₁
      SIf  = F.SIf g c₁
      SIfs = Fs.SIf g' c₁'
      RI   = R.ResI j K∫r K∫fs cK eK γ∫' γ∫ γᴺ

      -- (R1) at this level.  Opaque.
      abstract
        r : Split.Off finDec fzero (λ y → Mb.SrcL j Bₒ (Mb.RootLeaf j B' PLb y) γᵣ ⊤ (λ _ → ω) c₁)
          ≃ Ms.SrcL (suc j) B' PLs γᵣ' ⊤ (λ _ → ω') c₁'
        r = OffFin _ ● ≃-sym SΠ ● ≃-sym SIr ● RI ● SIfs

        r-β : (ρ : Split.Off finDec fzero (λ y → Mb.SrcL j Bₒ (Mb.RootLeaf j B' PLb y) γᵣ ⊤ (λ _ → ω) c₁))
            → fst r ρ ≡ fst SIfs (fst RI (inv SIr (inv SΠ (fst (OffFin _) ρ))))
        r-β ρ = refl

      -- The rest part of a big cell (as Support.RootedWords's sepE gives it).
      restOf : Mb.SrcL (suc j) B' PLb γᵣ ⊤ (λ _ → ω) c₁
             → Split.Off finDec fzero (λ y → Mb.SrcL j Bₒ (Mb.RootLeaf j B' PLb y) γᵣ ⊤ (λ _ → ω) c₁)
      restOf c y _ = fst (Mb.SrcL-Π j Bₒ (Fin (suc (suc n))) (Mb.RootLeaf j B' PLb) γᵣ ⊤ (λ _ → ω) c₁) c y

      -- The rest part, read under the words.
      restW : (c : Mb.SrcL (suc j) B' PLb γᵣ ⊤ (λ _ → ω) c₁)
            → fst SΠ (Mb.SrcL-map j Bₒ κ γᵣ ⊤ (λ _ → ω) c₁ c) ≡ fst (OffFin _) (restOf c)
      restW c = funext λ y' →
          Mb.SrcL-Π-fwd j Bₒ (Fin (suc n)) (λ y' → Mb.RootLeaf j B' PLb (fsuc y')) γᵣ ⊤ (λ _ → ω) c₁
                        (Mb.SrcL-map j Bₒ κ γᵣ ⊤ (λ _ → ω) c₁ c) y'
        ∙ Mb.SrcL-map-∘ j Bₒ {Kf} {Kr} (λ w₁ w₂ wᵣ L ext d₁ k → k y') κ γᵣ ⊤ (λ _ → ω) c₁ c
        ∙ sym (Mb.SrcL-Π-fwd j Bₒ (Fin (suc (suc n))) (Mb.RootLeaf j B' PLb) γᵣ ⊤ (λ _ → ω) c₁ c (fsuc y'))

      -- The rest part's ∫-form is the restriction of the ∫-partner.
      restI : (c : Mb.SrcL (suc j) B' PLb γᵣ ⊤ (λ _ → ω) c₁)
            → R.Ib.IΠ-map j κ∫ γ∫ (inv SIf c) ≡ inv SIr (inv SΠ (fst (OffFin _) (restOf c)))
      restI c =
          sym (inv-η SIr (R.Ib.IΠ-map j κ∫ γ∫ (inv SIf c)))
        ∙ ap (inv SIr)
            ( F.RSf g c₁ (inv SIf c)
            ∙ ap (Mb.SrcL-map j Bₒ κ γᵣ ⊤ (λ _ → ω) c₁) (inv-ε SIf c)
            ∙ sym (inv-η SΠ (Mb.SrcL-map j Bₒ κ γᵣ ⊤ (λ _ → ω) c₁ c))
            ∙ ap (inv SΠ) (restW c))

      -- The ∫-partners of a big cell and of the small cell of its rest
      -- part are NatI-related.
      nrel : (c : Mb.SrcL (suc j) B' PLb γᵣ ⊤ (λ _ → ω) c₁)
           → R.N.⟦ ΠW (suc j) B' ⟧Tᴺ γᴺ (Ms.partT (suc j) t (hPsT {Γ} {suc j} {B'} t it) g' c₁' (fst r (restOf c)))
                                        (Mb.partT (suc j) t (hPbT {Γ} {suc j} {B'} t it) g c₁ c)
      nrel c =
        R.ResN j Bₒ K∫r cK eK κ∫ hypN γ∫' γ∫ γᴺ
          (Ms.partT (suc j) t (hPsT {Γ} {suc j} {B'} t it) g' c₁' (fst r (restOf c)))
          (Mb.partT (suc j) t (hPbT {Γ} {suc j} {B'} t it) g c₁ c)
          ( ap (λ z → fst RI (R.Ib.IΠ-map j κ∫ γ∫ (fst (Mb.IΠE (suc j) B' γ∫) z))) (PFb.partT-βF j B' t hPb fsuc g c₁ c)
          ∙ ap (λ z → fst RI (R.Ib.IΠ-map j κ∫ γ∫ z)) (inv-ε (Mb.IΠE (suc j) B' γ∫) (inv SIf c))
          ∙ ap (fst RI) (restI c)
          ∙ sym (inv-η SIfs _)
          ∙ ap (inv SIfs) (sym (r-β (restOf c)))
          ∙ sym (inv-ε (Ms.IΠE (suc j) B' γ∫') (inv SIfs (fst r (restOf c))))
          ∙ ap (fst (Ms.IΠE (suc j) B' γ∫')) (sym (PFs.partT-βF j B' t hPs (λ y → y) g' c₁' (fst r (restOf c)))))

  ----------------------------------------------------------------------
  -- The same, stated for any word length k: at a
  -- level's k = Lvl.m (tower i) these types are spelled as the tower's
  -- are, so that they are compared syntactically even at level zero;
  -- the case k = suc j is Lev.

  module _ {Γ : Con} (k : ℕᵉ) (B : Ty (Γ ▷W k)) (t : Tw (fstW k) B) (it : IdTop t)
           {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
           (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
           {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
           {ω' : Ms.Ω.ΩC Γ γ₂'}
           (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
           (c₁ : Mb.I₁.⟦ ΠW k B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW k B ⟧T γ₁')
           (c : Mb.SrcL k B (Mb.PtLeaf k t) γᵣ ⊤ (λ _ → ω) c₁)
           (c' : Ms.SrcL k B (Ms.PtLeaf k t) γᵣ' ⊤ (λ _ → ω') c₁') where

    NatS : Set
    NatS = R.N.⟦ ΠW k B ⟧Tᴺ γᴺ (Ms.partT k t (hPsT {Γ} {k} {B} t it) g' c₁' c') (Mb.partT k t (hPbT {Γ} {k} {B} t it) g c₁ c)

  RestRel : {Γ : Con} (k : ℕᵉ) (B : Ty (Γ ▷W k)) (t : Tw (fstW k) B) (it : IdTop t)
            {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
            (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
            {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
            {ω' : Ms.Ω.ΩC Γ γ₂'}
            (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
            (c₁ : Mb.I₁.⟦ ΠW k B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW k B ⟧T γ₁')
          → Mb.SrcL k B (Mb.PtLeaf k t) γᵣ ⊤ (λ _ → ω) c₁ → Ms.SrcL k B (Ms.PtLeaf k t) γᵣ' ⊤ (λ _ → ω') c₁' → Set
  RestRel zero    B t it g g' γᴺ c₁ c₁' c c' = ⊥
  RestRel (suc j) B t it g g' γᴺ c₁ c₁' c c' =
    c' ≡ fst (Lev.AtPts.r j B t it g g' γᴺ c₁ c₁') (Lev.AtPts.restOf j B t it g g' γᴺ c₁ c₁' c)

  nrelM : {Γ : Con} (k : ℕᵉ) (B : Ty (Γ ▷W k)) (t : Tw (fstW k) B) (it : IdTop t)
          {γ∫ : Mb.I∫.⟦ Γ ⟧C} {γ₁ : Mb.I₁.⟦ Γ ⟧C} {γ₂ : Mb.I₂.⟦ Γ ⟧C} {γᵣ : Mb.⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : Mb.Ω.ΩC Γ γ₂}
          (g : Mb.𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω)
          {γ∫' : Ms.I∫.⟦ Γ ⟧C} {γ₁' : Ms.I₁.⟦ Γ ⟧C} {γ₂' : Ms.I₂.⟦ Γ ⟧C} {γᵣ' : Ms.⟦ Γ ⟧Cᴿ γ₁' γ₂'}
          {ω' : Ms.Ω.ΩC Γ γ₂'}
          (g' : Ms.𝔅C Γ γ∫' γ₁' γ₂' γᵣ' ω') (γᴺ : R.N.⟦ Γ ⟧Cᴺ γ∫' γ∫)
          (c₁ : Mb.I₁.⟦ ΠW k B ⟧T γ₁) (c₁' : Ms.I₁.⟦ ΠW k B ⟧T γ₁')
          (c : Mb.SrcL k B (Mb.PtLeaf k t) γᵣ ⊤ (λ _ → ω) c₁) (c' : Ms.SrcL k B (Ms.PtLeaf k t) γᵣ' ⊤ (λ _ → ω') c₁')
        → RestRel k B t it g g' γᴺ c₁ c₁' c c' → NatS k B t it g g' γᴺ c₁ c₁' c c'
  nrelM zero    B t it g g' γᴺ c₁ c₁' c c' ()
  nrelM (suc j) B t it g g' γᴺ c₁ c₁' c c' refl = Lev.AtPts.nrel j B t it g g' γᴺ c₁ c₁' c

  ----------------------------------------------------------------------
  -- The tower.

  cpeB : (i : ℕᵉ) (g : Bb.G i) → Tb.Pc i g → Mb.⟦ Γₖ i ⟧Cᴿ (fst g) (fst (snd g))
  cpeB i g π = fst (Mb.CPE i {fst g} {fst (snd g)} {snd (snd g)}) π

  cpeS : (i : ℕᵉ) (g : Bs.G i) → Ts.Pc i g → Ms.⟦ Γₖ i ⟧Cᴿ (fst g) (fst (snd g))
  cpeS i g λ' = fst (Ms.CPE i {fst g} {fst (snd g)} {snd (snd g)}) λ'

  Inv : (i : ℕᵉ) (gb : Bb.G i) (gs : Bs.G i) → Tb.Pc i gb → Ts.Pc i gs → Set
  Inv i gb gs π λ' =
    Σ (Σ (Mb.I∫.⟦ Γₖ i ⟧C) (λ γ∫ → Mb.𝔅C (Γₖ i) γ∫ (fst gb) (fst (snd gb)) (cpeB i gb π) (snd (snd gb)))) (λ Pb →
    Σ (Σ (Ms.I∫.⟦ Γₖ i ⟧C) (λ γ∫' → Ms.𝔅C (Γₖ i) γ∫' (fst gs) (fst (snd gs)) (cpeS i gs λ') (snd (snd gs)))) (λ Ps →
      R.N.⟦ Γₖ i ⟧Cᴺ (fst Ps) (fst Pb)))

  -- The level-i point of a big base point one level up, spelled as
  -- CayleySide.PointwiseCells.CPE (suc i) spells it inside (fst (fst gb), …),
  -- so that the relational cell of InvStep's target is compared
  -- syntactically.
  retB : (i : ℕᵉ) (gb : Bb.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) {γ∫ : Mb.I∫.⟦ Γₖ i ⟧C}
       → Mb.𝔅C (Γₖ i) γ∫ (fst (Bb.pr i gb)) (fst (snd (Bb.pr i gb))) (cpeB i (Bb.pr i gb) π) (snd (snd (Bb.pr i gb)))
       → Mb.𝔅C (Γₖ i) γ∫ (fst (fst gb)) (fst (fst (snd gb)))
                (fst (Mb.CPE i {fst (fst gb)} {fst (fst (snd gb))} {fst (snd (snd gb))}) π) (fst (snd (snd gb)))
  retB i gb π g = g

  retS : (i : ℕᵉ) (gs : Bs.G (suc i)) (λ' : Ts.Pc i (Bs.pr i gs)) {γ∫ : Ms.I∫.⟦ Γₖ i ⟧C}
       → Ms.𝔅C (Γₖ i) γ∫ (fst (Bs.pr i gs)) (fst (snd (Bs.pr i gs))) (cpeS i (Bs.pr i gs) λ') (snd (snd (Bs.pr i gs)))
       → Ms.𝔅C (Γₖ i) γ∫ (fst (fst gs)) (fst (fst (snd gs)))
                (fst (Ms.CPE i {fst (fst gs)} {fst (fst (snd gs))} {fst (snd (snd gs))}) λ') (fst (snd (snd gs)))
  retS i gs λ' g = g

  -- (R1) at each level: the only definition by cases on the level,
  -- with nrelK below.
  R1lev : (i : ℕᵉ) (gb : Bb.G (suc i)) (gs : Bs.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) (λ' : Ts.Pc i (Bs.pr i gs))
        → Inv i (Bb.pr i gb) (Bs.pr i gs) π λ' → Tb.Rest i gb π ≃ Ts.Ac i gs λ'
  R1lev zero    gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ) =
    Lev.AtPts.r {Γₖ zero} zero (Lvl.B (tower zero)) (NC.bodyTw zero) (bodyIdTop zero)
                (retB zero gb π g) (retS zero gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs))
  R1lev (suc i) gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ) =
    Lev.AtPts.r {Γₖ (suc i)} (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (bodyIdTop (suc i))
                (retB (suc i) gb π g) (retS (suc i) gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs))

  -- The invariant one level up, at the tower's spelling of the level.
  nrelK : (i : ℕᵉ) (gb : Bb.G (suc i)) (gs : Bs.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) (c : Tb.Ac i gb π)
          (λ' : Ts.Pc i (Bs.pr i gs))
          (γ∫ : Mb.I∫.⟦ Γₖ i ⟧C)
          (g : Mb.𝔅C (Γₖ i) γ∫ (fst (Bb.pr i gb)) (fst (snd (Bb.pr i gb))) (cpeB i (Bb.pr i gb) π) (snd (snd (Bb.pr i gb))))
          (γ∫' : Ms.I∫.⟦ Γₖ i ⟧C)
          (g' : Ms.𝔅C (Γₖ i) γ∫' (fst (Bs.pr i gs)) (fst (snd (Bs.pr i gs))) (cpeS i (Bs.pr i gs) λ') (snd (snd (Bs.pr i gs))))
          (γᴺ : R.N.⟦ Γₖ i ⟧Cᴺ γ∫' γ∫)
        → NatS (Lvl.m (tower i)) (Lvl.B (tower i)) (NC.bodyTw i) (bodyIdTop i)
               (retB i gb π g) (retS i gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs)) c
               (fst (R1lev i gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ)) (snd (fst (Tb.spl i gb π) c)))
  nrelK zero    gb gs π c λ' γ∫ g γ∫' g' γᴺ =
    nrelM (Lvl.m (tower zero)) (Lvl.B (tower zero)) (NC.bodyTw zero) (bodyIdTop zero)
          (retB zero gb π g) (retS zero gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs)) c _ refl
  nrelK (suc i) gb gs π c λ' γ∫ g γ∫' g' γᴺ =
    nrelM (Lvl.m (tower (suc i))) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (bodyIdTop (suc i))
          (retB (suc i) gb π g) (retS (suc i) gs λ' g') γᴺ (snd (fst gb)) (snd (fst gs)) c _ refl

  -- One step of the invariant, generic in the level: Aₖ i stays stuck.
  InvStep : (i : ℕᵉ) (gb : Bb.G (suc i)) (gs : Bs.G (suc i)) (π : Tb.Pc i (Bb.pr i gb)) (c : Tb.Ac i gb π)
            (λ' : Ts.Pc i (Bs.pr i gs)) (I : Inv i (Bb.pr i gb) (Bs.pr i gs) π λ')
          → Inv (suc i) gb gs (π , c) (λ' , fst (R1lev i gb gs π λ' I) (snd (fst (Tb.spl i gb π) c)))
  InvStep i gb gs π c λ' ((γ∫ , g) , (γ∫' , g') , γᴺ) =
      ((γ∫ , Mb.partT (Lvl.m (tower i)) (NC.bodyTw i) (hPbT {Γₖ i} {Lvl.m (tower i)} {Lvl.B (tower i)} (NC.bodyTw i) (bodyIdTop i))
                      (retB i gb π g) (snd (fst gb)) c)
      , (retB i gb π g
        , Mb.partRelK i (hPbT {Γₖ i} {Lvl.m (tower i)} {Lvl.B (tower i)} (NC.bodyTw i) (bodyIdTop i))
                      (retB i gb π g) (snd (fst gb)) (snd (fst (snd gb))) (snd (snd (snd gb))) c))
    , ((γ∫' , Ms.partT (Lvl.m (tower i)) (NC.bodyTw i) (hPsT {Γₖ i} {Lvl.m (tower i)} {Lvl.B (tower i)} (NC.bodyTw i) (bodyIdTop i))
                       (retS i gs λ' g') (snd (fst gs))
                       (fst (R1lev i gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ)) (snd (fst (Tb.spl i gb π) c))))
      , (retS i gs λ' g'
        , Ms.partRelK i (hPsT {Γₖ i} {Lvl.m (tower i)} {Lvl.B (tower i)} (NC.bodyTw i) (bodyIdTop i))
                      (retS i gs λ' g') (snd (fst gs)) (snd (fst (snd gs))) (snd (snd (snd gs)))
                      (fst (R1lev i gb gs π λ' ((γ∫ , g) , (γ∫' , g') , γᴺ)) (snd (fst (Tb.spl i gb π) c)))))
    , (γᴺ , nrelK i gb gs π c λ' γ∫ g γ∫' g' γᴺ)

  ----------------------------------------------------------------------
  -- (R1) at every level and any base points, with the invariant.

  mutual
    r1 : (i : ℕᵉ) (gb : Bb.G i) (gs : Bs.G i) → P.R1 i gb gs
    r1 zero    gb gs = tt
    r1 (suc i) gb gs = r1 i (Bb.pr i gb) (Bs.pr i gs) , λ π → R1lev i gb gs π _ (invN i (Bb.pr i gb) (Bs.pr i gs) π)

    invN : (i : ℕᵉ) (gb : Bb.G i) (gs : Bs.G i) (π : Tb.Pc i gb) → Inv i gb gs π (fst (fst (P.E i gb gs (r1 i gb gs)) π))
    invN zero    gb gs π       = (tt , tt) , (tt , tt) , tt
    invN (suc i) gb gs (π , c) = InvStep i gb gs π c _ (invN i (Bb.pr i gb) (Bs.pr i gs) π)
