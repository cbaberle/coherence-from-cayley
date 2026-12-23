{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The part of a cell at the words through both top objects can be read off
-- its partner over the category of elements.
--
-- Generic: it is used at T′ and at T for every face.  With Step01 it turns
-- equations between these parts into equations between the partners.
--
-- At a level whose words have length K + 1 (body B, tower t), a
-- pointwise cell c has
--
--   RtC K c      its top-rooted part (Tele.spl's first component:
--                rootE at top);
--   PreT K T     the Top2 part of a top-rooted part at level 0
--                (Sec.sec2 zero's first component: rootP, then sec);
--   Top2T K T    the same at level n + 1, the top label outermost
--                (Sec.sec2 (suc n)'s first component: topE, then rootP
--                at every label, then sec);
--   restrI K u   the Top2 restriction of an ∫-cell (the roots sec, then
--                top: Tower.Step12's restr₃/restr₂ at K = j + 1, its
--                restrZ₃/restrZ₂ at K = 0).
--
-- The readings, through partT's IΠ form u (Tower.Step01's siRt, teF):
--
--   lemI K    PreT K (RtC K (SI u)) ≡ siRt K (restrI K u): refl at K = 0;
--             at K = j + 1 two SrcL-Π-fwd, SrcL-map-∘, and RS with
--             cpt = refl (as TopParts.Level.lemG, with two roots);
--   lemII K   Top2T K T ≡ teF K (PreT K T): refl at K = 0; at K = j + 1
--             SrcL-Π-fwd, SL-fib-map and SrcL-map-∘ on both sides, the
--             composite leaf maps equal on the nose;
--   eu        a cell is SI of its ∫-partner's IΠ form (as
--             TopParts.Level's eu: the full SI only through the name
--             Full.SIf, with PartF.partT-βF);
--   top2R, top2S   the readings at a cell c, through its ∫-partner.
--
-- A different spelling of an argument nested inside SI makes the checker
-- unfold the equivalences and compare their proofs.  So the full SI is only
-- ever named (Full.SIf), and other SI arguments are left to unification.
--
--   injLem0, injLem   if two cells agree under such readings, their partners
--               do too (the step from the pointwise hypothesis to the ∫
--               form).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
import Cayley.Recursion.Step as RCo
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
open import Cayley.Comparison.Naturality.RestParts.Spelling using (module PartF)
open import Cayley.Comparison.Assembly.PeelingLevel using () renaming (module Peel to B1P)
open import Cayley.Comparison.Assembly.SecondObject using (module RootP)
open import Cayley.Comparison.Support.RootedWords using (module Roots)
import Cayley.Comparison.Cube.Tower.Step01 as CQSI

------------------------------------------------------------------------
-- A function's graph from readings through equivalences.

injLem0 : {A₃ A₂ X₃ X₂ : Set} (e₃ : A₃ ≃ X₃) (e₂ : A₂ ≃ X₂) (cr : A₃ → A₂)
          {a₃ : A₃} {a₂ : A₂} {t₃ : X₃} {t₂ : X₂}
        → t₃ ≡ fst e₃ a₃ → t₂ ≡ fst e₂ a₂ → t₂ ≡ fst e₂ (cr (inv e₃ t₃))
        → cr a₃ ≡ a₂
injLem0 e₃ e₂ cr {a₃} {a₂} {t₃} {t₂} p₃ p₂ h =
    sym (inv-η e₂ (cr a₃))
  ∙ ap (inv e₂) (sym (ap (λ z → fst e₂ (cr z)) q₃) ∙ sym h ∙ p₂)
  ∙ inv-η e₂ a₂
  where
    q₃ : inv e₃ t₃ ≡ a₃
    q₃ = ap (inv e₃) p₃ ∙ inv-η e₃ a₃

injLem : {A₃ A₂ X₃ X₂ T₃ T₂ : Set} (e₃ : A₃ ≃ X₃) (f₃ : X₃ ≃ T₃) (e₂ : A₂ ≃ X₂) (f₂ : X₂ ≃ T₂) (cr : A₃ → A₂)
         {a₃ : A₃} {a₂ : A₂} {t₃ : T₃} {t₂ : T₂}
       → t₃ ≡ fst f₃ (fst e₃ a₃) → t₂ ≡ fst f₂ (fst e₂ a₂) → t₂ ≡ fst f₂ (fst e₂ (cr (inv e₃ (inv f₃ t₃))))
       → cr a₃ ≡ a₂
injLem e₃ f₃ e₂ f₂ cr {a₃} {a₂} {t₃} {t₂} p₃ p₂ h =
    sym (inv-η (e₂ ● f₂) (cr a₃))
  ∙ ap (inv (e₂ ● f₂)) (sym (ap (λ z → fst f₂ (fst e₂ (cr z))) q₃) ∙ sym h ∙ p₂)
  ∙ inv-η (e₂ ● f₂) a₂
  where
    q₃ : inv e₃ (inv f₃ t₃) ≡ a₃
    q₃ = ap (λ z → inv e₃ (inv f₃ z)) p₃ ∙ ap (inv e₃) (inv-η f₃ (fst e₃ a₃)) ∙ inv-η e₃ a₃

------------------------------------------------------------------------
-- At a Sec instance.

module Br {Ob' : Set} (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c)
          (Q : Ob' → ⊤ → Set) (F : (a b : Ob') → H a b → RCo.Fam Ob' Q a b)
          (φ : (a b c : Ob') (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ RCo.famcomp Ob' Q a b c (F b c g) (F a b f))
          (dec : (x y : Ob') → Dec (x ≡ y)) (top sec : Ob') where

  open AtModel H m Q F φ
  open PartF H m Q F φ using (partT-βF)
  open B1P H m Q F φ dec top using (FibLeaf ; topLeafE ; topE)
  open RootP H m Q F φ using (rootP)
  open Roots H m Q F φ using (rootE)

  Bₒ : {Γ : Con} (K : ℕᵉ) → Ty (Γ ▷W suc K) → Ty (Γ ▷W K)
  Bₒ K B = Πo (Π (hom oz (oso (fstW K))) B)

  -- The Top2 restriction of an ∫-cell: the roots sec, then top.
  restrI : {Γ : Con} (γ∫ : I∫.⟦ Γ ⟧C) (K : ℕᵉ) (B : Ty (Γ ▷W suc K))
         → IΠ (suc K) {Γ} I∫.⟦ B ⟧T γ∫ → CQSI.Rd.Int H m Q F φ dec top sec γ∫ K B
  restrI γ∫ zero    B u ŝ b c gg ff ŵ l = u (sec , ŝ) b c gg ff (top , ŵ) l
  restrI {Γ} γ∫ (suc j) B u =
    IΠ-map j {Γ} {sucK∫ j {Γ} (sucK∫ (suc j) {Γ} I∫.⟦ B ⟧T)} {stepK∫ j {Γ} (stepK∫ (suc j) {Γ} I∫.⟦ B ⟧T top) sec}
           (λ δ k₀ ŝ h ŵ l → k₀ (sec , ŝ) h (top , ŵ) l) γ∫ u

  module AtPt {Γ : Con} {γ∫ : I∫.⟦ Γ ⟧C} {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂} {ω : ΩC Γ γ₂}
              (g : 𝔅C Γ γ∫ γ₁ γ₂ γᵣ ω) where

    ------------------------------------------------------------------
    -- The readings of a cell.

    -- Tele.spl's top-rooted component.
    RtC : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁)
        → SrcL (suc K) B (PtLeaf (suc K) t) γᵣ ⊤ (λ _ → ω) c₁
        → SrcL K (Bₒ K B) (RootLeaf K B (PtLeaf (suc K) t) top) γᵣ ⊤ (λ _ → ω) c₁
    RtC K B t c₁ c = fst (rootE K B (PtLeaf (suc K) t) γᵣ ⊤ (λ _ → ω) c₁) c top

    -- Sec.sec2's Top2 component, at level 0 and at level n + 1.
    PreT : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁)
         → SrcL K (Bₒ K B) (RootLeaf K B (PtLeaf (suc K) t) top) γᵣ ⊤ (λ _ → ω) c₁
         → CQSI.Rd.AtPt.TopRt H m Q F φ dec top sec g K B t c₁
    PreT K B t c₁ T = fst (rootP K (Bₒ K B) (RootLeaf K B (PtLeaf (suc K) t) top) γᵣ ⊤ (λ _ → ω) c₁) T sec

    Top2T : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁)
          → SrcL K (Bₒ K B) (RootLeaf K B (PtLeaf (suc K) t) top) γᵣ ⊤ (λ _ → ω) c₁
          → CQSI.Rd.AtPt.TopF H m Q F φ dec top sec g K B t c₁
    Top2T K B t c₁ T x =
      fst (rootP K (Bₒ K B) (FibLeaf K B t x) γᵣ ⊤ (λ _ → ω) c₁) (fst (topE K B t γᵣ ⊤ (λ _ → ω) c₁) T x) sec

    ------------------------------------------------------------------
    -- (i) The root reading at the top, then sec, through SI.

    lemI : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (hP : (w : I₁.⟦ Γ ▷W suc K ⟧C) → isProp (I₁.⟦ B ⟧T w))
           (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁) (u : IΠ (suc K) {Γ} I∫.⟦ B ⟧T γ∫)
         → PreT K B t c₁ (RtC K B t c₁ (fst (Full.SIf K B t hP {Ob'} (λ y → y) g c₁) u))
           ≡ fst (CQSI.Rd.AtPt.siRt H m Q F φ dec top sec g K B t hP c₁) (restrI γ∫ K B u)
    lemI zero    B t hP c₁ u = refl
    lemI (suc j) B t hP c₁ u = l1 ∙ l2 ∙ sym l3
      where
        -- Aliases only for leaves and leaf maps: a different spelling
        -- nested in an argument of SI (a leaf hypothesis SIL) makes the
        -- conversion checker unfold the equivalences and compare their
        -- proofs (over 18 GB at the first attempt).  The full SI is only
        -- ever named (Full.SIf); RS's SI arguments are solved by
        -- unification.
        Bo : Ty (Γ ▷W suc j)
        Bo = Bₒ (suc j) B

        B₂ : Ty (Γ ▷W j)
        B₂ = Bₒ j Bo

        Kt : Leaf (suc j) Bo
        Kt = RootLeaf (suc j) B (PtLeaf (suc (suc j)) t) top

        c : SrcL (suc (suc j)) B (PtLeaf (suc (suc j)) t) γᵣ ⊤ (λ _ → ω) c₁
        c = fst (Full.SIf (suc j) B t hP {Ob'} (λ y → y) g c₁) u

        κt : LeafMap (suc j) Bo (sucLeaf (suc j) B (PtLeaf (suc (suc j)) t)) Kt
        κt w₁ w₂ wᵣ L ext d₁ k = k top

        κ₂ : LeafMap j B₂ (sucLeaf j Bo (sucLeaf (suc j) B (PtLeaf (suc (suc j)) t))) (RootLeaf j Bo Kt sec)
        κ₂ w₁ w₂ wᵣ L ext d₁ k = sucMap j Bo {sucLeaf (suc j) B (PtLeaf (suc (suc j)) t)} {Kt} κt w₁ w₂ wᵣ L ext d₁ k sec

        l1 : PreT (suc j) B t c₁ (RtC (suc j) B t c₁ c)
           ≡ SrcL-map j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo Kt sec} (λ w₁ w₂ wᵣ L ext d₁ k → k sec) γᵣ ⊤ (λ _ → ω) c₁
               (SrcL-map (suc j) Bo {sucLeaf (suc j) B (PtLeaf (suc (suc j)) t)} {Kt} κt γᵣ ⊤ (λ _ → ω) c₁ c)
        l1 = SrcL-Π-fwd j B₂ Ob' (RootLeaf j Bo Kt) γᵣ ⊤ (λ _ → ω) c₁ (RtC (suc j) B t c₁ c) sec
           ∙ ap (SrcL-map j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo Kt sec} (λ w₁ w₂ wᵣ L ext d₁ k → k sec) γᵣ ⊤ (λ _ → ω) c₁)
                (SrcL-Π-fwd (suc j) Bo Ob' (RootLeaf (suc j) B (PtLeaf (suc (suc j)) t)) γᵣ ⊤ (λ _ → ω) c₁ c top)

        l2 : SrcL-map j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo Kt sec} (λ w₁ w₂ wᵣ L ext d₁ k → k sec) γᵣ ⊤ (λ _ → ω) c₁
               (SrcL-map (suc j) Bo {sucLeaf (suc j) B (PtLeaf (suc (suc j)) t)} {Kt} κt γᵣ ⊤ (λ _ → ω) c₁ c)
           ≡ SrcL-map j B₂ κ₂ γᵣ ⊤ (λ _ → ω) c₁ c
        l2 = SrcL-map-∘ j B₂ {sucLeaf j Bo (sucLeaf (suc j) B (PtLeaf (suc (suc j)) t))} {sucLeaf j Bo Kt} {RootLeaf j Bo Kt sec}
                        (λ w₁ w₂ wᵣ L ext d₁ k → k sec) (sucMap j Bo {sucLeaf (suc j) B (PtLeaf (suc (suc j)) t)} {Kt} κt)
                        γᵣ ⊤ (λ _ → ω) c₁ c

        l3 : fst (CQSI.Rd.AtPt.siRt H m Q F φ dec top sec g (suc j) B t hP c₁) (restrI γ∫ (suc j) B u)
           ≡ SrcL-map j B₂ κ₂ γᵣ ⊤ (λ _ → ω) c₁ c
        -- RS's SI arguments are left to unification with siRt's and c's
        -- unfoldings (assignments, not comparisons).
        l3 = RS j _ _ _
                (sucK∫ j {Γ} (sucK∫ (suc j) {Γ} I∫.⟦ B ⟧T)) (stepK∫ j {Γ} (stepK∫ (suc j) {Γ} I∫.⟦ B ⟧T top) sec)
                _ _ κ₂ (λ δ k₀ ŝ h ŵ l → k₀ (sec , ŝ) h (top , ŵ) l)
                (λ w₁ w₂ wᵣ L ext ρ d₁ b → refl) g c₁ u

    ------------------------------------------------------------------
    -- (ii) The top label outermost commutes with the root reading.

    lemII : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁)
            (T : SrcL K (Bₒ K B) (RootLeaf K B (PtLeaf (suc K) t) top) γᵣ ⊤ (λ _ → ω) c₁)
          → Top2T K B t c₁ T ≡ fst (CQSI.Rd.AtPt.teF H m Q F φ dec top sec g K B t c₁) (PreT K B t c₁ T)
    lemII zero    B t c₁ T = refl
    lemII (suc j) B t c₁ T = funext λ x → lhs x ∙ sym (rhs x)
      where
        Bo : Ty (Γ ▷W suc j)
        Bo = Bₒ (suc j) B

        B₂ : Ty (Γ ▷W j)
        B₂ = Bₒ j Bo

        KP : Leaf (suc (suc j)) B
        KP = PtLeaf (suc (suc j)) t

        Kt : Leaf (suc j) Bo
        Kt = RootLeaf (suc j) B KP top

        Kall : Leaf (suc j) Bo
        Kall w₁ w₂ wᵣ L ext d₁ = (x : Q top tt) → FibLeaf (suc j) B t x w₁ w₂ wᵣ L ext d₁

        κa : (x : Q top tt) → LeafMap (suc j) Bo Kt (FibLeaf (suc j) B t x)
        κa x w₁ w₂ wᵣ L ext d₁ k = fst (topLeafE (suc j) B t w₁ w₂ wᵣ L ext d₁) k x

        -- teF's leaf equivalence (Tower.Step01, verbatim).
        eL : (w₁ : I₁.⟦ Γ ▷W j ⟧C) (w₂ : I₂.⟦ Γ ▷W j ⟧C) (wᵣ : ⟦ Γ ▷W j ⟧Cᴿ w₁ w₂) (L : Set)
             (ext : L → ΩC (Γ ▷W j) w₂) (d₁ : I₁.⟦ B₂ ⟧T w₁)
           → RootLeaf j Bo Kt sec w₁ w₂ wᵣ L ext d₁
             ≃ ((x : Q top tt) → RootLeaf j Bo (FibLeaf (suc j) B t x) sec w₁ w₂ wᵣ L ext d₁)
        eL w₁ w₂ wᵣ L ext d₁ =
            Π-fib (λ h → topLeafE (suc j) B t ((w₁ , sec) , h) ((w₂ , sec) , hᴿ j wᵣ h)
                                   ((wᵣ , refl) , rᴿ refl (⟦ fstW j ⟧oᴿ wᵣ) h)
                                   (LS L ext (fstW j) (hᴿ j wᵣ h)) (extS j ext (hᴿ j wᵣ h)) (d₁ sec h))
          ● CQSI.swap1

        Kall' : Leaf j B₂
        Kall' w₁ w₂ wᵣ L ext d₁ = (x : Q top tt) → RootLeaf j Bo (FibLeaf (suc j) B t x) sec w₁ w₂ wᵣ L ext d₁

        κR : (x : Q top tt) → LeafMap j B₂ (RootLeaf j Bo Kt sec) (λ w₁ w₂ wᵣ L ext d₁ → RootLeaf j Bo (FibLeaf (suc j) B t x) sec w₁ w₂ wᵣ L ext d₁)
        κR x w₁ w₂ wᵣ L ext d₁ k = fst (eL w₁ w₂ wᵣ L ext d₁) k x

        Y : (x : Q top tt) → SrcL (suc j) Bo (FibLeaf (suc j) B t x) γᵣ ⊤ (λ _ → ω) c₁
        Y x = fst (topE (suc j) B t γᵣ ⊤ (λ _ → ω) c₁) T x

        eY : (x : Q top tt) → Y x ≡ SrcL-map (suc j) Bo {Kt} {FibLeaf (suc j) B t x} (κa x) γᵣ ⊤ (λ _ → ω) c₁ T
        eY x =
            SrcL-Π-fwd (suc j) Bo (Q top tt) (FibLeaf (suc j) B t) γᵣ ⊤ (λ _ → ω) c₁
                       (fst (SrcL-fib (suc j) Bo Kt Kall (topLeafE (suc j) B t) γᵣ ⊤ (λ _ → ω) c₁) T) x
          ∙ ap (SrcL-map (suc j) Bo {Kall} {FibLeaf (suc j) B t x} (λ w₁ w₂ wᵣ L ext d₁ k → k x) γᵣ ⊤ (λ _ → ω) c₁)
               (SL-fib-map (suc j) Bo Kt Kall (topLeafE (suc j) B t) γᵣ ⊤ (λ _ → ω) c₁ T)
          ∙ SrcL-map-∘ (suc j) Bo {Kt} {Kall} {FibLeaf (suc j) B t x} (λ w₁ w₂ wᵣ L ext d₁ k → k x)
                       (λ w₁ w₂ wᵣ L ext d₁ → fst (topLeafE (suc j) B t w₁ w₂ wᵣ L ext d₁)) γᵣ ⊤ (λ _ → ω) c₁ T

        lhs : (x : Q top tt)
            → Top2T (suc j) B t c₁ T x
              ≡ SrcL-map j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec}
                  (λ w₁ w₂ wᵣ L ext d₁ k → sucMap j Bo {Kt} {FibLeaf (suc j) B t x} (κa x) w₁ w₂ wᵣ L ext d₁ k sec)
                  γᵣ ⊤ (λ _ → ω) c₁ T
        lhs x =
            SrcL-Π-fwd j B₂ Ob' (RootLeaf j Bo (FibLeaf (suc j) B t x)) γᵣ ⊤ (λ _ → ω) c₁ (Y x) sec
          ∙ ap (SrcL-map j B₂ {sucLeaf j Bo (FibLeaf (suc j) B t x)} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec}
                         (λ w₁ w₂ wᵣ L ext d₁ k → k sec) γᵣ ⊤ (λ _ → ω) c₁) (eY x)
          ∙ SrcL-map-∘ j B₂ {sucLeaf j Bo Kt} {sucLeaf j Bo (FibLeaf (suc j) B t x)} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec}
                       (λ w₁ w₂ wᵣ L ext d₁ k → k sec) (sucMap j Bo {Kt} {FibLeaf (suc j) B t x} (κa x))
                       γᵣ ⊤ (λ _ → ω) c₁ T

        P : SrcL j B₂ (RootLeaf j Bo Kt sec) γᵣ ⊤ (λ _ → ω) c₁
        P = PreT (suc j) B t c₁ T

        eP : P ≡ SrcL-map j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo Kt sec} (λ w₁ w₂ wᵣ L ext d₁ k → k sec) γᵣ ⊤ (λ _ → ω) c₁ T
        eP = SrcL-Π-fwd j B₂ Ob' (RootLeaf j Bo Kt) γᵣ ⊤ (λ _ → ω) c₁ T sec

        rhs : (x : Q top tt)
            → fst (CQSI.Rd.AtPt.teF H m Q F φ dec top sec g (suc j) B t c₁) P x
              ≡ SrcL-map j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec}
                  (λ w₁ w₂ wᵣ L ext d₁ k → κR x w₁ w₂ wᵣ L ext d₁ (k sec))
                  γᵣ ⊤ (λ _ → ω) c₁ T
        rhs x =
            SrcL-Π-fwd j B₂ (Q top tt) (λ x' → RootLeaf j Bo (FibLeaf (suc j) B t x') sec) γᵣ ⊤ (λ _ → ω) c₁
                       (fst (SrcL-fib j B₂ (RootLeaf j Bo Kt sec) Kall' eL γᵣ ⊤ (λ _ → ω) c₁) P) x
          ∙ ap (SrcL-map j B₂ {Kall'} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec} (λ w₁ w₂ wᵣ L ext d₁ k → k x)
                         γᵣ ⊤ (λ _ → ω) c₁)
               (SL-fib-map j B₂ (RootLeaf j Bo Kt sec) Kall' eL γᵣ ⊤ (λ _ → ω) c₁ P)
          ∙ SrcL-map-∘ j B₂ {RootLeaf j Bo Kt sec} {Kall'} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec}
                       (λ w₁ w₂ wᵣ L ext d₁ k → k x) (λ w₁ w₂ wᵣ L ext d₁ → fst (eL w₁ w₂ wᵣ L ext d₁))
                       γᵣ ⊤ (λ _ → ω) c₁ P
          ∙ ap (SrcL-map j B₂ {RootLeaf j Bo Kt sec} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec} (κR x)
                         γᵣ ⊤ (λ _ → ω) c₁) eP
          ∙ SrcL-map-∘ j B₂ {sucLeaf j Bo Kt} {RootLeaf j Bo Kt sec} {RootLeaf j Bo (FibLeaf (suc j) B t x) sec}
                       (κR x) (λ w₁ w₂ wᵣ L ext d₁ k → k sec) γᵣ ⊤ (λ _ → ω) c₁ T

    ------------------------------------------------------------------
    -- At a cell, through its ∫-partner.

    uP : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (hP : (w : I₁.⟦ Γ ▷W suc K ⟧C) → isProp (I₁.⟦ B ⟧T w))
         (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁) → SrcL (suc K) B (PtLeaf (suc K) t) γᵣ ⊤ (λ _ → ω) c₁
       → IΠ (suc K) {Γ} I∫.⟦ B ⟧T γ∫
    uP K B t hP c₁ c = fst (IΠE (suc K) B γ∫) (partT (suc K) t hP g c₁ c)

    -- As TopParts.Level's eu: the full SI only through the name Full.SIf.
    eu : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (hP : (w : I₁.⟦ Γ ▷W suc K ⟧C) → isProp (I₁.⟦ B ⟧T w))
         (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁) (c : SrcL (suc K) B (PtLeaf (suc K) t) γᵣ ⊤ (λ _ → ω) c₁)
       → fst (Full.SIf K B t hP {Ob'} (λ y → y) g c₁) (uP K B t hP c₁ c) ≡ c
    eu K B t hP c₁ c =
        ap (λ z → fst (Full.SIf K B t hP {Ob'} (λ y → y) g c₁) (fst (IΠE (suc K) B γ∫) z)) (partT-βF K B t hP {Ob'} (λ y → y) g c₁ c)
      ∙ ap (fst (Full.SIf K B t hP {Ob'} (λ y → y) g c₁)) (inv-ε (IΠE (suc K) B γ∫) (inv (Full.SIf K B t hP {Ob'} (λ y → y) g c₁) c))
      ∙ inv-ε (Full.SIf K B t hP {Ob'} (λ y → y) g c₁) c

    top2R : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (hP : (w : I₁.⟦ Γ ▷W suc K ⟧C) → isProp (I₁.⟦ B ⟧T w))
            (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁) (c : SrcL (suc K) B (PtLeaf (suc K) t) γᵣ ⊤ (λ _ → ω) c₁)
          → PreT K B t c₁ (RtC K B t c₁ c)
            ≡ fst (CQSI.Rd.AtPt.siRt H m Q F φ dec top sec g K B t hP c₁) (restrI γ∫ K B (uP K B t hP c₁ c))
    top2R K B t hP c₁ c =
        ap (λ z → PreT K B t c₁ (RtC K B t c₁ z)) (sym (eu K B t hP c₁ c))
      ∙ lemI K B t hP c₁ (uP K B t hP c₁ c)

    top2S : (K : ℕᵉ) (B : Ty (Γ ▷W suc K)) (t : Tw (fstW (suc K)) B) (hP : (w : I₁.⟦ Γ ▷W suc K ⟧C) → isProp (I₁.⟦ B ⟧T w))
            (c₁ : I₁.⟦ ΠW (suc K) B ⟧T γ₁) (c : SrcL (suc K) B (PtLeaf (suc K) t) γᵣ ⊤ (λ _ → ω) c₁)
          → Top2T K B t c₁ (RtC K B t c₁ c)
            ≡ fst (CQSI.Rd.AtPt.teF H m Q F φ dec top sec g K B t c₁)
                  (fst (CQSI.Rd.AtPt.siRt H m Q F φ dec top sec g K B t hP c₁) (restrI γ∫ K B (uP K B t hP c₁ c)))
    top2S K B t hP c₁ c =
        lemII K B t c₁ (RtC K B t c₁ c)
      ∙ ap (fst (CQSI.Rd.AtPt.teF H m Q F φ dec top sec g K B t c₁)) (top2R K B t hP c₁ c)
