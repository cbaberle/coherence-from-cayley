{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A Π over the words of a graph restricts to a smaller graph, also when the
-- small objects match the big ones only up to an equivalence of fibres.
--
-- RestParts.Words.Res takes the small objects to be Σ (Fin n) (W ∘ fsuc), so
-- the small graph must be the restriction of the big one on the nose.  In
-- the model at a face, the small model is the label cone's ⊤-model, which
-- agrees with the restriction only by cases on the objects.  So here the
-- small objects are Σ (Fin n) W' with
--
--   eW a : W' a ≃ W (fsuc a),   ι (a , w) = (fsuc a , eW a w).
--
-- Only ΠR changes (one more Π-base along eW); the rest is as in
-- RestParts.Words, with two additions:
--
--   homTrNat   the hom binder's equivalence (homTr) is natural in leaf
--              maps (J on the object path);
--   ResNat     ResI is natural in leaf maps: restricting, then mapping
--              the leaves, is mapping, then restricting, when the leaf
--              equivalences commute with the maps.
------------------------------------------------------------------------

module Cayley.Comparison.Naturality.RestParts.FaceWords where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Instances.SemiSimplicialTypes using (Fin ; fzero ; fsuc)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (ΠFin ; Π-isContr ; Π⊥-contr)
open import Cayley.Comparison.Naturality.RestParts.Words using (module IPi)

module ResW {n : ℕ} (W : Fin (suc n) → Set) (W' : Fin n → Set) (eW : (a : Fin n) → W' a ≃ W (fsuc a))
            -- the big graph, on the objects over Fin (suc n)
            (H : Σ (Fin (suc n)) W → Σ (Fin (suc n)) W → Set)
            (m : (a b c : Σ (Fin (suc n)) W) → H b c → H a b → H a c)
            -- the small graph
            (H' : Σ (Fin n) W' → Σ (Fin n) W' → Set)
            (m' : (a b c : Σ (Fin n) W') → H' b c → H' a b → H' a c)
            (eH : (x y : Σ (Fin n) W')
                → H' x y ≃ H (fsuc (fst x) , fst (eW (fst x)) (snd x)) (fsuc (fst y) , fst (eW (fst y)) (snd y)))
            (μ : (x y z : Σ (Fin n) W') (g : H' y z) (f : H' x y)
               → fst (eH x z) (m' x y z g f)
                 ≡ m (fsuc (fst x) , fst (eW (fst x)) (snd x)) (fsuc (fst y) , fst (eW (fst y)) (snd y))
                     (fsuc (fst z) , fst (eW (fst z)) (snd z))
                     (fst (eH y z) g) (fst (eH x y) f))
            -- nothing maps into an object over fzero
            (noIn : (x : Σ (Fin (suc n)) W) (d : Σ (Fin (suc n)) W) → fst d ≡ fzero → H x d → ⊥) where

  Ob Ob' : Set
  Ob  = Σ (Fin (suc n)) W
  Ob' = Σ (Fin n) W'

  ι : Ob' → Ob
  ι o = fsuc (fst o) , fst (eW (fst o)) (snd o)

  S : (x y : Ob') → H' x y → H (ι x) (ι y) → Set
  S x y u' u = fst (eH x y) u' ≡ u

  Sm : (a b c : Ob') {g' : H' b c} {g : H (ι b) (ι c)} {f' : H' a b} {f : H (ι a) (ι b)}
     → S b c g' g → S a b f' f → S a c (m' a b c g' f') (m (ι a) (ι b) (ι c) g f)
  Sm a b c refl refl = μ a b c _ _

  module N = NatI ι H' H m' m S Sm
  module Ib = IPi H m
  module Is = IPi H' m'
  module I₁ = Interp H' m'
  module I₂ = Interp H m

  -- A Π over the big objects whose components over fzero are
  -- contractible is the Π over the small ones; forward map: restriction
  -- along ι.
  ΠR : (P : Ob → Set) → ((ŵ : W fzero) → isContr (P (fzero , ŵ))) → ((o : Ob) → P o) ≃ ((o' : Ob') → P (ι o'))
  ΠR P c =
      ((λ φ a ŵ → φ (a , ŵ)) , qinv→isEquiv (λ ψ o → ψ (fst o) (snd o)) (λ _ → refl) (λ _ → refl))
    ● ΠFin (λ a → (ŵ : W a) → P (a , ŵ)) (Π-isContr c)
    ● Π-fib (λ a → Π-base (eW a) (λ ŵ → P (fsuc a , ŵ)))
    ● ((λ ψ o → ψ (fst o) (snd o)) , qinv→isEquiv (λ φ a w → φ (a , w)) (λ _ → refl) (λ _ → refl))

  -- The hom binder over a NatI-related first object.
  homTr : {x : Ob'} {d' : Ob'} {d : Ob} (p : ι d' ≡ d)
          (P : H (ι x) d → Set) (P' : H' x d' → Set)
        → ((h' : H' x d') (h : H (ι x) d) → N.homN refl p h' h → P h ≃ P' h')
        → ((h : H (ι x) d) → P h) ≃ ((h' : H' x d') → P' h')
  homTr {x} {d'} refl P P' e = Π-base (eH x d') P ● Π-fib (λ h' → e h' _ refl)

  homTr-β : {x : Ob'} {d' : Ob'} {d : Ob} (p : ι d' ≡ d)
            (P : H (ι x) d → Set) (P' : H' x d' → Set)
            (e : (h' : H' x d') (h : H (ι x) d) → N.homN refl p h' h → P h ≃ P' h')
            (φ : (h : H (ι x) d) → P h) (h' : H' x d') (h : H (ι x) d) (hᴺ : N.homN refl p h' h)
          → fst (homTr p P P' e) φ h' ≡ fst (e h' h hᴺ) (φ h)
  homTr-β {x} {d'} refl P P' e φ h' .(fst (eH x d') h') refl = refl

  -- homTr is natural in leaf maps.
  homTrNat : {x : Ob'} {d' : Ob'} {d : Ob} (p : ι d' ≡ d)
             (P P₂ : H (ι x) d → Set) (P' P₂' : H' x d' → Set)
             (e : (h' : H' x d') (h : H (ι x) d) → N.homN refl p h' h → P h ≃ P' h')
             (e₂ : (h' : H' x d') (h : H (ι x) d) → N.homN refl p h' h → P₂ h ≃ P₂' h')
             (ν : (h : H (ι x) d) → P h → P₂ h) (ν' : (h' : H' x d') → P' h' → P₂' h')
             (hν : (h' : H' x d') (h : H (ι x) d) (hᴺ : N.homN refl p h' h) (z : P h)
                 → fst (e₂ h' h hᴺ) (ν h z) ≡ ν' h' (fst (e h' h hᴺ) z))
             (φ : (h : H (ι x) d) → P h)
           → fst (homTr p P₂ P₂' e₂) (λ h → ν h (φ h)) ≡ (λ h' → ν' h' (fst (homTr p P P' e) φ h'))
  homTrNat {x} {d'} refl P P₂ P' P₂' e e₂ ν ν' hν φ =
    funext (λ h' → hν h' (fst (eH x d') h') refl (φ (fst (eH x d') h')))

  private
    contr-top : {d : Ob} → fst d ≡ fzero → {x : Ob} {P : H x d → Set} → isContr ((h : H x d) → P h)
    contr-top t {x} = Π⊥-contr (noIn x _ t)

  -- The leaves: contractible at a top first object, and related over
  -- related words.
  module _ {Γ : Con} where

    Cond : (j : ℕᵉ) → (I₂.⟦ Γ ▷W j ⟧C → Set) → Set
    Cond j Kb = (δ : I₂.⟦ Γ ▷W j ⟧C) → fst (I₂.⟦ fstW j ⟧o δ) ≡ fzero → isContr (Kb δ)

    LeafE : (j : ℕᵉ) → (I₂.⟦ Γ ▷W j ⟧C → Set) → (I₁.⟦ Γ ▷W j ⟧C → Set) → Set
    LeafE j Kb Ks = (δ' : I₁.⟦ Γ ▷W j ⟧C) (δ : I₂.⟦ Γ ▷W j ⟧C) → N.⟦ Γ ▷W j ⟧Cᴺ δ' δ → Kb δ ≃ Ks δ'

  sucKb : (j : ℕᵉ) {Γ : Con} → (I₂.⟦ Γ ▷W suc j ⟧C → Set) → I₂.⟦ Γ ▷W j ⟧C → Set
  sucKb j Kb δ = (x : Ob) (h : H x (I₂.⟦ fstW j ⟧o δ)) → Kb ((δ , x) , h)

  sucKs : (j : ℕᵉ) {Γ : Con} → (I₁.⟦ Γ ▷W suc j ⟧C → Set) → I₁.⟦ Γ ▷W j ⟧C → Set
  sucKs j Ks δ' = (x' : Ob') (h' : H' x' (I₁.⟦ fstW j ⟧o δ')) → Ks ((δ' , x') , h')

  sucCond : (j : ℕᵉ) {Γ : Con} (Kb : I₂.⟦ Γ ▷W suc j ⟧C → Set) → Cond {Γ} (suc j) Kb → Cond {Γ} j (sucKb j Kb)
  sucCond j Kb cK δ t = Π-isContr (λ x → contr-top t)

  sucLeafE : (j : ℕᵉ) {Γ : Con} (Kb : I₂.⟦ Γ ▷W suc j ⟧C → Set) (Ks : I₁.⟦ Γ ▷W suc j ⟧C → Set)
           → Cond {Γ} (suc j) Kb → LeafE {Γ} (suc j) Kb Ks → LeafE {Γ} j (sucKb j Kb) (sucKs j Ks)
  sucLeafE j Kb Ks cK eK δ' δ δᴺ =
      ΠR (λ x → (h : H x (I₂.⟦ fstW j ⟧o δ)) → Kb ((δ , x) , h))
         (λ ŵ → Π-isContr (λ h → cK ((δ , (fzero , ŵ)) , h) refl))
    ● Π-fib (λ x' → homTr (N.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Kb ((δ , ι x') , h)) (λ h' → Ks ((δ' , x') , h'))
                          (λ h' h hᴺ → eK ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ)))

  -- The restriction.
  ResI : (j : ℕᵉ) {Γ : Con} (Kb : I₂.⟦ Γ ▷W j ⟧C → Set) (Ks : I₁.⟦ Γ ▷W j ⟧C → Set)
       → Cond {Γ} j Kb → LeafE {Γ} j Kb Ks
       → (γ' : I₁.⟦ Γ ⟧C) (γ : I₂.⟦ Γ ⟧C) → N.⟦ Γ ⟧Cᴺ γ' γ → Ib.IΠ j {Γ} Kb γ ≃ Is.IΠ j {Γ} Ks γ'
  ResI zero {Γ} Kb Ks cK eK γ' γ γᴺ =
      ΠR _ (λ ŵ → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                     cK (((((γ , (fzero , ŵ)) , b) , c) , g) , f) refl)
    ● Π-fib λ a' →
        ΠR _ (λ ŵ → Π-isContr λ c → Π-isContr λ g → contr-top refl)
      ● Π-fib λ b' →
          ΠR _ (λ ŵ → contr-top refl)
        ● Π-fib λ c' →
            Π-base (eH b' c') _
          ● Π-fib λ g' →
              Π-base (eH a' b') _
            ● Π-fib λ f' →
                eK (((((γ' , a') , b') , c') , g') , f')
                   (((((γ , ι a') , ι b') , ι c') , fst (eH b' c') g') , fst (eH a' b') f')
                   (((((γᴺ , refl) , refl) , refl) , refl) , refl)
  ResI (suc j) {Γ} Kb Ks cK eK γ' γ γᴺ =
    ResI j {Γ} (sucKb j Kb) (sucKs j Ks) (sucCond j Kb cK) (sucLeafE j Kb Ks cK eK) γ' γ γᴺ

  -- The restriction is the graph of NatI.
  ResN : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (Kb : I₂.⟦ Γ ▷W j ⟧C → Set)
         (cK : Cond {Γ} j Kb) (eK : LeafE {Γ} j Kb I₁.⟦ B ⟧T)
         (ν : (δ : I₂.⟦ Γ ▷W j ⟧C) → I₂.⟦ B ⟧T δ → Kb δ)
         (hyp : (δ' : I₁.⟦ Γ ▷W j ⟧C) (δ : I₂.⟦ Γ ▷W j ⟧C) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ' δ)
                (b' : I₁.⟦ B ⟧T δ') (b : I₂.⟦ B ⟧T δ) → fst (eK δ' δ δᴺ) (ν δ b) ≡ b' → N.⟦ B ⟧Tᴺ δᴺ b' b)
         (γ' : I₁.⟦ Γ ⟧C) (γ : I₂.⟦ Γ ⟧C) (γᴺ : N.⟦ Γ ⟧Cᴺ γ' γ)
         (c' : I₁.⟦ ΠW j B ⟧T γ') (c : I₂.⟦ ΠW j B ⟧T γ)
       → fst (ResI j {Γ} Kb I₁.⟦ B ⟧T cK eK γ' γ γᴺ) (Ib.IΠ-map j {Γ} ν γ (fst (Ib.IΠE j B γ) c))
         ≡ fst (Is.IΠE j B γ') c'
       → N.⟦ ΠW j B ⟧Tᴺ γᴺ c' c
  ResN zero B Kb cK eK ν hyp γ' γ γᴺ c' c e a' .(ι a') refl b' .(ι b') refl c'' .(ι c'') refl
       g' .(fst (eH b' c'') g') refl f' .(fst (eH a' b') f') refl =
    hyp (((((γ' , a') , b') , c'') , g') , f')
        (((((γ , ι a') , ι b') , ι c'') , fst (eH b' c'') g') , fst (eH a' b') f')
        (((((γᴺ , refl) , refl) , refl) , refl) , refl)
        (c' a' b' c'' g' f') (c (ι a') (ι b') (ι c'') (fst (eH b' c'') g') (fst (eH a' b') f'))
        (happly (happly (happly (happly (happly e a') b') c'') g') f')
  ResN (suc j) {Γ} B Kb cK eK ν hyp γ' γ γᴺ c' c e =
    ResN j (Πo (Π (hom oz (oso (fstW j))) B)) (sucKb j Kb) (sucCond j Kb cK) (sucLeafE j Kb I₁.⟦ B ⟧T cK eK)
         (λ δ k x h → ν _ (k x h)) hyp' γ' γ γᴺ c' c e
    where
      hyp' : (δ' : I₁.⟦ Γ ▷W j ⟧C) (δ : I₂.⟦ Γ ▷W j ⟧C) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ' δ)
             (b' : I₁.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T δ') (b : I₂.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧T δ)
           → fst (sucLeafE j Kb I₁.⟦ B ⟧T cK eK δ' δ δᴺ) (λ x h → ν _ (b x h)) ≡ b'
           → N.⟦ Πo (Π (hom oz (oso (fstW j))) B) ⟧Tᴺ δᴺ b' b
      hyp' δ' δ δᴺ b' b e' x' .(ι x') refl h' h hᴺ =
        hyp ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ) (b' x' h') (b (ι x') h)
            ( sym (homTr-β (N.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Kb ((δ , ι x') , h)) (λ h' → I₁.⟦ B ⟧T ((δ' , x') , h'))
                           (λ h' h hᴺ → eK ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ))
                           (λ h → ν _ (b (ι x') h)) h' h hᴺ)
            ∙ happly (happly e' x') h')

  -- The restriction is natural in leaf maps.
  ResNat : (j : ℕᵉ) {Γ : Con} (Kb Kb' : I₂.⟦ Γ ▷W j ⟧C → Set) (Ks Ks' : I₁.⟦ Γ ▷W j ⟧C → Set)
           (cK : Cond {Γ} j Kb) (eK : LeafE {Γ} j Kb Ks) (cK' : Cond {Γ} j Kb') (eK' : LeafE {Γ} j Kb' Ks')
           (νb : (δ : I₂.⟦ Γ ▷W j ⟧C) → Kb δ → Kb' δ) (νs : (δ' : I₁.⟦ Γ ▷W j ⟧C) → Ks δ' → Ks' δ')
           (hν : (δ' : I₁.⟦ Γ ▷W j ⟧C) (δ : I₂.⟦ Γ ▷W j ⟧C) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ' δ) (k : Kb δ)
               → fst (eK' δ' δ δᴺ) (νb δ k) ≡ νs δ' (fst (eK δ' δ δᴺ) k))
           (γ' : I₁.⟦ Γ ⟧C) (γ : I₂.⟦ Γ ⟧C) (γᴺ : N.⟦ Γ ⟧Cᴺ γ' γ) (u : Ib.IΠ j {Γ} Kb γ)
         → fst (ResI j {Γ} Kb' Ks' cK' eK' γ' γ γᴺ) (Ib.IΠ-map j {Γ} νb γ u)
           ≡ Is.IΠ-map j {Γ} νs γ' (fst (ResI j {Γ} Kb Ks cK eK γ' γ γᴺ) u)
  ResNat zero Kb Kb' Ks Ks' cK eK cK' eK' νb νs hν γ' γ γᴺ u =
    funext λ a' → funext λ b' → funext λ c' → funext λ g' → funext λ f' →
      hν (((((γ' , a') , b') , c') , g') , f')
         (((((γ , ι a') , ι b') , ι c') , fst (eH b' c') g') , fst (eH a' b') f')
         (((((γᴺ , refl) , refl) , refl) , refl) , refl)
         (u (ι a') (ι b') (ι c') (fst (eH b' c') g') (fst (eH a' b') f'))
  ResNat (suc j) {Γ} Kb Kb' Ks Ks' cK eK cK' eK' νb νs hν γ' γ γᴺ u =
    ResNat j (sucKb j Kb) (sucKb j Kb') (sucKs j Ks) (sucKs j Ks')
           (sucCond j Kb cK) (sucLeafE j Kb Ks cK eK) (sucCond j Kb' cK') (sucLeafE j Kb' Ks' cK' eK')
           (λ δ k x h → νb _ (k x h)) (λ δ' k x' h' → νs _ (k x' h')) hν' γ' γ γᴺ u
    where
      hν' : (δ' : I₁.⟦ Γ ▷W j ⟧C) (δ : I₂.⟦ Γ ▷W j ⟧C) (δᴺ : N.⟦ Γ ▷W j ⟧Cᴺ δ' δ) (k : sucKb j Kb δ)
          → fst (sucLeafE j Kb' Ks' cK' eK' δ' δ δᴺ) (λ x h → νb _ (k x h))
            ≡ (λ x' h' → νs _ (fst (sucLeafE j Kb Ks cK eK δ' δ δᴺ) k x' h'))
      hν' δ' δ δᴺ k = funext λ x' →
        homTrNat (N.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Kb ((δ , ι x') , h)) (λ h → Kb' ((δ , ι x') , h))
                 (λ h' → Ks ((δ' , x') , h')) (λ h' → Ks' ((δ' , x') , h'))
                 (λ h' h hᴺ → eK ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ))
                 (λ h' h hᴺ → eK' ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ))
                 (λ h z → νb _ z) (λ h' z → νs _ z)
                 (λ h' h hᴺ z → hν ((δ' , x') , h') ((δ , ι x') , h) ((δᴺ , refl) , hᴺ) z)
                 (k (ι x'))
