{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- A Π over words restricts along the inclusion of the cone over x into the
-- big model, if its components at words that start at a top object are
-- contractible.
--
--   ResX     IΠ_big j Kb γ ≃ IΠ_⊤x j K⊤ γ⊤ over related points, when
--            both leaves are contractible at words whose first object is
--            over fzero (RestParts.Words.Res.Cond, on either side) and the
--            leaves correspond over related words.  Its forward map is
--            precomposition with ι_x on every object binder and with the
--            letter maps eHx (preΠ, homEX: each equivalence is spelled
--            with that forward map), then the leaves.  At the top-rooted
--            leaves of a level both conditions hold, since nothing maps
--            into fzero.
--
-- Over objects, ι_x restricts to the identity over fsuc and sends the
-- one top object to (fzero , x); the other top objects (fzero , x') of
-- ∫F carry contractible components (Cond), as does (fzero , tt) of ∫F⊤x.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)

module Cayley.Comparison.Naturality.TopParts.Words (j₀ : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib ; Π-base)
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Instances.SemiSimplicialTypes using (fzero ; fsuc)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Comparison.Naturality.RestParts.FiniteProducts using (Π-isContr ; Π⊥-contr)
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X

open import Cayley.Comparison.Naturality.RestParts.Main j₀ using (noInB)

module X0 = R2X j₀
open X0 using (module Sp ; module Gn)

M : ℕ
M = X0.PH.M

-- Transfer of an equivalence along a homotopy of forward maps.
isEquiv-~ : {A B : Set} (e : A ≃ B) (g : A → B) → ((a : A) → fst e a ≡ g a) → isEquiv g
isEquiv-~ e g H = qinv→isEquiv (inv e) (λ a → ap (inv e) (sym (H a)) ∙ inv-η e a) (λ b → sym (H (inv e b)) ∙ inv-ε e b)

module AtX (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
           (nI : X fzero → (a : Ob (suc M)) → Gn.Gr a fzero → ⊥) where

  open X0.AtX X F φ nI

  module AtX₁ (x : X fzero) where

    open AtTop x

    module Jb = Tb.R.I₂
    module J⊤ = T⊤.R.I₂
    module Ib = Tb.R.Ib
    module I⊤ = T⊤.R.Ib

    --------------------------------------------------------------------
    -- Precomposition with ι_x on one object binder.

    preΠ : (Q : ObX → Set) (Q' : Ob⊤ → Set) → ((w : X fzero) → isContr (Q (fzero , w)))
         → ((a : Ob⊤) → Q (ιx a) ≃ Q' a) → ((a : ObX) → Q a) ≃ ((a : Ob⊤) → Q' a)
    preΠ Q Q' cQ θ =
      (λ ψ a → fst (θ a) (ψ (ιx a))) , isEquiv-~ E _ H
      where
        c' : (u : ⊤) → isContr (Q' (fzero , u))
        c' u = contr-≃ (≃-sym (θ (fzero , u))) (cQ x)

        E : ((a : ObX) → Q a) ≃ ((a : Ob⊤) → Q' a)
        E = Tb.R.ΠR Q cQ ● Π-fib (λ a' → θ (T⊤.R.ι a')) ● ≃-sym (T⊤.R.ΠR Q' c')

        H : (ψ : (a : ObX) → Q a) → fst E ψ ≡ (λ a → fst (θ a) (ψ (ιx a)))
        H ψ = funext h
          where
            h : (a : Ob⊤) → fst E ψ a ≡ fst (θ a) (ψ (ιx a))
            h (fzero , u)  = snd (c' u) _
            h (fsuc a , v) = refl

    -- One letter, over a pair of object paths: precomposition with eHx.
    homEX : {y⊤ d⊤ : Ob⊤} {d : ObX} (p : ιx d⊤ ≡ d)
            (P : Tb.Mb.∫H (ιx y⊤) d → Set) (P⊤ : T⊤.Mb.∫H y⊤ d⊤ → Set)
          → ((h⊤ : T⊤.Mb.∫H y⊤ d⊤) (h : Tb.Mb.∫H (ιx y⊤) d) → Nx.homN {y⊤} {d⊤} {ιx y⊤} {d} refl p h⊤ h → P h ≃ P⊤ h⊤)
          → ((h : Tb.Mb.∫H (ιx y⊤) d) → P h) ≃ ((h⊤ : T⊤.Mb.∫H y⊤ d⊤) → P⊤ h⊤)
    homEX {y⊤} {d⊤} refl P P⊤ e = Π-base (eHx y⊤ d⊤) P ● Π-fib (λ h⊤ → e h⊤ _ refl)

    homEX-β : {y⊤ d⊤ : Ob⊤} {d : ObX} (p : ιx d⊤ ≡ d)
              (P : Tb.Mb.∫H (ιx y⊤) d → Set) (P⊤ : T⊤.Mb.∫H y⊤ d⊤ → Set)
              (e : (h⊤ : T⊤.Mb.∫H y⊤ d⊤) (h : Tb.Mb.∫H (ιx y⊤) d) → Nx.homN {y⊤} {d⊤} {ιx y⊤} {d} refl p h⊤ h → P h ≃ P⊤ h⊤)
              (ψ : (h : Tb.Mb.∫H (ιx y⊤) d) → P h) (h⊤ : T⊤.Mb.∫H y⊤ d⊤) (h : Tb.Mb.∫H (ιx y⊤) d)
              (hᴺ : Nx.homN {y⊤} {d⊤} {ιx y⊤} {d} refl p h⊤ h)
            → fst (homEX p P P⊤ e) ψ h⊤ ≡ fst (e h⊤ h hᴺ) (ψ h)
    homEX-β {y⊤} {d⊤} refl P P⊤ e ψ h⊤ .(fst (eHx y⊤ d⊤) h⊤) refl = refl

    --------------------------------------------------------------------
    -- The leaves.

    module _ {Γ : Con} where

      LeafX : (j : ℕᵉ) → (Jb.⟦ Γ ▷W j ⟧C → Set) → (J⊤.⟦ Γ ▷W j ⟧C → Set) → Set
      LeafX j Kb K⊤ = (δ⊤ : J⊤.⟦ Γ ▷W j ⟧C) (δ : Jb.⟦ Γ ▷W j ⟧C) → Nx.⟦ Γ ▷W j ⟧Cᴺ δ⊤ δ → Kb δ ≃ K⊤ δ⊤

    contrB : {d : ObX} → fst d ≡ fzero → {y : ObX} {P : Tb.Mb.∫H y d → Set} → isContr ((h : Tb.Mb.∫H y d) → P h)
    contrB {d} t {y} = Π⊥-contr (λ h → noInB (fst y) (tr (Sp.B.Δ≤ (fst y)) t (fst h)))

    -- Opaque: comparing its spellings in ResXN's recursive call unfolds
    -- preΠ's proof of equivalence (past 28 GB).
    abstract
      sucLeafX : (j : ℕᵉ) {Γ : Con} (Kb : Jb.⟦ Γ ▷W suc j ⟧C → Set) (K⊤ : J⊤.⟦ Γ ▷W suc j ⟧C → Set)
               → Tb.R.Cond {Γ} (suc j) Kb → LeafX {Γ} (suc j) Kb K⊤
               → LeafX {Γ} j (Tb.R.sucKb j Kb) (T⊤.R.sucKb j K⊤)
      sucLeafX j Kb K⊤ cb eK δ⊤ δ δᴺ =
        preΠ (λ y → (h : Tb.Mb.∫H y (Jb.⟦ fstW j ⟧o δ)) → Kb ((δ , y) , h))
             (λ y⊤ → (h⊤ : T⊤.Mb.∫H y⊤ (J⊤.⟦ fstW j ⟧o δ⊤)) → K⊤ ((δ⊤ , y⊤) , h⊤))
             (λ w → Π-isContr (λ h → cb ((δ , (fzero , w)) , h) refl))
             (λ y⊤ → homEX {y⊤} {J⊤.⟦ fstW j ⟧o δ⊤} {Jb.⟦ fstW j ⟧o δ} (Nx.⟦ fstW j ⟧oᴺ δᴺ) (λ h → Kb ((δ , ιx y⊤) , h)) (λ h⊤ → K⊤ ((δ⊤ , y⊤) , h⊤))
                           (λ h⊤ h hᴺ → eK ((δ⊤ , y⊤) , h⊤) ((δ , ιx y⊤) , h) ((δᴺ , refl) , hᴺ)))

      sucLeafX-β : (j : ℕᵉ) {Γ : Con} (Kb : Jb.⟦ Γ ▷W suc j ⟧C → Set) (K⊤ : J⊤.⟦ Γ ▷W suc j ⟧C → Set)
                   (cb : Tb.R.Cond {Γ} (suc j) Kb) (eK : LeafX {Γ} (suc j) Kb K⊤)
                   (δ⊤ : J⊤.⟦ Γ ▷W j ⟧C) (δ : Jb.⟦ Γ ▷W j ⟧C) (δᴺ : Nx.⟦ Γ ▷W j ⟧Cᴺ δ⊤ δ)
                   (ψ : Tb.R.sucKb j Kb δ) (y⊤ : Ob⊤)
                 → fst (sucLeafX j Kb K⊤ cb eK δ⊤ δ δᴺ) ψ y⊤
                   ≡ fst (homEX {y⊤} {J⊤.⟦ fstW j ⟧o δ⊤} {Jb.⟦ fstW j ⟧o δ} (Nx.⟦ fstW j ⟧oᴺ δᴺ)
                                (λ h → Kb ((δ , ιx y⊤) , h)) (λ h⊤ → K⊤ ((δ⊤ , y⊤) , h⊤))
                                (λ h⊤ h hᴺ → eK ((δ⊤ , y⊤) , h⊤) ((δ , ιx y⊤) , h) ((δᴺ , refl) , hᴺ)))
                         (ψ (ιx y⊤))
      sucLeafX-β j Kb K⊤ cb eK δ⊤ δ δᴺ ψ y⊤ = refl

    --------------------------------------------------------------------
    -- The restriction.

    ResX : (j : ℕᵉ) {Γ : Con} (Kb : Jb.⟦ Γ ▷W j ⟧C → Set) (K⊤ : J⊤.⟦ Γ ▷W j ⟧C → Set)
         → Tb.R.Cond {Γ} j Kb → LeafX {Γ} j Kb K⊤
         → (γ⊤ : J⊤.⟦ Γ ⟧C) (γ : Jb.⟦ Γ ⟧C) → Nx.⟦ Γ ⟧Cᴺ γ⊤ γ → Ib.IΠ j {Γ} Kb γ ≃ I⊤.IΠ j {Γ} K⊤ γ⊤
    ResX zero {Γ} Kb K⊤ cb eK γ⊤ γ γᴺ =
      preΠ _ _ (λ w → Π-isContr λ b → Π-isContr λ c → Π-isContr λ g → Π-isContr λ f →
                        cb (((((γ , (fzero , w)) , b) , c) , g) , f) refl) λ a →
        preΠ _ _ (λ w → Π-isContr λ c → Π-isContr λ g → contrB refl) λ b →
          preΠ _ _ (λ w → contrB refl) λ c →
            homEX {b} {c} {ιx c} refl _ _ λ g⊤ g gᴺ →
              homEX {a} {b} {ιx b} refl _ _ λ f⊤ f fᴺ →
                eK (((((γ⊤ , a) , b) , c) , g⊤) , f⊤) (((((γ , ιx a) , ιx b) , ιx c) , g) , f)
                   (((((γᴺ , refl) , refl) , refl) , gᴺ) , fᴺ)
    ResX (suc j) {Γ} Kb K⊤ cb eK γ⊤ γ γᴺ =
      ResX j {Γ} (Tb.R.sucKb j Kb) (T⊤.R.sucKb j K⊤) (Tb.R.sucCond j Kb cb) (sucLeafX j Kb K⊤ cb eK) γ⊤ γ γᴺ
