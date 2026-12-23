{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- Interpretation at the collage commutes with normal forms: every term sends
-- points in normal form to values in normal form.
--
-- It follows that every cell type has exactly one normal form over each glue
-- value (cellContr).  This is the paper's step from cells at the collage to
-- relational cells, for all levels at once; the statement is explained in
-- NormalForms.Statement.
--
-- The normal-form evidence of a context, type, object, substitution, or term
-- is the target relation R⊥ together with, at each π : ⟨ p ⟩, the source
-- relation R⊤ π and the triangle of NormalForms.Model (NFg in
-- NormalForms.GlueEvidence).  Every clause is then an instance of a generic
-- lemma of NormalForms.GlueEvidence or of the hom lemmas below:
--
--   NFC-ε, NFC-▷      reshuffling, with judgmental inverses;
--   NFC-▷o            the triangle of the new object is contractible
--                     (rcancel, tri-η);
--   NFT-hom           NFThom: the evidence is a path of collage values
--                     (by path induction on the object paths, globally
--                     at R⊥ and at each π for the rest);
--   NFT-Id, NFT-IdV   NFg-Id in NormalForms.GlueEvidence (the glue path
--                     glPath);
--   NFT-Π, NFT-Πo     application;
--   NFT-[]            ≃-refl.
--
-- oto, by induction on the identity tower: hom by NFThom and OTO-graph; Id
-- by NFg-Id, OTO-Id, and glPath-≃; conversions by otoConv in
-- NormalForms.GlueEvidence.  cellContr: right-contractibility (Good) holds
-- at identity towers (oto), and passes through Π over hom and Πo (GoodΠ in
-- NormalForms.GlueEvidence, with the domains' layers contractible), hence
-- through ΠW; the bodies of the tower are identity towers (bodyTw, as in
-- Evaluation.NextLevel, restated here so as not to import it).  pr⊤ and pr⊥
-- are projections: the R⊤ relation at π = tt and R⊥.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Main where

open import Cayley.Foundations.Prelude using (_≡_ ; refl ; Σ ; _,_ ; fst ; snd ; ⊤ ; tt ; _×_ ; sym ; _∙_ ; ap ; tr ; tr₂ ; _≃_ ; qinv→isEquiv ; inv ; ≃-refl ; ≃-sym ; _●_ ; isContr ; fib ; hProp ; ⟨_⟩ ; funext ; singl-contr)
open import Cayley.Foundations.Equivalences using (Σ-fib ; Π-fib ; happlyE ; Σ≡E)
open import Cayley.Collage.Base using (GI)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1
open import Cayley.Correctness.Syntax.Base
open Syntax
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2)
open import Cayley.Correctness.NormalForms.Types using (apn)
open import Cayley.Correctness.NormalForms.GlueEvidence
import Cayley.Correctness.NormalForms.Collage as NH
import Cayley.Correctness.NormalForms.Model as NF
open import Cayley.Correctness.Syntax.IdentityExtensionStatements using (isOTO ; OTO-Id)
open import Cayley.Correctness.Syntax.Conversions using (reflˢ)
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv ; shape)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW ; ΠW ; module AssocWord ; bodyα)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.NormalForms.Statement using (module D3At ; D3 ; toNFI ; glPath)
open import Cayley.Correctness.NormalForms.Interface using (NFI)

------------------------------------------------------------------------
-- The shape of the bodies of the tower (as Evaluation.NextLevel.bodyTw).

twNext : (L : Lvl) {r₀ : Obj (Lvl.Γ L ▷W Lvl.m L)} → Tw r₀ (Lvl.B L) → Tw (fstW (suc (Lvl.m L))) (Next.B' L)
twNext L tw = shape tw (Next.κ L) (fstW (suc (Lvl.m L))) (SC.Canon.ylκ (Lvl.θ L) (Lvl.yl L) (Lvl.m L)) (Next.u L)

tw₃ : Tw (fstW (suc zero)) bodyα
tw₃ = twId (twHom AssocWord.x₇ AssocWord.c₇ reflˢ) _ _

bodyTw : (n : ℕᵉ) → Tw (fstW (Lvl.m (tower n))) (Lvl.B (tower n))
bodyTw zero    = tw₃
bodyTw (suc n) = twNext (tower n) (bodyTw n)

------------------------------------------------------------------------
-- The model at a collage.

module Assembly {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
                (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp) where

  open NH.Base F m m' φ p
  module M (π : ⟨ p ⟩) = NF.Model F m m' φ p π
  module D = D3At F m m' φ p

  ----------------------------------------------------------------------
  -- The evidence.

  NFC : (Γ : Con) → Ip.⟦ Γ ⟧C → (γ₂ : I₂.⟦ Γ ⟧C) → D.PartC Γ γ₂ → Set
  NFC Γ = NFg (λ π → M.R⊤.⟦_⟧Cᴿ π Γ) (λ π → Rr.⟦ Γ ⟧Cᴿ) R⊥.⟦ Γ ⟧Cᴿ (λ π → M.NC π Γ)

  NFT : {Γ : Con} (A : Ty Γ) {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
      → NFC Γ γp γ₂ u → Ip.⟦ A ⟧T γp → (a₂ : I₂.⟦ A ⟧T γ₂) → D.PartT A u a₂ → Set
  NFT A {γp} {γ₂} {u} e =
    NFg (λ π → M.R⊤.⟦_⟧Tᴿ π A (fst (snd e π))) (λ π → Rr.⟦ A ⟧Tᴿ (snd (u π))) (R⊥.⟦ A ⟧Tᴿ (fst e))
        (λ π → apn (M.NT π A) γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))

  NFo : {Γ : Con} (x : Obj Γ) {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
      → NFC Γ γp γ₂ u → Ip.⟦ x ⟧o γp ≡ I₂.⟦ x ⟧o γ₂
  NFo x e = R⊥.⟦ x ⟧oᴿ (fst e)

  NFS : {Δ Γ : Con} (σ : Sub Δ Γ) {δp : Ip.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} {u : D.PartC Δ δ₂}
      → NFC Δ δp δ₂ u → NFC Γ (Ip.⟦ σ ⟧S δp) (I₂.⟦ σ ⟧S δ₂) (D.gls σ u)
  NFS σ {δp} {δ₂} {u} e =
    R⊥.⟦ σ ⟧Sᴿ (fst e)
    , λ π → M.R⊤.⟦_⟧Sᴿ π σ (fst (snd e π))
          , M.NS π σ δp (fst (u π)) δ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π))

  NFt : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
        (e : NFC Γ γp γ₂ u) → NFT A e (Ip.⟦ t ⟧t γp) (I₂.⟦ t ⟧t γ₂) (D.glt t u)
  NFt t {γp} {γ₂} {u} e =
    R⊥.⟦ t ⟧tᴿ (fst e)
    , λ π → M.R⊤.⟦_⟧tᴿ π t (fst (snd e π))
          , M.NFl π t γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π))

  ----------------------------------------------------------------------
  -- Contexts.

  NFC-ε : {u : D.PartC ε tt} → NFC ε tt tt u ≃ ⊤
  NFC-ε = qeq (λ _ → tt) (λ _ → tt , λ π → tt , tt) (λ _ → refl) (λ _ → refl)

  NFC-▷ : {Γ : Con} {A : Ty Γ} {γp : Ip.⟦ Γ ⟧C} {ap : Ip.⟦ A ⟧T γp} {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂}
          {u : D.PartC (Γ ▷ A) (γ₂ , a₂)}
        → NFC (Γ ▷ A) (γp , ap) (γ₂ , a₂) u ≃ Σ (NFC Γ γp γ₂ (D.uΓ A u)) (λ e → NFT A e ap a₂ (D.uA A u))
  NFC-▷ = qeq (λ e → (fst (fst e) , λ π → fst (fst (snd e π)) , fst (snd (snd e π)))
                   , (snd (fst e) , λ π → snd (fst (snd e π)) , snd (snd (snd e π))))
              (λ z → (fst (fst z) , fst (snd z))
                   , λ π → (fst (snd (fst z) π) , fst (snd (snd z) π)) , (snd (snd (fst z) π) , snd (snd (snd z) π)))
              (λ _ → refl) (λ _ → refl)

  NFC-▷o : {Γ : Con} {γp : Ip.⟦ Γ ⟧C} {o : Ob} {γ₂ : I₂.⟦ Γ ⟧C} {o₂ : Ob} {u : D.PartC (Γ ▷o) (γ₂ , o₂)}
         → NFC (Γ ▷o) (γp , o) (γ₂ , o₂) u ≃ (NFC Γ γp γ₂ (D.uΓo u) × (o ≡ o₂))
  NFC-▷o {Γ} {γp} {o} {γ₂} {o₂} {u} = qeq to from ft (λ _ → refl)
    where
      to : NFC (Γ ▷o) (γp , o) (γ₂ , o₂) u → NFC Γ γp γ₂ (D.uΓo u) × (o ≡ o₂)
      to e = (fst (fst e) , λ π → fst (fst (snd e π)) , fst (snd (snd e π))) , snd (fst e)
      from : NFC Γ γp γ₂ (D.uΓo u) × (o ≡ o₂) → NFC (Γ ▷o) (γp , o) (γ₂ , o₂) u
      from z = (fst (fst z) , snd z)
             , λ π → (fst (snd (fst z) π) , snd z ∙ sym (snd (snd (u π))))
                   , (snd (snd (fst z) π) , rcancel (snd z) (snd (snd (u π))))
      ft : (e : NFC (Γ ▷o) (γp , o) (γ₂ , o₂) u) → from (to e) ≡ e
      ft e = ap (λ h → (fst (fst e) , snd (fst e)) , h)
                (funext (λ π → ap (λ w → (fst (fst (snd e π)) , fst w) , (fst (snd (snd e π)) , snd w))
                                  (tri-η (snd (fst (snd e π))) (snd (snd (u π))) (snd (fst e)) (snd (snd (snd e π))))))

  ----------------------------------------------------------------------
  -- hom.

  -- A source letter with its relation, as a fibre point, as an
  -- equivalence.
  homFib-≃ : {A₁ A₂ B₁ B₂ : Ob} (pa : A₁ ≡ A₂) (pb : B₁ ≡ B₂) {y : K A₂ B₂}
           → Σ (H A₁ B₁) (λ x → Rr.homR pa pb x y) ≃ fib (F A₂ B₂) y
  homFib-≃ pa pb = (λ z → D.homFib pa pb (fst z) (snd z)) , qinv→isEquiv (g pa pb) (hη pa pb) (hε pa pb)
    where
      g : {A₁ A₂ B₁ B₂ : Ob} (pa : A₁ ≡ A₂) (pb : B₁ ≡ B₂) {y : K A₂ B₂} → fib (F A₂ B₂) y → Σ (H A₁ B₁) (λ x → Rr.homR pa pb x y)
      g refl refl z = z
      hη : {A₁ A₂ B₁ B₂ : Ob} (pa : A₁ ≡ A₂) (pb : B₁ ≡ B₂) {y : K A₂ B₂} (z : Σ (H A₁ B₁) (λ x → Rr.homR pa pb x y))
        → g pa pb (D.homFib pa pb (fst z) (snd z)) ≡ z
      hη refl refl z = refl
      hε : {A₁ A₂ B₁ B₂ : Ob} (pa : A₁ ≡ A₂) (pb : B₁ ≡ B₂) {y : K A₂ B₂} (z : fib (F A₂ B₂) y)
        → D.homFib pa pb (fst (g pa pb z)) (snd (g pa pb z)) ≡ z
      hε refl refl z = refl

  -- Transport of collage values along the object paths.
  tr₂-≃ : {a a' b b' : Ob} (pa : a ≡ a') (pb : b ≡ b') → G a b ≃ G a' b'
  tr₂-≃ pa pb = tr₂ (λ A B → GI (F A B) p) pa pb , qinv→isEquiv (tr₂ (λ A B → GI (F A B) p) (sym pa) (sym pb)) (hη pa pb) (hε pa pb)
    where
      hη : {a a' b b' : Ob} (pa : a ≡ a') (pb : b ≡ b') (x : G a b)
        → tr₂ (λ A B → GI (F A B) p) (sym pa) (sym pb) (tr₂ (λ A B → GI (F A B) p) pa pb x) ≡ x
      hη refl refl x = refl
      hε : {a a' b b' : Ob} (pa : a ≡ a') (pb : b ≡ b') (x : G a' b')
        → tr₂ (λ A B → GI (F A B) p) pa pb (tr₂ (λ A B → GI (F A B) p) (sym pa) (sym pb) x) ≡ x
      hε refl refl x = refl

  module HomAt (π : ⟨ p ⟩) where
    open At π

    L3 : {cp dp : Ob} {y : K cp dp} (w : ⟨ p ⟩ → fib (F cp dp) y) {x : H cp dp} {r : F cp dp x ≡ y}
       → Σ (fst (w π) ≡ x) (λ h⊤ → TriH (y , w) h⊤ r refl) ≃ (w π ≡ (x , r))
    L3 {cp} {dp} {y} w = qeq to from ft tf
      where
        to : {x : H cp dp} {r : F cp dp x ≡ y} → Σ (fst (w π) ≡ x) (λ h⊤ → TriH (y , w) h⊤ r refl) → w π ≡ (x , r)
        to (refl , refl) = refl
        from : {x : H cp dp} {r : F cp dp x ≡ y} → w π ≡ (x , r) → Σ (fst (w π) ≡ x) (λ h⊤ → TriH (y , w) h⊤ r refl)
        from refl = refl , refl
        ft : {x : H cp dp} {r : F cp dp x ≡ y} (z : Σ (fst (w π) ≡ x) (λ h⊤ → TriH (y , w) h⊤ r refl)) → from (to z) ≡ z
        ft (refl , refl) = refl
        tf : {x : H cp dp} {r : F cp dp x ≡ y} (q : w π ≡ (x , r)) → to (from q) ≡ q
        tf refl = refl

    L2 : {cp dp c₁ d₁ : Ob} (pa⊤ : cp ≡ c₁) (paᵣ : c₁ ≡ cp) (pb⊤ : dp ≡ d₁) (pbᵣ : d₁ ≡ dp)
         (ea : refl ≡ pa⊤ ∙ paᵣ) (eb : refl ≡ pb⊤ ∙ pbᵣ)
         {y a₂ : K cp dp} (w : ⟨ p ⟩ → fib (F cp dp) y) (h⊥ : y ≡ a₂) (x : H c₁ d₁) (r : Rr.homR paᵣ pbᵣ x a₂)
       → Σ (R⊤.homR pa⊤ pb⊤ (y , w) x) (λ h⊤ → HomN ea eb h⊤ r h⊥)
         ≃ (tr (fib (F cp dp)) h⊥ (w π) ≡ D.homFib paᵣ pbᵣ x r)
    L2 refl _ refl _ refl refl w refl x r = L3 w

    -- The layers of the hom evidence are contractible.
    D2h : {cp c₁ dp d₁ : Ob} (pa : cp ≡ c₁) (pb : dp ≡ d₁) (ap : G cp dp) → isContr (Σ (H c₁ d₁) (R⊤.homR pa pb ap))
    D2h refl refl ap = singl-contr (fst (snd ap π))

    D3h : {cp c₁ c₂ dp d₁ d₂ : Ob} {pa⊤ : cp ≡ c₁} {paᵣ : c₁ ≡ c₂} {pa⊥ : cp ≡ c₂}
          {pb⊤ : dp ≡ d₁} {pbᵣ : d₁ ≡ d₂} {pb⊥ : dp ≡ d₂}
          (ea : pa⊥ ≡ pa⊤ ∙ paᵣ) (eb : pb⊥ ≡ pb⊤ ∙ pbᵣ) (ap : G cp dp) (a₁ : H c₁ d₁) (a₂ : K c₂ d₂)
          (a⊤ : R⊤.homR pa⊤ pb⊤ ap a₁) (a⊥ : R⊥.homR pa⊥ pb⊥ ap a₂)
        → isContr (Σ (Rr.homR paᵣ pbᵣ a₁ a₂) (λ aᵣ → HomN ea eb a⊤ aᵣ a⊥))
    D3h {pa⊤ = refl} {refl} {pb⊤ = refl} {refl} refl refl ap a₁ a₂ refl refl = singl-contr (snd (snd ap π))

  D1h : {cp c₂ dp d₂ : Ob} (pa : cp ≡ c₂) (pb : dp ≡ d₂) (ap : G cp dp) → isContr (Σ (K c₂ d₂) (R⊥.homR pa pb ap))
  D1h refl refl ap = singl-contr (fst ap)

  trΠ : {X : Set} {B : X → Set} {y a₂ : X} (h : y ≡ a₂) (w : ⟨ p ⟩ → B y) (W : ⟨ p ⟩ → B a₂)
      → (tr (λ y → ⟨ p ⟩ → B y) h w ≡ W) ≃ ((π : ⟨ p ⟩) → tr B h (w π) ≡ W π)
  trΠ refl w W = happlyE

  -- The hom evidence is a path of collage values.
  NFThom : {cp c₂ dp d₂ : Ob} (pa⊥ : cp ≡ c₂) (pb⊥ : dp ≡ d₂)
           {c₁ d₁ : ⟨ p ⟩ → Ob} (pa⊤ : (π : ⟨ p ⟩) → cp ≡ c₁ π) (paᵣ : (π : ⟨ p ⟩) → c₁ π ≡ c₂)
           (pb⊤ : (π : ⟨ p ⟩) → dp ≡ d₁ π) (pbᵣ : (π : ⟨ p ⟩) → d₁ π ≡ d₂)
           (ea : (π : ⟨ p ⟩) → pa⊥ ≡ pa⊤ π ∙ paᵣ π) (eb : (π : ⟨ p ⟩) → pb⊥ ≡ pb⊤ π ∙ pbᵣ π)
           (ap : G cp dp) (a₂ : K c₂ d₂) (v : (π : ⟨ p ⟩) → Σ (H (c₁ π) (d₁ π)) (λ x → Rr.homR (paᵣ π) (pbᵣ π) x a₂))
         → NFg (λ π → At.R⊤.homR π (pa⊤ π) (pb⊤ π)) (λ π → Rr.homR (paᵣ π) (pbᵣ π)) (R⊥.homR pa⊥ pb⊥)
               (λ π aₚ a₁ a₂ a⊤ aᵣ a⊥ → At.HomN π (ea π) (eb π) {aₚ} {a₁} {a₂} a⊤ aᵣ a⊥) ap a₂ v
           ≃ (tr₂ (λ A B → GI (F A B) p) pa⊥ pb⊥ ap ≡ (a₂ , λ π → D.homFib (paᵣ π) (pbᵣ π) (fst (v π)) (snd (v π))))
  NFThom refl refl pa⊤ paᵣ pb⊤ pbᵣ ea eb (y , w) a₂ v =
    Σ-fib (λ h⊥ → Π-fib (λ π → HomAt.L2 π (pa⊤ π) (paᵣ π) (pb⊤ π) (pbᵣ π) (ea π) (eb π) w h⊥ (fst (v π)) (snd (v π)))
                  ● ≃-sym (trΠ h⊥ w (λ π → D.homFib (paᵣ π) (pbᵣ π) (fst (v π)) (snd (v π)))))
    ● ≃-sym Σ≡E

  ----------------------------------------------------------------------
  -- Types.

  NFT-hom : {Γ : Con} {a b : Obj Γ} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
            (e : NFC Γ γp γ₂ u) {ap : Ip.⟦ hom a b ⟧T γp} {a₂ : I₂.⟦ hom a b ⟧T γ₂} {v : D.PartT (hom a b) u a₂}
          → NFT (hom a b) e ap a₂ v
          ≃ (tr₂ (λ A B → GI (F A B) p) (NFo a e) (NFo b e) ap
             ≡ (a₂ , λ π → D.homFib (Rr.⟦ a ⟧oᴿ (snd (u π))) (Rr.⟦ b ⟧oᴿ (snd (u π))) (fst (v π)) (snd (v π))))
  NFT-hom {Γ} {a} {b} {γp} {γ₂} {u} e {ap} {a₂} {v} =
    NFThom (R⊥.⟦ a ⟧oᴿ (fst e)) (R⊥.⟦ b ⟧oᴿ (fst e))
           (λ π → M.R⊤.⟦_⟧oᴿ π a (fst (snd e π))) (λ π → Rr.⟦ a ⟧oᴿ (snd (u π)))
           (λ π → M.R⊤.⟦_⟧oᴿ π b (fst (snd e π))) (λ π → Rr.⟦ b ⟧oᴿ (snd (u π)))
           (λ π → M.NO π a γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
           (λ π → M.NO π b γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
           ap a₂ v

  NFT-Id : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
           (e : NFC Γ γp γ₂ u) {qp : Ip.⟦ Id A s t ⟧T γp} {q₂ : I₂.⟦ Id A s t ⟧T γ₂}
           {w : D.PartT (Id A s t) u q₂}
         → NFT (Id A s t) e qp q₂ w
         ≃ PathOver2 (λ ap (g : D.GlT A γ₂ u) → NFT A e ap (fst g) (snd g))
                     qp (glPath (λ π → Rr.⟦ A ⟧Tᴿ (snd (u π))) q₂ w) (NFt s e) (NFt t e)
  NFT-Id {Γ} {A} {s} {t} {γp} {γ₂} {u} e {qp} {q₂} {w} =
    Local.NFg-Id (λ π → M.R⊤.⟦_⟧Tᴿ π A (fst (snd e π))) (λ π → Rr.⟦ A ⟧Tᴿ (snd (u π))) (R⊥.⟦ A ⟧Tᴿ (fst e))
                 (λ π → apn (M.NT π A) γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                 (fst (NFt s e)) (fst (NFt t e)) (λ π → fst (snd (NFt s e) π)) (λ π → fst (snd (NFt t e) π))
                 (λ π → snd (snd (NFt s e) π)) (λ π → snd (snd (NFt t e) π)) qp q₂ w

  NFT-IdV : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {γp : Ip.⟦ Γ ⟧C} {ap : Ip.⟦ A ⟧T γp}
            {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂} {u : D.PartC (Γ ▷ A) (γ₂ , a₂)}
            (e : NFC (Γ ▷ A) (γp , ap) (γ₂ , a₂) u) {qp : Ip.⟦ IdV A a ⟧T (γp , ap)}
            {q₂ : I₂.⟦ IdV A a ⟧T (γ₂ , a₂)} {w : D.PartT (IdV A a) u q₂}
          → NFT (IdV A a) e qp q₂ w
          ≃ PathOver2 (λ ap' (g : D.GlT A γ₂ (D.uΓ A u)) → NFT A (fst (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e)) ap' (fst g) (snd g))
                      qp (glPath (λ π → Rr.⟦ A ⟧Tᴿ (fst (snd (u π)))) q₂ w)
                      (NFt a (fst (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e)))
                      (snd (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e))
  NFT-IdV {Γ} {A} {a} {γp} {ap} {γ₂} {a₂} {u} e {qp} {q₂} {w} =
    Local.NFg-Id (λ π → M.R⊤.⟦_⟧Tᴿ π A (fst (fst (snd e π)))) (λ π → Rr.⟦ A ⟧Tᴿ (fst (snd (u π))))
                 (R⊥.⟦ A ⟧Tᴿ (fst (fst e)))
                 (λ π → apn (M.NT π A) γp (fst (fst (u π))) γ₂ (fst (fst (snd e π))) (fst (snd (u π))) (fst (fst e))
                            (fst (snd (snd e π))))
                 (fst (NFt a e')) (snd (fst e)) (λ π → fst (snd (NFt a e') π)) (λ π → snd (fst (snd e π)))
                 (λ π → snd (snd (NFt a e') π)) (λ π → snd (snd (snd e π))) qp q₂ w
    where
      e' : NFC Γ γp γ₂ (D.uΓ A u)
      e' = fst (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e)

  NFT-Π : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
          (e : NFC Γ γp γ₂ u) {fp : Ip.⟦ Π A B ⟧T γp} {f₂ : I₂.⟦ Π A B ⟧T γ₂} {v : D.PartT (Π A B) u f₂}
        → NFT (Π A B) e fp f₂ v
        → ((ap : Ip.⟦ A ⟧T γp) (a₂ : I₂.⟦ A ⟧T γ₂) (va : D.PartT A u a₂) (ea : NFT A e ap a₂ va)
           → NFT B (inv (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {D.ext A u va}) (e , ea)) (fp ap) (f₂ a₂)
                   (λ π → fst (v π) (fst (va π)) , snd (v π) (fst (va π)) a₂ (snd (va π))))
  NFT-Π e f ap a₂ va ea =
    fst f ap a₂ (fst ea)
    , λ π → fst (snd f π) ap (fst (va π)) (fst (snd ea π))
          , snd (snd f π) ap (fst (va π)) a₂ (fst (snd ea π)) (snd (va π)) (fst ea) (snd (snd ea π))

  NFT-Πo : {Γ : Con} {B : Ty (Γ ▷o)} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂}
           (e : NFC Γ γp γ₂ u) {fp : Ip.⟦ Πo B ⟧T γp} {f₂ : I₂.⟦ Πo B ⟧T γ₂} {v : D.PartT (Πo B) u f₂}
         → NFT (Πo B) e fp f₂ v
         → ((o : Ob) → NFT B (inv (NFC-▷o {Γ} {γp} {o} {γ₂} {o} {D.exto u o}) (e , refl)) (fp o) (f₂ o)
                           (λ π → fst (v π) o , snd (v π) o o refl))
  NFT-Πo e f o =
    fst f o o refl , λ π → fst (snd f π) o o refl , snd (snd f π) o o o refl refl refl refl

  NFT-[] : {Γ Δ : Con} {A : Ty Γ} (σ : Sub Δ Γ) {δp : Ip.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} {u : D.PartC Δ δ₂}
           (e : NFC Δ δp δ₂ u) {ap : Ip.⟦ A [ σ ]T ⟧T δp} {a₂ : I₂.⟦ A [ σ ]T ⟧T δ₂} {v : D.PartT (A [ σ ]T) u a₂}
         → NFT (A [ σ ]T) e ap a₂ v ≃ NFT A (NFS σ e) ap a₂ v
  NFT-[] σ e = ≃-refl

  ----------------------------------------------------------------------
  -- One-to-one at the identity towers over hom.

  oto : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A
      → {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂} (e : NFC Γ γp γ₂ u)
      → isOTO (λ ap (g : D.GlT A γ₂ u) → NFT A e ap (fst g) (snd g))
  oto {Γ} (twHom c d _) {γp} {γ₂} {u} e =
    OTO-pw (λ ap g → NFT-hom {Γ} {c} {d} e {ap} {fst g} {snd g})
           (OTO-graph (tr₂-≃ (NFo c e) (NFo d e))
                      (Σ-fib (λ a₂ → Π-fib (λ π → homFib-≃ (Rr.⟦ c ⟧oᴿ (snd (u π))) (Rr.⟦ d ⟧oᴿ (snd (u π)))))))
  oto {Γ} (twId {A} tA s t) {γp} {γ₂} {u} e =
    OTO-pw (λ qp g → NFT-Id {Γ} {A} {s} {t} e {qp} {fst g} {snd g})
           (OTO-post (Local.glPath-≃ (λ π → M.R⊤.⟦_⟧Tᴿ π A (fst (snd e π))) (λ π → Rr.⟦ A ⟧Tᴿ (snd (u π)))
                                     (R⊥.⟦ A ⟧Tᴿ (fst e))
                                     (λ π → apn (M.NT π A) γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                                     (I₂.⟦ s ⟧t γ₂ , D.glt s u) (I₂.⟦ t ⟧t γ₂ , D.glt t u))
                     (OTO-Id (λ ap (g : D.GlT A γ₂ u) → NFT A e ap (fst g) (snd g)) (oto tA e) (NFt s e) (NFt t e)))
  oto {Γ} (twConv {A} {A'} E tA) {γp} {γ₂} {u} e =
    otoConv {R⊤ = λ π γp γ₁ γ⊤ → M.R⊤.⟦_⟧Tᴿ π A γ⊤} {R⊤' = λ π γp γ₁ γ⊤ → M.R⊤.⟦_⟧Tᴿ π A' γ⊤}
            {Rᵣ = λ γ₁ γ₂ γᵣ → Rr.⟦ A ⟧Tᴿ γᵣ} {Rᵣ' = λ γ₁ γ₂ γᵣ → Rr.⟦ A' ⟧Tᴿ γᵣ}
            {R⊥ = λ γp γ₂ γ⊥ → R⊥.⟦ A ⟧Tᴿ γ⊥} {R⊥' = λ γp γ₂ γ⊥ → R⊥.⟦ A' ⟧Tᴿ γ⊥}
            {N = λ π → M.NT π A} {N' = λ π → M.NT π A'}
            Ip.⟦ E ⟧≈ I₁.⟦ E ⟧≈ I₂.⟦ E ⟧≈ Rr.⟦ E ⟧≈ᴿ R⊥.⟦ E ⟧≈ᴿ (λ π → M.R⊤.⟦_⟧≈ᴿ π E) (λ π → M.N≈ π E) e (oto tA e)

  ----------------------------------------------------------------------
  -- Right-contractibility, through Π over hom and Πo.

  Good : {Γ : Con} → Ty Γ → Set
  Good {Γ} A = {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : D.PartC Γ γ₂} (e : NFC Γ γp γ₂ u)
               (c₂ : I₂.⟦ A ⟧T γ₂) (v : D.PartT A u c₂) → isContr (Σ (Ip.⟦ A ⟧T γp) (λ cp → NFT A e cp c₂ v))

  Good-Tw : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → Good A
  Good-Tw tA e c₂ v = snd (oto tA e) (c₂ , v)

  Good-Πhom : {Γ : Con} {a b : Obj Γ} {B : Ty (Γ ▷ hom a b)} → Good B → Good (Π (hom a b) B)
  Good-Πhom {Γ} {a} {b} {B} gB {γp} {γ₂} {u} e f₂ v =
    GoodΠ {R⊤ = λ π → At.R⊤.homR π (M.R⊤.⟦_⟧oᴿ π a (fst (snd e π))) (M.R⊤.⟦_⟧oᴿ π b (fst (snd e π)))}
          {Rᵣ = λ π → Rr.homR (Rr.⟦ a ⟧oᴿ (snd (u π))) (Rr.⟦ b ⟧oᴿ (snd (u π)))}
          {R⊥ = R⊥.homR (R⊥.⟦ a ⟧oᴿ (fst e)) (R⊥.⟦ b ⟧oᴿ (fst e))}
          {N = λ π aₚ a₁ a₂ a⊤ aᵣ a⊥ → At.HomN π (M.NO π a γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                                                 (M.NO π b γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                                                 {aₚ} {a₁} {a₂} a⊤ aᵣ a⊥}
          (D1h (R⊥.⟦ a ⟧oᴿ (fst e)) (R⊥.⟦ b ⟧oᴿ (fst e)))
          (λ π → HomAt.D2h π (M.R⊤.⟦_⟧oᴿ π a (fst (snd e π))) (M.R⊤.⟦_⟧oᴿ π b (fst (snd e π))))
          (λ π → HomAt.D3h π (M.NO π a γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π)))
                             (M.NO π b γp (fst (u π)) γ₂ (fst (snd e π)) (snd (u π)) (fst e) (snd (snd e π))))
          {Bp = λ ap → Ip.⟦ B ⟧T (γp , ap)} {B₁ = λ π a₁ → I₁.⟦ B ⟧T (fst (u π) , a₁)} {B₂ = λ a₂ → I₂.⟦ B ⟧T (γ₂ , a₂)}
          (λ π ap a₁ a⊤ → M.R⊤.⟦_⟧Tᴿ π B {γp , ap} {fst (u π) , a₁} (fst (snd e π) , a⊤))
          (λ π a₁ a₂ aᵣ → Rr.⟦ B ⟧Tᴿ {fst (u π) , a₁} {γ₂ , a₂} (snd (u π) , aᵣ))
          (λ ap a₂ a⊥ → R⊥.⟦ B ⟧Tᴿ {γp , ap} {γ₂ , a₂} (fst e , a⊥))
          (λ π ap a₁ a₂ a⊤ aᵣ a⊥ aₙ → apn (M.NT π B) (γp , ap) (fst (u π) , a₁) (γ₂ , a₂) (fst (snd e π) , a⊤)
                                          (snd (u π) , aᵣ) (fst e , a⊥) (snd (snd e π) , aₙ))
          (λ ap a₂ a⊥ va b₂ vb →
             gB {γp , ap} {γ₂ , a₂} {λ π → (fst (u π) , fst (va π)) , (snd (u π) , fst (snd (snd (va π))))}
                ((fst e , a⊥) , λ π → (fst (snd e π) , fst (snd (va π))) , (snd (snd e π) , snd (snd (snd (va π)))))
                b₂ vb)
          f₂ (λ π → fst (v π)) (λ π → snd (v π))

  D3o : {oₚ o₁ o₂ : Ob} (q⊤ : oₚ ≡ o₁) (q⊥ : oₚ ≡ o₂) → isContr (Σ (o₁ ≡ o₂) (λ qᵣ → q⊥ ≡ q⊤ ∙ qᵣ))
  D3o refl q⊥ = singl-contr q⊥

  Good-Πo : {Γ : Con} {B : Ty (Γ ▷o)} → Good B → Good (Πo B)
  Good-Πo {Γ} {B} gB {γp} {γ₂} {u} e f₂ v =
    GoodΠ {P = ⟨ p ⟩} {Ap = Ob} {A₂ = Ob} {A₁ = λ π → Ob}
          {R⊤ = λ π → _≡_} {Rᵣ = λ π → _≡_} {R⊥ = _≡_} {N = λ π oₚ o₁ o₂ q⊤ qᵣ q⊥ → q⊥ ≡ q⊤ ∙ qᵣ}
          singl-contr (λ π → singl-contr) (λ π oₚ o₁ o₂ q⊤ q⊥ → D3o q⊤ q⊥)
          {Bp = λ o → Ip.⟦ B ⟧T (γp , o)} {B₁ = λ π o → I₁.⟦ B ⟧T (fst (u π) , o)} {B₂ = λ o → I₂.⟦ B ⟧T (γ₂ , o)}
          (λ π oₚ o₁ q → M.R⊤.⟦_⟧Tᴿ π B {γp , oₚ} {fst (u π) , o₁} (fst (snd e π) , q))
          (λ π o₁ o₂ q → Rr.⟦ B ⟧Tᴿ {fst (u π) , o₁} {γ₂ , o₂} (snd (u π) , q))
          (λ oₚ o₂ q → R⊥.⟦ B ⟧Tᴿ {γp , oₚ} {γ₂ , o₂} (fst e , q))
          (λ π oₚ o₁ o₂ q⊤ qᵣ q⊥ qₙ → apn (M.NT π B) (γp , oₚ) (fst (u π) , o₁) (γ₂ , o₂) (fst (snd e π) , q⊤)
                                          (snd (u π) , qᵣ) (fst e , q⊥) (snd (snd e π) , qₙ))
          (λ oₚ o₂ q⊥ vo b₂ vb →
             gB {γp , oₚ} {γ₂ , o₂} {λ π → (fst (u π) , fst (vo π)) , (snd (u π) , fst (snd (snd (vo π))))}
                ((fst e , q⊥) , λ π → (fst (snd e π) , fst (snd (vo π))) , (snd (snd e π) , snd (snd (snd (vo π)))))
                b₂ vb)
          f₂ (λ π → fst (v π)) (λ π → snd (v π))

  Good-ΠW : {Γ : Con} (n : ℕᵉ) {B : Ty (Γ ▷W n)} → Good B → Good (ΠW n B)
  Good-ΠW zero {B} gB =
    Good-Πo {B = Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)))}
      (Good-Πo {B = Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))}
        (Good-Πo {B = Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)}
          (Good-Πhom {a = oso oz} {b = oz} {B = Π (hom (os (oso (oso oz))) (os (oso oz))) B}
            (Good-Πhom {a = os (oso (oso oz))} {b = os (oso oz)} {B = B} gB))))
  Good-ΠW (suc n) {B} gB =
    Good-ΠW n {B = Πo (Π (hom oz (oso (fstW n))) B)}
      (Good-Πo {B = Π (hom oz (oso (fstW n))) B} (Good-Πhom {a = oz} {b = oso (fstW n)} {B = B} gB))

  cellContr : (k : ℕᵉ) {γp : Ip.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} {u : D.PartC (Γₖ k) γ₂}
              (e : NFC (Γₖ k) γp γ₂ u) (c₂ : I₂.⟦ Aₖ k ⟧T γ₂) (v : D.PartT (Aₖ k) u c₂)
            → isContr (Σ (Ip.⟦ Aₖ k ⟧T γp) (λ cp → NFT (Aₖ k) e cp c₂ v))
  cellContr k = Good-ΠW (Lvl.m (tower k)) (Good-Tw (bodyTw k))

  ----------------------------------------------------------------------
  -- The model.

  model : D.D3Model
  model = record
    { NFC = NFC
    ; NFT = λ {Γ} A → NFT {Γ} A
    ; NFo = λ {Γ} x → NFo {Γ} x
    ; NFS = λ {Δ} {Γ} σ → NFS {Δ} {Γ} σ
    ; NFt = λ {Γ} {A} t → NFt {Γ} {A} t
    ; NFC-ε = NFC-ε
    ; NFC-▷ = λ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u} → NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}
    ; NFC-▷o = λ {Γ} {γp} {o} {γ₂} {o₂} {u} → NFC-▷o {Γ} {γp} {o} {γ₂} {o₂} {u}
    ; NFT-hom = λ {Γ} {a} {b} → NFT-hom {Γ} {a} {b}
    ; NFT-Id = λ {Γ} {A} {s} {t} → NFT-Id {Γ} {A} {s} {t}
    ; NFT-IdV = λ {Γ} {A} {a} {γp} {ap} {γ₂} {a₂} {u} → NFT-IdV {Γ} {A} {a} {γp} {ap} {γ₂} {a₂} {u}
    ; NFT-Π = λ {Γ} {A} {B} → NFT-Π {Γ} {A} {B}
    ; NFT-Πo = λ {Γ} {B} → NFT-Πo {Γ} {B}
    ; NFT-[] = λ {Γ} {Δ} {A} → NFT-[] {Γ} {Δ} {A}
    ; oto = λ {Γ} {r} {A} → oto {Γ} {r} {A}
    ; cellContr = cellContr }

------------------------------------------------------------------------
-- Commutation with normal forms, and the interface's NFI.

d3 : D3
d3 = record
  { model = λ F m m' φ p → Assembly.model F m m' φ p
  ; pr⊤   = λ F m m' φ Γ e → fst (snd e tt)
  ; pr⊥   = λ F m m' φ Γ e → fst e }

nfi : NFI
nfi = toNFI d3
