{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The inductive step: the parts of the interface at level k + 1, from the
-- interface at level k for every type of objects.
--
-- Correctness.Main puts them together, with the last field from
-- Induction.ClauseCompatibility.
--
--   (2) Θ' := Θnext Θ coreK, with the core lemma of Induction.CoreLemma;
--       its section is a normal form (Θ-σ': the evidence at level k paired
--       with that of the centre), and its ends are inv SIP (k+1) of the
--       strict data (Θ-ends'), both by construction.
--   (1) e' := eNext e T, e-m' on the first component, and T': top cells
--       over a level-(k+1) structure (s₀ , t₀) are next cells, as in
--       Level3.Clause1 and Level3.Clause2, at every level (Tc in At):
--         Top-Σ (Sa), HomD-fibR along e (SfR), the explicit base moved by
--         ε' (Tε, a transport whose forward map is tr), the core lemma
--         backwards (Cr), the transports of the reading along e-m, canonS,
--         and cell-canon (RTr), the agreement of the two readings at level
--         k (Br), and the evaluation lemma at level k at the strict cell
--         and its lifts (C4k).
--   (3) the strict point extended by the strict cell, canonS' from
--       canon-next in Induction.Assembly, and the next strict cell and its
--       lifts as the (opaque) centre of strictCellF in
--       Evaluation.StrictUniqueness, at level k + 1.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ)
import Cayley.Correctness.Induction.Interface as SP
import Cayley.Correctness.NormalForms.Main as NC

module Cayley.Correctness.Induction.NextLevel (Ob : Set) (k : ℕᵉ) (pss : (X : Set) → SP.P X NC.nfi k) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
import Cayley.Collage.HomSigma as HS
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Translation.Words using (suc)
import Cayley.Correctness.Translation.Tower as SL
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Evaluation.StrictLifts using (module OmegaF)
open import Cayley.Correctness.Evaluation.NextLevel using (module AtLevel ; bodyTw)
open import Cayley.Correctness.Evaluation.StrictUniqueness using (strictCellF)
open import Cayley.Correctness.Evaluation.ExplicitTower Ob
open import Cayley.Correctness.Induction.Interface Ob NC.nfi using (NFsec ; Ends ; LFamOver ; toLFam ; reading)
import Cayley.Correctness.Induction.Assembly NC.nfi as PS
open import Cayley.Correctness.Induction.CoreLemma Ob using (module Core)
open import Cayley.Correctness.Induction.DependentHoms Ob using (HomD-fibR)

ps : SP.P Ob NC.nfi k
ps = pss Ob

open SP.P ps using (e ; e-m ; T ; Θ ; strictΓ ; canonS ; strictCell ; strictω ; strictč ; lf)

------------------------------------------------------------------------
-- Generic lemmas.

-- The relational cell type at interpreted points (RelCell at prj u, prj v
-- is this, judgmentally).
RelCellAt : {H K : Graph} (F : GMap H K) (x : 𝔸 k H) (y : 𝔸 k K) → RelPair k F x y
          → PS.CellAt Ob k x → PS.CellAt Ob k y → Set
RelCellAt {H} {K} F x y ρ c c' = RelModel.⟦_⟧Tᴿ H K (fst x) (fst y) F (fst ρ) (Aₖ k) (snd ρ) c c'

-- Transport as an equivalence whose forward map is tr.
trEq : {A : Set ℓ} (P : A → Set ℓ') {x y : A} → x ≡ y → P x ≃ P y
trEq P q = tr P q , qinv→isEquiv (tr P (sym q)) (η q) (tr-sym-cancel P q)
  where
    η : {x y : _} (q : x ≡ y) (u : P x) → tr P (sym q) (tr P q u) ≡ u
    η refl u = refl

-- The reading's transports, on a relational cell.
RTrE : {G : Graph} {m₀ m₁ : Comp G} (em : m₁ ≡ m₀) (x : 𝔸 k G) (a : PS.CellAt Ob k x)
       {y₀ y₁ : 𝔸 k (Yon G)} (cS : y₀ ≡ y₁) {c₀ : PS.CellAt Ob k y₀} {c₁ : PS.CellAt Ob k y₁}
       (cc : c₀ ≡ tr (PS.CellAt Ob k) (sym cS) c₁) (ρ : RelPair k (L m₀) x y₀)
     → RelCellAt (L m₀) x y₀ ρ a c₀
     ≃ RelCellAt (L m₁) x y₁ (tr (λ z → RelPair k (L m₁) x z) cS (tr (λ m → RelPair k (L m) x y₀) (sym em) ρ)) a c₁
RTrE refl x a refl refl ρ = ≃-refl

-- The reading's transports, on a relational pair one level up.
TrPair : {G : Graph} {m₀ m₁ : Comp G} (em : m₁ ≡ m₀) (x : 𝔸 k G) (a : PS.CellAt Ob k x)
         {y₀ y₁ : 𝔸 k (Yon G)} (cS : y₀ ≡ y₁) {c₀ : PS.CellAt Ob k y₀} {c₁ : PS.CellAt Ob k y₁}
         (cc : c₀ ≡ tr (PS.CellAt Ob k) (sym cS) c₁) (ρ : RelPair k (L m₀) x y₀) (r : RelCellAt (L m₀) x y₀ ρ a c₀)
       → tr (λ z → RelPair (suc k) (L m₁) (fst x , (snd x , a)) z) (PS.pairTr Ob k cS cc)
            (tr (λ m → RelPair (suc k) (L m) (fst x , (snd x , a)) (fst y₀ , (snd y₀ , c₀))) (sym em)
                (fst ρ , (snd ρ , r)))
       ≡ ( fst (tr (λ z → RelPair k (L m₁) x z) cS (tr (λ m → RelPair k (L m) x y₀) (sym em) ρ))
         , ( snd (tr (λ z → RelPair k (L m₁) x z) cS (tr (λ m → RelPair k (L m) x y₀) (sym em) ρ))
           , fst (RTrE em x a cS cc ρ) r ) )
TrPair refl x a refl refl ρ r = refl

-- Along the bridge at level k.
BrPair : {G : Graph} {m₁ : Comp G} (x : 𝔸 k G) (a : PS.CellAt Ob k x) (y : 𝔸 k (Yon G)) (c : PS.CellAt Ob k y)
         {ρ₀ ρ₁ : RelPair k (L m₁) x y} (q : ρ₀ ≡ ρ₁) (z : RelCellAt (L m₁) x y ρ₁ a c)
       → _≡_ {A = RelPair (suc k) (L m₁) (fst x , (snd x , a)) (fst y , (snd y , c))}
             (fst ρ₁ , (snd ρ₁ , z))
             (fst ρ₀ , (snd ρ₀ , fst (trE (λ ρ' → RelCellAt (L m₁) x y ρ' a c) (sym q)) z))
BrPair x a y c refl z = refl

------------------------------------------------------------------------
-- (2) The explicit base at k + 1.

coreK : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v)
        (c : CellF k H u) (c' : CellF k K v)
      → RelCell k F ρ (lower c) (lower c') ≃ HS.HomD Ob (CellF k) F (fst (Θ F u v) ρ) c c'
coreK F u v ρ c c' = Core.core k ps F u v ρ c c'

Θ' : {H K : Graph} (F : GMap H K) (u : E (suc k) H) (v : E (suc k) K) → RHom (suc k) F u v ≃ Hom (E (suc k)) F u v
Θ' = Θnext k Θ coreK

Θ-σ' : {H K : Graph} (F : GMap H K) (u : E (suc k) H) (v : E (suc k) K) (w : RHom (suc k) F u v) (p : hProp)
     → NFsec (suc k) F u v w p (fst (fst (Θ' F u v) w) p)
Θ-σ' F u v w p = Core.nfs k ps F (fst u) (fst v) (drop k w) p (lower (snd v) , lower (snd u) , snd (snd w))

Θ-ends' : {H K : Graph} (F : GMap H K) (u : E (suc k) H) (v : E (suc k) K) (w : RHom (suc k) F u v)
        → Ends (suc k) F u v w (fst (Θ' F u v) w) (Θ-σ' F u v w)
Θ-ends' F u v w = Core.end⊤ k ps F (fst u) (fst v) (drop k w) (lower (snd v) , lower (snd u) , snd (snd w))
                , Core.end⊥ k ps F (fst u) (fst v) (drop k w) (lower (snd v) , lower (snd u) , snd (snd w))

------------------------------------------------------------------------
-- (3) Strict targets at k + 1.

strictΓ' : (Ob' : Set) (Q : Ob → Ob' → Set) → Ctx (suc k) (Fam Q) (famcomp Q)
strictΓ' Ob' Q = strictΓ Ob' Q , strictCell Ob' Q

canonS' : (Ob' : Set) (Q : Ob → Ob' → Set)
        → prj (suc k) (fst (eNext k e T) (can (Stage∞ ⌈ suc k ⌉) Ob' Q)) ≡ (famcomp Q , strictΓ' Ob' Q)
canonS' Ob' Q = PS.canon-next k pss Ob Ob' Q

strictω' : (Ob' : Set) (Q : Ob → Ob' → Set) (y : Ob') → OmegaF.ΩC Q y (Γₖ (suc k)) (strictΓ' Ob' Q)
strictω' Ob' Q y = strictω Ob' Q y , strictč Ob' Q y

-- The next strict cell and its lifts: the centre of the contractible
-- type of strict cells with Ω lifts (opaque).
abstract
  strictC' : (Ob' : Set) (Q : Ob → Ob' → Set)
           → isContr (Σ (Interp.⟦_⟧T (Fam Q) (famcomp Q) (Aₖ (suc k)) (strictΓ' Ob' Q))
                        (λ c₂ → (y : Ob') → OmegaF.ΩT Q y (Aₖ (suc k)) (strictω' Ob' Q y) c₂))
  strictC' Ob' Q = strictCellF Q (SL.Lvl.m (SL.tower (suc k))) (SL.Lvl.B (SL.tower (suc k))) (bodyTw (suc k))
                               (strictΓ' Ob' Q) (strictω' Ob' Q)

strictCell' : (Ob' : Set) (Q : Ob → Ob' → Set) → Interp.⟦_⟧T (Fam Q) (famcomp Q) (Aₖ (suc k)) (strictΓ' Ob' Q)
strictCell' Ob' Q = fst (fst (strictC' Ob' Q))

strictč' : (Ob' : Set) (Q : Ob → Ob' → Set) (y : Ob')
         → OmegaF.ΩT Q y (Aₖ (suc k)) (strictω' Ob' Q y) (strictCell' Ob' Q)
strictč' Ob' Q y = snd (fst (strictC' Ob' Q)) y

------------------------------------------------------------------------
-- (1) Top cells at k + 1.

-- Level-k top cells, as a family over S ⌈ k ⌉.
TopF : (G : Graph) → S ⌈ k ⌉ G → Set₁
TopF G s = Top (Stage∞ ⌈ k ⌉) {G} s

eT : {G : Graph} (s : S ⌈ k ⌉ G) → TopF G s ≃ CellF k G (fst e s)
eT s = T s ● liftE

module At {G : Graph} (s₀ : S ⌈ k ⌉ G) (t₀ : Top (Stage∞ ⌈ k ⌉) s₀) where

  -- The level-k hom datum of t₀, through e.
  k₀ : Hom (E k) (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))
  k₀ = restrict (λ {G'} → fst (e {G'})) (fst t₀)

  ρ₀ : RHom k (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))
  ρ₀ = inv (Θ (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))) k₀

  Sa : Top (Stage∞ ⌈ suc k ⌉) {G} (s₀ , t₀)
     ≃ HS.HomD Ob TopF (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst t₀) t₀ (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))
  Sa = HS.Top-Σ Ob TopF (L (mul (Stage∞ ⌈ k ⌉) s₀)) {s = s₀} {t = t₀}
                {s' = can (Stage∞ ⌈ k ⌉) Ob (YonP G)} {t' = ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)} (fst t₀)

  SfR : HS.HomD Ob TopF (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst t₀) t₀ (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))
      ≃ HS.HomD Ob (CellF k) (L (mul (Stage∞ ⌈ k ⌉) s₀)) k₀
                (lift (fst (T s₀) t₀))
                (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))))
  SfR = HomD-fibR (λ {G'} → fst (e {G'})) TopF (CellF k) eT (L (mul (Stage∞ ⌈ k ⌉) s₀))
                  {s = s₀} {s' = can (Stage∞ ⌈ k ⌉) Ob (YonP G)} (fst t₀) t₀ (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))

  Tε : HS.HomD Ob (CellF k) (L (mul (Stage∞ ⌈ k ⌉) s₀)) k₀
               (lift (fst (T s₀) t₀))
               (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))))
     ≃ HS.HomD Ob (CellF k) (L (mul (Stage∞ ⌈ k ⌉) s₀))
               (fst (Θ (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))) ρ₀)
               (lift (fst (T s₀) t₀))
               (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))))
  Tε = trEq (λ h → HS.HomD Ob (CellF k) (L (mul (Stage∞ ⌈ k ⌉) s₀)) h
                            (lift (fst (T s₀) t₀))
                            (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)))))
            (sym (ε' (Θ (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))) k₀))

  Cr : HS.HomD Ob (CellF k) (L (mul (Stage∞ ⌈ k ⌉) s₀))
               (fst (Θ (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G)))) ρ₀)
               (lift (fst (T s₀) t₀))
               (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G))))
     ≃ RelCell k (L (mul (Stage∞ ⌈ k ⌉) s₀)) ρ₀ (fst (T s₀) t₀)
               (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)))
  Cr = ≃-sym (coreK (L (mul (Stage∞ ⌈ k ⌉) s₀)) (fst e s₀) (fst e (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) ρ₀
                    (lift (fst (T s₀) t₀))
                    (lift (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)))))

  RTr : RelCell k (L (mul (Stage∞ ⌈ k ⌉) s₀)) ρ₀ (fst (T s₀) t₀)
                (fst (T (can (Stage∞ ⌈ k ⌉) Ob (YonP G))) (ext ⌈ k ⌉ (canon ⌈ k ⌉) Ob (YonP G)))
      ≃ RelCellAt (L (mOf k (fst e s₀))) (prj k (fst e s₀)) (famcomp (YonP G) , strictΓ Ob (YonP G))
                  (reading k e e-m Θ strictΓ canonS s₀ t₀) (fst (T s₀) t₀) (strictCell Ob (YonP G))
  RTr = RTrE (e-m s₀) (prj k (fst e s₀)) (fst (T s₀) t₀) (canonS Ob (YonP G))
             (PS.cell-canon k pss Ob Ob (YonP G)) ρ₀

  -- The evaluation lemma's data at level k, for (s₀ , t₀).
  lf₀ : LFamOver k (mOf k (fst e s₀)) (γOf k (fst e s₀)) (fst (T s₀) t₀)
                 (strictΓ Ob (YonP G)) (strictω Ob (YonP G)) (reading k e e-m Θ strictΓ canonS s₀ t₀)
  lf₀ = lf s₀ t₀

  Br : RelCellAt (L (mOf k (fst e s₀))) (prj k (fst e s₀)) (famcomp (YonP G) , strictΓ Ob (YonP G))
                 (reading k e e-m Θ strictΓ canonS s₀ t₀) (fst (T s₀) t₀) (strictCell Ob (YonP G))
     ≃ RelCellAt (L (mOf k (fst e s₀))) (prj k (fst e s₀)) (famcomp (YonP G) , strictΓ Ob (YonP G))
                 (LFamOver.φℓ lf₀ , LFamOver.γᵣ lf₀) (fst (T s₀) t₀) (strictCell Ob (YonP G))
  Br = trE (λ ρ' → RelCellAt (L (mOf k (fst e s₀))) (prj k (fst e s₀)) (famcomp (YonP G) , strictΓ Ob (YonP G))
                              ρ' (fst (T s₀) t₀) (strictCell Ob (YonP G)))
           (sym (LFamOver.bridge lf₀))

  C4k : RelCellAt (L (mOf k (fst e s₀))) (prj k (fst e s₀)) (famcomp (YonP G) , strictΓ Ob (YonP G))
                  (LFamOver.φℓ lf₀ , LFamOver.γᵣ lf₀) (fst (T s₀) t₀) (strictCell Ob (YonP G))
      ≃ CellT (suc k) (fst (eNext k e T) (s₀ , t₀))
  C4k = AtLevel.C4 G (mOf k (fst e s₀)) (LFamOver.φℓ lf₀) (SL.tower k) (bodyTw k) (toLFam k lf₀)
                   (strictCell Ob (YonP G)) (strictč Ob (YonP G))

  pre : Top (Stage∞ ⌈ suc k ⌉) {G} (s₀ , t₀)
      ≃ RelCellAt (L (mOf k (fst e s₀))) (prj k (fst e s₀)) (famcomp (YonP G) , strictΓ Ob (YonP G))
                  (LFamOver.φℓ lf₀ , LFamOver.γᵣ lf₀) (fst (T s₀) t₀) (strictCell Ob (YonP G))
  pre = Sa ● SfR ● Tε ● Cr ● RTr ● Br

  Tc : Top (Stage∞ ⌈ suc k ⌉) {G} (s₀ , t₀) ≃ CellT (suc k) (fst (eNext k e T) (s₀ , t₀))
  Tc = pre ● C4k

T' : {G : Graph} (s : S ⌈ suc k ⌉ G) → Top (Stage∞ ⌈ suc k ⌉) s ≃ CellT (suc k) (fst (eNext k e T) s)
T' s = At.Tc (fst s) (snd s)

e-m' : {G : Graph} (s : S ⌈ suc k ⌉ G) → mOf (suc k) (fst (eNext k e T) s) ≡ mul (Stage∞ ⌈ suc k ⌉) s
e-m' s = e-m (fst s)
