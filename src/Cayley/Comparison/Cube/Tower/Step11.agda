{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the cells of the big cone at the words through both top
-- objects are the product, over the faces θ, of those of the model at θ.
--
-- This is the equivalence that the cube speaks about; the rest of the cube
-- shows that it is compatible with the levels below.  It is the analogue,
-- one object further, of TopParts.Level's R2lev.
--
-- The two sides are the instances of Assembly.SecondObject over Gr (M+1) n
-- at the big cone's labels, and over Gr|θ′ at the values of
-- Assembly.FaceModels.  At each level the words have length K + 1 (K = 0 at
-- level 0, K = Lvl.m (tower n) at level n + 1), and
--
--   coreK K   Int₃ K ≃ Π θ′. Int₂ θ′ K, by cases on K: Step10's coreZ at 0,
--             Tower.Step08's core at j + 1; the bodies' NatTw data from
--             Tower.Step09 (bodyNZ, bodyN) at a tower whose base target is
--             the deepest object;
--   R2levθ i  the equivalence at level i: siRt⁻¹ ● coreK 0 ● Π θ′. siRt at
--             level 0, and teF⁻¹ ● siRt⁻¹ ● coreK K ● Π θ′. (siRt ● teF) at
--             level n + 1, with siRt and teF from Step01 (at T′ on the left,
--             at the model at θ′ on the right), at the body towers
--             NormalForms.Main.bodyTw.
--
-- The points are taken as TopParts.Level's R2lev takes them: at each end a
-- base point, a telescope point, its ∫-partner with the bridge relation
-- (retX's form), and the bodies' proposition proofs; at each θ′ the partners
-- are related along ι_θ′.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step11 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele ; finDec)
open import Cayley.Comparison.Assembly.SecondObject using (module Sec)
open import Cayley.Comparison.Naturality.RestParts.PointwiseCells using (module AtModel)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.FaceGraphs as FaceGraphs
import Cayley.Comparison.Assembly.FaceModels as FaceModels
import Cayley.Comparison.Naturality.SecondPeel.BigConeGlue as SqH
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step07 as CQS
import Cayley.Comparison.Cube.Tower.Step08 as CQC
import Cayley.Comparison.Cube.Tower.Step09 as CQB
import Cayley.Comparison.Cube.Tower.Step01 as CQSI
import Cayley.Comparison.Cube.Tower.Step10 as CQZ

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtW (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      O₂ : Set
      O₂ = Ob (suc (suc M))

      ----------------------------------------------------------------
      -- T′'s Sec instance.

      t₃' : ConePeeling.AtData.Bg.Ftop k n hn' X' F' φ' hM
      t₃' = SqH.Sp.AtD.AtL.t' k n hn' X' F' φ' hM t p w nIc nIT

      p₃' : ConePeeling.AtData.Bg.φtop k n hn' X' F' φ' hM t₃'
      p₃' = SqH.Sp.AtD.AtL.p' k n hn' X' F' φ' hM t p w nIc nIT

      H₃ : O₂ → O₂ → Set
      H₃ = ConeGraphs.Gr (suc M) n

      m₃ : (a b c : O₂) → H₃ b c → H₃ a b → H₃ a c
      m₃ = ConeGraphs.Gr-comp (suc M) n

      Q₃ : O₂ → ⊤ → Set
      Q₃ = ConePeeling.AtData.Bg.Q⊤ k n hn' X' F' φ' hM

      F₃ : (a b : O₂) → H₃ a b → RCo.Fam O₂ Q₃ a b
      F₃ = ConePeeling.AtData.Bg.FT k n hn' X' F' φ' hM t₃'

      φ₃ : (a b c : O₂) (g : H₃ b c) (f : H₃ a b) → F₃ a c (m₃ a b c g f) ≡ RCo.famcomp O₂ Q₃ a b c (F₃ b c g) (F₃ a b f)
      φ₃ = ConePeeling.AtData.Bg.φT k n hn' X' F' φ' hM t₃' p₃'

      ----------------------------------------------------------------
      -- T_θ′'s Sec instances.

      X₀ : Ob M → Set
      X₀ = ConePeeling.AtData.X k n hn' X' F' φ' hM

      H₂ : Δ₊ (suc M) n → O₂ → O₂ → Set
      H₂ θ′ = FaceGraphs.Grθ M n θ′

      m₂ : (θ′ : Δ₊ (suc M) n) (a b c : O₂) → H₂ θ′ b c → H₂ θ′ a b → H₂ θ′ a c
      m₂ θ′ = FaceGraphs.Grθ-comp M n θ′

      Q₂ : Δ₊ (suc M) n → O₂ → ⊤ → Set
      Q₂ θ′ = FaceModels.AtTheta.QTT k n θ′ X₀ (ConePeeling.AtData.F k n hn' X' F' φ' hM) (ConePeeling.AtData.φ k n hn' X' F' φ' hM)

      F₂ : (θ′ : Δ₊ (suc M) n) (a b : O₂) → H₂ θ′ a b → RCo.Fam O₂ (Q₂ θ′) a b
      F₂ θ′ = FaceModels.AtTheta.AtValues.FTT k n θ′ X₀ (ConePeeling.AtData.F k n hn' X' F' φ' hM)
                (ConePeeling.AtData.φ k n hn' X' F' φ' hM) t p
                (ConePeeling.AtData.Ftx k n hn' X' F' φ' hM (fst (w θ′))) (ConePeeling.AtData.φtx k n hn' X' F' φ' hM (fst (w θ′)))
                (snd (w θ′))

      φ₂ : (θ′ : Δ₊ (suc M) n) (a b c : O₂) (g : H₂ θ′ b c) (f : H₂ θ′ a b)
         → F₂ θ′ a c (m₂ θ′ a b c g f) ≡ RCo.famcomp O₂ (Q₂ θ′) a b c (F₂ θ′ b c g) (F₂ θ′ a b f)
      φ₂ θ′ = FaceModels.AtTheta.AtValues.φTT k n θ′ X₀ (ConePeeling.AtData.F k n hn' X' F' φ' hM)
                (ConePeeling.AtData.φ k n hn' X' F' φ' hM) t p
                (ConePeeling.AtData.Ftx k n hn' X' F' φ' hM (fst (w θ′))) (ConePeeling.AtData.φtx k n hn' X' F' φ' hM (fst (w θ′)))
                (snd (w θ′))

      ----------------------------------------------------------------
      -- The ∫ points and their relations, as Tower.Step08 spells them.

      I₃C : Con → Set
      I₃C = CQS.Sp.AtD.AtW.I₃.⟦_⟧C k n hn' X' F' φ' hM t p w nIc nIU nIT

      I₂C : Δ₊ (suc M) n → Con → Set
      I₂C θ′ = CQL.Sp.AtD.AtL.I₂.⟦_⟧C k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT

      NC : (θ′ : Δ₊ (suc M) n) (Γ : Con) → I₂C θ′ Γ → I₃C Γ → Set
      NC θ′ = CQL.Sp.AtD.AtL.N.⟦_⟧Cᴺ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT

      ----------------------------------------------------------------
      -- The core, by cases on the length.

      Int₃ : {Γ : Con} → I₃C Γ → (K : ℕᵉ) → Ty (Γ ▷W suc K) → Set
      Int₃ = CQSI.Rd.Int H₃ m₃ Q₃ F₃ φ₃ finDec fzero (fsuc fzero)

      Int₂ : (θ′ : Δ₊ (suc M) n) {Γ : Con} → I₂C θ′ Γ → (K : ℕᵉ) → Ty (Γ ▷W suc K) → Set
      Int₂ θ′ = CQSI.Rd.Int (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero (fsuc fzero)

      coreK : (K : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc K)) (t' : Tw (fstW (suc K)) B) → CQB.baseTgt t' ≡ˢ CQB.lastW (suc K)
            → (γ₃ : I₃C Γ) (γ₂ : (θ′ : Δ₊ (suc M) n) → I₂C θ′ Γ) (γᴺ : (θ′ : Δ₊ (suc M) n) → NC θ′ Γ (γ₂ θ′) γ₃)
            → Int₃ γ₃ K B ≃ ((θ′ : Δ₊ (suc M) n) → Int₂ θ′ (γ₂ θ′) K B)
      coreK zero B t' bt γ₃ γ₂ γᴺ =
        CQZ.Sp.AtD.AtW.CoreZ.coreZ k n hn' X' F' φ' hM t p w nIc nIU nIT B γ₃ γ₂ γᴺ
          (λ θ′ → CQB.Sp.AtD.AtL.LeafZ.bodyNZ k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT B t' bt)
      coreK (suc j) B t' bt γ₃ γ₂ γᴺ =
        CQC.Sp.AtD.AtW.Core.core k n hn' X' F' φ' hM t p w nIc nIU nIT j B γ₃ γ₂ γᴺ
          (λ θ′ → CQB.Sp.AtD.AtL.bodyN k n hn' X' F' φ' hM t p w θ′ nIc nIU nIT j B t' bt)

      ----------------------------------------------------------------
      -- The levels' points.

      G₃ : ℕᵉ → Set
      G₃ = Base.G O₂ H₃ m₃ Q₃

      pr₃ : (i : ℕᵉ) → G₃ (suc i) → G₃ i
      pr₃ = Base.pr O₂ H₃ m₃ Q₃

      Pc₃ : (i : ℕᵉ) → G₃ i → Set
      Pc₃ = Tele.Pc O₂ H₃ m₃ Q₃ F₃ φ₃ finDec fzero

      Top2₃ : (i : ℕᵉ) (g : G₃ (suc i)) → Pc₃ i (pr₃ i g) → Set
      Top2₃ = Sec.Top2 O₂ H₃ m₃ Q₃ F₃ φ₃ finDec fzero (fsuc fzero)

      BR₃ : (i : ℕᵉ) (g : G₃ (suc i)) → Pc₃ i (pr₃ i g) → I₃C (Γₖ i) → Set
      BR₃ i g π γ = AtModel.𝔅C H₃ m₃ Q₃ F₃ φ₃ (Γₖ i) γ (fst (fst g)) (fst (fst (snd g)))
                      (Tele.cpe O₂ H₃ m₃ Q₃ F₃ φ₃ finDec fzero i g π) (fst (snd (snd g)))

      HP₃ : ℕᵉ → Set
      HP₃ i = (v : AtModel.I₁.⟦_⟧C H₃ m₃ Q₃ F₃ φ₃ (Γₖ i ▷W Lvl.m (tower i)))
            → isProp (AtModel.I₁.⟦_⟧T H₃ m₃ Q₃ F₃ φ₃ (Lvl.B (tower i)) v)

      G₂ : Δ₊ (suc M) n → ℕᵉ → Set
      G₂ θ′ = Base.G O₂ (H₂ θ′) (m₂ θ′) (Q₂ θ′)

      pr₂ : (θ′ : Δ₊ (suc M) n) (i : ℕᵉ) → G₂ θ′ (suc i) → G₂ θ′ i
      pr₂ θ′ = Base.pr O₂ (H₂ θ′) (m₂ θ′) (Q₂ θ′)

      Pc₂ : (θ′ : Δ₊ (suc M) n) (i : ℕᵉ) → G₂ θ′ i → Set
      Pc₂ θ′ = Tele.Pc O₂ (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero

      Top2₂ : (θ′ : Δ₊ (suc M) n) (i : ℕᵉ) (g : G₂ θ′ (suc i)) → Pc₂ θ′ i (pr₂ θ′ i g) → Set
      Top2₂ θ′ = Sec.Top2 O₂ (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero (fsuc fzero)

      BR₂ : (θ′ : Δ₊ (suc M) n) (i : ℕᵉ) (g : G₂ θ′ (suc i)) → Pc₂ θ′ i (pr₂ θ′ i g) → I₂C θ′ (Γₖ i) → Set
      BR₂ θ′ i g π γ = AtModel.𝔅C (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) (Γₖ i) γ (fst (fst g)) (fst (fst (snd g)))
                         (Tele.cpe O₂ (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero i g π) (fst (snd (snd g)))

      HP₂ : Δ₊ (suc M) n → ℕᵉ → Set
      HP₂ θ′ i = (v : AtModel.I₁.⟦_⟧C (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) (Γₖ i ▷W Lvl.m (tower i)))
               → isProp (AtModel.I₁.⟦_⟧T (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) (Lvl.B (tower i)) v)

      ----------------------------------------------------------------
      -- (R2) along θ at each level: the only definition by cases on the
      -- level.

      R2levθ : (i : ℕᵉ) (g₃ : G₃ (suc i)) (π₃ : Pc₃ i (pr₃ i g₃)) (γ₃ : I₃C (Γₖ i)) (r₃ : BR₃ i g₃ π₃ γ₃) (hP₃ : HP₃ i)
               (g₂ : (θ′ : Δ₊ (suc M) n) → G₂ θ′ (suc i)) (π₂ : (θ′ : Δ₊ (suc M) n) → Pc₂ θ′ i (pr₂ θ′ i (g₂ θ′)))
               (γ₂ : (θ′ : Δ₊ (suc M) n) → I₂C θ′ (Γₖ i)) (r₂ : (θ′ : Δ₊ (suc M) n) → BR₂ θ′ i (g₂ θ′) (π₂ θ′) (γ₂ θ′))
               (hP₂ : (θ′ : Δ₊ (suc M) n) → HP₂ θ′ i) (γᴺ : (θ′ : Δ₊ (suc M) n) → NC θ′ (Γₖ i) (γ₂ θ′) γ₃)
             → Top2₃ i g₃ π₃ ≃ ((θ′ : Δ₊ (suc M) n) → Top2₂ θ′ i (g₂ θ′) (π₂ θ′))
      R2levθ zero g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ =
          ≃-sym (CQSI.Rd.AtPt.siRt H₃ m₃ Q₃ F₃ φ₃ finDec fzero (fsuc fzero) r₃
                   zero (Lvl.B (tower zero)) (NC.bodyTw zero) hP₃ (snd (fst g₃)))
        ● coreK zero (Lvl.B (tower zero)) (NC.bodyTw zero) (CQB.bodyTgt zero) γ₃ γ₂ γᴺ
        ● Π-fib (λ θ′ → CQSI.Rd.AtPt.siRt (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero (fsuc fzero) (r₂ θ′)
                          zero (Lvl.B (tower zero)) (NC.bodyTw zero) (hP₂ θ′) (snd (fst (g₂ θ′))))
      R2levθ (suc i) g₃ π₃ γ₃ r₃ hP₃ g₂ π₂ γ₂ r₂ hP₂ γᴺ =
          ≃-sym (CQSI.Rd.AtPt.teF H₃ m₃ Q₃ F₃ φ₃ finDec fzero (fsuc fzero) r₃
                   (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (snd (fst g₃)))
        ● ≃-sym (CQSI.Rd.AtPt.siRt H₃ m₃ Q₃ F₃ φ₃ finDec fzero (fsuc fzero) r₃
                   (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) hP₃ (snd (fst g₃)))
        ● coreK (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (CQB.bodyTgt (suc i)) γ₃ γ₂ γᴺ
        ● Π-fib (λ θ′ → CQSI.Rd.AtPt.siRt (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero (fsuc fzero) (r₂ θ′)
                          (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (hP₂ θ′) (snd (fst (g₂ θ′)))
                        ● CQSI.Rd.AtPt.teF (H₂ θ′) (m₂ θ′) (Q₂ θ′) (F₂ θ′) (φ₂ θ′) finDec fzero (fsuc fzero) (r₂ θ′)
                          (Lvl.m (tower i)) (Lvl.B (tower (suc i))) (NC.bodyTw (suc i)) (snd (fst (g₂ θ′))))
