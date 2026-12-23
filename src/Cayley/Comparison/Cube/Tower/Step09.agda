{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The body of a cell ends at the last object of its word, so the condition
-- of Step04 holds at the words through both top objects.
--
-- A tower Tw r A has one hom-type, at its base (Step04); its target is
-- baseTgt.  In the syntax:
--
--   shapeTgt  Translation.CellShapes.shape moves the base target along 𝒞p
--             and σ (shapeHom's twHom is at b [ 𝒞p X ]o [ σ ]o, liftT);
--   lastW     the deepest object of a word (c of a b c g f, kept by
--             every extension);
--   κLast     the canonical substitution κ sends the deepest object to
--             the deepest object (as fκ for the first object: at 0 by
--             computation, above along τ);
--   bodyTgt   the base target of NormalForms.Main.bodyTw i is lastW at its
--             length, by induction on the level (c₇ at level 0).
--
-- At ι_θ (Tower.Step04's AtL):
--
--   basePin   BasePθ from NotSec of the interpreted base target;
--   lowLast   at a word of lower objects the deepest object is lower;
--   bodyN     Leaf2.BodyN (Tower.Step06) at any tower whose base
--             target is the deepest object: NTwθ at the Top2 words
--             (deepest object lower, hence not sec);
--   BodyNZ, bodyNZ  the same at the Top2 words of level 0 (root a = sec,
--             then b c lower, then the top).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.Tower.Step09 where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; fsuc ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax
open import Cayley.Correctness.Syntax.Conversions using (_≡ˢ_ ; reflˢ ; apˢ ; _∙ˢ_)
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv ; shape)
open import Cayley.Correctness.Translation.Translation using (𝒞C ; 𝒞p ; 𝒞y)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; _▷W_ ; fstW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; module Next ; tower)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
import Cayley.Correctness.NormalForms.Main as NC
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Cube.Tower.Step04 as CQTw
import Cayley.Comparison.Cube.Tower.Step05 as CQL
import Cayley.Comparison.Cube.Tower.Step06 as CQF

------------------------------------------------------------------------
-- Syntax.

-- The target of a tower's base hom.
baseTgt : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → Obj Γ
baseTgt (twHom c d _) = d
baseTgt (twId t s u)  = baseTgt t
baseTgt (twConv e t)  = baseTgt t

-- shape moves it along the projection and σ.
shapeTgt : {X Y : Con} {r₀ : Obj X} {A : Ty X} (t : Tw r₀ A) (σ : Sub Y (𝒞C X)) (r : Obj Y)
           (yr : 𝒞y X [ σ ]o ≡ˢ r) (a : Tm Y (A [ 𝒞p X ]T [ σ ]T))
         → baseTgt (shape t σ r yr a) ≡ˢ baseTgt t [ 𝒞p X ]o [ σ ]o
shapeTgt (twHom c d _)        σ r yr a = reflˢ
shapeTgt (twId tA s t)        σ r yr a = shapeTgt tA σ r yr (s [ 𝒞p _ ]t [ σ ]t)
shapeTgt (twConv eq tA)       σ r yr a = shapeTgt tA σ r yr (coe ([]≈ ([]≈ (sym≈ eq))) a)

-- The deepest object of a word.
lastW : {Γ : Con} (n : ℕᵉ) → Obj (Γ ▷W n)
lastW zero    = os (os oz)
lastW (suc n) = os (oso (lastW n))

-- κ keeps it.
κLast : {Γ Ξ : Con} (θ₀ : Sub (Ξ ▷o) (𝒞C Γ)) (yl : 𝒞y Γ [ θ₀ ]o ≡ˢ oz) (n : ℕᵉ)
      → lastW {Γ} n [ 𝒞p (Γ ▷W n) ]o [ SC.Canon.κ θ₀ yl n ]o ≡ˢ lastW {Ξ} (suc n)
κLast θ₀ yl zero    = reflˢ
κLast θ₀ yl (suc n) = apˢ (_[ SC.τ n ]o) (κLast θ₀ yl n)

-- The body towers' base targets.
bodyTgt : (i : ℕᵉ) → baseTgt (NC.bodyTw i) ≡ˢ lastW {Lvl.Γ (tower i)} (Lvl.m (tower i))
bodyTgt zero    = reflˢ
bodyTgt (suc i) =
    shapeTgt (NC.bodyTw i) (Next.κ (tower i)) (fstW (suc (Lvl.m (tower i))))
             (SC.Canon.ylκ (Lvl.θ (tower i)) (Lvl.yl (tower i)) (Lvl.m (tower i))) (Next.u (tower i))
  ∙ˢ ( apˢ (λ o → o [ 𝒞p (Lvl.Γ (tower i) ▷W Lvl.m (tower i)) ]o [ Next.κ (tower i) ]o) (bodyTgt i)
     ∙ˢ κLast (Lvl.θ (tower i)) (Lvl.yl (tower i)) (Lvl.m (tower i)))

-- Transport of an inner family of objects along an outer equation.
trO : {Γ : Con} {o o' : Obj Γ} → o ≡ˢ o' → (P : Obj Γ → Set) → P o' → P o
trO reflˢ P x = x

------------------------------------------------------------------------
-- At ι_θ.

module Sp (k : ℕᵉ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f))
    (hM : M < suc M) where

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      -- Tower.Step05 at the same arguments (its only application here).
      open CQL.Sp.AtD.AtL k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      NotSec : ObT → Set
      NotSec = CQTw.Sp.AtD.AtL.NotSec k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      BasePθ : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → I₂.⟦ Γ ⟧C → Set
      BasePθ = CQTw.Sp.AtD.AtL.BasePθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

      basePin : {Γ : Con} {r : Obj Γ} {A : Ty Γ} (t' : Tw r A) (γ : I₂.⟦ Γ ⟧C)
              → NotSec (I₂.⟦ baseTgt t' ⟧o γ) → BasePθ t' γ
      basePin (twHom c d _) γ ns = ns
      basePin (twId t' s u) γ ns = basePin t' γ ns
      basePin (twConv e t') γ ns = basePin t' γ ns

      lowLast : {Γ : Con} (j : ℕᵉ) (δ : I₂.⟦ Γ ▷W j ⟧C) → LowW {Γ} j δ → Low (I₂.⟦ lastW j ⟧o δ)
      lowLast zero    (((((γ , a) , b) , c) , g) , f) (la , lb , lc) = lc
      lowLast (suc j) ((δ , y) , h)                  (lw , ly)      = lowLast j δ lw

      lowNS : (o : ObT) → Low o → NotSec o
      lowNS (fsuc (fsuc a) , v) lo = tt

      -- The base hom at a tower whose base target is the deepest object.
      baseLast : {Γ : Con} (J : ℕᵉ) {B : Ty (Γ ▷W J)} (t' : Tw (fstW J) B) → baseTgt t' ≡ˢ lastW J
               → (γ : I₂.⟦ Γ ▷W J ⟧C) → Low (I₂.⟦ lastW J ⟧o γ) → BasePθ t' γ
      baseLast J t' bt γ lo =
        basePin t' γ (trO bt (λ o → NotSec (I₂.⟦ o ⟧o γ)) (lowNS (I₂.⟦ lastW J ⟧o γ) lo))

      ----------------------------------------------------------------
      -- The Top2 words of the inner levels.

      bodyN : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W suc (suc j))) (t' : Tw (fstW (suc (suc j))) B)
            → baseTgt t' ≡ˢ lastW (suc (suc j))
            → CQF.Sp.AtD.AtL.Leaf2.BodyN k n hn' X' F' φ' hM t p w θ nIc nIU nIT j B
      bodyN j {Γ} B t' bt δ₂ δ₃ lw δᴺ h h' hᴺ u l =
        CQTw.Sp.AtD.AtL.NTwθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT t'
          {(((δ₂ , (fsuc fzero , tt)) , h) , (fzero , u)) , l}
          {(((δ₃ , (fsuc fzero , fst (w θ))) , h') , (fzero , u)) , CQF.Sp.AtD.AtL.lθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT u}
          ((((δᴺ , refl) , hᴺ) , refl) , refl)
          (baseLast (suc (suc j)) t' bt ((((δ₂ , (fsuc fzero , tt)) , h) , (fzero , u)) , l) (lowLast j δ₂ lw))

      ----------------------------------------------------------------
      -- The Top2 words of level 0: a = sec, b c lower, then the top.

      module LeafZ {Γ : Con} (B : Ty (Γ ▷W suc zero)) where

        xθ : X' fzero
        xθ = fst (w θ)

        lθ : (u : ⊤) → HT' (fzero , u) (fsuc fzero , xθ)
        lθ = CQF.Sp.AtD.AtL.lθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT

        W₃Z : (γ₃ : I₃.⟦ Γ ⟧C) (b c : ObT') → HT' b c → HT' (fsuc fzero , xθ) b → ⊤ → I₃.⟦ Γ ▷W suc zero ⟧C
        W₃Z γ₃ b c gg ff u = (((((((γ₃ , (fsuc fzero , xθ)) , b) , c) , gg) , ff) , (fzero , u)) , lθ u)

        W₂Z : (γ₂ : I₂.⟦ Γ ⟧C) (ŝ : ⊤) (b c : ObT) → HT b c → HT (fsuc fzero , ŝ) b → (u : ⊤)
            → HT (fzero , u) (fsuc fzero , ŝ) → I₂.⟦ Γ ▷W suc zero ⟧C
        W₂Z γ₂ ŝ b c gg ff u l = (((((((γ₂ , (fsuc fzero , ŝ)) , b) , c) , gg) , ff) , (fzero , u)) , l)

        -- The body's NatTw data at these words.
        BodyNZ : Set
        BodyNZ = (γ₂ : I₂.⟦ Γ ⟧C) (γ₃ : I₃.⟦ Γ ⟧C) (γᴺ : N.⟦ Γ ⟧Cᴺ γ₂ γ₃)
                 (b c : ObT) (lb : Low b) (lc : Low c) (gg : HT b c) (gg' : HT' (ιθ b) (ιθ c))
                 (gᴺ : N.homN {b} {c} {ιθ b} {ιθ c} refl refl gg gg')
                 (ff : HT (fsuc fzero , tt) b) (ff' : HT' (fsuc fzero , xθ) (ιθ b))
                 (fᴺ : N.homN {fsuc fzero , tt} {b} {fsuc fzero , xθ} {ιθ b} refl refl ff ff')
                 (u : ⊤) (l : HT (fzero , u) (fsuc fzero , tt))
               → Σ (I₂.⟦ B ⟧T (W₂Z γ₂ tt b c gg ff u l) ≃ I₃.⟦ B ⟧T (W₃Z γ₃ (ιθ b) (ιθ c) gg' ff' u))
                   (λ e → (a₂ : I₂.⟦ B ⟧T (W₂Z γ₂ tt b c gg ff u l)) (a₃ : I₃.⟦ B ⟧T (W₃Z γ₃ (ιθ b) (ιθ c) gg' ff' u))
                        → N.⟦ B ⟧Tᴺ (((((((γᴺ , refl) , refl) , refl) , gᴺ) , fᴺ) , refl) , refl) a₂ a₃
                          ≃ (fst e a₂ ≡ a₃))

        bodyNZ : (t' : Tw (fstW (suc zero)) B) → baseTgt t' ≡ˢ lastW (suc zero) → BodyNZ
        bodyNZ t' bt γ₂ γ₃ γᴺ b c lb lc gg gg' gᴺ ff ff' fᴺ u l =
          CQTw.Sp.AtD.AtL.NTwθ k n hn' X' F' φ' hM t p w θ nIc nIU nIT t'
            {W₂Z γ₂ tt b c gg ff u l} {W₃Z γ₃ (ιθ b) (ιθ c) gg' ff' u}
            (((((((γᴺ , refl) , refl) , refl) , gᴺ) , fᴺ) , refl) , refl)
            (baseLast (suc zero) t' bt (W₂Z γ₂ tt b c gg ff u l) lc)
