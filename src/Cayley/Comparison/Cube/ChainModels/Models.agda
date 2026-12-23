{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The contexts and cells of the tower, interpreted in the simplicial model
-- over the cube's three chains, and uniqueness of completion at the
-- tetrahedron and its faces through the apex.
--
-- Uniqueness of completion says that a point over a face is determined by
-- its restriction to the face opposite to the apex L.  For the tetrahedron,
-- it says that the base face determines all the others; TowerState.Step03
-- combines this with the given faces through L.
--
-- At one face θ, at level K = 4 + j of the model of arrows, over any
-- interpretation parameters of the three chain models (comp, compC, compN,
-- and JNᴹ, one set per chain) and the 3-face keep σ (σ : Th 3 3 variable):
--
--   O₁, H₁, …     the types of objects and of arrows of the three chains
--                 (Setup.ChainsGeneric.ChG.O and
--                 Letters.Graphs.Main.GCR.HN);
--
--   Γ₁, Γ₂, Γ₃    ⟦Γₖ i⟧C at the chain models; A₁, A₂, A₃ ⟦Aₖ i⟧T;
--   ch i          ExtensionInterface's R1ChOf at the three chains, with
--                 base δ₀ 2 = {1,2,3} and
--                   chain 1 (L, c, T, T′):  faces {0,1,2} = (L, c, T) and
--                     {0,1,3} = (L, c, T′), third face {0,2,3} = T_L;
--                   chain 2 (L, U, T, T′):  {0,1,2} = (L, U, T), {0,1,3} =
--                     (L, U, T′), third face {0,2,3} = T_L;
--                   chain 3 (L, U, U′, T′): {0,1,2} = (L, U, U′), {0,2,3} =
--                     (L, U′, T′), third face {0,1,3} = (L, U, T′);
--                 where T_L = (L, T, T′);
--   E i           ExtensionInterface's ExtOf at ⟦Aₖ i⟧T (the fibres);
--   chS, ch0      ch (suc i) ≡ extCh3 (ch i) (E i) and ch 0 ≡ Ch⊤3, by refl
--                 (the model at a longer context is the extension by the
--                 fibres, on the nose);
--   uc₁, uc₂, uc₃ uniqueness of completion at the tetrahedron: at every
--                 context section z over it, the base restriction of the
--                 fibre (Ext.fb (E i) z) is an equivalence
--                 (Model.Uniqueness.Main at Setup.ChainsGeneric's hyp3);
--   uc₁·012, …    the same at the faces through the apex, against their own
--                 base edges (hyp012, hyp013, hyp023).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.Models where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; fzero ; Δ₊)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Translation.Words using () renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; keep ; _⊙ᵉ_)
import Cayley.Comparison.CayleySide.TruncatedTypes as SL
import Cayley.Recursion.Step as RCo
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw ; CS)
open import Cayley.Comparison.Model.SectionMaps using (prod)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (δ₀ ; UCat)
open import Cayley.Comparison.Model.Uniqueness.Main using (module UCW)
open import Cayley.Comparison.Model.Letters.Base using (ₑ3)
open import Cayley.Comparison.Model.Letters.Graphs.Main using (module GCR)
open import Cayley.Comparison.Cube.Setup.ChainsGeneric using (module ChG)
open import Cayley.Comparison.Cube.Setup.TriangleEdges using (e01 ; e02 ; e12)
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
import Cayley.Comparison.Cube.Setup.Chains as CQCh
import Cayley.Comparison.Cube.ChainModels.ContextTetrahedra as KX0
import Cayley.Comparison.Cube.ChainModels.ExtensionInterface as KX1

-- The letter level 4 + j.
K4 : ℕᵉ → ℕᵉ
K4 j = suc (suc (suc (suc j)))

-- The base face {1,2,3} of a 3-face.
δb3 : Thᵉ (suc (suc (suc zero))) (suc (suc (suc (suc zero))))
δb3 = δ₀ (suc (suc zero))

module Sp (k : ℕʷ) where

  open ConePeeling k using (M)

  module AtD (n : ℕ) (hn' : suc M < n) (X' : Ob (suc M) → Set)
    (F' : (a b : Ob (suc M)) → SL.Δ≤ (suc M) a b → RCo.Fam (Ob (suc M)) (λ a _ → X' a) a b)
    (φ' : (a b c : Ob (suc M)) (g : SL.Δ≤ (suc M) b c) (f : SL.Δ≤ (suc M) a b)
        → F' a c (SL.Δ≤-comp (suc M) a b c g f)
        ≡ RCo.famcomp (Ob (suc M)) (λ a _ → X' a) a b c (F' b c g) (F' a b f)) where

    hM : M < suc M
    hM = Models.<-suc M M

    module AtL (t : ConePeeling.AtData.Sm.Ftop k n hn' X' F' φ' hM)
               (p : ConePeeling.AtData.Sm.φtop k n hn' X' F' φ' hM t)
               (w : (θ : Δ₊ (suc M) n) → Σ (X' fzero) (ConePeeling.AtData.Qθ k n hn' X' F' φ' hM θ t))
               (θ : Δ₊ (suc M) n)
               (nIc : (a : Ob (suc M)) → ConeGraphs.Gr M n a fzero → ⊥)
               (nIU : (a : Ob (suc M)) → ConeGraphs.Gr M (suc M) a fzero → ⊥)
               (nIT : (a : Ob (suc (suc M))) → ConeGraphs.Gr (suc M) n a fzero → ⊥) where

      ----------------------------------------------------------------
      -- The chain models' object nerves and letter towers.

      O₁ O₂ O₃ : (j : ℕᵉ) → DTw (K4 j) (Sig.ε (K4 j) {ₑ3})
      O₁ j = ChG.O (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.embK₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (K4 j)
      O₂ j = ChG.O (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.embK₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (K4 j)
      O₃ j = ChG.O (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT)
                   (CQCh.Sp.AtD.AtL.embK₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (K4 j)

      H₁ : (j : ℕᵉ) → DTw (K4 j) (prod (K4 j) (Sig.ext (K4 j) (Sig.ε (K4 j)) (O₁ j)) (Sig.ext (K4 j) (Sig.ε (K4 j)) (O₁ j)))
      H₁ j = GCR.HN ₑ3 (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc j)

      H₂ : (j : ℕᵉ) → DTw (K4 j) (prod (K4 j) (Sig.ext (K4 j) (Sig.ε (K4 j)) (O₂ j)) (Sig.ext (K4 j) (Sig.ε (K4 j)) (O₂ j)))
      H₂ j = GCR.HN ₑ3 (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc j)

      H₃ : (j : ℕᵉ) → DTw (K4 j) (prod (K4 j) (Sig.ext (K4 j) (Sig.ε (K4 j)) (O₃ j)) (Sig.ext (K4 j) (Sig.ε (K4 j)) (O₃ j)))
      H₃ j = GCR.HN ₑ3 (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (suc j)

      ----------------------------------------------------------------
      -- The chains' model data at ⟦Γₖ i⟧C, their fibres at ⟦Aₖ i⟧T,
      -- and uniqueness of completion.

      module ChM (j : ℕᵉ) (σ : Thᵉ ₑ3 ₑ3)
                 (comp₁ : IntM.CompTy (O₁ j) (H₁ j)) (compC₁ : IntM.CompCTy (O₁ j) (H₁ j) comp₁)
                 (compN₁ : IntM.CompNTy (O₁ j) (H₁ j) comp₁) (JNᴹ₁ : IntM.JNTy (O₁ j) (H₁ j))
                 (comp₂ : IntM.CompTy (O₂ j) (H₂ j)) (compC₂ : IntM.CompCTy (O₂ j) (H₂ j) comp₂)
                 (compN₂ : IntM.CompNTy (O₂ j) (H₂ j) comp₂) (JNᴹ₂ : IntM.JNTy (O₂ j) (H₂ j))
                 (comp₃ : IntM.CompTy (O₃ j) (H₃ j)) (compC₃ : IntM.CompCTy (O₃ j) (H₃ j) comp₃)
                 (compN₃ : IntM.CompNTy (O₃ j) (H₃ j) comp₃) (JNᴹ₃ : IntM.JNTy (O₃ j) (H₃ j)) where

        Γ₁ : ℕʷ → CTw (K4 j) ₑ3
        Γ₁ i = IntM.Interp.⟦_⟧C {K4 j} {ₑ3} (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁ (Γₖ i)

        A₁ : (i : ℕʷ) → DTw (K4 j) (Γ₁ i)
        A₁ i = IntM.Interp.⟦_⟧T {K4 j} {ₑ3} (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁ (Aₖ i)

        Γ₂ : ℕʷ → CTw (K4 j) ₑ3
        Γ₂ i = IntM.Interp.⟦_⟧C {K4 j} {ₑ3} (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂ (Γₖ i)

        A₂ : (i : ℕʷ) → DTw (K4 j) (Γ₂ i)
        A₂ i = IntM.Interp.⟦_⟧T {K4 j} {ₑ3} (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂ (Aₖ i)

        Γ₃ : ℕʷ → CTw (K4 j) ₑ3
        Γ₃ i = IntM.Interp.⟦_⟧C {K4 j} {ₑ3} (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (Γₖ i)

        A₃ : (i : ℕʷ) → DTw (K4 j) (Γ₃ i)
        A₃ i = IntM.Interp.⟦_⟧T {K4 j} {ₑ3} (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (Aₖ i)

        ch : ℕʷ → KX0.Ch3
        ch i = KX0.mkCh3 (KX1.Probe.R1ChOf (suc (suc (suc j))) (keep σ) δb3 (keep e01) (keep e02) (keep e12) (Γ₁ i)) (KX1.Probe.R1ChOf (suc (suc (suc j))) (keep σ) δb3 (keep e01) (keep e02) (keep e12) (Γ₂ i)) (KX1.Probe.R1ChOf (suc (suc (suc j))) (keep σ) δb3 (keep e01) (keep e12) (keep e02) (Γ₃ i))

        E : (i : ℕʷ) → KX0.Ext3 (ch i)
        E i = KX0.mkExt3 (KX1.Probe.ExtOf (suc (suc (suc j))) (keep σ) δb3 (keep e01) (keep e02) (keep e12) (Γ₁ i) (A₁ i)) (KX1.Probe.ExtOf (suc (suc (suc j))) (keep σ) δb3 (keep e01) (keep e02) (keep e12) (Γ₂ i) (A₂ i)) (KX1.Probe.ExtOf (suc (suc (suc j))) (keep σ) δb3 (keep e01) (keep e12) (keep e02) (Γ₃ i) (A₃ i))

        -- the simplicial model is the extension interface on the nose
        chS : (i : ℕʷ) → ch (sucʷ i) ≡ KX0.extCh3 (ch i) (E i)
        chS i = refl

        ch0 : ch zeroʷ ≡ KX0.Ch⊤3
        ch0 = refl

        -- Uniqueness of completion at the 3-face keep σ: the base
        -- restriction of the fibre is an equivalence at every context
        -- section over the 3-face.
        uc₁ : (i : ℕʷ) (z : KX0.Ch.Z (KX0.Ch3.c₁ (ch i))) → isEquiv (KX0.Ext.fb (KX0.Ext3.e₁ (E i)) z)
        uc₁ i = UCW.At.ucA (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁ (keep σ)
                    (ChG.At4.hyp3 (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₁ compC₁ compN₁ JNᴹ₁ σ) i

        uc₂ : (i : ℕʷ) (z : KX0.Ch.Z (KX0.Ch3.c₂ (ch i))) → isEquiv (KX0.Ext.fb (KX0.Ext3.e₂ (E i)) z)
        uc₂ i = UCW.At.ucA (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂ (keep σ)
                    (ChG.At4.hyp3 (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₂ compC₂ compN₂ JNᴹ₂ σ) i

        uc₃ : (i : ℕʷ) (z : KX0.Ch.Z (KX0.Ch3.c₃ (ch i))) → isEquiv (KX0.Ext.fb (KX0.Ext3.e₃ (E i)) z)
        uc₃ i = UCW.At.ucA (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (keep σ)
                    (ChG.At4.hyp3 (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₃ compC₃ compN₃ JNᴹ₃ σ) i

        -- The same at the apex faces {0,1,2}, {0,1,3}, {0,2,3} of each
        -- chain, against their own base edges.
        uc₁·012 : (i : ℕʷ) (z : CS (K4 j) (Γ₁ i) (keep σ ⊙ᵉ keep e01)) → UCat (K4 j) (Γ₁ i) (A₁ i) (keep σ ⊙ᵉ keep e01) z
        uc₁·012 i = UCW.At.ucA (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁ (keep σ ⊙ᵉ keep e01)
                        (ChG.At4.hyp012 (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₁ compC₁ compN₁ JNᴹ₁ σ) i

        uc₁·013 : (i : ℕʷ) (z : CS (K4 j) (Γ₁ i) (keep σ ⊙ᵉ keep e02)) → UCat (K4 j) (Γ₁ i) (A₁ i) (keep σ ⊙ᵉ keep e02) z
        uc₁·013 i = UCW.At.ucA (O₁ j) (H₁ j) comp₁ compC₁ compN₁ JNᴹ₁ (keep σ ⊙ᵉ keep e02)
                        (ChG.At4.hyp013 (CQCh.Sp.AtD.AtL.X₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₁ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₁ compC₁ compN₁ JNᴹ₁ σ) i

        uc₂·012 : (i : ℕʷ) (z : CS (K4 j) (Γ₂ i) (keep σ ⊙ᵉ keep e01)) → UCat (K4 j) (Γ₂ i) (A₂ i) (keep σ ⊙ᵉ keep e01) z
        uc₂·012 i = UCW.At.ucA (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂ (keep σ ⊙ᵉ keep e01)
                        (ChG.At4.hyp012 (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₂ compC₂ compN₂ JNᴹ₂ σ) i

        uc₂·013 : (i : ℕʷ) (z : CS (K4 j) (Γ₂ i) (keep σ ⊙ᵉ keep e02)) → UCat (K4 j) (Γ₂ i) (A₂ i) (keep σ ⊙ᵉ keep e02) z
        uc₂·013 i = UCW.At.ucA (O₂ j) (H₂ j) comp₂ compC₂ compN₂ JNᴹ₂ (keep σ ⊙ᵉ keep e02)
                        (ChG.At4.hyp013 (CQCh.Sp.AtD.AtL.X₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₂ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₂ compC₂ compN₂ JNᴹ₂ σ) i

        uc₃·012 : (i : ℕʷ) (z : CS (K4 j) (Γ₃ i) (keep σ ⊙ᵉ keep e01)) → UCat (K4 j) (Γ₃ i) (A₃ i) (keep σ ⊙ᵉ keep e01) z
        uc₃·012 i = UCW.At.ucA (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (keep σ ⊙ᵉ keep e01)
                        (ChG.At4.hyp012 (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₃ compC₃ compN₃ JNᴹ₃ σ) i

        uc₃·023 : (i : ℕʷ) (z : CS (K4 j) (Γ₃ i) (keep σ ⊙ᵉ keep e12)) → UCat (K4 j) (Γ₃ i) (A₃ i) (keep σ ⊙ᵉ keep e12) z
        uc₃·023 i = UCW.At.ucA (O₃ j) (H₃ j) comp₃ compC₃ compN₃ JNᴹ₃ (keep σ ⊙ᵉ keep e12)
                        (ChG.At4.hyp023 (CQCh.Sp.AtD.AtL.X₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.c₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.Hv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.mv₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lc₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lm₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.cmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.lcmp₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) (CQCh.Sp.AtD.AtL.embK₃ k n hn' X' F' φ' t p w θ nIc nIU nIT) j comp₃ compC₃ compN₃ JNᴹ₃ σ) i
