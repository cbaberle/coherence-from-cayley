{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The equation that CanonicalPoints asks for holds at a triangle of a graph
-- chain as soon as it holds when all composites agree strictly.
--
-- At a concrete triangle, the equations between composites may be stuck
-- terms, but every one of them is an outer loop.  Outer equality has no
-- nontrivial loops, so they may be replaced by reflᶠ.
--
-- At a triangle of a graph chain (Letters.Graphs.Main.GCR) the vertex moves
-- are reflᵉ, and the maps and witnesses of the edge {0,2} are the composites
-- of those of the other two edges on the nose.  What may be stuck is the
-- composite equation E = cmp σ, the letter equation L over it, the loops Q
-- and R of the categories of elements, and the path Rp built from R.  So,
-- over a face lemma Core (Graphs.Step02.Face.Core) whose 02 edge is the
-- composite:
--
--   S₃, Sm₃     the composite's graph package (witnesses μ M₁₃);
--   TS E, T0    GivenTriangles.CanonicalPoints.TlSide over the packages, the
--               1→3 one moved along a loop E (T0: unmoved, E = reflᶠ);
--   cptq, cpt   the canonical point along E and a ∫-loop (Graphs.Step02's
--               form);
--   LTy, clo    the letter equations L over E (Graphs.Step02's Face.LTy),
--               and the canonical closure K.h1L … E L Q R;
--   mvSide,     a side D over T0, with its canonical witnesses d₀r and
--   d₀, mvDq    its unique quotients, moved along E (and Q) by outer K;
--   CCT E L Q R
--               CanonicalPoints's CC for (cpt, clo) against mvSide E;
--   HTy         the same condition at reflᶠ loops: the comparison map at the
--               flat core is D's closure at the canonical witnesses;
--   ccGen       HTy → CCT E L Q R for every E, L, Q, and R: outer K on E,
--               then on L, then on the three loops and Rp;
--   At.Cmp      GivenTriangles.CanonicalPoints's Cmp at (cpt, clo), the
--               moved side and d₀, with functional 1→2 and 1→3 sides
--               (graphs) and the moved quotients, hence canPath, toC, fromC.
--
-- With ψflatA and ψflatI of CanonicalPointsReductions, HTy says that the
-- value of natM is the given closure at refl witnesses.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.GivenTriangles.ClosureCondition where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; coeᶠ)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Strict.Step02 using (module PkgS)
open import Cayley.Comparison.Model.Letters.Graphs.Step01 using (module Gr)
open import Cayley.Comparison.Model.Letters.Graphs.Step02 using (HY ; flat ; module Face)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (D23)
open import Cayley.Comparison.Cube.GivenTriangles.CanonicalPoints using (ψ ; module TlSide)

module CCF {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
           (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c)
           (mY : (i : I) (a b c : Xf i) → HY Xf Hf mf i b c → HY Xf Hf mf i a b → HY Xf Hf mf i a c)
           {i₀ i₁ i₂ : I}
           (ι₁ : Xf i₀ → Xf i₁) (G₁ : Gr.LMapG Xf Hf mf i₀ i₁ ι₁) (GY₁ : Face.LMapY Xf Hf mf mY i₀ i₁ ι₁)
           (M₁ : Face.MTy Xf Hf mf mY i₀ i₁ ι₁ G₁) (Y₁ : Face.YTy Xf Hf mf mY i₀ i₁ ι₁ G₁ GY₁ M₁)
           (ι₂ : Xf i₁ → Xf i₂) (G₂ : Gr.LMapG Xf Hf mf i₁ i₂ ι₂) (GY₂ : Face.LMapY Xf Hf mf mY i₁ i₂ ι₂)
           (M₂ : Face.MTy Xf Hf mf mY i₁ i₂ ι₂ G₂) (Y₂ : Face.YTy Xf Hf mf mY i₁ i₂ ι₂ G₂ GY₂ M₂) where

  module F = Face Xf Hf mf mY
  module GP = Gr Xf Hf mf
  module PS = PkgS Xf Hf mf
  open Pkg Xf Hf mf using (Rel ; Clo ; trSc ; trSmc)
  module K = F.Core {i₀} {i₁} {i₂} ι₁ G₁ GY₁ M₁ Y₁ ι₂ G₂ GY₂ M₂ Y₂

  ----------------------------------------------------------------------
  -- The composite 02 edge and its graph package.

  M₁₃ : F.MTy i₀ i₂ K.ι₁₃ K.G₁₃
  M₁₃ w = M₂ (F.GYs ι₁ G₁ M₁ w)

  S₃ : Rel i₀ i₂ K.ι₁₃
  S₃ = GP.GrR K.ι₁₃ K.G₁₃

  Sm₃ : Clo i₀ i₂ K.ι₁₃ S₃
  Sm₃ = GP.GrClo K.ι₁₃ K.G₁₃ (F.μ M₁₃)

  module TS (E : K.ι₁₃ ≡ᶠ K.ι₁₃) =
    TlSide ι₁ ι₂ (Hf i₀) (Hf i₁) (Hf i₂) (mf i₀) (mf i₁) (mf i₂)
           (GP.GrR ι₁ G₁) (GP.GrClo ι₁ G₁ (F.μ M₁)) (GP.GrR ι₂ G₂) (GP.GrClo ι₂ G₂ (F.μ M₂))
           (trSc E S₃) (trSmc E S₃ Sm₃)

  module T0 = TS reflᶠ

  -- The ∫-loops (Q's values) and the HY ∫-paths (R's values).
  QTy : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ b → Hf i₀ a b)) → SSet
  QTy y = _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ z → Hf i₂ x z))}
               (K.ι₁₃ (fst y) , (K.ι₁₃ (fst (snd y)) , K.G₁₃ (snd (snd y))))
               (K.ι₁₃ (fst y) , (K.ι₁₃ (fst (snd y)) , K.G₁₃ (snd (snd y))))

  w₀ : (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b) → HY Xf Hf mf i₀ a c
  w₀ a b c g f = (b , (g , (f , mf i₀ a b c g f))) , refl

  -- The canonical point along E and a ∫-loop q (Graphs.Step02's form).
  cptq : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) (a b : Xf i₀) (u : Hf i₀ a b) → QTy (a , (b , u)) → TS.CT.Tot E a b u
  cptq E a b u q = (G₁ u , refl) , ((K.G₁₃ u , coeᶠ (PS.trSc-path E S₃ u q) refl) , refl)

  module At (GY₃ : F.LMapY i₀ i₂ K.ι₁₃) (Y₃ : F.YTy i₀ i₂ K.ι₁₃ K.G₁₃ GY₃ M₁₃) where

    RTy : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ c → HY Xf Hf mf i₀ a c)) → SSet
    RTy y = _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ z → HY Xf Hf mf i₂ x z))}
                 (K.ι₁₃ (fst y) , (K.ι₁₃ (fst (snd y)) , GY₃ (snd (snd y))))
                 (K.ι₁₃ (fst y) , (K.ι₁₃ (fst (snd y)) , GY₂ (GY₁ (snd (snd y)))))

    QFam : SSet
    QFam = (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ b → Hf i₀ a b))) → QTy y

    RFam : SSet
    RFam = (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ c → HY Xf Hf mf i₀ a c))) → RTy y

    cpt : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) → QFam → (a b : Xf i₀) (u : Hf i₀ a b) → TS.CT.Tot E a b u
    cpt E Q a b u = cptq E a b u (Q (a , (b , u)))

    -- The letter equations over E (Graphs.Step02.Face.LTy at the
    -- composite).
    LTy : K.ι₁₃ ≡ᶠ K.ι₁₃ → SSet
    LTy E = F.LTy {i₀} {i₁} {i₂} ι₁ G₁ ι₂ G₂ K.ι₁₃ K.G₁₃ E

    -- The canonical closure: the face lemma's core, at the composite.
    clo : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) (L : LTy E) (Q : QFam) → RFam → TS.CT.CloTy E (cpt E Q)
    clo E L Q R = K.h1L K.ι₁₃ K.G₁₃ GY₃ M₁₃ Y₃ E L Q R

    --------------------------------------------------------------------
    -- A given side over the unmoved packages, moved along E.

    module Gv (D : T0.Side)
              (d₀r : (a b : Xf i₀) (u : Hf i₀ a b) → T0.uncZ (fst D) a b u (cptq reflᶠ a b u reflᶠ)) where

      mvSide : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) → TS.Side E
      mvSide reflᶠ = D

      Tl : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) → TS.TlT E
      Tl E = fst (mvSide E)

      Tlm : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) → TS.TlmT E (Tl E)
      Tlm E = snd (mvSide E)

      mvDq : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) → ((a b : Xf i₀) → D23 (fst D a b)) → (a b : Xf i₀) → D23 (Tl E a b)
      mvDq reflᶠ dq = dq

      d₀q : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) (a b : Xf i₀) (u : Hf i₀ a b) (q : QTy (a , (b , u)))
          → TS.uncZ E (Tl E) a b u (cptq E a b u q)
      d₀q reflᶠ a b u reflᶠ = d₀r a b u

      d₀ : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) (Q : QFam) (a b : Xf i₀) (u : Hf i₀ a b) → TS.uncZ E (Tl E) a b u (cpt E Q a b u)
      d₀ E Q a b u = d₀q E a b u (Q (a , (b , u)))

      ------------------------------------------------------------------
      -- The closure condition, and its form at reflᶠ loops.

      CCT : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) → LTy E → QFam → RFam → Set
      CCT E L Q R =
        (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b)
        → ψ (TS.uncZ E (Tl E) a c (mf i₀ a b c g f)) (cpt E Q a c (mf i₀ a b c g f)) (d₀ E Q a c (mf i₀ a b c g f))
            (TS.CT.comp E a b c (cpt E Q b c g) (cpt E Q a b f)) (clo E L Q R a b c g f)
          ≡ TS.TlmZ E (Tl E) (Tlm E) a b c (cpt E Q b c g) (cpt E Q a b f) (d₀ E Q b c g) (d₀ E Q a b f)

      HTy : Set
      HTy =
        (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b)
        → ψ (T0.uncZ (fst D) a c (mf i₀ a b c g f)) (cptq reflᶠ a c (mf i₀ a b c g f) reflᶠ) (d₀r a c (mf i₀ a b c g f))
            (T0.CT.comp a b c (cptq reflᶠ b c g reflᶠ) (cptq reflᶠ a b f reflᶠ))
            (flat (λ u → G₂ u) (F.μ M₁ a b c g f) (F.μ M₂ (ι₁ a) (ι₁ b) (ι₁ c) (G₁ g) (G₁ f))
                  (M₂ (F.GYs ι₁ G₁ M₁ (w₀ a b c g f)))
                  (F.natM ι₂ G₂ M₂ (ι₁ b) (G₁ g) (G₁ f) (G₁ (mf i₀ a b c g f)) (F.μ M₁ a b c g f)))
          ≡ T0.TlmZ (fst D) (snd D) a b c (cptq reflᶠ b c g reflᶠ) (cptq reflᶠ a b f reflᶠ) (d₀r b c g) (d₀r a b f)

      module Pf (H : HTy) where

        -- The three ∫-loops and h2's HY path: outer K.
        cc3 : (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b)
              (qg : QTy (b , (c , g))) (qf : QTy (a , (b , f))) (qh : QTy (a , (c , mf i₀ a b c g f)))
              (Rp : _≡ᶠ_ {A = HY Xf Hf mf i₂ (K.ι₁₃ a) (K.ι₁₃ c)}
                         (F.GYs K.ι₁₃ K.G₁₃ M₁₃ (w₀ a b c g f)) (F.GYs ι₂ G₂ M₂ (F.GYs ι₁ G₁ M₁ (w₀ a b c g f))))
            → ψ (T0.uncZ (fst D) a c (mf i₀ a b c g f)) (cptq reflᶠ a c (mf i₀ a b c g f) qh)
                (d₀q reflᶠ a c (mf i₀ a b c g f) qh)
                (T0.CT.comp a b c (cptq reflᶠ b c g qg) (cptq reflᶠ a b f qf)) (K.h3 M₁₃ a b c g f qg qf qh Rp)
              ≡ T0.TlmZ (fst D) (snd D) a b c (cptq reflᶠ b c g qg) (cptq reflᶠ a b f qf)
                        (d₀q reflᶠ b c g qg) (d₀q reflᶠ a b f qf)
        cc3 a b c g f reflᶠ reflᶠ reflᶠ reflᶠ = H a b c g f

        -- h1's funextᴺ equation Geq: outer K.
        cc2 : (Q : QFam) (R : RFam)
              (Geq : _≡ᶠ_ {A = (a b : Xf i₀) → Hf i₀ a b → Hf i₂ (K.ι₁₃ a) (K.ι₁₃ b)}
                          (λ a b u → K.G₁₃ u) (λ a b u → K.G₁₃ u))
              (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b)
            → ψ (T0.uncZ (fst D) a c (mf i₀ a b c g f)) (cpt reflᶠ Q a c (mf i₀ a b c g f)) (d₀ reflᶠ Q a c (mf i₀ a b c g f))
                (T0.CT.comp a b c (cpt reflᶠ Q b c g) (cpt reflᶠ Q a b f))
                (K.h2 (λ a b u → K.G₁₃ u) Geq GY₃ M₁₃ Y₃ Q R a b c g f)
              ≡ T0.TlmZ (fst D) (snd D) a b c (cpt reflᶠ Q b c g) (cpt reflᶠ Q a b f) (d₀ reflᶠ Q b c g) (d₀ reflᶠ Q a b f)
        cc2 Q R reflᶠ a b c g f =
          cc3 a b c g f (Q (b , (c , g))) (Q (a , (b , f))) (Q (a , (c , mf i₀ a b c g f))) _

        -- The composite equation E: outer K; the letter equation L is
        -- h2's Geq (outer K in cc2).
        ccGen : (E : K.ι₁₃ ≡ᶠ K.ι₁₃) (L : LTy E) (Q : QFam) (R : RFam) → CCT E L Q R
        ccGen reflᶠ L Q R a b c g f = cc2 Q R L a b c g f

      ------------------------------------------------------------------
      -- GivenTriangles.CanonicalPoints's comparison at (cpt, clo): toC and fromC.

      module Cmp (E : K.ι₁₃ ≡ᶠ K.ι₁₃) (L : LTy E) (Q : QFam) (R : RFam) (dq : (a b : Xf i₀) → D23 (fst D a b)) =
        TS.Can.Cmp E (cpt E Q) (clo E L Q R) (Tl E) (Tlm E) (d₀ E Q)
                   (GP.funGr ι₁ G₁) (GP.funR-trSc E S₃ (GP.funGr K.ι₁₃ K.G₁₃)) (mvDq E dq)
