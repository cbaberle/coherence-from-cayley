{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For three composition-preserving maps of graphs that form a triangle, the
-- canonical points of the ternary relation are closed under composition.
--
-- The difficulty is that the maps preserve composition only up to given
-- paths, and the paths of the three maps must be compared.
--
-- The composite graph HY (composable pairs with a composite and a path
-- h ≡ m g f) carries the preservation witnesses of a letter map as an
-- ordinary letter map: GY (b , g , f , h , p) = (ι b , G g , G f , G h ,
-- M (b , g , f , h , p)).  Over HY the coherence of the witnesses
-- along a 2-face is the ∫-composite equation of the HY chain, which
-- Strict.Step03.SD supplies for every letter chain.
--
--   HY₀, HY        the composite graph of a graph with composition;
--   MTy, GYs, μ    a witness family over HY, the standard letter map
--                  of HY built from it, and the preservation witness
--                  μ M a b c g f := M (b , g , f , m g f , refl);
--   flat           the closure of the canonical points in flat form;
--   natM           M (… , h , p) ≡ ap G p ∙ M (… , m g f , refl) (J);
--   sndK3          the third component of an outer path between
--                  triples with equal first components (outer K);
--   Face.LTy(M)    the letter equation's type over the object
--                  equation E (and the six moves), by J on E (and the
--                  moves): G₀₂ ≡ᶠ G₁₂ ∘ G₀₁ once E is reflᶠ;
--   Face.clo       the face lemma: for three edges moved to the
--                  vertices of a 2-face along six outer paths, a
--                  composite equation E of the object maps, a letter
--                  equation L over E, the ∫-composite equations Q
--                  (graph) and R (HY), and standard forms Y of the HY
--                  letter maps, the canonical points of the graph
--                  packages with witnesses μ M are closed under
--                  composition (Graphs.Step01.CanTri.CloTy).  Proof: J on
--                  the six paths and on E (Core.h1L); then J on L; the
--                  HY equation at the composite point
--                  (b , g , f , m g f , refl) by J; the remaining loops
--                  by outer K; natM and flat.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Graphs.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg)
open import Cayley.Comparison.Model.Letters.Strict.Step02 using (module PkgS)
open import Cayley.Comparison.Model.Letters.Graphs.Step01 using (module Gr ; module CanTri)

------------------------------------------------------------------------
-- The composite graph.

HY₀ : (A : Set) (HA : A → A → Set) (mA : (a b c : A) → HA b c → HA a b → HA a c) → A → A → Set
HY₀ A HA mA a c = Σ (Σ A (λ b → Σ (HA b c) (λ _ → Σ (HA a b) (λ _ → HA a c))))
                    (λ q → snd (snd (snd q)) ≡ mA a (fst q) c (fst (snd q)) (fst (snd (snd q))))

HY : {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
     (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) (i : I) → Xf i → Xf i → Set
HY Xf Hf mf i = HY₀ (Xf i) (Hf i) (mf i)

------------------------------------------------------------------------
-- Generic path lemmas.

flat : {B₁ B₃ : Set} (F : B₁ → B₃) {x₁ y₁ : B₁} {y₃ : B₃} (μ₁ : x₁ ≡ y₁) (μ₂ : F y₁ ≡ y₃) (μ₃ : F x₁ ≡ y₃)
     → μ₃ ≡ ap F μ₁ ∙ μ₂
     → _≡_ {A = Σ (Σ B₁ (λ u₁ → x₁ ≡ u₁)) (λ w₁ → Σ (Σ B₃ (λ u₂ → F x₁ ≡ u₂)) (λ w₃ → F (fst w₁) ≡ fst w₃))}
           ((y₁ , μ₁) , ((y₃ , μ₃) , μ₂)) ((x₁ , refl) , ((F x₁ , refl) , refl))
flat F refl refl .refl refl = refl

sndK3 : {A : Set} {B : A → A → Set} {x y : A} {z z' : B x y}
      → _≡ᶠ_ {A = Σ A (λ x' → Σ A (λ y' → B x' y'))} (x , (y , z)) (x , (y , z')) → z ≡ᶠ z'
sndK3 reflᶠ = reflᶠ

------------------------------------------------------------------------
-- The face lemma.

module Face {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
            (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c)
            (mY : (i : I) (a b c : Xf i) → HY Xf Hf mf i b c → HY Xf Hf mf i a b → HY Xf Hf mf i a c) where

  open Pkg Xf Hf mf
  module PS = PkgS Xf Hf mf
  module PY = PkgS Xf (HY Xf Hf mf) mY
  module GP = Gr Xf Hf mf

  LMapY : (k k' : I) → (Xf k → Xf k') → Set
  LMapY k k' ι = {a c : Xf k} → HY Xf Hf mf k a c → HY Xf Hf mf k' (ι a) (ι c)

  MTy : (k k' : I) (ι : Xf k → Xf k') → GP.LMapG k k' ι → Set
  MTy k k' ι G = {a c : Xf k} (w : HY Xf Hf mf k a c)
               → G (snd (snd (snd (fst w))))
                 ≡ mf k' (ι a) (ι (fst (fst w))) (ι c) (G (fst (snd (fst w)))) (G (fst (snd (snd (fst w)))))

  GYs : {k k' : I} (ι : Xf k → Xf k') (G : GP.LMapG k k' ι) → MTy k k' ι G → LMapY k k' ι
  GYs ι G M w = (ι (fst (fst w)) , (G (fst (snd (fst w))) , (G (fst (snd (snd (fst w)))) , G (snd (snd (snd (fst w))))))) , M w

  YTy : (k k' : I) (ι : Xf k → Xf k') (G : GP.LMapG k k' ι) → LMapY k k' ι → MTy k k' ι G → SSet
  YTy k k' ι G GY M = {a c : Xf k} (w : HY Xf Hf mf k a c) → GY w ≡ᶠ GYs ι G M w

  μ : {k k' : I} {ι : Xf k → Xf k'} {G : GP.LMapG k k' ι} → MTy k k' ι G → GP.MuTy ι G
  μ {k} M a b c g f = M {a} {c} ((b , (g , (f , mf k a b c g f))) , refl)

  -- An edge's ∫-maps, moved to the face's vertices.
  ∫ι : {i i' k k' : I} (p₀ : i ≡ᵉ k) (p₁ : i' ≡ᵉ k') (ι : Xf k → Xf k') (G : GP.LMapG k k' ι)
     → Σ (Xf i) (λ a → Σ (Xf i) (λ b → Hf i a b)) → Σ (Xf i') (λ a → Σ (Xf i') (λ b → Hf i' a b))
  ∫ι p₀ p₁ ι G w = trι p₀ p₁ ι (fst w) , (trι p₀ p₁ ι (fst (snd w)) , PS.trGm p₀ p₁ ι G (snd (snd w)))

  ∫ιY : {i i' k k' : I} (p₀ : i ≡ᵉ k) (p₁ : i' ≡ᵉ k') (ι : Xf k → Xf k') (GY : LMapY k k' ι)
      → Σ (Xf i) (λ a → Σ (Xf i) (λ b → HY Xf Hf mf i a b)) → Σ (Xf i') (λ a → Σ (Xf i') (λ b → HY Xf Hf mf i' a b))
  ∫ιY p₀ p₁ ι GY w = trι p₀ p₁ ι (fst w) , (trι p₀ p₁ ι (fst (snd w)) , PY.trGm p₀ p₁ ι GY (snd (snd w)))

  -- M at any path component, from M at refl.
  natM : {k k' : I} (ι : Xf k → Xf k') (G : GP.LMapG k k' ι) (M : MTy k k' ι G) {a c : Xf k}
         (b : Xf k) (g : Hf k b c) (f : Hf k a b) (h : Hf k a c) (p : h ≡ mf k a b c g f)
       → M ((b , (g , (f , h))) , p) ≡ ap G p ∙ M ((b , (g , (f , mf k a b c g f))) , refl)
  natM ι G M b g f .(mf _ _ b _ g f) refl = refl

  module _ {i₀ i₁ i₂ : I} where

    --------------------------------------------------------------------
    -- The letter equation's type, over the object equation E (J on E):
    -- G₀₂ ≡ᶠ G₁₂ ∘ G₀₁ once E is reflᶠ.

    LTy : (ι₁ : Xf i₀ → Xf i₁) (G₁ : GP.LMapG i₀ i₁ ι₁) (ι₂ : Xf i₁ → Xf i₂) (G₂ : GP.LMapG i₁ i₂ ι₂)
          (ι₃ : Xf i₀ → Xf i₂) (G₃ : GP.LMapG i₀ i₂ ι₃) → ι₃ ≡ᶠ (λ a → ι₂ (ι₁ a)) → SSet
    LTy ι₁ G₁ ι₂ G₂ _ G₃ reflᶠ =
      _≡ᶠ_ {A = (a b : Xf i₀) → Hf i₀ a b → Hf i₂ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))} (λ a b u → G₃ u) (λ a b u → G₂ (G₁ u))

    --------------------------------------------------------------------
    -- After the moves and the object equation: the edges 01, 12 fixed.

    module Core (ι₁ : Xf i₀ → Xf i₁) (G₁ : GP.LMapG i₀ i₁ ι₁) (GY₁ : LMapY i₀ i₁ ι₁) (M₁ : MTy i₀ i₁ ι₁ G₁)
                (Y₁ : YTy i₀ i₁ ι₁ G₁ GY₁ M₁)
                (ι₂ : Xf i₁ → Xf i₂) (G₂ : GP.LMapG i₁ i₂ ι₂) (GY₂ : LMapY i₁ i₂ ι₂) (M₂ : MTy i₁ i₂ ι₂ G₂)
                (Y₂ : YTy i₁ i₂ ι₂ G₂ GY₂ M₂) where

      ι₁₃ : Xf i₀ → Xf i₂
      ι₁₃ a = ι₂ (ι₁ a)

      G₁₃ : GP.LMapG i₀ i₂ ι₁₃
      G₁₃ u = G₂ (G₁ u)

      module CT (M₃ : MTy i₀ i₂ ι₁₃ G₁₃) =
        CanTri ι₁ ι₂ (Hf i₀) (Hf i₁) (Hf i₂) (mf i₀) (mf i₁) (mf i₂)
               (GP.GrR ι₁ G₁) (GP.GrClo ι₁ G₁ (μ M₁)) (GP.GrR ι₂ G₂) (GP.GrClo ι₂ G₂ (μ M₂))
               (GP.GrR ι₁₃ G₁₃) (GP.GrClo ι₁₃ G₁₃ (μ M₃))

      -- The canonical point, along any ∫-loop Qu.
      cptQ : (M₃ : MTy i₀ i₂ ι₁₃ G₁₃) (a b : Xf i₀) (u : Hf i₀ a b)
           → _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → Hf i₂ x y))} (ι₁₃ a , (ι₁₃ b , G₁₃ u)) (ι₁₃ a , (ι₁₃ b , G₁₃ u))
           → CT.Tot M₃ a b u
      cptQ M₃ a b u Qu = (G₁ u , refl) , ((G₁₃ u , coeᶠ (PS.trSc-path reflᶠ (GP.GrR ι₁₃ G₁₃) u Qu) refl) , refl)

      -- The flat core: J on the HY equation at the composite point.
      core2 : (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b)
              (μ₀₂ : G₁₃ (mf i₀ a b c g f) ≡ mf i₂ (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) (G₁₃ g) (G₁₃ f))
            → _≡ᶠ_ {A = HY Xf Hf mf i₂ (ι₁₃ a) (ι₁₃ c)}
                   ((ι₁₃ b , (G₁₃ g , (G₁₃ f , G₁₃ (mf i₀ a b c g f)))) , μ₀₂)
                   (GYs ι₂ G₂ M₂ (GYs ι₁ G₁ M₁ ((b , (g , (f , mf i₀ a b c g f))) , refl)))
            → _≡_ {A = Σ (Σ (Hf i₁ (ι₁ a) (ι₁ c)) (λ u₁ → G₁ (mf i₀ a b c g f) ≡ u₁))
                         (λ w₁ → Σ (Σ (Hf i₂ (ι₁₃ a) (ι₁₃ c)) (λ u₂ → G₁₃ (mf i₀ a b c g f) ≡ u₂))
                                   (λ w₃ → G₂ (fst w₁) ≡ fst w₃))}
                  ((mf i₁ (ι₁ a) (ι₁ b) (ι₁ c) (G₁ g) (G₁ f) , μ M₁ a b c g f) ,
                   ((mf i₂ (ι₁₃ a) (ι₁₃ b) (ι₁₃ c) (G₁₃ g) (G₁₃ f) , μ₀₂) ,
                    μ M₂ (ι₁ a) (ι₁ b) (ι₁ c) (G₁ g) (G₁ f)))
                  ((G₁ (mf i₀ a b c g f) , refl) , ((G₁₃ (mf i₀ a b c g f) , refl) , refl))
      core2 a b c g f _ reflᶠ =
        flat (λ u → G₂ u) (μ M₁ a b c g f) (μ M₂ (ι₁ a) (ι₁ b) (ι₁ c) (G₁ g) (G₁ f))
             (M₂ (GYs ι₁ G₁ M₁ ((b , (g , (f , mf i₀ a b c g f))) , refl)))
             (natM ι₂ G₂ M₂ (ι₁ b) (G₁ g) (G₁ f) (G₁ (mf i₀ a b c g f)) (μ M₁ a b c g f))

      -- The ∫-loops of the three letters: outer K.
      h3 : (M₃ : MTy i₀ i₂ ι₁₃ G₁₃) (a b c : Xf i₀) (g : Hf i₀ b c) (f : Hf i₀ a b)
           (Qg : _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → Hf i₂ x y))} (ι₁₃ b , (ι₁₃ c , G₁₃ g)) (ι₁₃ b , (ι₁₃ c , G₁₃ g)))
           (Qf : _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → Hf i₂ x y))} (ι₁₃ a , (ι₁₃ b , G₁₃ f)) (ι₁₃ a , (ι₁₃ b , G₁₃ f)))
           (Qh : _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → Hf i₂ x y))}
                      (ι₁₃ a , (ι₁₃ c , G₁₃ (mf i₀ a b c g f))) (ι₁₃ a , (ι₁₃ c , G₁₃ (mf i₀ a b c g f))))
         → _≡ᶠ_ {A = HY Xf Hf mf i₂ (ι₁₃ a) (ι₁₃ c)}
                (GYs ι₁₃ G₁₃ M₃ ((b , (g , (f , mf i₀ a b c g f))) , refl))
                (GYs ι₂ G₂ M₂ (GYs ι₁ G₁ M₁ ((b , (g , (f , mf i₀ a b c g f))) , refl)))
         → CT.comp M₃ a b c (cptQ M₃ b c g Qg) (cptQ M₃ a b f Qf) ≡ cptQ M₃ a c (mf i₀ a b c g f) Qh
      h3 M₃ a b c g f reflᶠ reflᶠ reflᶠ Rp = core2 a b c g f (μ M₃ a b c g f) Rp

      -- G₀₂ ≡ᶠ G₁₂ ∘ G₀₁: J.
      h2 : (G₃ : (a b : Xf i₀) → Hf i₀ a b → Hf i₂ (ι₁₃ a) (ι₁₃ b)) (Geq : G₃ ≡ᶠ (λ a b u → G₁₃ u))
           (GY₃ : LMapY i₀ i₂ ι₁₃) (M₃ : MTy i₀ i₂ ι₁₃ (λ {a} {b} → G₃ a b))
           (Y₃ : YTy i₀ i₂ ι₁₃ (λ {a} {b} → G₃ a b) GY₃ M₃)
           (Q : (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ b → Hf i₀ a b)))
              → _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → Hf i₂ x y))}
                     (ι₁₃ (fst y) , (ι₁₃ (fst (snd y)) , G₃ (fst y) (fst (snd y)) (snd (snd y))))
                     (ι₁₃ (fst y) , (ι₁₃ (fst (snd y)) , G₁₃ (snd (snd y)))))
           (R : (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ c → HY Xf Hf mf i₀ a c)))
              → _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → HY Xf Hf mf i₂ x y))}
                     (ι₁₃ (fst y) , (ι₁₃ (fst (snd y)) , GY₃ (snd (snd y))))
                     (ι₁₃ (fst y) , (ι₁₃ (fst (snd y)) , GY₂ (GY₁ (snd (snd y))))))
         → CanTri.CloTy ι₁ ι₂ (Hf i₀) (Hf i₁) (Hf i₂) (mf i₀) (mf i₁) (mf i₂)
             (GP.GrR ι₁ G₁) (GP.GrClo ι₁ G₁ (μ M₁)) (GP.GrR ι₂ G₂) (GP.GrClo ι₂ G₂ (μ M₂))
             (GP.GrR ι₁₃ (λ {a} {b} → G₃ a b)) (GP.GrClo ι₁₃ (λ {a} {b} → G₃ a b) (μ M₃))
             (λ a b u → (G₁ u , refl) ,
                        ((G₁₃ u , coeᶠ (PS.trSc-path reflᶠ (GP.GrR ι₁₃ (λ {a} {b} → G₃ a b)) u (Q (a , (b , u)))) refl) , refl))
      h2 _ reflᶠ GY₃ M₃ Y₃ Q R a b c g f =
        h3 M₃ a b c g f (Q (b , (c , g))) (Q (a , (b , f))) (Q (a , (c , mf i₀ a b c g f)))
           (   symᶠ (Y₃ w)
            ∙ᶠ sndK3 {B = HY Xf Hf mf i₂} (R (a , (c , w)))
            ∙ᶠ apᶠ (λ z → GY₂ z) (Y₁ w)
            ∙ᶠ Y₂ (GYs ι₁ G₁ M₁ w))
        where
          w : HY Xf Hf mf i₀ a c
          w = (b , (g , (f , mf i₀ a b c g f))) , refl

      -- The object equation: J; the letter equation an input.
      h1L : (ι₃ : Xf i₀ → Xf i₂) (G₃ : GP.LMapG i₀ i₂ ι₃) (GY₃ : LMapY i₀ i₂ ι₃) (M₃ : MTy i₀ i₂ ι₃ G₃)
            (Y₃ : YTy i₀ i₂ ι₃ G₃ GY₃ M₃) (E : ι₃ ≡ᶠ ι₁₃) (L : LTy ι₁ G₁ ι₂ G₂ ι₃ G₃ E)
            (Q : (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ b → Hf i₀ a b)))
               → _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → Hf i₂ x y))}
                      (ι₃ (fst y) , (ι₃ (fst (snd y)) , G₃ (snd (snd y))))
                      (ι₁₃ (fst y) , (ι₁₃ (fst (snd y)) , G₁₃ (snd (snd y)))))
            (R : (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ c → HY Xf Hf mf i₀ a c)))
               → _≡ᶠ_ {A = Σ (Xf i₂) (λ x → Σ (Xf i₂) (λ y → HY Xf Hf mf i₂ x y))}
                      (ι₃ (fst y) , (ι₃ (fst (snd y)) , GY₃ (snd (snd y))))
                      (ι₁₃ (fst y) , (ι₁₃ (fst (snd y)) , GY₂ (GY₁ (snd (snd y))))))
          → CanTri.CloTy ι₁ ι₂ (Hf i₀) (Hf i₁) (Hf i₂) (mf i₀) (mf i₁) (mf i₂)
              (GP.GrR ι₁ G₁) (GP.GrClo ι₁ G₁ (μ M₁)) (GP.GrR ι₂ G₂) (GP.GrClo ι₂ G₂ (μ M₂))
              (trSc E (GP.GrR ι₃ G₃)) (trSmc E (GP.GrR ι₃ G₃) (GP.GrClo ι₃ G₃ (μ M₃)))
              (λ a b u → (G₁ u , refl) ,
                         ((G₁₃ u , coeᶠ (PS.trSc-path E (GP.GrR ι₃ G₃) u (Q (a , (b , u)))) refl) , refl))
      h1L _ G₃ GY₃ M₃ Y₃ reflᶠ L Q R = h2 (λ a b u → G₃ u) L GY₃ M₃ Y₃ Q R

    --------------------------------------------------------------------
    -- The letter equation's type and default, with the six moves.

    LTyM : {k₀ k₁ l₀ l₁ n₀ n₁ : I}
           (p₀ : i₀ ≡ᵉ k₀) (p₁ : i₁ ≡ᵉ k₁) (q₀ : i₁ ≡ᵉ l₀) (q₁ : i₂ ≡ᵉ l₁) (r₀ : i₀ ≡ᵉ n₀) (r₁ : i₂ ≡ᵉ n₁)
           (ι₁ : Xf k₀ → Xf k₁) (G₁ : GP.LMapG k₀ k₁ ι₁) (ι₂ : Xf l₀ → Xf l₁) (G₂ : GP.LMapG l₀ l₁ ι₂)
           (ι₃ : Xf n₀ → Xf n₁) (G₃ : GP.LMapG n₀ n₁ ι₃)
           (E : trι r₀ r₁ ι₃ ≡ᶠ (λ a → trι q₀ q₁ ι₂ (trι p₀ p₁ ι₁ a))) → SSet
    LTyM reflᵉ reflᵉ reflᵉ reflᵉ reflᵉ reflᵉ ι₁ G₁ ι₂ G₂ ι₃ G₃ E = LTy ι₁ G₁ ι₂ G₂ ι₃ G₃ E

    --------------------------------------------------------------------
    -- The face lemma.

    clo : {k₀ k₁ l₀ l₁ n₀ n₁ : I}
          (p₀ : i₀ ≡ᵉ k₀) (p₁ : i₁ ≡ᵉ k₁) (q₀ : i₁ ≡ᵉ l₀) (q₁ : i₂ ≡ᵉ l₁) (r₀ : i₀ ≡ᵉ n₀) (r₁ : i₂ ≡ᵉ n₁)
          (ι₁ : Xf k₀ → Xf k₁) (G₁ : GP.LMapG k₀ k₁ ι₁) (GY₁ : LMapY k₀ k₁ ι₁) (M₁ : MTy k₀ k₁ ι₁ G₁)
          (Y₁ : YTy k₀ k₁ ι₁ G₁ GY₁ M₁)
          (ι₂ : Xf l₀ → Xf l₁) (G₂ : GP.LMapG l₀ l₁ ι₂) (GY₂ : LMapY l₀ l₁ ι₂) (M₂ : MTy l₀ l₁ ι₂ G₂)
          (Y₂ : YTy l₀ l₁ ι₂ G₂ GY₂ M₂)
          (ι₃ : Xf n₀ → Xf n₁) (G₃ : GP.LMapG n₀ n₁ ι₃) (GY₃ : LMapY n₀ n₁ ι₃) (M₃ : MTy n₀ n₁ ι₃ G₃)
          (Y₃ : YTy n₀ n₁ ι₃ G₃ GY₃ M₃)
          (E : trι r₀ r₁ ι₃ ≡ᶠ (λ a → trι q₀ q₁ ι₂ (trι p₀ p₁ ι₁ a)))
          (L : LTyM p₀ p₁ q₀ q₁ r₀ r₁ ι₁ G₁ ι₂ G₂ ι₃ G₃ E)
          (Q : (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ b → Hf i₀ a b))) → ∫ι r₀ r₁ ι₃ G₃ y ≡ᶠ ∫ι q₀ q₁ ι₂ G₂ (∫ι p₀ p₁ ι₁ G₁ y))
          (R : (y : Σ (Xf i₀) (λ a → Σ (Xf i₀) (λ c → HY Xf Hf mf i₀ a c)))
             → ∫ιY r₀ r₁ ι₃ GY₃ y ≡ᶠ ∫ιY q₀ q₁ ι₂ GY₂ (∫ιY p₀ p₁ ι₁ GY₁ y))
        → CanTri.CloTy (trι p₀ p₁ ι₁) (trι q₀ q₁ ι₂) (Hf i₀) (Hf i₁) (Hf i₂) (mf i₀) (mf i₁) (mf i₂)
            (trS p₀ p₁ ι₁ (GP.GrR ι₁ G₁)) (trSm p₀ p₁ ι₁ (GP.GrR ι₁ G₁) (GP.GrClo ι₁ G₁ (μ M₁)))
            (trS q₀ q₁ ι₂ (GP.GrR ι₂ G₂)) (trSm q₀ q₁ ι₂ (GP.GrR ι₂ G₂) (GP.GrClo ι₂ G₂ (μ M₂)))
            (trSc E (trS r₀ r₁ ι₃ (GP.GrR ι₃ G₃)))
            (trSmc E (trS r₀ r₁ ι₃ (GP.GrR ι₃ G₃)) (trSm r₀ r₁ ι₃ (GP.GrR ι₃ G₃) (GP.GrClo ι₃ G₃ (μ M₃))))
            (λ a b u →
               (PS.trGm p₀ p₁ ι₁ G₁ u , PS.trê p₀ p₁ ι₁ G₁ (GP.GrR ι₁ G₁) (λ a' b' u' → refl) a b u) ,
               ((PS.trGm q₀ q₁ ι₂ G₂ (PS.trGm p₀ p₁ ι₁ G₁ u) ,
                 coeᶠ (PS.trSc-path E (trS r₀ r₁ ι₃ (GP.GrR ι₃ G₃)) u (Q (a , (b , u))))
                      (PS.trê r₀ r₁ ι₃ G₃ (GP.GrR ι₃ G₃) (λ a' b' u' → refl) a b u)) ,
                PS.trê q₀ q₁ ι₂ G₂ (GP.GrR ι₂ G₂) (λ a' b' u' → refl) (trι p₀ p₁ ι₁ a) (trι p₀ p₁ ι₁ b) (PS.trGm p₀ p₁ ι₁ G₁ u)))
    clo reflᵉ reflᵉ reflᵉ reflᵉ reflᵉ reflᵉ ι₁ G₁ GY₁ M₁ Y₁ ι₂ G₂ GY₂ M₂ Y₂ ι₃ G₃ GY₃ M₃ Y₃ E L Q R =
      Core.h1L ι₁ G₁ GY₁ M₁ Y₁ ι₂ G₂ GY₂ M₂ Y₂ ι₃ G₃ GY₃ M₃ Y₃ E L Q R
