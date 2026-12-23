{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The graph of a map of arrows as a relation on an edge, and the ternary
-- relation that holds at one chosen point; both are functional.
--
-- Contractibility:
--   ctr-fib      a family over a contractible base whose total is
--                contractible has contractible fibres;
--   fibC         in Σ x : A₁. Σ y : A₃. P x y with A₁, A₃ contractible,
--                the fibre of p ↦ (x , y , p) over any point is
--                contractible.
--
-- Gr (over Pkg's Xf, Hf, mf):
--   GrR, GrClo   the graph package of a letter map G (S a b u u' :=
--                G u ≡ u'), closed under composition by a preservation
--                witness μ (MuTy);
--   funGr        a graph is functional (FunS);
--   embGr        its second projection is an embedding when G is;
--   funR-trS,    functionality survives Nerve.Coercions's moves along outer
--   funR-trSc    paths of vertices and of maps.
--
-- CanTri (over HomT's triangle parameters, as Nerve.Coercions.TlmTy):
--   Tot          the triangle data over a first letter u₀, ordered
--                ((u₁ , s₁₂) , ((u₂ , s₁₃) , s₂₃));
--   comp         its componentwise composite (m's and Sm's);
--   TlC cpt      the ternary relation "is the canonical point cpt u₀";
--   TlmC         TlC's closure (TlmTy) from closure of cpt under
--                composition (CloTy), by J;
--   TriFunC      TriFun for TlC, from functionality of S₁ and S₁₃
--                (fibC).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Graphs.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions using (isProp→isSet)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (isEmb)
open import Cayley.Comparison.Model.Uniqueness.Step02 using (equiv→emb ; emb-htpy ; emb-∘)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Nerve.Coercions using (module Pkg ; TlmTy)

------------------------------------------------------------------------
-- Contractibility.

ctr-fib : {A : Set} (B : A → Set) → isContr A → isContr (Σ A B) → (a : A) → isContr (B a)
ctr-fib {A} B cA ((a₀ , b₀) , h) a =
  tr B (pA a₀ a) b₀ ,
  λ b → ap (λ q → tr B q b₀) (isProp→isSet pA (pA a₀ a) (ap fst (h (a , b)))) ∙ trF (h (a , b))
  where
    pA : isProp A
    pA = isContr→isProp cA

    trF : {u v : Σ A B} (q : u ≡ v) → tr B (ap fst q) (snd u) ≡ snd v
    trF refl = refl

×-contr : {A B : Set} → isContr A → isContr B → isContr (A × B)
×-contr (a , ha) (b , hb) = (a , b) , λ w → ×-path (ha (fst w)) (hb (snd w))

fibC : {A₁ A₃ : Set} (P : A₁ → A₃ → Set) → isContr A₁ → isContr A₃
     → (c : Σ A₁ (λ x → Σ A₃ (λ y → P x y))) (x : A₁) (y : A₃)
     → isContr (Σ (P x y) (λ p → (x , (y , p)) ≡ c))
fibC {A₁} {A₃} P c₁ c₃ c x y =
  ctr-fib (λ (w : A₁ × A₃) → Σ (P (fst w) (snd w)) (λ p → (fst w , (snd w , p)) ≡ c))
          (×-contr c₁ c₃) (((fst c , fst (snd c)) , (snd (snd c) , refl)) , tot c) (x , y)
  where
    tot : (c' : Σ A₁ (λ x' → Σ A₃ (λ y' → P x' y')))
          (w : Σ (A₁ × A₃) (λ w → Σ (P (fst w) (snd w)) (λ p → (fst w , (snd w , p)) ≡ c')))
        → ((fst c' , fst (snd c')) , (snd (snd c') , refl)) ≡ w
    tot .(x' , (y' , p)) ((x' , y') , (p , refl)) = refl

------------------------------------------------------------------------
-- Graph packages.

module Gr {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
          (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where

  open Pkg Xf Hf mf

  LMapG : (i j : I) → (Xf i → Xf j) → Set
  LMapG i j ι = {a b : Xf i} → Hf i a b → Hf j (ι a) (ι b)

  GrR : {i j : I} (ι : Xf i → Xf j) → LMapG i j ι → Rel i j ι
  GrR ι G a b u u' = G u ≡ u'

  MuTy : {i j : I} (ι : Xf i → Xf j) → LMapG i j ι → Set
  MuTy {i} {j} ι G = (a b c : Xf i) (g : Hf i b c) (f : Hf i a b) → G (mf i a b c g f) ≡ mf j (ι a) (ι b) (ι c) (G g) (G f)

  GrClo : {i j : I} (ι : Xf i → Xf j) (G : LMapG i j ι) → MuTy ι G → Clo i j ι (GrR ι G)
  GrClo ι G μ a b c {g'} {_} {f'} {_} refl refl = μ a b c g' f'

  FunR : {i j : I} (ι : Xf i → Xf j) → Rel i j ι → Set
  FunR {i} {j} ι S = (a b : Xf i) (u₀ : Hf i a b) → isContr (Σ (Hf j (ι a) (ι b)) (S a b u₀))

  funGr : {i j : I} (ι : Xf i → Xf j) (G : LMapG i j ι) → FunR ι (GrR ι G)
  funGr ι G a b u₀ = singl-contr (G u₀)

  funR-trS : {i i' j j' : I} (e₀ : i' ≡ᵉ i) (e₁ : j' ≡ᵉ j) (ι : Xf i → Xf j) (S : Rel i j ι)
           → FunR ι S → FunR (trι e₀ e₁ ι) (trS e₀ e₁ ι S)
  funR-trS reflᵉ reflᵉ ι S h = h

  funR-trSc : {i j : I} {ι ι' : Xf i → Xf j} (E : ι ≡ᶠ ι') (S : Rel i j ι) → FunR ι S → FunR ι' (trSc E S)
  funR-trSc reflᶠ S h = h

  embGr : {i j : I} (ι : Xf i → Xf j) (G : LMapG i j ι) (a b : Xf i) → isEmb (λ (u : Hf i a b) → G u)
        → isEmb (λ (w : Σ (Hf i a b) (λ u₀ → Σ (Hf j (ι a) (ι b)) (λ u₁ → GrR ι G a b u₀ u₁))) → fst (snd w))
  embGr {i} {j} ι G a b eG =
    emb-htpy (λ w → fst (snd w)) (λ w → G (fst w)) (λ w → sym (snd (snd w)))
             (emb-∘ fst (λ u → G u) (equiv→emb fst (qinv→isEquiv (λ u → u , (G u , refl)) sec (λ u → refl))) eG)
    where
      sec : (w : Σ (Hf i a b) (λ u₀ → Σ (Hf j (ι a) (ι b)) (λ u₁ → G u₀ ≡ u₁))) → (fst w , (G (fst w) , refl)) ≡ w
      sec (u , (.(G u) , refl)) = refl

------------------------------------------------------------------------
-- Canonical triangle witnesses.

module CanTri {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
       (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
       (m₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (m₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
       (m₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
       (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
       (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
            → S₁ b c g' g → S₁ a b f' f → S₁ a c (m₁ a b c g' f') (m₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
       (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
       (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
            → S₂ b c g' g → S₂ a b f' f → S₂ a c (m₂ a b c g' f') (m₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
       (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
       (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
             → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (m₁ a b c g' f') (m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f)) where

  Tot : (a b : Ob₁) → H₁ a b → Set
  Tot a b u₀ = Σ (Σ (H₂ (ι₁ a) (ι₁ b)) (S₁ a b u₀))
                 (λ w₁ → Σ (Σ (H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))) (S₁₃ a b u₀)) (λ w₃ → S₂ (ι₁ a) (ι₁ b) (fst w₁) (fst w₃)))

  comp : (a b c : Ob₁) {g : H₁ b c} {f : H₁ a b} → Tot b c g → Tot a b f → Tot a c (m₁ a b c g f)
  comp a b c zg zf =
    (m₂ (ι₁ a) (ι₁ b) (ι₁ c) (fst (fst zg)) (fst (fst zf)) , Sm₁ a b c (snd (fst zg)) (snd (fst zf))) ,
    ((m₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) (fst (fst (snd zg))) (fst (fst (snd zf))) ,
      Sm₁₃ a b c (snd (fst (snd zg))) (snd (fst (snd zf)))) ,
     Sm₂ (ι₁ a) (ι₁ b) (ι₁ c) (snd (snd zg)) (snd (snd zf)))

  module _ (cpt : (a b : Ob₁) (u₀ : H₁ a b) → Tot a b u₀) where

    TlC : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b)
    TlC a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃ = ((u₁ , s₁₂) , ((u₂ , s₁₃) , s₂₃)) ≡ cpt a b u₀

    CloTy : Set
    CloTy = (a b c : Ob₁) (g : H₁ b c) (f : H₁ a b) → comp a b c (cpt b c g) (cpt a b f) ≡ cpt a c (m₁ a b c g f)

    TlmC : CloTy → TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ TlC
    TlmC clo a b c {g₁} {g₂} {g₃} {f₁} {f₂} {f₃} {g₁₂} {g₂₃} {g₁₃} {f₁₂} {f₂₃} {f₁₃} hg hf =
      hlp ((g₂ , g₁₂) , ((g₃ , g₁₃) , g₂₃)) ((f₂ , f₁₂) , ((f₃ , f₁₃) , f₂₃)) hg hf
      where
        hlp : (zg : Tot b c g₁) (zf : Tot a b f₁) → zg ≡ cpt b c g₁ → zf ≡ cpt a b f₁
            → comp a b c zg zf ≡ cpt a c (m₁ a b c g₁ f₁)
        hlp _ _ refl refl = clo a b c g₁ f₁

    TriFunC : ((a b : Ob₁) (u₀ : H₁ a b) → isContr (Σ (H₂ (ι₁ a) (ι₁ b)) (S₁ a b u₀)))
            → ((a b : Ob₁) (u₀ : H₁ a b) → isContr (Σ (H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))) (S₁₃ a b u₀)))
            → (a b : Ob₁) (u₀ : H₁ a b) (u₁ : H₂ (ι₁ a) (ι₁ b)) (u₂ : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)))
              (s₁₂ : S₁ a b u₀ u₁) (s₁₃ : S₁₃ a b u₀ u₂)
            → isContr (Σ (S₂ (ι₁ a) (ι₁ b) u₁ u₂) (λ s₂₃ → TlC a b u₀ u₁ u₂ s₁₂ s₂₃ s₁₃))
    TriFunC f1 f13 a b u₀ u₁ u₂ s₁₂ s₁₃ =
      fibC (λ w₁ w₃ → S₂ (ι₁ a) (ι₁ b) (fst w₁) (fst w₃)) (f1 a b u₀) (f13 a b u₀) (cpt a b u₀) (u₁ , s₁₂) (u₂ , s₁₃)
