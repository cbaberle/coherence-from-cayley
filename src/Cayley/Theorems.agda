{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- What is proved.
--
-- Every theorem of the paper that is formalised, each with its statement
-- written out and its number in the first version of the paper (December
-- 2026), roughly in the paper's order.  The proofs are elsewhere: each
-- entry names the definition that proves it.
--
-- To see what a statement means, follow its definitions; to see what it
-- assumes, look at Cayley.Axioms, which holds every postulate.  All the
-- statements are internal: "for every n" is a Π-type over the natural
-- numbers of the theory, except in the two metatheorems (correct and
-- SST≃Dep), where n ranges over the outer natural numbers of two-level
-- type theory.  Those two are also the only ones that need --two-level.
------------------------------------------------------------------------

module Cayley.Theorems where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.IteratedIdentity using (D ; Sec)
open import Cayley.Collage.Base using (GI ; GI-⊤ ; GI-⊥ ; GI-⊤-path ; GI-⊥-path)

import Cayley.Foundations.Parametricity as Par
import Cayley.Collage.ConeContraction as Cone
import Cayley.Collage.HomomorphismPrinciple as SHP
import Cayley.Collage.HomomorphismPrincipleBinary as SHPBin
import Cayley.Collage.HomomorphismPrincipleFunctions as SHPFun
import Cayley.Collage.Glue as Glue
import Cayley.Foundations.IteratedIdentity as II
import Cayley.Recursion.UniformUniverse as U
import Cayley.Recursion.TowerUniqueness as TU
import Cayley.Recursion.TowerUniquenessClassical as TUC
import Cayley.Recursion.Cutoffs as Cut
import Cayley.Recursion.CutoffsWords as CutW
import Cayley.Recursion.PropNullTypes as PN
import Cayley.Recursion.Structures as Rec
import Cayley.LowLevels.Level1 as L1
import Cayley.LowLevels.Level2.Correctness as L2
import Cayley.LowLevels.Level2.CoreLemma as L2C
import Cayley.LowLevels.Level3.Correctness as L3
import Cayley.LowLevels.Level3.MacLaneK5 as K₅
import Cayley.LowLevels.Level3.Base1 as B1
import Cayley.LowLevels.Level3.Multiplihedron as J
import Cayley.LowLevels.Level3.TopEnd as J′
import Cayley.LowLevels.Cells.Facets as Facets
import Cayley.Instances.Semigroups as Sgp
import Cayley.Instances.SetValuedGraphs as SV
import Cayley.Instances.SimplexStructure as Δ
import Cayley.Instances.SemiSimplicialTypes as SST
import Cayley.Instances.SemiSimplicialSets as SSet
import Cayley.Instances.SemiSimplicialGroupoids as SGpd
import Cayley.Comparison.LowDegrees.Degree4.SemiSimplicial2Types as S2
import Cayley.Comparison.LowDegrees.Degree4.StrictCubeAnySource as Cube
import Cayley.Comparison.CayleySide.TruncatedTypes as Trunc
import Cayley.Comparison.DependentSide.Tower as Dep
import Cayley.Comparison.LowDegrees.Degree2 as Deg2
import Cayley.Comparison.LowDegrees.Degree3.DependentSide as Deg3
import Cayley.Comparison.LowDegrees.Degree3.Main as Deg3
import Cayley.Comparison.LowDegrees.Degree4.DependentSide as Deg4
import Cayley.Comparison.LowDegrees.Degree4.Main as Deg4
import Cayley.Correctness.Main as Correct
import Cayley.Correctness.Translation.Words as W
import Cayley.Correctness.Translation.Levels as Lv
import Cayley.Correctness.Evaluation.ExplicitTower as T
import Cayley.Comparison.Main as Compare

------------------------------------------------------------------------
-- Parametricity and the hom operator

-- Definition 3.1, Lemma 3.2.  The collage GI f of a map f : X → Y is a
-- family over the propositions that is X at ⊤ and Y at ⊥.
collage : {X Y : Set} → (X → Y) → hProp → Set
collage {X} {Y} f p = Σ Y (λ y → ⟨ p ⟩ → Σ X (λ x → f x ≡ y))

collage-⊤ : {X Y : Set} (f : X → Y) → collage f ⊤ₚ ≃ X
collage-⊤ = GI-⊤

collage-⊥ : {X Y : Set} (f : X → Y) → collage f ⊥ₚ ≃ Y
collage-⊥ = GI-⊥

-- Lemma 3.6.  Every map from the propositions to a small type is
-- constant.
prop-null : (A : Set) → isEquiv (λ (a : A) (_ : hProp) → a)
prop-null = Par.hProp-null

-- Theorem 3.7.  Homs in the identity family along f are paths f a ≡ b.
shp-id : {X Y : Set} (f : X → Y) (a : X) (b : Y)
       → Σ ((p : hProp) → GI f p)
           (λ σ → (tr id (GI-⊤-path f) (σ ⊤ₚ) ≡ a) × (tr id (GI-⊥-path f) (σ ⊥ₚ) ≡ b))
       ≃ (f a ≡ b)
shp-id = SHP.SHP-id

-- Lemma 3.8.  A map out of partial elements into a small type is
-- determined by its value at the empty one.
cone-contraction : {A B C : Set} (g : (p : hProp) → (⟨ p ⟩ → A) → (⟨ p ⟩ → B) → C)
                   (p : hProp) (u : ⟨ p ⟩ → A) (v : ⟨ p ⟩ → B)
                 → g ⊥ₚ ⊥-elim ⊥-elim ≡ g p u v
cone-contraction = Cone.cone

-- Theorem 3.9.  Homs of binary operations are proofs that the maps
-- commute with them.
shp-bin : {X₁ Y₁ X₂ Y₂ X₃ Y₃ : Set} (f₁ : X₁ → Y₁) (f₂ : X₂ → Y₂) (f₃ : X₃ → Y₃)
          (m : X₁ → X₂ → X₃) (n : Y₁ → Y₂ → Y₃)
        → Σ ((p : hProp) → GI f₁ p → GI f₂ p → GI f₃ p)
            (λ τ → ((x₁ : X₁) (x₂ : X₂)
                    → fst (GI-⊤ f₃) (τ ⊤ₚ (inv (GI-⊤ f₁) x₁) (inv (GI-⊤ f₂) x₂)) ≡ m x₁ x₂)
                 × ((y₁ : Y₁) (y₂ : Y₂)
                    → fst (GI-⊥ f₃) (τ ⊥ₚ (inv (GI-⊥ f₁) y₁) (inv (GI-⊥ f₂) y₂)) ≡ n y₁ y₂))
        ≃ ((x₁ : X₁) (x₂ : X₂) → f₃ (m x₁ x₂) ≡ n (f₁ x₁) (f₂ x₂))
shp-bin = SHPBin.Bin.SHP-bin

module _ {Ob : Set} where
  open Rec Ob

  -- Theorem 3.10.  Homs of composition laws are functoriality witnesses.
  shp-comp : {H K : Graph} (F : GMap H K) (m : Comp H) (n : Comp K)
           → Hom (λ G → Lift₁ (Comp G)) F (lift m) (lift n)
           ≃ ((a b c : Ob) (g : H b c) (f : H a b)
              → F a c (m a b c g f) ≡ n a b c (F b c g) (F a b f))
  shp-comp = L1.SHP-comp Ob

-- Proposition 3.12.  Sections of a glue type are normal data, and identity types
-- of glue types are glue types.
module _ {W : Set} (Φ : W → Set) (C : W → Set) (E : (w : W) → C w → Φ w → Set) where

  glue-sections : Σ ((w : W) → C w) (λ c → (w : W) (e : Φ w) → E w (c w) e)
                ≃ ((p : hProp) (w : W) (u : ⟨ p ⟩ → Φ w)
                   → Σ (C w) (λ c → (π : ⟨ p ⟩) → E w c (u π)))
  glue-sections = Glue.GlueSHP.GlueE Φ C E

  glue-identity : (l r : Σ ((w : W) → C w) (λ c → (w : W) (e : Φ w) → E w (c w) e))
                  (p : hProp) (w : W) (u : ⟨ p ⟩ → Φ w)
                → (fst glue-sections l p w u ≡ fst glue-sections r p w u)
                ≃ Σ (fst l w ≡ fst r w)
                    (λ q → (π : ⟨ p ⟩) → tr (λ c → E w c (u π)) q (snd l w (u π)) ≡ snd r w (u π))
  glue-identity = Glue.GlueId.pathE Φ C E

------------------------------------------------------------------------
-- Canonical towers

-- Theorem 4.3.  Polymorphic m-fold compositions, in the universe and in
-- family graphs, are unique.
universe-uniform : (m : ℕ)
  → isContr ((Q : U.Fin (suc m) → Set)
             → ((i : U.Fin m) → Q (U.inj i) → Q (U.fs i)) → Q U.fz → Q (U.last m))
universe-uniform = U.universe-uniform

families-uniform : (m : ℕ)
  → isContr ((Ob Ob' : Set) (P : Ob → Ob' → Set) (x : U.Fin (suc m) → Ob)
             → ((i : U.Fin m) (y : Ob') → P (x (U.inj i)) y → P (x (U.fs i)) y)
             → (y : Ob') → P (x U.fz) y → P (x (U.last m)) y)
families-uniform = U.famComp-contr

-- Lemma 4.5.  Fixing the ends of a section raises the dimension by one.
raise-dimension : {A : hProp → Set₁} {M : Set₁}
                → ((a : A ⊤ₚ × A ⊥ₚ) → D 1 M (Sec A a))
                → (d : ℕ) (T : hProp → Set₁) → ((p : hProp) → D d (A p) (T p))
                → (t : T ⊤ₚ × T ⊥ₚ) → D (suc d) M (Sec T t)
raise-dimension = II.lift-D

-- Corollary 4.7.  Partial towers of canonical structures are unique, at every
-- level.
canonical-towers : (n : ℕ) → isContr (Rec.Partial' n)
canonical-towers = TU.Ax∞-thm

-- Lemma 4.6.  Sections of a function type over collages are homotopies,
-- and so are homs of operations of every arity: a one-fold identity type
-- in the k-ary maps from H to K.
shp-functions : {X Y X' Y' : Set} (f : X → Y) (g : X' → Y')
                (α : GI f ⊤ₚ → GI g ⊤ₚ) (β : GI f ⊥ₚ → GI g ⊥ₚ)
              → Sec (λ p → GI f p → GI g p) (α , β)
              ≃ ((x : X) → g (fst (GI-⊤ g) (α (inv (GI-⊤ f) x)))
                         ≡ fst (GI-⊥ g) (β (inv (GI-⊥ f) (f x))))
shp-functions = SHPFun.SHPF.SHP-Sec

module _ {Ob : Set} where
  open Rec Ob
  open TU.AtOb Ob using (Op ; M)

  shp-operations : (k : ℕ) {H K : Graph} (F : GMap H K)
                   (a : Lift₁ (Op k (GIG F ⊤ₚ)) × Lift₁ (Op k (GIG F ⊥ₚ)))
                 → D 1 (Lift₁ (M k H K)) (Sec (λ p → Lift₁ (Op k (GIG F p))) a)
  shp-operations = TU.AtOb.opSec Ob
  open Cut.Cor Ob using (HomLvl ; NoLong)

  -- Theorem 4.4, Corollary 4.13.  Over any partial tower, the top cells over a
  -- level-n structure are an (n+1)-fold identity type in the (n+3)-ary
  -- operations.
  dimension : (n : ℕ) (c : Partial' n) (H : Graph) (s : Str (stageAt' n c Ob) H)
            → D (suc n) (Lift₁ (Op (suc (suc (suc n))) H)) (Top (stageAt' n c Ob) s)
  dimension n c = TU.inv-all n c Ob

  -- Proposition 4.14.  The fibres of restriction of homs.
  restriction-fibres : (n : ℕ) {H K : Graph} (F : GMap H K)
                       {s : S (suc n) H} {t : S (suc n) K} (k : Hom (S n) F (fst s) (fst t))
                     → D (suc (suc n)) (Lift₁ (M (suc (suc (suc n))) H K))
                         (fib (restrict {S = S (suc n)} {S' = S n} fst {F = F} {s = s} {t = t}) k)
  restriction-fibres = Cut.Cor.resfib Ob

  -- Corollary 4.15.  HomLvl (r + 2) H says that the hom-types of H are r-types.
  truncation-prop : (r : ℕ) {H : Graph} → HomLvl (suc (suc r)) H
                  → (s : S r H) → isProp (Top (Stage∞ r) s)
  truncation-prop = Cut.Cor.Top-prop Ob

  truncation : (r : ℕ) {H : Graph} → HomLvl (suc (suc r)) H → SC H ≃ S (suc r) H
  truncation = Cut.Cor.SC-trunc Ob

  truncation-functors : (r : ℕ) {H K : Graph} (F : GMap H K) (s : SC H) (t : SC K)
                      → HomLvl (suc (suc r)) K → Fun∞ F s t ≃ Hom (S r) F (fst s r) (fst t r)
  truncation-functors = Cut.Cor.Fun∞-trunc Ob

  -- Corollary 4.16.  NoLong (L + 2) H says that H has no composable words of
  -- length greater than L + 2.
  bounded-words : (L : ℕ) {H : Graph} → NoLong (suc (suc L)) H → SC H ≃ S L H
  bounded-words = CutW.CorW.SC-words Ob

  bounded-words-functors : (L : ℕ) {H K : Graph} (F : GMap H K) (s : SC H) (t : SC K)
                         → NoLong (suc (suc L)) H
                         → Fun∞ F s t ≃ Hom (S L) F (fst s L) (fst t L)
  bounded-words-functors = Cut.Cor.Fun∞-words Ob

------------------------------------------------------------------------
-- Correctness

module _ {Ob : Set} {H : Ob → Ob → Set} where
  open Rec Ob

  -- Theorem 4.8.  A level-1 structure is an associative composition.
  level-1 : S 1 H ≃ Σ (Comp H) (λ m →
              (a b c : Ob) (g : H b c) (f : H a b) (x : Ob) (h : H x a)
              → m x a c (m a b c g f) h ≡ m x b c g (m x a b f h))
  level-1 = L1.S₁≃Assoc Ob

  -- Theorem 4.9.  A level-2 structure adds a filler for the pentagon.
  level-2 : S 2 H ≃ Σ (Comp H) (λ m → Σ (L1.Assoc Ob m) (λ α →
              (a b d x : Ob) (g : H b d) (f : H a b) (h : H x a) (z : Ob) (k : H z x)
              → α x a d (m a b d g f) h z k ∙ α a b d g f z (m z x a h k)
              ≡ ap (λ u → m z x d u k) (α a b d g f x h)
                ∙ α x b d g (m x a b f h) z k
                ∙ ap (m z b d g) (α x a b f h z k)))
  level-2 = L2.S₂≃Pent Ob

  -- Theorem 4.10.  A level-3 structure adds a filler for the associahedron
  -- K₅.
  level-3 : S 3 H ≃ Σ (Comp H) (λ m → Σ (L1.Assoc Ob m) (λ α →
              Σ (L2.Pent Ob m α) (λ π → K₅.K5 Ob m α π)))
  level-3 = L3.S₃K Ob

-- Theorem 4.11.  Correctness at every level: a level-k structure is a
-- composition law with a filler for each of the first k cells that the
-- Cayley translation generates.
correct : (k : W.ℕᵉ) {Ob : Set} {H : Ob → Ob → Set} → Rec.S Ob Lv.⌈ k ⌉ H ≃ T.𝔸 Ob k H
correct = Correct.correct

-- Proposition 4.12, the count.  Apart from the new top face, each facet
-- of the associahedron K_{k+1} comes from exactly one facet of K_k, which
-- contributes itself and, if its block ends the word or it is the top face
-- (Ext), one more.  Here k = n + 3.
facet-count : (n : ℕ) → Facets.Facet (suc (suc (suc (suc n))))
            ≃ (⊤ Facets.⊎ Σ (Facets.Facet (suc (suc (suc n))))
                            (λ F → ⊤ Facets.⊎ Facets.Ext (Facets.Facet.a F) (Facets.Facet.b F)))
facet-count = Facets.Rec.facetRec

------------------------------------------------------------------------
-- Semigroups, and structures on set-valued graphs

-- Corollary 5.1.  A level-1 semigroup is a type with an associative operation.
semigroups-1 : (Y : Set)
             → Sgp.ASemigroup 1 Y
             ≃ Σ (Y → Y → Y) (λ μ → (x y z : Y) → μ (μ x y) z ≡ μ x (μ y z))
semigroups-1 = Sgp.ASemigroup₁≃

-- Theorem 5.2.  On a graph with set-valued homs, a structure of any
-- level is a composition law with the property of being associative.
module _ {Ob : Set} {H : Ob → Ob → Set} (hH : (a b : Ob) → SV.isSet Ob (H a b)) where
  open Rec Ob

  set-valued : (n : ℕ) (m : Comp H) → L1.Assoc Ob m → isContr (fib (mul (Stage∞ n)) m)
  set-valued = SV.S-contr Ob hH

  set-valued-embedding : (n : ℕ) (m : Comp H) → isProp (fib (mul (Stage∞ n)) m)
  set-valued-embedding = SV.S-unique Ob hH

  set-valued-∞ : (m : Comp H) → L1.Assoc Ob m → isContr (Σ (SC H) (λ δ → lower (fst δ 0) ≡ m))
  set-valued-∞ = SV.SC-contr Ob hH

------------------------------------------------------------------------
-- Semi-simplicial types

-- Corollary 5.3.  The simplex category has exactly one ∞-structure.
simplex-structure : isContr (Σ (Rec.SC ℕ SST.Δ₊ᵒᵖ) (λ δ → lower (fst δ 0) ≡ SST.Δ₊ᵒᵖ-comp))
simplex-structure = Δ.δΔ-unique

-- Theorem 5.6.  In every degree, truncated semi-simplicial types are the
-- usual dependent towers.
sst-every-degree : (N : Dep.ℕᵉ) → Trunc.SST≤ Dep.⌈ N ⌉ ≃ Dep.Dep≤ N
sst-every-degree = Compare.SST≃Dep

-- The comparison of Theorem 5.6 in degrees ≤ 4, proved directly, with the
-- dependent towers written out by hand.
sst-1 : Trunc.SST≤ 1 ≃ Deg2.Dep≤1
sst-1 = Deg2.SST≤1≃Dep≤1

sst-2 : Trunc.SST≤ 2 ≃ Deg2.Dep≤2
sst-2 = Deg2.SST≤2≃Dep≤2

sst-3 : Trunc.SST≤ 3 ≃ Deg3.Dep≤3
sst-3 = Deg3.SST≤3≃Dep≤3

sst-4 : Trunc.SST≤ 4 ≃ Deg4.Dep≤4
sst-4 = Deg4.SST≤4≃Dep≤4

-- Theorem 5.7.  Homomorphism data one level up, into a family graph, are
-- cubes: one at each point of each composable quadruple.
module _ {Ob Ob' : Set} (P : Ob → Ob' → Set) where
  open Rec Ob

  j4-cube : {H : Graph} (F : GMap H (Fam P)) (m : Comp H)
            (φ : L1.isFunctor Ob F m (famcomp P)) (α : L1.Assoc Ob m)
            (h : L2C.Hex' Ob F m (famcomp P) φ α (J′.reflA Ob P)) (π : L2.Pent Ob m α)
          → J.J₄ Ob F m (famcomp P) φ α (J′.reflA Ob P) h π (J′.reflP Ob P)
          ≃ ((a b d x : Ob) (g : H b d) (f : H a b) (k : H x a) (z : Ob) (l : H z x)
             → Cube.Gen.At.Cube Ob P F m φ α h π a b d x g f k z l)
  j4-cube = Cube.Gen.J₄-cubesG Ob P

-- Theorem 5.8.  Semi-simplicial types whose simplices are sets, or
-- 1-types, or 2-types.
levelwise-sets : SSet.SST-set ≃ SSet.ssSet
levelwise-sets = SSet.SST-set≃ssSet

levelwise-groupoids : SGpd.SST-gpd ≃ SGpd.Pseudo
levelwise-groupoids = SGpd.SST-gpd≃Pseudo

-- For 2-types: level-1 data, with a cube at every point of every flag.
levelwise-2-types : (X : ℕ → Set) → ((n : ℕ) → S2.is2Type (X n))
  → Σ (Rec.GMap ℕ SST.Δ₊ᵒᵖ SST.C[ X ])
      (λ F → Rec.Fun∞ ℕ F (fst Δ.δΔ) (Rec.canSC ℕ (λ a _ → X a)))
  ≃ Σ (Rec.GMap ℕ SST.Δ₊ᵒᵖ SST.C[ X ]) (λ F →
      Σ (B1.RHom₁ ℕ F SST.Δ₊ᵒᵖ-comp (Rec.famcomp ℕ (λ a _ → X a)) Δ.Δ₊ᵒᵖ-assoc (J′.reflA ℕ (λ a _ → X a)))
        (λ r → (a b d x : ℕ) (g : SST.Δ₊ᵒᵖ b d) (f : SST.Δ₊ᵒᵖ a b) (h : SST.Δ₊ᵒᵖ x a) (z : ℕ) (k : SST.Δ₊ᵒᵖ z x)
             → Cube.Gen.At.Cube ℕ (λ a _ → X a) F SST.Δ₊ᵒᵖ-comp (fst r) Δ.Δ₊ᵒᵖ-assoc (snd r) S2.πΔ
                                a b d x g f h z k))
levelwise-2-types = S2.Fun∞-2type

------------------------------------------------------------------------
-- The role of the axiom (none of these uses it)

-- Proposition 6.3.  The Prop-null types satisfy the axiom, they are all
-- types exactly if it holds, and what weak excluded middle says about them.
prop-null-types-satisfy-PA : (A : Set) → PN.isNullP A → isEquiv (λ (a : A) (_ : PN.UProp) → a)
prop-null-types-satisfy-PA = PN.PA-UProp

PA→all-prop-null : ((A : Set) → isEquiv (λ (a : A) (_ : Set) → a)) → (X : Set) → PN.isNullP X
PA→all-prop-null = PN.PA→allNull

all-prop-null→PA : ((X : Set) → PN.isNullP X) → (A : Set) → isEquiv (λ (a : A) (_ : Set) → a)
all-prop-null→PA = PN.allNull→PA

Bool-null→¬WLEM : PN.isNullP PN.Bool → TUC.WLEM → ⊥
Bool-null→¬WLEM = PN.Bool-null→¬WLEM

¬WLEM→Bool-null : (TUC.WLEM → ⊥) → PN.isNullP PN.Bool
¬WLEM→Bool-null = PN.¬WLEM→Bool-null

WLEM→prop-null-is-prop : TUC.WLEM → {X : Set} → PN.isNullP X → isProp X
WLEM→prop-null-is-prop = PN.WLEM→null-prop
