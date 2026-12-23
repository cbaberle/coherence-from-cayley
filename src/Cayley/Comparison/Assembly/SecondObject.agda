{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- At every level, the words that start at the top object split by their
-- second object: those through a chosen object, and the others.
--
--   level 0      the words are top → a → b → c, and a is the outermost
--                binder of SrcL zero;
--   level n + 1  the words are top → (a word of length j + 1, j = Lvl.m
--                (tower n)) with the top label x outermost
--                (Assembly.PeelingLevel.AtLevel.TopPart); the second object
--                is the root of the shorter word, moved outermost by
--                Support.RootedWords.Roots.rootE.
--
-- Both are one lemma, rootP, by recursion on the length j of the shorter
-- word (RootP: its words with a given root), so that j stays
-- Lvl.m (tower n) at the call site: casing on n there and restating the
-- leaf at the closed j made a single definition take 35 s at n = 0, and
-- longer above.  Then Split at the root.
--
--   Top2 i g π   the top-rooted words whose second object is sec;
--   TopR i g π   the others (second object ≠ sec);
--   sec2 i g π   Top i g π ≃ Top2 i g π × TopR i g π.
--
-- In the split of a cone over Gr (M+1) n (Assembly.ConePeeling), sec is the
-- object of degree M + 1: Top2 is the data through the faces of dimension
-- M + 1, and TopR the cone over Gr M n.  Plain HoTT over outer levels.
------------------------------------------------------------------------

module Cayley.Comparison.Assembly.SecondObject where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (Π-fib)
open import Cayley.Instances.SimplexStructure using (Dec)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con ; Ty ; hom ; Π ; Πo ; oz ; oso)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc ; fstW ; _▷W_ ; ΠW)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Recursion.Step as RCo
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Support.RootedWords using (module Split ; module Roots)
open import Cayley.Comparison.CayleySide.PointwiseCells using (module PtWords)
open import Cayley.Comparison.CayleySide.PointwiseGeneric using (module Pointwise)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Comparison.Assembly.PeelingInstance using (module Base ; module Tele)

-- A Π of products is a product of Π's.
Π× : {A : Set} {P R : A → Set} → ((x : A) → P x × R x) ≃ (((x : A) → P x) × ((x : A) → R x))
Π× = (λ f → (λ x → fst (f x)) , (λ x → snd (f x)))
   , qinv→isEquiv (λ { (p , r) x → p x , r x }) (λ _ → refl) (λ _ → refl)

-- The words of a SrcL j with a given root (the root of a word of length
-- j + 1: the outermost binder a at j = 0, the innermost sucLeaf binder
-- above), and the root moved outermost.
module RootP {Ob' : Set} (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c)
             (Q : Ob' → ⊤ → Set) (F : (a b : Ob') → H a b → RCo.Fam Ob' Q a b)
             (φ : (a b c : Ob') (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ RCo.famcomp Ob' Q a b c (F b c g) (F a b f))
             where

  open RelModel H (RCo.Fam Ob' Q) m (RCo.famcomp Ob' Q) F φ
  open Pointwise H m Q F φ using (module Ω)
  open Ω using (ΩC)
  open PtWords H m Q F φ
  open Roots H m Q F φ using (RootLeaf ; rootE)

  RP : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K : Leaf j B)
     → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
     → I₁.⟦ ΠW j B ⟧T γ₁ → Ob' → Set
  RP zero    B K {γ₁} {γ₂} γᵣ L₀ ext₀ c₁ a =
    (b c : Ob') (g : H b c) (f : H a b)
    → K (((((γ₁ , a) , b) , c) , g) , f) (((((γ₂ , a) , b) , c) , F b c g) , F a b f)
        (((((γᵣ , refl) , refl) , refl) , refl) , refl)
        (LZ L₀ (F b c g) (F a b f)) (extZ ext₀ (F b c g) (F a b f)) (c₁ a b c g f)
  RP (suc j) B K γᵣ L₀ ext₀ c₁ y = SrcL j (Πo (Π (hom oz (oso (fstW j))) B)) (RootLeaf j B K y) γᵣ L₀ ext₀ c₁

  rootP : (j : ℕᵉ) {Γ : Con} (B : Ty (Γ ▷W j)) (K : Leaf j B)
        → {γ₁ : I₁.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} (γᵣ : ⟦ Γ ⟧Cᴿ γ₁ γ₂) (L₀ : Set) (ext₀ : L₀ → ΩC Γ γ₂)
          (c₁ : I₁.⟦ ΠW j B ⟧T γ₁)
        → SrcL j B K γᵣ L₀ ext₀ c₁ ≃ ((y : Ob') → RP j B K γᵣ L₀ ext₀ c₁ y)
  rootP zero    B K γᵣ L₀ ext₀ c₁ = ≃-refl
  rootP (suc j) B K γᵣ L₀ ext₀ c₁ = rootE j B K γᵣ L₀ ext₀ c₁

module Sec (Ob' : Set) (H : Ob' → Ob' → Set) (m : (a b c : Ob') → H b c → H a b → H a c)
           (Q : Ob' → ⊤ → Set) (F : (a b : Ob') → H a b → RCo.Fam Ob' Q a b)
           (φ : (a b c : Ob') (g : H b c) (f : H a b) → F a c (m a b c g f) ≡ RCo.famcomp Ob' Q a b c (F b c g) (F a b f))
           (dec : (x y : Ob') → Dec (x ≡ y)) (top sec : Ob') where

  open Base Ob' H m Q using (G ; pr)
  open Tele Ob' H m Q F φ dec top
  open RootP H m Q F φ using (RP ; rootP)
  open Split dec sec using (Off ; split)

  private
    B₀ : Ty (Γₖ zero ▷W zero)
    B₀ = Πo (Π (hom oz (oso (fstW zero))) (Lvl.B (tower zero)))

    K₀ : W.Leaf zero B₀
    K₀ = Rt.RootLeaf zero (Lvl.B (tower zero)) (W.PtLeaf (suc zero) (NC.bodyTw zero)) top

    -- At level n + 1, as in Assembly.PeelingLevel.AtLevel n.
    Bₒ : (n : ℕᵉ) → Ty (Γₖ (suc n) ▷W Lvl.m (tower n))
    Bₒ n = Πo (Π (hom oz (oso (fstW (Lvl.m (tower n))))) (Lvl.B (tower (suc n))))

    KX : (n : ℕᵉ) → Q top tt → W.Leaf (Lvl.m (tower n)) (Bₒ n)
    KX n x = Pl.FibLeaf (Lvl.m (tower n)) (Lvl.B (tower (suc n))) (NC.bodyTw (suc n)) x

  -- The top-rooted words of level i, by their second object.
  Body0 : (g : G (suc zero)) → Pc zero (pr zero g) → Ob' → Set
  Body0 g π = RP zero B₀ K₀ (cpe zero g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))

  BodyS : (n : ℕᵉ) (g : G (suc (suc n))) → Pc (suc n) (pr (suc n) g) → Q top tt → Ob' → Set
  BodyS n g π x =
    RP (Lvl.m (tower n)) (Bₒ n) (KX n x) (cpe (suc n) g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))

  Top2 TopR : (i : ℕᵉ) (g : G (suc i)) → Pc i (pr i g) → Set
  Top2 zero    g π = Body0 g π sec
  Top2 (suc n) g π = (x : Q top tt) → BodyS n g π x sec
  TopR zero    g π = Off (Body0 g π)
  TopR (suc n) g π = (x : Q top tt) → Off (BodyS n g π x)

  sec2 : (i : ℕᵉ) (g : G (suc i)) (π : Pc i (pr i g)) → Top i g π ≃ (Top2 i g π × TopR i g π)
  sec2 zero    g π = split
  sec2 (suc n) g π =
      Π-fib (λ x → rootP (Lvl.m (tower n)) (Bₒ n) (KX n x) (cpe (suc n) g π) ⊤ (λ _ → fst (snd (snd g))) (snd (fst g))
                 ● split)
    ● Π×
