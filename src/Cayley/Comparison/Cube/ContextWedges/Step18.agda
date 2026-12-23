{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- In a tower of wedges, the third face's horn path at one level, projected
-- along a wedge step, is the horn path of the level below.
--
-- This is the square (Sq.square) that carries a third face from level to
-- level.  The rest of the module is the path algebra for it, with a strong
-- form of "comes from an outer path" (IsOs) that is closed under it.
--
--   IsOs                 an inner path that is outer-equal to inn of an
--                        outer path (Step13.IsO with an outer witness
--                        equation): closed under refl, ∙, sym, ap, and two
--                        such paths with the same ends are outer-equal
--                        (isos-uniq, outer K).  Every lemma here matches
--                        outer witnesses only, so it applies to inner goals
--                        and to outer ones alike;
--   rearr3, rearr5, cong3, cong5, apfstΣ, ap2
--                        the inner path algebra the level projections
--                        use, each with its IsOs closure (…-isos: at IsOs
--                        inputs the 2-path is IsOs; by matching, at free
--                        ends);
--   hpathᶠ               outer paths of horns (two edges and a vertex
--                        path) from outer paths of the edges and IsOs
--                        vertex paths;
--   mkΩ, ρΩ              a path of wedges from paths of their edge
--                        agreements and a vertex-2 coherence, and its image
--                        in the (face, face, {0,2}-path) skeleton;
--   Sq.square            ContextWedges.Step17.Lev's two levels, along any
--                        path st of projected wedges: the level-1 third
--                        face's horn path, projected and moved along st,
--                        is the level-0 one at the end of st, after the
--                        face's own step (Lev.At.horn, then naturality
--                        of the third face in the wedge).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ContextWedges.Step18 where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences using (ap-∘)
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; apᶠ)
open import Cayley.Comparison.Model.Uniqueness.Statement using (inn)
import Cayley.Comparison.Cube.ContextWedges.Step17 as W0

------------------------------------------------------------------------
-- Strong IsO.

record IsOs {A : Set} {x y : A} (p : x ≡ y) : SSet where
  constructor isos
  field
    oP : x ≡ᶠ y
    oE : p ≡ᶠ inn oP
open IsOs public

module _ {A : Set} where

  isos-inn : {x y : A} (P : x ≡ᶠ y) → IsOs (inn P)
  isos-inn P = isos P reflᶠ

  isos-refl : {x : A} → IsOs (refl {x = x})
  isos-refl = isos reflᶠ reflᶠ

  isos-∙ : {x y z : A} {p : x ≡ y} {q : y ≡ z} → IsOs p → IsOs q → IsOs (p ∙ q)
  isos-∙ (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

  isos-sym : {x y : A} {p : x ≡ y} → IsOs p → IsOs (sym p)
  isos-sym (isos reflᶠ reflᶠ) = isos-refl

  -- two IsOs paths with the same ends are outer-equal
  isos-uniq : {x y : A} {p q : x ≡ y} → IsOs p → IsOs q → p ≡ᶠ q
  isos-uniq (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = reflᶠ

  isos-eq : {x y : A} {p q : x ≡ y} → IsOs p → IsOs q → p ≡ q
  isos-eq op oq = inn (isos-uniq op oq)

  -- inn of parallel outer paths (outer K)
  innKᶠ : {x y : A} (P Q : x ≡ᶠ y) → inn P ≡ᶠ inn Q
  innKᶠ reflᶠ reflᶠ = reflᶠ

isos-ap : {A B : Set} (f : A → B) {x y : A} {p : x ≡ y} → IsOs p → IsOs (ap f p)
isos-ap f (isos reflᶠ reflᶠ) = isos-refl

------------------------------------------------------------------------
-- The inner path algebra, and its IsOs closures.

ap2 : {A B C : Set} (F : A → B → C) {a a' : A} {b b' : B} → a ≡ a' → b ≡ b' → F a b ≡ F a' b'
ap2 F refl refl = refl

ap2-isos : {A B C : Set} (F : A → B → C) {a a' : A} {b b' : B} {p : a ≡ a'} {q : b ≡ b'}
         → IsOs p → IsOs q → IsOs (ap2 F p q)
ap2-isos F (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

rearr3 : {A B : Set} (h : A → B) {x y z w : A} (p : x ≡ y) (q : y ≡ z) (r : w ≡ z)
       → ap h (p ∙ q ∙ sym r) ≡ ap h p ∙ ap h q ∙ sym (ap h r)
rearr3 h refl refl refl = refl

rearr3-isos : {A B : Set} (h : A → B) {x y z w : A} {p : x ≡ y} {q : y ≡ z} {r : w ≡ z}
            → IsOs p → IsOs q → IsOs r → IsOs (rearr3 h p q r)
rearr3-isos h (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

rearr5 : {A B : Set} (h : A → B) {x₀ x₁ x₂ x₃ x₄ x₅ : A}
         (a : x₀ ≡ x₁) (b : x₁ ≡ x₂) (c : x₂ ≡ x₃) (d : x₄ ≡ x₃) (e : x₅ ≡ x₄)
       → ap h (a ∙ b ∙ c ∙ sym d ∙ sym e) ≡ ap h a ∙ ap h b ∙ ap h c ∙ sym (ap h d) ∙ sym (ap h e)
rearr5 h refl refl refl refl refl = refl

rearr5-isos : {A B : Set} (h : A → B) {x₀ x₁ x₂ x₃ x₄ x₅ : A}
              {a : x₀ ≡ x₁} {b : x₁ ≡ x₂} {c : x₂ ≡ x₃} {d : x₄ ≡ x₃} {e : x₅ ≡ x₄}
            → IsOs a → IsOs b → IsOs c → IsOs d → IsOs e → IsOs (rearr5 h a b c d e)
rearr5-isos h (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

cong3 : {A : Set} {x y z w : A} {a a' : x ≡ y} {b b' : y ≡ z} {c c' : w ≡ z}
      → a ≡ a' → b ≡ b' → c ≡ c' → a ∙ b ∙ sym c ≡ a' ∙ b' ∙ sym c'
cong3 refl refl refl = refl

cong3-isos : {A : Set} {x y z w : A} {a a' : x ≡ y} {b b' : y ≡ z} {c c' : w ≡ z}
             {α : a ≡ a'} {β : b ≡ b'} {γ : c ≡ c'}
           → IsOs α → IsOs β → IsOs γ → IsOs (cong3 α β γ)
cong3-isos (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

cong5 : {A : Set} {x₀ x₁ x₂ x₃ x₄ x₅ : A}
        {a a' : x₀ ≡ x₁} {b b' : x₁ ≡ x₂} {c c' : x₂ ≡ x₃} {d d' : x₄ ≡ x₃} {e e' : x₅ ≡ x₄}
      → a ≡ a' → b ≡ b' → c ≡ c' → d ≡ d' → e ≡ e'
      → a ∙ b ∙ c ∙ sym d ∙ sym e ≡ a' ∙ b' ∙ c' ∙ sym d' ∙ sym e'
cong5 refl refl refl refl refl = refl

cong5-isos : {A : Set} {x₀ x₁ x₂ x₃ x₄ x₅ : A}
             {a a' : x₀ ≡ x₁} {b b' : x₁ ≡ x₂} {c c' : x₂ ≡ x₃} {d d' : x₄ ≡ x₃} {e e' : x₅ ≡ x₄}
             {α : a ≡ a'} {β : b ≡ b'} {γ : c ≡ c'} {δ : d ≡ d'} {ε : e ≡ e'}
           → IsOs α → IsOs β → IsOs γ → IsOs δ → IsOs ε → IsOs (cong5 α β γ δ ε)
cong5-isos (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) (isos reflᶠ reflᶠ) = isos-refl

-- ap fst after a Σ-map is the base map after ap fst
apfstΣ : {E₀ V₀ : Set} {E' : E₀ → Set} {V' : V₀ → Set} (v₀ : E₀ → V₀) (v' : (e : E₀) → E' e → V' (v₀ e))
         {α γ : Σ E₀ E'} (s : α ≡ γ)
       → ap fst (ap (λ x → _,_ {B = V'} (v₀ (fst x)) (v' (fst x) (snd x))) s) ≡ ap v₀ (ap fst s)
apfstΣ v₀ v' refl = refl

apfstΣ-isos : {E₀ V₀ : Set} {E' : E₀ → Set} {V' : V₀ → Set} (v₀ : E₀ → V₀) (v' : (e : E₀) → E' e → V' (v₀ e))
              {α γ : Σ E₀ E'} {s : α ≡ γ} → IsOs s → IsOs (apfstΣ {V' = V'} v₀ v' s)
apfstΣ-isos v₀ v' (isos reflᶠ reflᶠ) = isos-refl

------------------------------------------------------------------------
-- Outer paths of horns.

hpathᶠ : {E₁ E₃ V : Set} (v₁ : E₁ → V) (v₃ : E₃ → V) {e₁ e₂ : E₁} {e₁' e₂' : E₃}
         {u : v₁ e₁ ≡ v₃ e₁'} {u' : v₁ e₂ ≡ v₃ e₂'}
       → e₁ ≡ᶠ e₂ → e₁' ≡ᶠ e₂' → IsOs u → IsOs u'
       → _≡ᶠ_ {A = Σ E₁ (λ e → Σ E₃ (λ e' → v₁ e ≡ v₃ e'))} (e₁ , e₁' , u) (e₂ , e₂' , u')
hpathᶠ v₁ v₃ reflᶠ reflᶠ (isos U reflᶠ) (isos U' reflᶠ) = apᶠ (λ w → (_ , _ , w)) (innKᶠ U U')

------------------------------------------------------------------------
-- Paths of wedges (KC3P2.Third.Wd's shape, the base fixed).

ap-const : {A B : Set} (k : B) {x y : A} (p : x ≡ y) → ap (λ _ → k) p ≡ refl
ap-const k refl = refl

module WdG {Fa Fa' E12 E23 E02 V2 : Set} (∂1 : Fa → E12) (∂2 : Fa' → E23) (B1 : E12) (B2 : E23)
           (a02 : Fa → E02) (g02 : Fa' → E02) (ve : E02 → V2)
           (π2 : (f : Fa) → ∂1 f ≡ B1 → (g : Fa') → ∂2 g ≡ B2 → ve (a02 f) ≡ ve (g02 g)) where

  W : Set
  W = Σ (fib ∂1 B1) (λ fq → Σ (fib ∂2 B2) (λ gq →
        fib (ap ve {x = a02 (fst fq)} {y = g02 (fst gq)}) (π2 (fst fq) (snd fq) (fst gq) (snd gq))))

  -- the skeleton: the two faces and their {0,2} agreement
  ST : Set
  ST = Σ Fa (λ f → Σ Fa' (λ g → a02 f ≡ g02 g))

  ρ : W → ST
  ρ w = fst (fst w) , fst (fst (snd w)) , fst (snd (snd w))

  mkΩ : {f : Fa} {g : Fa'} {q₁ q₁' : ∂1 f ≡ B1} {q₂ q₂' : ∂2 g ≡ B2} {s s' : a02 f ≡ g02 g}
        {c : ap ve s ≡ π2 f q₁ g q₂} {c' : ap ve s' ≡ π2 f q₁' g q₂'}
        (X₁ : q₁ ≡ q₁') (X₂ : q₂ ≡ q₂') (Y : s ≡ s')
      → c ∙ ap2 (λ a b → π2 f a g b) X₁ X₂ ≡ ap (ap ve) Y ∙ c'
      → _≡_ {A = W} ((f , q₁) , (g , q₂) , (s , c)) ((f , q₁') , (g , q₂') , (s' , c'))
  mkΩ {f} {g} {q₁} {.q₁} {q₂} {.q₂} {s} {.s} {c} refl refl refl Z =
    ap (λ d → _,_ {B = λ fq → Σ (fib ∂2 B2) (λ gq → fib (ap ve {x = a02 (fst fq)} {y = g02 (fst gq)}) (π2 (fst fq) (snd fq) (fst gq) (snd gq)))}
                  (f , q₁) ((g , q₂) , (s , d)))
       (sym (∙-unitʳ c) ∙ Z)

  ρΩ : {f : Fa} {g : Fa'} {q₁ q₁' : ∂1 f ≡ B1} {q₂ q₂' : ∂2 g ≡ B2} {s s' : a02 f ≡ g02 g}
       {c : ap ve s ≡ π2 f q₁ g q₂} {c' : ap ve s' ≡ π2 f q₁' g q₂'}
       (X₁ : q₁ ≡ q₁') (X₂ : q₂ ≡ q₂') (Y : s ≡ s')
       (Z : c ∙ ap2 (λ a b → π2 f a g b) X₁ X₂ ≡ ap (ap ve) Y ∙ c')
     → ap ρ (mkΩ X₁ X₂ Y Z) ≡ ap (λ t → _,_ {B = λ f → Σ Fa' (λ g → a02 f ≡ g02 g)} f (g , t)) Y
  ρΩ {f} {g} {q₁} {.q₁} {q₂} {.q₂} {s} {.s} {c} refl refl refl Z =
      sym (ap-∘ (λ d → _,_ {B = λ fq → Σ (fib ∂2 B2) (λ gq → fib (ap ve {x = a02 (fst fq)} {y = g02 (fst gq)}) (π2 (fst fq) (snd fq) (fst gq) (snd gq)))}
                             (f , q₁) ((g , q₂) , (s , d))) ρ (sym (∙-unitʳ c) ∙ Z))
    ∙ ap-const (f , g , s) (sym (∙-unitʳ c) ∙ Z)

------------------------------------------------------------------------
-- Two levels of ContextWedges.Step17.Lev, along a path of wedges.

-- (a ∙ (T ∙ sym c)) ∙ (c ∙ S) ≡ a ∙ (T ∙ S)
cancelM : {Y : Set} {x y z w v : Y} (a : x ≡ y) (T : y ≡ z) (c : w ≡ z) (S : z ≡ v)
        → (a ∙ (T ∙ sym c)) ∙ (c ∙ S) ≡ a ∙ (T ∙ S)
cancelM refl refl refl refl = refl

module Sq {Z₀ Fb₀ Fy₀ H₀ : Set} {Z' : Z₀ → Set} {Fb' : Fb₀ → Set}
  (ZE₀ : Z₀ ≃ Fb₀) (Wd₀ : Fb₀ → Set) (Wc₀ : (b : Fb₀) → isContr (Wd₀ b))
  (wz₀ : (z : Z₀) → Wd₀ (fst ZE₀ z)) (ry₀ : Z₀ → Fy₀) (hy₀ : Fy₀ → H₀) (hw₀ : (b : Fb₀) → Wd₀ b → H₀)
  (hywz₀ : (z : Z₀) → hy₀ (ry₀ z) ≡ hw₀ (fst ZE₀ z) (wz₀ z))
  (ZE' : (z : Z₀) → Z' z → Fb' (fst ZE₀ z)) (eZE' : (z : Z₀) → isEquiv (ZE' z))
  {Fy' : Fy₀ → Set} {H₁ : Set}
  (Wd₁ : Σ Fb₀ Fb' → Set) (Wc₁ : (b : Σ Fb₀ Fb') → isContr (Wd₁ b))
  (wz₁ : (z : Σ Z₀ Z') → Wd₁ (fst (W0.ΣMapε.E' {B = Z'} {B' = Fb'} ZE₀ ZE' eZE') z))
  (ry' : (z : Σ Z₀ Z') → Fy' (ry₀ (fst z)))
  (hy₁ : Σ Fy₀ Fy' → H₁) (hw₁ : (b : Σ Fb₀ Fb') → Wd₁ b → H₁)
  (hywz₁ : (z : Σ Z₀ Z') → hy₁ (ry₀ (fst z) , ry' z) ≡ hw₁ (fst (W0.ΣMapε.E' {B = Z'} {B' = Fb'} ZE₀ ZE' eZE') z) (wz₁ z))
  (pW : (b : Σ Fb₀ Fb') → Wd₁ b → Wd₀ (fst b)) (pH : H₁ → H₀)
  (chy : (y : Σ Fy₀ Fy') → pH (hy₁ y) ≡ hy₀ (fst y))
  (chw : (b : Σ Fb₀ Fb') (w : Wd₁ b) → pH (hw₁ b w) ≡ hw₀ (fst b) (pW b w))
  (chywz : (z : Σ Z₀ Z') → ap pH (hywz₁ z) ∙ chw (fst (W0.ΣMapε.E' {B = Z'} {B' = Fb'} ZE₀ ZE' eZE') z) (wz₁ z)
                         ≡ chy (ry₀ (fst z) , ry' z) ∙ hywz₀ (fst z)
                           ∙ ap (hw₀ (fst ZE₀ (fst z))) (isContr→isProp (Wc₀ (fst ZE₀ (fst z))) (wz₀ (fst z)) (pW (fst (W0.ΣMapε.E' {B = Z'} {B' = Fb'} ZE₀ ZE' eZE') z) (wz₁ z)))) where

  module LV = W0.Lev {Z' = Z'} {Fb' = Fb'} ZE₀ Wd₀ Wc₀ wz₀ ry₀ hy₀ hw₀ hywz₀ ZE' eZE'
  module L = LV.At {Fy' = Fy'} {H₁ = H₁} Wd₁ Wc₁ wz₁ ry' hy₁ hw₁ hywz₁ pW pH chy chw chywz

  -- the level-0 third face as a function of the wedge
  third₀ : Σ Fb₀ Wd₀ → Fy₀
  third₀ u = fst (L.C₀.third (fst u) (snd u))

  nat₀ : {u v : Σ Fb₀ Wd₀} (st : u ≡ v)
       → snd (L.C₀.third (fst u) (snd u)) ∙ ap L.C₀.hwΣ st ≡ ap (λ u' → hy₀ (third₀ u')) st ∙ snd (L.C₀.third (fst v) (snd v))
  nat₀ {u} refl = ∙-unitʳ (snd (L.C₀.third (fst u) (snd u)))

  -- the third face's level step along st
  faceStep : (b₁ : Σ Fb₀ Fb') (wg₁ : Wd₁ b₁) {v : Σ Fb₀ Wd₀} (st : _≡_ {A = Σ Fb₀ Wd₀} (fst b₁ , pW b₁ wg₁) v)
           → fst (fst (L.C₁.third b₁ wg₁)) ≡ third₀ v
  faceStep b₁ wg₁ st = ap third₀ st

  -- its horn step: the level-1 horn path, projected and moved along st,
  -- is the level-0 horn path after the face's step
  square : (b₁ : Σ Fb₀ Fb') (wg₁ : Wd₁ b₁) {v : Σ Fb₀ Wd₀} (st : _≡_ {A = Σ Fb₀ Wd₀} (fst b₁ , pW b₁ wg₁) v)
         → ap pH (snd (L.C₁.third b₁ wg₁)) ∙ chw b₁ wg₁ ∙ ap L.C₀.hwΣ st
           ≡ chy (fst (L.C₁.third b₁ wg₁)) ∙ ap hy₀ (faceStep b₁ wg₁ st) ∙ snd (L.C₀.third (fst v) (snd v))
  square b₁ wg₁ st =
      ap (λ r → r ∙ chw b₁ wg₁ ∙ ap L.C₀.hwΣ st) (L.horn b₁ wg₁)
    ∙ cancelM (chy (fst (L.C₁.third b₁ wg₁))) (snd (L.C₀.third (fst b₁) (pW b₁ wg₁))) (chw b₁ wg₁) (ap L.C₀.hwΣ st)
    ∙ ap (λ r → chy (fst (L.C₁.third b₁ wg₁)) ∙ r)
         (nat₀ st ∙ ap (λ r → r ∙ snd (L.C₀.third _ _)) (ap-∘ third₀ hy₀ st))
