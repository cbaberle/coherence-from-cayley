{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Composition of arrows in the simplicial model, over every context, from
-- the composite of one generic pair of composable arrows.
--
-- Every composable pair is a substitution instance of the generic one.  So
-- the congruence and the naturality that Interpretation.Base.Interp asks for
-- hold because substitution respects conversions.
--
--   Θ₃ = ε ▷o ▷o ▷o, with its objects x₁ x₂ x₃;
--   G  = Θ₃ ▷ hom x₂ x₃ ▷ hom x₁ x₂ [wk]      (the generic composable
--                                              pair);
--   mc : Tm G (hom x₁ x₃ [wk ∘ wk])           (the composition, a
--                                              parameter);
--   gθ a b c = ((! ,o a) ,o b) ,o c : Γ → Θ₃,
--   g a b c s t = (gθ a b c , s) , t : Γ → G  (s, t coerced along
--                                              hom[]);
--   comp a b c s t = coe E (mc [g a b c s t]).
--
-- compC: g is a congruence in s and t (,C), and mc [-] respects ≈s
-- ([≈s]t).  compN: g a b c s t ∘ σ ≈s g a' b' c' s' t' at objects
-- related to the composites (,o∘ and ,∘ with ,C; pmσ), and mc [-]
-- commutes with ∘ ([∘]t); every remaining coercion is collapsed by
-- coe-coe and coe-irr (cc2–cc4).  So comp's congruence and naturality
-- are reindexings along related maps into the generic triple.
--
-- Everything is stated with the rules of the conversion interface
-- (Conversions.Interface.ModelConv).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Interpretation.Composition where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts using (DTw)
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)

module CompM {K d : ℕᵉ} (O : DTw K (Sig.ε K {d})) (H : DTw K (prod K (Sig.ext K (Sig.ε K) O) (Sig.ext K (Sig.ε K) O))) where

  open IntM O H

  ----------------------------------------------------------------------
  -- Collapsing chains of coercions.

  cc2 : {Γ : Conᴹ} {A B C : Tyᴹ Γ} (e₁ : _≈ᴹ_ {Γ} A B) (e₂ : _≈ᴹ_ {Γ} B C) (e : _≈ᴹ_ {Γ} A C) (u : Tmᴹ Γ A)
      → _≈tᴹ_ {Γ} {C} (coeᴹ {Γ} {B} {C} e₂ (coeᴹ {Γ} {A} {B} e₁ u)) (coeᴹ {Γ} {A} {C} e u)
  cc2 {Γ} {A} {B} {C} e₁ e₂ e u =
    tr≈tᴹ (coe-coeᴹ {Γ} {A} {B} {C} {e₁} {e₂} {u}) (coe-irrᴹ (tr≈ᴹ {Γ} {A} {B} {C} e₁ e₂) e {u})

  cc3 : {Γ : Conᴹ} {A B C D : Tyᴹ Γ} (e₁ : _≈ᴹ_ {Γ} A B) (e₂ : _≈ᴹ_ {Γ} B C) (e₃ : _≈ᴹ_ {Γ} C D) (e : _≈ᴹ_ {Γ} A D)
        (u : Tmᴹ Γ A)
      → _≈tᴹ_ {Γ} {D} (coeᴹ {Γ} {C} {D} e₃ (coeᴹ {Γ} {B} {C} e₂ (coeᴹ {Γ} {A} {B} e₁ u))) (coeᴹ {Γ} {A} {D} e u)
  cc3 {Γ} {A} {B} {C} {D} e₁ e₂ e₃ e u =
    tr≈tᴹ (coeCᴹ {Γ} {C} {D} {e₃} (cc2 e₁ e₂ (tr≈ᴹ {Γ} {A} {B} {C} e₁ e₂) u))
          (cc2 (tr≈ᴹ {Γ} {A} {B} {C} e₁ e₂) e₃ e u)

  cc4 : {Γ : Conᴹ} {A B C D E : Tyᴹ Γ} (e₁ : _≈ᴹ_ {Γ} A B) (e₂ : _≈ᴹ_ {Γ} B C) (e₃ : _≈ᴹ_ {Γ} C D)
        (e₄ : _≈ᴹ_ {Γ} D E) (e : _≈ᴹ_ {Γ} A E) (u : Tmᴹ Γ A)
      → _≈tᴹ_ {Γ} {E} (coeᴹ {Γ} {D} {E} e₄ (coeᴹ {Γ} {C} {D} e₃ (coeᴹ {Γ} {B} {C} e₂ (coeᴹ {Γ} {A} {B} e₁ u))))
              (coeᴹ {Γ} {A} {E} e u)
  cc4 {Γ} {A} {B} {C} {D} {E} e₁ e₂ e₃ e₄ e u =
    tr≈tᴹ (coeCᴹ {Γ} {D} {E} {e₄} (cc3 e₁ e₂ e₃ e₁₂₃ u)) (cc2 e₁₂₃ e₄ e u)
    where e₁₂₃ = tr≈ᴹ {Γ} {A} {C} {D} (tr≈ᴹ {Γ} {A} {B} {C} e₁ e₂) e₃

  ----------------------------------------------------------------------
  -- An extension of a map, precomposed: (f , coe eB u) ∘ σ ≈s
  -- (f′ , coe eB′ (coe eBB (u [σ]))) for f ∘ σ ≈s f′.

  pmσ : {Γ Δ Θ : Conᴹ} {A : Tyᴹ Θ} {B : Tyᴹ Γ} {B' : Tyᴹ Δ} (f : Subᴹ Γ Θ) (f' : Subᴹ Δ Θ) (σ : Subᴹ Δ Γ)
        (h : _≈sᴹ_ (f ∘ᴹ σ) f') (eB : _≈ᴹ_ {Γ} B (A [ f ]Tᴹ)) (eB' : _≈ᴹ_ {Δ} B' (A [ f' ]Tᴹ))
        (eBB : _≈ᴹ_ {Δ} (B [ σ ]Tᴹ) B') (u : Tmᴹ Γ B)
      → _≈sᴹ_ (_,ᴹ_ {A = A} f (coeᴹ {Γ} {B} {A [ f ]Tᴹ} eB u) ∘ᴹ σ)
              (_,ᴹ_ {A = A} f' (coeᴹ {Δ} {B'} {A [ f' ]Tᴹ} eB' (coeᴹ {Δ} {B [ σ ]Tᴹ} {B'} eBB (_[_]tᴹ {A = B} u σ))))
  pmσ {Γ} {Δ} {Θ} {A} {B} {B'} f f' σ h eB eB' eBB u =
    tr≈sᴹ (,∘ᴹ {A = A} {f} {coeᴹ {Γ} {B} {A [ f ]Tᴹ} eB u} {σ}) (,Cᴹ {A = A} h p)
    where
      uσ = _[_]tᴹ {A = B} u σ
      e∘ = [∘]ᴹ {A = A} {f} {σ}
      eh = [≈s]ᴹ {A = A} h
      Z = tr≈ᴹ {Δ} {B [ σ ]Tᴹ} {B'} {A [ f' ]Tᴹ} eBB eB'
      p : _≈tᴹ_ {Δ} {A [ f' ]Tᴹ}
                (coeᴹ {Δ} {A [ f ∘ᴹ σ ]Tᴹ} {A [ f' ]Tᴹ} eh
                      (coeᴹ {Δ} {(A [ f ]Tᴹ) [ σ ]Tᴹ} {A [ f ∘ᴹ σ ]Tᴹ} e∘
                            (_[_]tᴹ {A = A [ f ]Tᴹ} (coeᴹ {Γ} {B} {A [ f ]Tᴹ} eB u) σ)))
                (coeᴹ {Δ} {B'} {A [ f' ]Tᴹ} eB' (coeᴹ {Δ} {B [ σ ]Tᴹ} {B'} eBB uσ))
      p = tr≈tᴹ (coeCᴹ {Δ} {A [ f ∘ᴹ σ ]Tᴹ} {A [ f' ]Tᴹ} {eh}
                       (coeCᴹ {Δ} {(A [ f ]Tᴹ) [ σ ]Tᴹ} {A [ f ∘ᴹ σ ]Tᴹ} {e∘}
                              (coe[]ᴹ {A = B} {A [ f ]Tᴹ} {eB} {u} {σ})))
           (tr≈tᴹ (cc3 ([]≈ᴹ {A = B} {A [ f ]Tᴹ} {σ} eB) e∘ eh Z uσ)
                  (sym≈tᴹ (cc2 eBB eB' Z uσ)))

  ----------------------------------------------------------------------
  -- The generic triple.

  Θ₃ : Conᴹ
  Θ₃ = ((εᴹ ▷oᴹ) ▷oᴹ) ▷oᴹ

  x₁ x₂ x₃ : ObjM Θ₃
  x₁ = osoM {(εᴹ ▷oᴹ) ▷oᴹ} (osoM {εᴹ ▷oᴹ} (ozM {εᴹ}))
  x₂ = osoM {(εᴹ ▷oᴹ) ▷oᴹ} (ozM {εᴹ ▷oᴹ})
  x₃ = ozM {(εᴹ ▷oᴹ) ▷oᴹ}

  Hbc : Tyᴹ Θ₃
  Hbc = homM {Θ₃} x₂ x₃

  G₁ : Conᴹ
  G₁ = Θ₃ ▷ᴹ Hbc

  Hab : Tyᴹ G₁
  Hab = homM {Θ₃} x₁ x₂ [ wkᴹ {Θ₃} {Hbc} ]Tᴹ

  G : Conᴹ
  G = G₁ ▷ᴹ Hab

  w2 : Subᴹ G Θ₃
  w2 = wkᴹ {Θ₃} {Hbc} ∘ᴹ wkᴹ {G₁} {Hab}

  Hac : Tyᴹ G
  Hac = homM {Θ₃} x₁ x₃ [ w2 ]Tᴹ

  ----------------------------------------------------------------------
  -- The classifying maps and their objects.

  g₀ : {Γ : Conᴹ} (a : ObjM Γ) → Subᴹ Γ (εᴹ ▷oᴹ)
  g₀ {Γ} a = εSᴹ {Γ} ,oᴹ a

  g₀₁ : {Γ : Conᴹ} (a b : ObjM Γ) → Subᴹ Γ ((εᴹ ▷oᴹ) ▷oᴹ)
  g₀₁ a b = g₀ a ,oᴹ b

  gθ : {Γ : Conᴹ} (a b c : ObjM Γ) → Subᴹ Γ Θ₃
  gθ a b c = g₀₁ a b ,oᴹ c

  h₃ : {Γ : Conᴹ} (a b c : ObjM Γ) → _≈sᴹ_ {Γ} {𝕆ᴹ} (x₃ [ gθ a b c ]oM) c
  h₃ a b c = oz,oᴹ {σ = g₀₁ a b} {c}

  h₂ : {Γ : Conᴹ} (a b c : ObjM Γ) → _≈sᴹ_ {Γ} {𝕆ᴹ} (x₂ [ gθ a b c ]oM) b
  h₂ a b c =
    tr≈sᴹ (∘∘ᴹ {σ = ozM {εᴹ ▷oᴹ}} {wkoᴹ {(εᴹ ▷oᴹ) ▷oᴹ}} {gθ a b c})
   (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ozM {εᴹ ▷oᴹ}}) (wko∘,oᴹ {σ = g₀₁ a b} {c}))
          (oz,oᴹ {σ = g₀ a} {b}))

  h₁ : {Γ : Conᴹ} (a b c : ObjM Γ) → _≈sᴹ_ {Γ} {𝕆ᴹ} (x₁ [ gθ a b c ]oM) a
  h₁ {Γ} a b c =
    tr≈sᴹ (∘∘ᴹ {σ = ozM {εᴹ} [ wkoᴹ {εᴹ ▷oᴹ} ]oM} {wkoᴹ {(εᴹ ▷oᴹ) ▷oᴹ}} {gθ a b c})
   (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ozM {εᴹ} [ wkoᴹ {εᴹ ▷oᴹ} ]oM}) (wko∘,oᴹ {σ = g₀₁ a b} {c}))
   (tr≈sᴹ (∘∘ᴹ {σ = ozM {εᴹ}} {wkoᴹ {εᴹ ▷oᴹ}} {g₀₁ a b})
   (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = ozM {εᴹ}}) (wko∘,oᴹ {σ = g₀ a} {b}))
          (oz,oᴹ {σ = εSᴹ {Γ}} {a}))))

  -- The conversions along which the letters are coerced.
  e₁ : {Γ : Conᴹ} (a b c : ObjM Γ) → _≈ᴹ_ {Γ} (homM b c) (Hbc [ gθ a b c ]Tᴹ)
  e₁ {Γ} a b c = sym≈ᴹ (hom[]ᴹ {a = x₂} {x₃} {gθ a b c} (h₂ a b c) (h₃ a b c))

  g₁ : {Γ : Conᴹ} (a b c : ObjM Γ) → Tmᴹ Γ (homM b c) → Subᴹ Γ G₁
  g₁ {Γ} a b c s = _,ᴹ_ {A = Hbc} (gθ a b c) (coeᴹ {Γ} {homM b c} {Hbc [ gθ a b c ]Tᴹ} (e₁ a b c) s)

  -- wk ∘ g₁ ≈s gθ, and hence hom x₁ x₂ [wk] [g₁] ≈ hom a b.
  wkg₁ : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) → _≈sᴹ_ (wkᴹ {Θ₃} {Hbc} ∘ᴹ g₁ a b c s) (gθ a b c)
  wkg₁ {Γ} a b c s = wk∘,ᴹ {A = Hbc} {gθ a b c} {coeᴹ {Γ} {homM b c} {Hbc [ gθ a b c ]Tᴹ} (e₁ a b c) s}

  e₂ : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) → _≈ᴹ_ {Γ} (homM a b) (Hab [ g₁ a b c s ]Tᴹ)
  e₂ {Γ} a b c s =
    sym≈ᴹ (tr≈ᴹ ([∘]ᴹ {A = homM {Θ₃} x₁ x₂} {wkᴹ {Θ₃} {Hbc}} {g₁ a b c s})
                (hom[]ᴹ {a = x₁} {x₂} {wkᴹ {Θ₃} {Hbc} ∘ᴹ g₁ a b c s}
                        (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = x₁}) (wkg₁ a b c s)) (h₁ a b c))
                        (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = x₂}) (wkg₁ a b c s)) (h₂ a b c))))

  g : {Γ : Conᴹ} (a b c : ObjM Γ) → Tmᴹ Γ (homM b c) → Tmᴹ Γ (homM a b) → Subᴹ Γ G
  g {Γ} a b c s t = _,ᴹ_ {A = Hab} (g₁ a b c s) (coeᴹ {Γ} {homM a b} {Hab [ g₁ a b c s ]Tᴹ} (e₂ a b c s) t)

  -- w2 ∘ g ≈s gθ, and hence hom x₁ x₃ [w2] [g] ≈ hom a c.
  w2g : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b)) → _≈sᴹ_ (w2 ∘ᴹ g a b c s t) (gθ a b c)
  w2g {Γ} a b c s t =
    tr≈sᴹ (∘∘ᴹ {σ = wkᴹ {Θ₃} {Hbc}} {wkᴹ {G₁} {Hab}} {g a b c s t})
   (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = wkᴹ {Θ₃} {Hbc}})
               (wk∘,ᴹ {A = Hab} {g₁ a b c s} {coeᴹ {Γ} {homM a b} {Hab [ g₁ a b c s ]Tᴹ} (e₂ a b c s) t}))
          (wkg₁ a b c s))

  E : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
    → _≈ᴹ_ {Γ} (Hac [ g a b c s t ]Tᴹ) (homM a c)
  E {Γ} a b c s t =
    tr≈ᴹ ([∘]ᴹ {A = homM {Θ₃} x₁ x₃} {w2} {g a b c s t})
         (hom[]ᴹ {a = x₁} {x₃} {w2 ∘ᴹ g a b c s t}
                 (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = x₁}) (w2g a b c s t)) (h₁ a b c))
                 (tr≈sᴹ (∘Cᴹ (refl≈sᴹ {σ = x₃}) (w2g a b c s t)) (h₃ a b c)))

  -- gθ is natural: gθ a b c ∘ σ ≈s gθ a′ b′ c′ at related objects.
  gθσ : {Δ Γ : Conᴹ} (σ : Subᴹ Δ Γ) (a b c : ObjM Γ) {a' b' c' : ObjM Δ}
        (ha : _≈sᴹ_ {Δ} {𝕆ᴹ} (a [ σ ]oM) a') (hb : _≈sᴹ_ {Δ} {𝕆ᴹ} (b [ σ ]oM) b')
        (hc : _≈sᴹ_ {Δ} {𝕆ᴹ} (c [ σ ]oM) c')
      → _≈sᴹ_ (gθ a b c ∘ᴹ σ) (gθ a' b' c')
  gθσ {Δ} {Γ} σ a b c {a'} {b'} {c'} ha hb hc =
    tr≈sᴹ (,o∘ᴹ {σ = g₀₁ a b} {c} {σ} hc)
   (,oCᴹ {a = c'} (tr≈sᴹ (,o∘ᴹ {σ = g₀ a} {b} {σ} hb)
                  (,oCᴹ {a = b'} (tr≈sᴹ (,o∘ᴹ {σ = εSᴹ {Γ}} {a} {σ} ha)
                                 (,oCᴹ {a = a'} (εηᴹ {σ = εSᴹ {Γ} ∘ᴹ σ}))))))

  ----------------------------------------------------------------------
  -- The composition from a section over the generic pair.

  module FromSection (mc : Tmᴹ G Hac) where

    mcg : {Γ : Conᴹ} (a b c : ObjM Γ) (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b)) → Tmᴹ Γ (Hac [ g a b c s t ]Tᴹ)
    mcg a b c s t = _[_]tᴹ {A = Hac} mc (g a b c s t)

    comp : CompTy
    comp {Γ} a b c s t = coeᴹ {Γ} {Hac [ g a b c s t ]Tᴹ} {homM a c} (E a b c s t) (mcg a b c s t)

    -- Congruence.
    compC : CompCTy comp
    compC {Γ} a b c {s} {s'} {t} {t'} hs ht =
      tr≈tᴹ (coeCᴹ {Γ} {Hac [ g a b c s t ]Tᴹ} {homM a c} {E a b c s t} ([≈s]tᴹ {A = Hac} {mc} hg))
            (cc2 ([≈s]ᴹ {A = Hac} (sym≈sᴹ hg)) (E a b c s t) (E a b c s' t') (mcg a b c s' t'))
      where
        hg₁ : _≈sᴹ_ (g₁ a b c s) (g₁ a b c s')
        hg₁ = ,Cᴹ {A = Hbc} (refl≈sᴹ {σ = gθ a b c})
                  (tr≈tᴹ (cc2 (e₁ a b c) ([≈s]ᴹ {A = Hbc} (refl≈sᴹ {σ = gθ a b c})) (e₁ a b c) s)
                         (coeCᴹ {Γ} {homM b c} {Hbc [ gθ a b c ]Tᴹ} {e₁ a b c} hs))
        hg : _≈sᴹ_ (g a b c s t) (g a b c s' t')
        hg = ,Cᴹ {A = Hab} hg₁
                 (tr≈tᴹ (cc2 (e₂ a b c s) ([≈s]ᴹ {A = Hab} hg₁) (e₂ a b c s') t)
                        (coeCᴹ {Γ} {homM a b} {Hab [ g₁ a b c s' ]Tᴹ} {e₂ a b c s'} ht))

    -- Naturality, at objects related to the composites.
    compN : CompNTy comp
    compN {Δ} {Γ} σ a b c {a'} {b'} {c'} ha hb hc s t =
      tr≈tᴹ (coeCᴹ {Δ} {homM a c [ σ ]Tᴹ} {homM a' c'} {Hσ}
                   (tr≈tᴹ (coe[]ᴹ {A = Hac [ g a b c s t ]Tᴹ} {homM a c} {E a b c s t} {mcg a b c s t} {σ})
                          (coeCᴹ {Δ} {(Hac [ g a b c s t ]Tᴹ) [ σ ]Tᴹ} {homM a c [ σ ]Tᴹ} {[]≈ᴹ {σ = σ} (E a b c s t)}
                                 (tr≈tᴹ ([∘]tᴹ {A = Hac} {mc} {g a b c s t} {σ})
                                        (coeCᴹ {Δ} {Hac [ g a b c s t ∘ᴹ σ ]Tᴹ} {(Hac [ g a b c s t ]Tᴹ) [ σ ]Tᴹ}
                                               {sym≈ᴹ ([∘]ᴹ {A = Hac} {g a b c s t} {σ})}
                                               ([≈s]tᴹ {A = Hac} {mc} gσ))))))
            (cc4 ([≈s]ᴹ {A = Hac} (sym≈sᴹ gσ)) (sym≈ᴹ ([∘]ᴹ {A = Hac} {g a b c s t} {σ})) ([]≈ᴹ {σ = σ} (E a b c s t)) Hσ
                 (E a' b' c' s'' t'') (mcg a' b' c' s'' t''))
      where
        Hσ = hom[]ᴹ {a = a} {c} {σ} ha hc
        s'' = coeᴹ {Δ} {homM b c [ σ ]Tᴹ} {homM b' c'} (hom[]ᴹ {a = b} {c} {σ} hb hc) (_[_]tᴹ {A = homM b c} s σ)
        t'' = coeᴹ {Δ} {homM a b [ σ ]Tᴹ} {homM a' b'} (hom[]ᴹ {a = a} {b} {σ} ha hb) (_[_]tᴹ {A = homM a b} t σ)
        g₁σ : _≈sᴹ_ (g₁ a b c s ∘ᴹ σ) (g₁ a' b' c' s'')
        g₁σ = pmσ {A = Hbc} {homM b c} {homM b' c'} (gθ a b c) (gθ a' b' c') σ (gθσ σ a b c ha hb hc)
                  (e₁ a b c) (e₁ a' b' c') (hom[]ᴹ {a = b} {c} {σ} hb hc) s
        gσ : _≈sᴹ_ (g a b c s t ∘ᴹ σ) (g a' b' c' s'' t'')
        gσ = pmσ {A = Hab} {homM a b} {homM a' b'} (g₁ a b c s) (g₁ a' b' c' s'') σ g₁σ
                 (e₂ a b c s) (e₂ a' b' c' s'') (hom[]ᴹ {a = a} {b} {σ} ha hb) t
