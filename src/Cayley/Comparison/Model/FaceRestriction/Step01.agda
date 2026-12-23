{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The labels of the arrow type at vertices, edges, and triangles (graph,
-- naturality relation, ternary relation) respect outer equality in all their
-- data.
--
-- The letter tower H (Letters.Base) has three label formers: a vertex
-- graph Hv (level 0), NatI's homN (level 1) and HomT's homT (level 2).
-- Each is compared relationally: the raw data as
-- one packed outer equality, every argument a coercion (CoeOf).
--
--   PkV, hv-c      level 0: (type of objects, graph);
--   PkN, homN-c    level 1: NatI's nine parameters, then four objects,
--                  two object paths and two letters;
--   PkT, homT-c    level 2: HomT's nineteen parameters (three object
--                  types, sixteen module parameters), then six objects,
--                  six object paths, two TriO labels, three letters and
--                  three NatI labels;
--   Mt, St, Smt    the types of a composition, a letter relation and its
--                  closure (NatI's, HomT's and Pkg's m, S, Sm);
--   coeE-co,       Pkg's moves of an edge label (coeE along the vertex
--   coeC-co        paths, coeC along an equality of maps) are coercions.
-- Each proof matches the pack and the coercions on reflᶠ (outer K): the
-- pack first, so that every coercion's type equation is reflexive.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step01 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy ; module Pkg)

------------------------------------------------------------------------
-- The parameter types.

Mt : (O : Set) → (O → O → Set) → Set
Mt O H = (a b c : O) → H b c → H a b → H a c

St : {O O' : Set} → (O → O') → (O → O → Set) → (O' → O' → Set) → Set₁
St {O} ι H H' = (a b : O) → H a b → H' (ι a) (ι b) → Set

Smt : {O O' : Set} (ι : O → O') (H : O → O → Set) (H' : O' → O' → Set) → Mt O H → Mt O' H' → St ι H H' → Set
Smt {O} ι H H' m m' S = (a b c : O) {g' : H b c} {g : H' (ι b) (ι c)} {f' : H a b} {f : H' (ι a) (ι b)}
                      → S b c g' g → S a b f' f → S a c (m a b c g' f') (m' (ι a) (ι b) (ι c) g f)

------------------------------------------------------------------------
-- Level 0.

PkV : Set₁
PkV = Σ Set (λ O → O → O → Set)

hv-c : {Oᵃ Oᵇ : Set} {Hᵃ : Oᵃ → Oᵃ → Set} {Hᵇ : Oᵇ → Oᵇ → Set} → _≡ᶠ_ {A = PkV} (Oᵃ , Hᵃ) (Oᵇ , Hᵇ)
     → {x y : Oᵃ} {x' y' : Oᵇ} → CoeOf x' x → CoeOf y' y → Hᵃ x y ≡ᶠ Hᵇ x' y'
hv-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------
-- Level 1.

PkN : Set₁
PkN = Σ Set (λ O' → Σ Set (λ O → Σ (O' → O) (λ ι → Σ (O' → O' → Set) (λ H' → Σ (O → O → Set) (λ H →
      Σ (Mt O' H') (λ m' → Σ (Mt O H) (λ m → Σ (St ι H' H) (λ S → Smt ι H' H m' m S))))))))

homN-c : {Oᵃ' Oᵃ : Set} {ιᵃ : Oᵃ' → Oᵃ} {Hᵃ' : Oᵃ' → Oᵃ' → Set} {Hᵃ : Oᵃ → Oᵃ → Set} {mᵃ' : Mt Oᵃ' Hᵃ'} {mᵃ : Mt Oᵃ Hᵃ}
         {Sᵃ : St ιᵃ Hᵃ' Hᵃ} {Smᵃ : Smt ιᵃ Hᵃ' Hᵃ mᵃ' mᵃ Sᵃ}
         {Oᵇ' Oᵇ : Set} {ιᵇ : Oᵇ' → Oᵇ} {Hᵇ' : Oᵇ' → Oᵇ' → Set} {Hᵇ : Oᵇ → Oᵇ → Set} {mᵇ' : Mt Oᵇ' Hᵇ'} {mᵇ : Mt Oᵇ Hᵇ}
         {Sᵇ : St ιᵇ Hᵇ' Hᵇ} {Smᵇ : Smt ιᵇ Hᵇ' Hᵇ mᵇ' mᵇ Sᵇ}
       → _≡ᶠ_ {A = PkN} (Oᵃ' , (Oᵃ , (ιᵃ , (Hᵃ' , (Hᵃ , (mᵃ' , (mᵃ , (Sᵃ , Smᵃ))))))))
                        (Oᵇ' , (Oᵇ , (ιᵇ , (Hᵇ' , (Hᵇ , (mᵇ' , (mᵇ , (Sᵇ , Smᵇ))))))))
       → {x₁ y₁ : Oᵃ'} {x₂ y₂ : Oᵃ} {x₁' y₁' : Oᵇ'} {x₂' y₂' : Oᵇ}
       → CoeOf x₁' x₁ → CoeOf y₁' y₁ → CoeOf x₂' x₂ → CoeOf y₂' y₂
       → {p : ιᵃ x₁ ≡ x₂} {q : ιᵃ y₁ ≡ y₂} {p' : ιᵇ x₁' ≡ x₂'} {q' : ιᵇ y₁' ≡ y₂'} → CoeOf p' p → CoeOf q' q
       → {u : Hᵃ' x₁ y₁} {v : Hᵃ x₂ y₂} {u' : Hᵇ' x₁' y₁'} {v' : Hᵇ x₂' y₂'} → CoeOf u' u → CoeOf v' v
       → NatI.homN ιᵃ Hᵃ' Hᵃ mᵃ' mᵃ Sᵃ Smᵃ p q u v ≡ᶠ NatI.homN ιᵇ Hᵇ' Hᵇ mᵇ' mᵇ Sᵇ Smᵇ p' q' u' v'
homN-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
       (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------
-- Level 2.

PkT : Set₁
PkT = Σ Set (λ O₁ → Σ Set (λ O₂ → Σ Set (λ O₃ → Σ (O₁ → O₂) (λ ι₁ → Σ (O₂ → O₃) (λ ι₂ →
      Σ (O₁ → O₁ → Set) (λ H₁ → Σ (O₂ → O₂ → Set) (λ H₂ → Σ (O₃ → O₃ → Set) (λ H₃ →
      Σ (Mt O₁ H₁) (λ m₁ → Σ (Mt O₂ H₂) (λ m₂ → Σ (Mt O₃ H₃) (λ m₃ →
      Σ (St ι₁ H₁ H₂) (λ S₁ → Σ (Smt ι₁ H₁ H₂ m₁ m₂ S₁) (λ Sm₁ →
      Σ (St ι₂ H₂ H₃) (λ S₂ → Σ (Smt ι₂ H₂ H₃ m₂ m₃ S₂) (λ Sm₂ →
      Σ (St (λ a → ι₂ (ι₁ a)) H₁ H₃) (λ S₁₃ → Σ (Smt (λ a → ι₂ (ι₁ a)) H₁ H₃ m₁ m₃ S₁₃) (λ Sm₁₃ →
      Σ ((a b : O₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b)) (λ Tl →
        TlmTy ι₁ ι₂ H₁ H₂ H₃ m₁ m₂ m₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl))))))))))))))))))

homT-c : {O₁ᵃ O₂ᵃ O₃ᵃ : Set} {ι₁ᵃ : O₁ᵃ → O₂ᵃ} {ι₂ᵃ : O₂ᵃ → O₃ᵃ}
         {H₁ᵃ : O₁ᵃ → O₁ᵃ → Set} {H₂ᵃ : O₂ᵃ → O₂ᵃ → Set} {H₃ᵃ : O₃ᵃ → O₃ᵃ → Set}
         {m₁ᵃ : Mt O₁ᵃ H₁ᵃ} {m₂ᵃ : Mt O₂ᵃ H₂ᵃ} {m₃ᵃ : Mt O₃ᵃ H₃ᵃ}
         {S₁ᵃ : St ι₁ᵃ H₁ᵃ H₂ᵃ} {Sm₁ᵃ : Smt ι₁ᵃ H₁ᵃ H₂ᵃ m₁ᵃ m₂ᵃ S₁ᵃ}
         {S₂ᵃ : St ι₂ᵃ H₂ᵃ H₃ᵃ} {Sm₂ᵃ : Smt ι₂ᵃ H₂ᵃ H₃ᵃ m₂ᵃ m₃ᵃ S₂ᵃ}
         {S₁₃ᵃ : St (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ} {Sm₁₃ᵃ : Smt (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ m₁ᵃ m₃ᵃ S₁₃ᵃ}
         {Tlᵃ : (a b : O₁ᵃ) → Tri (S₁ᵃ a b) (S₂ᵃ (ι₁ᵃ a) (ι₁ᵃ b)) (S₁₃ᵃ a b)}
         {Tlmᵃ : TlmTy ι₁ᵃ ι₂ᵃ H₁ᵃ H₂ᵃ H₃ᵃ m₁ᵃ m₂ᵃ m₃ᵃ S₁ᵃ Sm₁ᵃ S₂ᵃ Sm₂ᵃ S₁₃ᵃ Sm₁₃ᵃ Tlᵃ}
         {O₁ᵇ O₂ᵇ O₃ᵇ : Set} {ι₁ᵇ : O₁ᵇ → O₂ᵇ} {ι₂ᵇ : O₂ᵇ → O₃ᵇ}
         {H₁ᵇ : O₁ᵇ → O₁ᵇ → Set} {H₂ᵇ : O₂ᵇ → O₂ᵇ → Set} {H₃ᵇ : O₃ᵇ → O₃ᵇ → Set}
         {m₁ᵇ : Mt O₁ᵇ H₁ᵇ} {m₂ᵇ : Mt O₂ᵇ H₂ᵇ} {m₃ᵇ : Mt O₃ᵇ H₃ᵇ}
         {S₁ᵇ : St ι₁ᵇ H₁ᵇ H₂ᵇ} {Sm₁ᵇ : Smt ι₁ᵇ H₁ᵇ H₂ᵇ m₁ᵇ m₂ᵇ S₁ᵇ}
         {S₂ᵇ : St ι₂ᵇ H₂ᵇ H₃ᵇ} {Sm₂ᵇ : Smt ι₂ᵇ H₂ᵇ H₃ᵇ m₂ᵇ m₃ᵇ S₂ᵇ}
         {S₁₃ᵇ : St (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ} {Sm₁₃ᵇ : Smt (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ m₁ᵇ m₃ᵇ S₁₃ᵇ}
         {Tlᵇ : (a b : O₁ᵇ) → Tri (S₁ᵇ a b) (S₂ᵇ (ι₁ᵇ a) (ι₁ᵇ b)) (S₁₃ᵇ a b)}
         {Tlmᵇ : TlmTy ι₁ᵇ ι₂ᵇ H₁ᵇ H₂ᵇ H₃ᵇ m₁ᵇ m₂ᵇ m₃ᵇ S₁ᵇ Sm₁ᵇ S₂ᵇ Sm₂ᵇ S₁₃ᵇ Sm₁₃ᵇ Tlᵇ}
       → _≡ᶠ_ {A = PkT} (O₁ᵃ , (O₂ᵃ , (O₃ᵃ , (ι₁ᵃ , (ι₂ᵃ , (H₁ᵃ , (H₂ᵃ , (H₃ᵃ , (m₁ᵃ , (m₂ᵃ , (m₃ᵃ ,
                         (S₁ᵃ , (Sm₁ᵃ , (S₂ᵃ , (Sm₂ᵃ , (S₁₃ᵃ , (Sm₁₃ᵃ , (Tlᵃ , Tlmᵃ))))))))))))))))))
                        (O₁ᵇ , (O₂ᵇ , (O₃ᵇ , (ι₁ᵇ , (ι₂ᵇ , (H₁ᵇ , (H₂ᵇ , (H₃ᵇ , (m₁ᵇ , (m₂ᵇ , (m₃ᵇ ,
                         (S₁ᵇ , (Sm₁ᵇ , (S₂ᵇ , (Sm₂ᵇ , (S₁₃ᵇ , (Sm₁₃ᵇ , (Tlᵇ , Tlmᵇ))))))))))))))))))
       → {x₁ y₁ : O₁ᵃ} {x₂ y₂ : O₂ᵃ} {x₃ y₃ : O₃ᵃ} {x₁' y₁' : O₁ᵇ} {x₂' y₂' : O₂ᵇ} {x₃' y₃' : O₃ᵇ}
       → CoeOf x₁' x₁ → CoeOf y₁' y₁ → CoeOf x₂' x₂ → CoeOf y₂' y₂ → CoeOf x₃' x₃ → CoeOf y₃' y₃
       → {px₁₂ : ι₁ᵃ x₁ ≡ x₂} {px₂₃ : ι₂ᵃ x₂ ≡ x₃} {px₁₃ : ι₂ᵃ (ι₁ᵃ x₁) ≡ x₃}
         {px₁₂' : ι₁ᵇ x₁' ≡ x₂'} {px₂₃' : ι₂ᵇ x₂' ≡ x₃'} {px₁₃' : ι₂ᵇ (ι₁ᵇ x₁') ≡ x₃'}
       → CoeOf px₁₂' px₁₂ → CoeOf px₂₃' px₂₃ → CoeOf px₁₃' px₁₃
       → {tx : ObjT.TriO ι₁ᵃ ι₂ᵃ px₁₂ px₂₃ px₁₃} {tx' : ObjT.TriO ι₁ᵇ ι₂ᵇ px₁₂' px₂₃' px₁₃'} → CoeOf tx' tx
       → {py₁₂ : ι₁ᵃ y₁ ≡ y₂} {py₂₃ : ι₂ᵃ y₂ ≡ y₃} {py₁₃ : ι₂ᵃ (ι₁ᵃ y₁) ≡ y₃}
         {py₁₂' : ι₁ᵇ y₁' ≡ y₂'} {py₂₃' : ι₂ᵇ y₂' ≡ y₃'} {py₁₃' : ι₂ᵇ (ι₁ᵇ y₁') ≡ y₃'}
       → CoeOf py₁₂' py₁₂ → CoeOf py₂₃' py₂₃ → CoeOf py₁₃' py₁₃
       → {ty : ObjT.TriO ι₁ᵃ ι₂ᵃ py₁₂ py₂₃ py₁₃} {ty' : ObjT.TriO ι₁ᵇ ι₂ᵇ py₁₂' py₂₃' py₁₃'} → CoeOf ty' ty
       → {u₁ : H₁ᵃ x₁ y₁} {u₂ : H₂ᵃ x₂ y₂} {u₃ : H₃ᵃ x₃ y₃}
         {u₁' : H₁ᵇ x₁' y₁'} {u₂' : H₂ᵇ x₂' y₂'} {u₃' : H₃ᵇ x₃' y₃'}
       → CoeOf u₁' u₁ → CoeOf u₂' u₂ → CoeOf u₃' u₃
       → {h₁₂ : NatI.homN ι₁ᵃ H₁ᵃ H₂ᵃ m₁ᵃ m₂ᵃ S₁ᵃ Sm₁ᵃ px₁₂ py₁₂ u₁ u₂}
         {h₂₃ : NatI.homN ι₂ᵃ H₂ᵃ H₃ᵃ m₂ᵃ m₃ᵃ S₂ᵃ Sm₂ᵃ px₂₃ py₂₃ u₂ u₃}
         {h₁₃ : NatI.homN (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ m₁ᵃ m₃ᵃ S₁₃ᵃ Sm₁₃ᵃ px₁₃ py₁₃ u₁ u₃}
         {h₁₂' : NatI.homN ι₁ᵇ H₁ᵇ H₂ᵇ m₁ᵇ m₂ᵇ S₁ᵇ Sm₁ᵇ px₁₂' py₁₂' u₁' u₂'}
         {h₂₃' : NatI.homN ι₂ᵇ H₂ᵇ H₃ᵇ m₂ᵇ m₃ᵇ S₂ᵇ Sm₂ᵇ px₂₃' py₂₃' u₂' u₃'}
         {h₁₃' : NatI.homN (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ m₁ᵇ m₃ᵇ S₁₃ᵇ Sm₁₃ᵇ px₁₃' py₁₃' u₁' u₃'}
       → CoeOf h₁₂' h₁₂ → CoeOf h₂₃' h₂₃ → CoeOf h₁₃' h₁₃
       → HomT.homT ι₁ᵃ ι₂ᵃ H₁ᵃ H₂ᵃ H₃ᵃ m₁ᵃ m₂ᵃ m₃ᵃ S₁ᵃ Sm₁ᵃ S₂ᵃ Sm₂ᵃ S₁₃ᵃ Sm₁₃ᵃ Tlᵃ Tlmᵃ
                   px₁₂ px₂₃ px₁₃ tx py₁₂ py₂₃ py₁₃ ty u₁ u₂ u₃ h₁₂ h₂₃ h₁₃
         ≡ᶠ HomT.homT ι₁ᵇ ι₂ᵇ H₁ᵇ H₂ᵇ H₃ᵇ m₁ᵇ m₂ᵇ m₃ᵇ S₁ᵇ Sm₁ᵇ S₂ᵇ Sm₂ᵇ S₁₃ᵇ Sm₁₃ᵇ Tlᵇ Tlmᵇ
                      px₁₂' px₂₃' px₁₃' tx' py₁₂' py₂₃' py₁₃' ty' u₁' u₂' u₃' h₁₂' h₂₃' h₁₃'
homT-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
       (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
       (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
       (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

------------------------------------------------------------------------
-- Pkg's moves are coercions.

module _ {I : SSet} (Xf : I → Set) (Hf : (i : I) → Xf i → Xf i → Set)
         (mf : (i : I) (a b c : Xf i) → Hf i b c → Hf i a b → Hf i a c) where
  private
    module P = Pkg Xf Hf mf

  coeE-co : {i i' j j' : I} {e₀ : i' ≡ᵉ i} {e₁ : j' ≡ᵉ j} {ι : Xf i → Xf j} {S : P.Rel i j ι} {Sm : P.Clo i j ι S}
            {x₀ y₀ : Xf i'} {x₁ y₁ : Xf j'} {x₀' y₀' : Xf i} {x₁' y₁' : Xf j}
            {px₀ : trᵉ Xf e₀ x₀ ≡ᶠ x₀'} {py₀ : trᵉ Xf e₀ y₀ ≡ᶠ y₀'} {px₁ : trᵉ Xf e₁ x₁ ≡ᶠ x₁'} {py₁ : trᵉ Xf e₁ y₁ ≡ᶠ y₁'}
            {p : ι x₀' ≡ x₁'} {q : ι y₀' ≡ y₁'}
            {u₀ : Hf i' x₀ y₀} {u₁ : Hf j' x₁ y₁} {u₀' : Hf i x₀' y₀'} {u₁' : Hf j x₁' y₁'}
            {pu₀ : P.trH e₀ px₀ py₀ u₀ ≡ᶠ u₀'} {pu₁ : P.trH e₁ px₁ py₁ u₁ ≡ᶠ u₁'}
            (h : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀' u₁')
          → CoeOf (P.coeE e₀ e₁ ι S Sm px₀ py₀ px₁ py₁ p q pu₀ pu₁ h) h
  coeE-co {e₀ = reflᵉ} {reflᵉ} {px₀ = reflᶠ} {reflᶠ} {reflᶠ} {reflᶠ} {pu₀ = reflᶠ} {reflᶠ} h = cmk reflᶠ reflᶠ

  coeC-co : {i j : I} {ι ι' : Xf i → Xf j} {E : ι ≡ᶠ ι'} {S : P.Rel i j ι} {Sm : P.Clo i j ι S}
            {x₀ y₀ : Xf i} {x₁ y₁ : Xf j} {p : ι x₀ ≡ x₁} {q : ι y₀ ≡ y₁} {u₀ : Hf i x₀ y₀} {u₁ : Hf j x₁ y₁}
            (h : NatI.homN ι (Hf i) (Hf j) (mf i) (mf j) S Sm p q u₀ u₁)
          → CoeOf (P.coeC E S Sm p q h) h
  coeC-co {E = reflᶠ} h = cmk reflᶠ reflᶠ
