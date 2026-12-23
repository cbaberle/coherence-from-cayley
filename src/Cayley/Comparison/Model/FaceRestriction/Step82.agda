{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- For J, the term over the face is the restricted term, if its type, its
-- point, its motive, and its base are.
--
-- For a face τ, a comparison ι : Γ′ → Rτ Γ, eA : A′ ≈ (RτD A)[ι],
-- ha : coe eA a′ ≈t (RτS a)[ι], any conversion eI of the IdV clause
-- (FaceRestriction.Recursion's tIdV), the context step twice x₂ = x▷
-- (x▷ ι eA) eI (FaceRestriction.Step45, as FaceRestriction.Step83
-- instantiates x▷), eC : C′ ≈ (RτD C)[x₂], the face's conversion e₀′ of the
-- base, eD : D′ ≈ (RτD D)[ι] and hb : coe eD b′ ≈t (RτS b)[ι]:
--
--   mJcT    for any original base d₀ whose labels are coercions of b's
--           (FaceRestriction.Step81.HL0–HL2) and any e₀ : D ≈ C [reflV a],
--           coe eC (Jt Γ′ A′ a′ C′ (coe e₀′ b′)) ≈t
--             (RτS (Jt Γ A a C d₀))[x₂];
--   mJc4T   the same with the original data at K = 4 and d₀ the level-3
--           part of coe e₄ b₄ (HL0–HL2 by coeT-lab):
--           FaceRestriction.Recursion's mJc at the syntax, where 𝓉
--           (Jc C e₀ b) is fstᵉ of the K = 4 Jt.
--
-- Proof: J's naturality along ι is the simplicial model's JNt
-- (Conversions.Step36, a theorem for any k; its base relation from
-- Conversions.Main.secRel and hb), which moves the face's Jt to the
-- restricted data's Jt along JN₂ = ⟨⟨ι ∘ wk², coe X vz⟩ , coe Y vz⟩ (X, Y:
-- FaceRestriction.Step80); there FaceRestriction.Step76.rJ compares it with
-- the original's Jt along ιJg e (e := rIdV⁻¹), with the base relations
-- SX0–SX2 from FaceRestriction.Step81; then [JN₂] (hTx), compt, and the
-- square x₂ ≈s ιJg ∘ JN₂ (FaceRestriction.Step80.seq2G) move the result to
-- [x₂].  The restricted base is coe e₀J (RτS b), with e₀J : RτD D ≈
-- ((RτD C)[ιJg])[reflV (RτS a)]: RτCv e₀, rrx₃ at reflV, and ιJg ∘ reflV
-- (RτS a) ≈s Rτm (reflV a) (seq0F: FaceRestriction.Step80.seq0G, then
-- FaceRestriction.Step50.sreflVG at ι := id).
--
--   mJcA    the assembly over the internal choices (e, X, Y, the square,
--           e₀J, SX0–SX2) as arguments;
--   seq0F, e₀JF   the reflV square and e₀J;
--   MJcTy, MJc4Ty   the clauses' named Π-types.
--
-- Spelling.  The original base is an argument d₀ (not coe e₀ b at K = 3):
-- at the recursion's syntax, coeT N3 (𝓔 e₀) (𝓉 b) with its target C [reflV
-- a] spelled at K = 3 against the interpretation's fstᵉ (coeT N4 …) did not
-- finish in 100 s (the coercion paths compare the target's labels in two
-- spellings), while d₀ := fstᵉ (coeT N4 e₄ b₄) is the interpretation's own
-- term.  Every implicit argument is given.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step82 where

open import Cayley.Foundations.Prelude hiding (id ; _∘_)
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx)
open import Cayley.Comparison.Model.Substitution using (tx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.Reflexivity using (reflV)
open import Cayley.Comparison.Model.J using (Jt)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-refl ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; TeqH ; rxEq ; txEq ; teq-sym)
open import Cayley.Comparison.Model.Conversions.Step01 using (idT ; compT ; seq-refl ; seq-sym ; seq-trans ; ∘id)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; compt)
open import Cayley.Comparison.Model.Conversions.Step03 using (∘C)
open import Cayley.Comparison.Model.Conversions.Step05 using (txid)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.Conversions.Step13 using (JN2N)
open import Cayley.Comparison.Model.Conversions.Step14 using (DppN ; XTy ; YTy)
open import Cayley.Comparison.Model.Conversions.Main using (secRel)
open import Cayley.Comparison.Model.Conversions.Step36 using (JNt)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)
open import Cayley.Comparison.Model.FaceRestriction.Step03 using (N1 ; N2 ; N3)
open import Cayley.Comparison.Model.FaceRestriction.Step11 using (module IX)
open import Cayley.Comparison.Model.FaceRestriction.Step21 using (module RX3)
open import Cayley.Comparison.Model.FaceRestriction.Step06 using (module RS)
open import Cayley.Comparison.Model.FaceRestriction.Step43 using (module RV)
open import Cayley.Comparison.Model.FaceRestriction.Step23 using (module RC)
open import Cayley.Comparison.Model.FaceRestriction.Step69 using (module RJ1)
open import Cayley.Comparison.Model.FaceRestriction.Step75 using (module IJ)
open import Cayley.Comparison.Model.FaceRestriction.Step76 using (module RJ8)
open import Cayley.Comparison.Model.FaceRestriction.Step50 using (module SubP)
open import Cayley.Comparison.Model.FaceRestriction.Step51 using (hTr ; hTx ; hSym)
open import Cayley.Comparison.Model.FaceRestriction.Step80 using (XJ ; YJ ; seq2G ; eI0 ; seq0G)
open import Cayley.Comparison.Model.FaceRestriction.Step81 using (HL0 ; HL1 ; HL2 ; module SXG)
open import Cayley.Comparison.Model.FaceRestriction.Step22 using (coeT-lab)
open import Cayley.Comparison.Model.FaceRestriction.Recursion using (N4)

module JcG {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ using (Rτ₃ ; Rτm₃ ; RτD₃)
  open RS τ using (RτS₃)
  open IX τ using (ι▷)
  open IJ τ using (ιJg)
  open RJ1 τ using (SX0 ; SX1 ; SX2)
  open RV τ using (rIdV)
  open RC τ using (RτCv₃)
  open RX3 τ using (rrx₃)
  open SubP τ using (sreflVG)
  open SXG τ using (sx0G ; sx1G ; sx2G)

  ----------------------------------------------------------------------
  -- The assembly, over the internal choices.

  MJcATy : SSet₁
  MJcATy =
    {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
    {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
    {a' : DSec N3 Γ' A'} {a : DSec N3 Γ A}
    (ha : TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA a' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a)))
    (eI : Cv N3 (ext N3 Γ' A') (P N3 Γ' A' a') (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
    {C' : DTw N3 (DppN N3 Γ' A' a')} {C : DTw N3 (DppN N3 Γ A a)}
    (eC : Cv N3 (DppN N3 Γ' A' a') C' (rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)))
    {D' : DTw N3 Γ'} {D : DTw N3 Γ}
    (e₀' : Cv N3 Γ' D' (rx N3 (reflV N3 Γ' A' a') C')) (e₀ : Cv N3 Γ D (rx N3 (reflV N3 Γ A a) C))
    (eD : Cv N3 Γ' D' (rx N3 ι (RτD₃ Γ D)))
    {b' : DSec N3 Γ' D'} {b : DSec N3 Γ D}
    (hb : TeqH N3 {Γ = Γ'} {D'} {rx N3 ι (RτD₃ Γ D)} eD b' (tx N3 ι (RτD₃ Γ D) (RτS₃ Γ D b)))
    (d₀ : DSec N3 Γ (rx N3 (reflV N3 Γ A a) C))
    (hl₀ : HL0 Γ {D} {rx N3 (reflV N3 Γ A a) C} d₀ b) (hl₁ : HL1 Γ {D} {rx N3 (reflV N3 Γ A a) C} d₀ b) (hl₂ : HL2 Γ {D} {rx N3 (reflV N3 Γ A a) C} d₀ b)
    (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))
            (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
    (X : XTy N3 ι (RτD₃ Γ A) A' a') (Y : YTy N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X)
    (seq2 : Seq N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)))
    (e₀J : Cv N3 (Rτ₃ Γ) (RτD₃ Γ D) (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))))
    (hd₀ : SX0 (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C))) (fstᵉ (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))))) (fstᵉ (fstᵉ (d₀))) (fstᵉ (fstᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)))))
    (hd₁ : SX1 (fstᵉ Γ) (fstᵉ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C)) (fstᵉ (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))) (fstᵉ (d₀)) (fstᵉ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b))))
    (hd₂ : SX2 Γ (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C) (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) (d₀) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)))
    → TeqH N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} eC (Jt N3 Γ' A' a' C' (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')) (tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))

  abstract
   mJcA : MJcATy
   mJcA {Γ'} {Γ} ι {A'} {A} eA {a'} {a} ha eI {C'} {C} eC {D'} {D} e₀' e₀ eD {b'} {b} hb d₀ hl₀ hl₁ hl₂ e X Y seq2 e₀J hd₀ hd₁ hd₂ = final
    where
    eCJ : Cv N3 (DppN N3 Γ' A' a') C' (rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))
    eCJ = cv-trans N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} eC
            (cv-trans N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))}
               (rxEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C)) (compT N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C)))

    E : Cv N3 (DppN N3 Γ' A' a') (rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) (rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C))
    E = cv-trans N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)}
          (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (compT N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C)))
          (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} (rxEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C)))

    -- J along ι (the simplicial model's JNt).
    jn : TeqH N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} eCJ (Jt N3 Γ' A' a' C' (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')) (tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b))))
    jn = JNt N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' eA ha X Y (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) C' eCJ (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)) (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')
               (secRel N3 ι (RτD₃ Γ D) D' (RτS₃ Γ D b) b' eD hb (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) (rx N3 (reflV N3 Γ' A' a') C') e₀J e₀')

    -- J at the restricted data (FaceRestriction.Step76).
    j8 : TeqH N3 {Γ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} (cv-refl N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b))) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))
    j8 = RJ8.rJ τ Γ A a e C (d₀) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (cv-refl N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)) hd₀ hd₁ hd₂

    jA : TeqH N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))}
              (rxCv N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} (cv-refl N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))))
              (tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)))) (tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))))
    jA = hTx N3 {Δ = DppN N3 Γ' A' a'} {Γ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} (cv-refl N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))
             (rxCv N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} (cv-refl N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))) {Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b))} {tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))} j8

    jB : TeqH N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)}
              (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (compT N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C)))
              (tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))) (tx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))
    jB = hSym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (compT N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C))
              (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (compT N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C)))
              {tx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))} {tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))}
              (compt N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))

    jC : TeqH N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)}
              (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} (rxEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C)))
              (tx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))) (tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))
    jC = hSym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} (rxEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C))
              (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} (rxEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C)))
              {tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))} {tx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))}
              (txEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))

    jBC : TeqH N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} E
               (tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))) (tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))
    jBC = hTr N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)}
              (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} (compT N3 {Θ = DppN N3 Γ' A' a'} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (RτD₃ (DppN N3 Γ A a) C)))
              (cv-sym N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C)} (rxEq N3 {Δ = DppN N3 Γ' A' a'} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))} {cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)} seq2 (RτD₃ (DppN N3 Γ A a) C)))
              E {tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))} {tx N3 (cm∘ N3 (ιJg Γ A a e) (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y)) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))} {tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))}
              jB jC

    jABC : TeqH N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} E
                (tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)))) (tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))
    jABC = hTr N3 {Γ = DppN N3 Γ' A' a'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)}
               (rxCv N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)} (cv-refl N3 (DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))) E E
               {tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)))} {tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (tx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))} {tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))}
               jA jBC

    final : TeqH N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} eC (Jt N3 Γ' A' a' C' (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')) (tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))
    final = hTr N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} eCJ E eC
                {Jt N3 Γ' A' a' C' (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')} {tx N3 (JN2N N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X Y) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (Jt N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)) (coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))} e₀J (RτS₃ Γ D b)))} {tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀))}
                jn jABC

  ----------------------------------------------------------------------
  -- The reflV square at the restricted data, and e₀J.

  seq0F : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
        → Seq N3 (cm∘ N3 (ιJg Γ A a e) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) (Rτm₃ (reflV N3 Γ A a))
  seq0F Γ A a e =
    seq-trans N3 {Δ = Rτ₃ Γ} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ιJg Γ A a e) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {cm∘ N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)) (χm N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)) (χm N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} (eI0 N3 {RΓ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} (RτD₃ Γ A) (RτS₃ Γ A a) (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) e (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))))))) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {Rτm₃ (reflV N3 Γ A a)}
      (∘C N3 {Θ = Rτ₃ Γ} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} {ιJg Γ A a e} {cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)) (χm N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)) (χm N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} (eI0 N3 {RΓ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} (RτD₃ Γ A) (RτS₃ Γ A a) (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) e (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))))))} {reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)}
          (seq0G N3 {RΓ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} {Rτ₃ (DppN N3 Γ A a)} (RτD₃ Γ A) (RτS₃ Γ A a) (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))
                 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) e (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))) (eI0 N3 {RΓ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} (RτD₃ Γ A) (RτS₃ Γ A a) (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) e (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))
          (seq-refl N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))))
      (seq-trans N3 {Δ = Rτ₃ Γ} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)) (χm N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)) (χm N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} (eI0 N3 {RΓ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} (RτD₃ Γ A) (RτS₃ Γ A a) (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) e (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))))))) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {cm∘ N3 (Rτm₃ (reflV N3 Γ A a)) (idm N3 (Rτ₃ Γ))} {Rτm₃ (reflV N3 Γ A a)}
          (sreflVG {Rτ₃ Γ} {Γ} (idm N3 (Rτ₃ Γ)) {RτD₃ Γ A} {A} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))) {RτS₃ Γ A a} {a} (teq-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {tx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A) (RτS₃ Γ A a)} {coeT N3 {Γ = Rτ₃ Γ} {RτD₃ Γ A} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))) (RτS₃ Γ A a)} (txid N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a) (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A))))) (eI0 N3 {RΓ = Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} (RτD₃ Γ A) (RτS₃ Γ A a) (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) e (cv-sym N3 {Γ = Rτ₃ Γ} {rx N3 (idm N3 (Rτ₃ Γ)) (RτD₃ Γ A)} {RτD₃ Γ A} (idT N3 (Rτ₃ Γ) (RτD₃ Γ A)))))
          (∘id N3 {Δ = Rτ₃ Γ} {Γ = Rτ₃ (DppN N3 Γ A a)} (Rτm₃ (reflV N3 Γ A a))))

  e₀JF : (Γ : CTw N3 d) (A : DTw N3 Γ) (a : DSec N3 Γ A) (C : DTw N3 (DppN N3 Γ A a)) (D : DTw N3 Γ)
         (e₀ : Cv N3 Γ D (rx N3 (reflV N3 Γ A a) C)) (e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
       → Cv N3 (Rτ₃ Γ) (RτD₃ Γ D) (rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C)))
  e₀JF Γ A a C D e₀ e =
    cv-trans N3 {Γ = Rτ₃ Γ} {RτD₃ Γ D} {RτD₃ Γ (rx N3 (reflV N3 Γ A a) C)} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))}
      (RτCv₃ Γ {D} {rx N3 (reflV N3 Γ A a) C} e₀)
      (cv-trans N3 {Γ = Rτ₃ Γ} {RτD₃ Γ (rx N3 (reflV N3 Γ A a) C)} {rx N3 (Rτm₃ (reflV N3 Γ A a)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))}
        (rrx₃ {Γ} {DppN N3 Γ A a} (reflV N3 Γ A a) C)
        (cv-trans N3 {Γ = Rτ₃ Γ} {rx N3 (Rτm₃ (reflV N3 Γ A a)) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (cm∘ N3 (ιJg Γ A a e) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))) (RτD₃ (DppN N3 Γ A a) C)} {rx N3 (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))}
          (rxEq N3 {Δ = Rτ₃ Γ} {Γ = Rτ₃ (DppN N3 Γ A a)} {Rτm₃ (reflV N3 Γ A a)} {cm∘ N3 (ιJg Γ A a e) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))}
                (seq-sym N3 {Δ = Rτ₃ Γ} {Γ = Rτ₃ (DppN N3 Γ A a)} {cm∘ N3 (ιJg Γ A a e) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} {Rτm₃ (reflV N3 Γ A a)} (seq0F Γ A a e)) (RτD₃ (DppN N3 Γ A a) C))
          (compT N3 {Θ = Rτ₃ Γ} {Δ = DppN N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} {Γ = Rτ₃ (DppN N3 Γ A a)} (ιJg Γ A a e) (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (RτD₃ (DppN N3 Γ A a) C))))

  ----------------------------------------------------------------------
  -- The clause.

  MJcTy : SSet₁
  MJcTy =
    {Γ' : CTw N3 d'} {Γ : CTw N3 d} (ι : CMap N3 Γ' (Rτ₃ Γ))
    {A' : DTw N3 Γ'} {A : DTw N3 Γ} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ Γ A)))
    {a' : DSec N3 Γ' A'} {a : DSec N3 Γ A}
    (ha : TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA a' (tx N3 ι (RτD₃ Γ A) (RτS₃ Γ A a)))
    (eI : Cv N3 (ext N3 Γ' A') (P N3 Γ' A' a') (rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))))
    {C' : DTw N3 (DppN N3 Γ' A' a')} {C : DTw N3 (DppN N3 Γ A a)}
    (eC : Cv N3 (DppN N3 Γ' A' a') C' (rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)))
    {D' : DTw N3 Γ'} {D : DTw N3 Γ}
    (e₀' : Cv N3 Γ' D' (rx N3 (reflV N3 Γ' A' a') C')) (e₀ : Cv N3 Γ D (rx N3 (reflV N3 Γ A a) C))
    (eD : Cv N3 Γ' D' (rx N3 ι (RτD₃ Γ D)))
    {b' : DSec N3 Γ' D'} {b : DSec N3 Γ D}
    (hb : TeqH N3 {Γ = Γ'} {D'} {rx N3 ι (RτD₃ Γ D)} eD b' (tx N3 ι (RτD₃ Γ D) (RτS₃ Γ D b)))
    (d₀ : DSec N3 Γ (rx N3 (reflV N3 Γ A a) C))
    (hl₀ : HL0 Γ {D} {rx N3 (reflV N3 Γ A a) C} d₀ b) (hl₁ : HL1 Γ {D} {rx N3 (reflV N3 Γ A a) C} d₀ b) (hl₂ : HL2 Γ {D} {rx N3 (reflV N3 Γ A a) C} d₀ b)
    → TeqH N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C)} eC (Jt N3 Γ' A' a' C' (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')) (tx N3 (cm∘ N3 (ι▷ (ext N3 Γ A) (P N3 Γ A a)) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ Γ A) (cm∘ N3 (upm N3 ι (RτD₃ Γ A)) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ Γ A)} eA))) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} eI))) (RτD₃ (DppN N3 Γ A a) C) (RτS₃ (DppN N3 Γ A a) C (Jt N3 Γ A a C d₀)))

  abstract
   mJcT : MJcTy
   mJcT {Γ'} {Γ} ι {A'} {A} eA {a'} {a} ha eI {C'} {C} eC {D'} {D} e₀' e₀ eD {b'} {b} hb d₀ hl₀ hl₁ hl₂ =
     mJcA ι {A'} {A} eA {a'} {a} ha eI {C'} {C} eC {D'} {D} e₀' e₀ eD {b'} {b} hb d₀ hl₀ hl₁ hl₂ e X Y
       (seq2G N3 {Γ' = Γ'} {Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} {Rτ₃ (ext N3 (ext N3 Γ A) (P N3 Γ A a))} ι (RτD₃ Γ A) (RτS₃ Γ A a)
              {A'} eA a' (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) (ι▷ (ext N3 Γ A) (P N3 Γ A a)) eI e X Y)
       (e₀JF Γ A a C D e₀ e)
       (sx0G Γ D (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C) (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) d₀ b hl₀ (e₀JF Γ A a C D e₀ e))
       (sx1G Γ D (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C) (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) d₀ b hl₁ (e₀JF Γ A a C D e₀ e))
       (sx2G Γ D (rx N3 {d} {Γ} {ext N3 (ext N3 Γ A) (P N3 Γ A a)} (reflV N3 Γ A a) C) (rx N3 {d'} {Rτ₃ Γ} {ext N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a))} (reflV N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 (ιJg Γ A a e) (RτD₃ (DppN N3 Γ A a) C))) d₀ b hl₂ (e₀JF Γ A a C D e₀ e))
    where
     e : Cv N3 (ext N3 (Rτ₃ Γ) (RτD₃ Γ A)) (P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)) (rx N3 {d'} {ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {Rτ₃ (ext N3 Γ A)} (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)))
     e = cv-sym N3 {Γ = ext N3 (Rτ₃ Γ) (RτD₃ Γ A)} {rx N3 (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a))} {P N3 (Rτ₃ Γ) (RτD₃ Γ A) (RτS₃ Γ A a)} (rIdV Γ A a)
     X : XTy N3 ι (RτD₃ Γ A) A' a'
     X = XJ N3 {Δ = Γ'} {Γ = Rτ₃ Γ} ι (RτD₃ Γ A) A' a' eA
     Y : YTy N3 ι (RτD₃ Γ A) (RτS₃ Γ A a) A' a' X
     Y = YJ N3 {Γ' = Γ'} {Rτ₃ Γ} {Rτ₃ (ext N3 Γ A)} ι (RτD₃ Γ A) (RτS₃ Γ A a) {A'} eA a' (ι▷ Γ A) (RτD₃ (ext N3 Γ A) (P N3 Γ A a)) eI e X

  ----------------------------------------------------------------------
  -- The clause with the original data at K = 4: the original base is
  -- the level-3 part of coe e₄ b₄ (its labels are coeT's, HL0–HL2 by
  -- FaceRestriction.Step22.coeT-lab), so that at F5's syntax the clause's terms are
  -- the interpretation's own (𝓉 (Jc C e₀ b) is fstᵉ of Jt at K = 4).

  MJc4Ty : SSet₁
  MJc4Ty =
    {Γ' : CTw N3 d'} {Γ₄ : CTw N4 d} (ι : CMap N3 Γ' (Rτ₃ (fstᵉ Γ₄)))
    {A' : DTw N3 Γ'} {A₄ : DTw N4 Γ₄} (eA : Cv N3 Γ' A' (rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))))
    {a' : DSec N3 Γ' A'} {a₄ : DSec N4 Γ₄ A₄}
    (ha : TeqH N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA a' (tx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄)) (RτS₃ (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄))))
    (eI : Cv N3 (ext N3 Γ' A') (P N3 Γ' A' a') (rx N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))))
    {C' : DTw N3 (DppN N3 Γ' A' a')} {C₄ : DTw N4 (ext N4 (ext N4 Γ₄ A₄) (P N4 Γ₄ A₄ a₄))}
    (eC : Cv N3 (DppN N3 Γ' A' a') C' (rx N3 (cm∘ N3 (ι▷ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄))) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))} eI))) (RτD₃ (DppN N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)) (fstᵉ C₄))))
    {D' : DTw N3 Γ'} {D₄ : DTw N4 Γ₄}
    (e₀' : Cv N3 Γ' D' (rx N3 (reflV N3 Γ' A' a') C')) (e₄ : Cv N4 Γ₄ D₄ (rx N4 (reflV N4 Γ₄ A₄ a₄) C₄))
    (eD : Cv N3 Γ' D' (rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ D₄))))
    {b' : DSec N3 Γ' D'} {b₄ : DSec N4 Γ₄ D₄}
    (hb : TeqH N3 {Γ = Γ'} {D'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ D₄))} eD b' (tx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ D₄)) (RτS₃ (fstᵉ Γ₄) (fstᵉ D₄) (fstᵉ b₄))))
    → TeqH N3 {Γ = DppN N3 Γ' A' a'} {C'} {rx N3 (cm∘ N3 (ι▷ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄))) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))} eI))) (RτD₃ (DppN N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)) (fstᵉ C₄))} eC (Jt N3 Γ' A' a' C' (coeT N3 {Γ = Γ'} {D'} {rx N3 (reflV N3 Γ' A' a') C'} e₀' b')) (tx N3 (cm∘ N3 (ι▷ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄))) (cm∘ N3 (upm N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))) (χm N3 {Γ = ext N3 Γ' A'} {P N3 Γ' A' a'} {rx N3 (cm∘ N3 (ι▷ (fstᵉ Γ₄) (fstᵉ A₄)) (cm∘ N3 (upm N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))) (χm N3 {Γ = Γ'} {A'} {rx N3 ι (RτD₃ (fstᵉ Γ₄) (fstᵉ A₄))} eA))) (RτD₃ (ext N3 (fstᵉ Γ₄) (fstᵉ A₄)) (P N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)))} eI))) (RτD₃ (DppN N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)) (fstᵉ C₄)) (RτS₃ (DppN N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄)) (fstᵉ C₄) (Jt N3 (fstᵉ Γ₄) (fstᵉ A₄) (fstᵉ a₄) (fstᵉ C₄) (fstᵉ (coeT N4 {Γ = Γ₄} {D₄} {rx N4 (reflV N4 Γ₄ A₄ a₄) C₄} e₄ b₄)))))

  abstract
   mJc4T : MJc4Ty
   mJc4T {Γ'} {Γ₄} ι {A'} {A₄} eA {a'} {a₄} ha eI {C'} {C₄} eC {D'} {D₄} e₀' e₄ eD {b'} {b₄} hb =
     mJcT {Γ'} {fstᵉ Γ₄} ι {A'} {fstᵉ A₄} eA {a'} {fstᵉ a₄} ha eI {C'} {fstᵉ C₄} eC {D'} {fstᵉ D₄} e₀' (fstᵉ e₄) eD
          {b'} {fstᵉ b₄} hb (fstᵉ (coeT N4 {Γ = Γ₄} {D₄} {rx N4 (reflV N4 Γ₄ A₄ a₄) C₄} e₄ b₄))
          (λ σ γ → coeT-lab zero {d} {fstᵉ (fstᵉ (fstᵉ Γ₄))} {fstᵉ (fstᵉ (fstᵉ D₄))} {fstᵉ (fstᵉ (fstᵉ (rx N4 (reflV N4 Γ₄ A₄ a₄) C₄)))}
                               (fstᵉ (fstᵉ (fstᵉ e₄))) (fstᵉ (fstᵉ (fstᵉ b₄))) σ tt γ)
          (λ σ s γ → coeT-lab N1 {d} {fstᵉ (fstᵉ Γ₄)} {fstᵉ (fstᵉ D₄)} {fstᵉ (fstᵉ (rx N4 (reflV N4 Γ₄ A₄ a₄) C₄))}
                                (fstᵉ (fstᵉ e₄)) (fstᵉ (fstᵉ b₄)) σ s γ)
          (λ σ s γ → coeT-lab N2 {d} {fstᵉ Γ₄} {fstᵉ D₄} {fstᵉ (rx N4 (reflV N4 Γ₄ A₄ a₄) C₄)} (fstᵉ e₄) (fstᵉ b₄) σ s γ)
