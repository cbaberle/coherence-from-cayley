{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- λ-abstraction over objects, and its inverse, commute with substitution,
-- the conversions lamo[] and unlamo[].
--
-- Πo[] is Π[] followed by ΠC (Conversions.Step30.ΠoSub), so unlamo[] is
-- unlam[] followed by unlam-ΠC.  The two substitutions that result (along f
-- ↑, and backwards along χ⁻¹ := ⟨wk, coe vz⟩) meet f ↑o by hsq.  One generic
-- lemma, coe3, is needed besides rules proved before:
--
--   coe3        three coercions from A back to A act as none (one
--               c-same per label);
--   χχ          ⟨ wk , coe ([]≈ d) vz ⟩ ∘ ⟨ wk , coe ([]≈ d′) vz ⟩ ≈s id,
--               any d, d′ (pm∘, then pmC along wkPm at a term
--               relation from coeTx, vzpm and coe3, then ηs);
--   upχ         f ↑ ∘ χ⁻¹ ≈s f ↑o (hsq, ∘assoc, χχ, ∘id);
--   unlamoSub   unlamo[] : (unlamo t) [f ↑o] ≈t unlamo (coe e (t [f])),
--               for any e with Πo[]'s ends: unlamC (coe-coe′ to split e
--               into ΠSub and ΠC), unlamΠC, unlamSub, txC, tx∘, tx≈s
--               along upχ, coe3;
--   lamoSub     lamo[] : (lamo t) [f] ≈t coe e′ (lamo (t [f ↑o])), for
--               any e′ with sym≈ Πo[]'s ends; as lamSub, with ΠoSub and
--               unlamoSub.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step31 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᶠ)
open import Cayley.Comparison.Model.OuterSigma using (_,ᵉ_ ; fstᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (c-co ; c-∘ ; c-same ; cmk ; CMap ; rx ; !m)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz ; tx)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘ ; upm)
open import Cayley.Comparison.Model.Pi using (ΠT)
open import Cayley.Comparison.Model.Lambda using (lam ; unlam)
open import Cayley.Comparison.Model.ObjectPairing using (upo)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Teq ; Seq ; rxEq ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-sym ; seq-trans ; ∘assoc ; ∘id)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (pmC ; pm∘ ; ηs ; ∘C)
open import Cayley.Comparison.Model.Conversions.Step04 using (coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (coe-coe′ ; coeC′ ; txC ; teqH-flip ; tx≈s ; tx∘ ; vzpm ; coeTx)
open import Cayley.Comparison.Model.Conversions.Step07 using (unlam-lam ; lam-unlam)
open import Cayley.Comparison.Model.Conversions.Step28 using (unlamC ; lamC)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠSub)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm ; ΠC)
open import Cayley.Comparison.Model.Conversions.Step30 using (dcO ; χO ; hsq)
open import Cayley.Comparison.Model.Conversions.Step27 using (unlamΠC ; unlamSub)

------------------------------------------------------------------------
-- Three coercions from A back to A act as none.

coe3 : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C : DTw k Γ} (a : Cv k Γ A B) (b : Cv k Γ B C) (c : Cv k Γ C A)
       (t : DSec k Γ A) → Teq k {Γ = Γ} {A} (coeT k {Γ = Γ} {C} {A} c (coeT k {Γ = Γ} {B} {C} b (coeT k {Γ = Γ} {A} {B} a t))) t
coe3 zero    a b c t = record {}
coe3 (suc k) {Γ = Γ} {A} {B} {C} a b c t = coe3 k (fstᵉ a) (fstᵉ b) (fstᵉ c) (fstᵉ t) ,ᵉ
  (λ σ s x → c-same
     (c-∘ (c-co _ _)
          (c-∘ (coeTc k {Γ = Γ} {C} {A} c (coeT (suc k) {Γ = Γ} {B} {C} b (coeT (suc k) {Γ = Γ} {A} {B} a t)) σ s x)
               (c-∘ (coeTc k {Γ = Γ} {B} {C} b (coeT (suc k) {Γ = Γ} {A} {B} a t) σ s x)
                    (coeTc k {Γ = Γ} {A} {B} a t σ s x))))
     (cmk reflᶠ reflᶠ))

------------------------------------------------------------------------
-- ⟨ wk , coe vz ⟩ ∘ ⟨ wk , coe vz ⟩ ≈s id.

module XX (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (dc : Cv k Γ A A') (dc' : Cv k Γ A' A) where
  W = wkm k Γ A
  W' = wkm k Γ A'
  z = vz k Γ A
  z' = vz k Γ A'
  R : Cv k (ext k Γ A) (rx k W A) (rx k W A')
  R = rxCv k W {A} {A'} dc
  R₂ : Cv k (ext k Γ A') (rx k W' A') (rx k W' A)
  R₂ = rxCv k W' {A'} {A} dc'
  t = coeT k {Γ = ext k Γ A} {rx k W A} {rx k W A'} R z
  t' = coeT k {Γ = ext k Γ A'} {rx k W' A'} {rx k W' A} R₂ z'
  ψ : CMap k (ext k Γ A') (ext k Γ A)
  ψ = χm k {Γ = Γ} {A'} {A} dc'
  Wψ = cm∘ k W ψ
  e₁ : Cv k (ext k Γ A') (rx k ψ (rx k W A')) (rx k Wψ A')
  e₁ = cv-sym k {Γ = ext k Γ A'} {rx k Wψ A'} {rx k ψ (rx k W A')} (compT k W ψ A')
  hW : Seq k Wψ W'
  hW = wkPm k W' A t'
  E : Cv k (ext k Γ A') (rx k Wψ A') (rx k W' A')
  E = rxEq k hW A'
  R' : Cv k (ext k Γ A') (rx k ψ (rx k W A)) (rx k ψ (rx k W A'))
  R' = rxCv k ψ {rx k W A} {rx k W A'} R
  V : Cv k (ext k Γ A') (rx k W' A) (rx k ψ (rx k W A))
  V = cv-trans k {Γ = ext k Γ A'} {rx k W' A} {rx k Wψ A} {rx k ψ (rx k W A)}
        (cv-sym k {Γ = ext k Γ A'} {rx k Wψ A} {rx k W' A} (rxEq k hW A)) (compT k W ψ A)
  -- the composite's second component, and its relation to vz.
  u₀ = tx k ψ (rx k W A') t
  u = coeT k {Γ = ext k Γ A'} {rx k ψ (rx k W A')} {rx k Wψ A'} e₁ u₀

  tm : Teq k {Γ = ext k Γ A'} {rx k W' A'} (coeT k {Γ = ext k Γ A'} {rx k Wψ A'} {rx k W' A'} E u) z'
  tm = teq-trans k (coeC′ k E (coeC′ k e₁ (coeTx k ψ R z R')))
         (teq-trans k (coeC′ k E (coeC′ k e₁ (coeC′ k R' (vzpm k W' A t' V))))
           (teq-trans k (coeC′ k E (coeC′ k e₁ (coeC′ k R' (coe-coe′ k R₂ V (cv-trans k R₂ V) z'))))
             (teq-trans k (coeC′ k E (coeC′ k e₁ (coe-coe′ k (cv-trans k R₂ V) R' (cv-trans k (cv-trans k R₂ V) R') z')))
               (coe3 k (cv-trans k (cv-trans k R₂ V) R') e₁ E z'))))

χχ : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A A' : DTw k Γ} (dc : Cv k Γ A A') (dc' : Cv k Γ A' A)
   → Seq k (cm∘ k (χm k {Γ = Γ} {A} {A'} dc) (χm k {Γ = Γ} {A'} {A} dc')) (idm k (ext k Γ A'))
χχ k {Γ = Γ} {A} {A'} dc dc' =
  seq-trans k (pm∘ k W A' t ψ e₁)
    (seq-trans k (pmC k hW A' {u} {z'} tm) (seq-sym k (ηs k Γ A')))
  where open XX k {Γ = Γ} {A} {A'} dc dc'

------------------------------------------------------------------------
-- f ↑ ∘ χ⁻¹ ≈s f ↑o.

upχ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ)
    → Seq k (cm∘ k (upm k f (rx k (!m k Γ) O))
                   (χm k {Γ = Δ} {rx k (!m k Δ) O} {rx k f (rx k (!m k Γ) O)}
                       (cv-sym k {Γ = Δ} {rx k f (rx k (!m k Γ) O)} {rx k (!m k Δ) O} (dcO k O f))))
            (upo k O f)
upχ k {Δ = Δ} {Γ} O f =
  seq-trans k (∘C k (hsq k O f dc) (seq-refl k ψ))
    (seq-trans k (∘assoc k u χ ψ)
      (seq-trans k (∘C k (seq-refl k u) (χχ k {Γ = Δ} {Bf} {BΔ} dc dc')) (∘id k u)))
  where
    BΔ = rx k (!m k Δ) O
    Bf = rx k f (rx k (!m k Γ) O)
    dc = dcO k O f
    dc' = cv-sym k {Γ = Δ} {Bf} {BΔ} dc
    u = upo k O f
    χ = χm k {Γ = Δ} {Bf} {BΔ} dc
    ψ = χm k {Γ = Δ} {BΔ} {Bf} dc'

------------------------------------------------------------------------
-- unlamo[].

module UO (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (B : DTw k (ext k Γ (rx k (!m k Γ) O))) where
  BΓ = rx k (!m k Γ) O
  BΔ = rx k (!m k Δ) O
  Bf = rx k f BΓ
  Π = ΠT k Γ BΓ B
  g = upm k f BΓ
  u = upo k O f
  Bg = rx k g B
  Bu = rx k u B
  dc = dcO k O f
  dc' = cv-sym k {Γ = Δ} {Bf} {BΔ} dc
  ψ = χm k {Γ = Δ} {BΔ} {Bf} dc'
  ΠS : Cv k Δ (rx k f Π) (ΠT k Δ Bf Bg)
  ΠS = ΠSub k f BΓ B
  e₂ : Cv k (ext k Δ Bf) Bg (rx k (χO k O f) Bu)
  e₂ = cv-trans k {Γ = ext k Δ Bf} {Bg} {rx k (cm∘ k u (χO k O f)) B} {rx k (χO k O f) Bu}
         (rxEq k (hsq k O f dc) B) (compT k u (χO k O f) B)
  PC : Cv k Δ (ΠT k Δ Bf Bg) (ΠT k Δ BΔ Bu)
  PC = ΠC k {Γ = Δ} {Bf} {BΔ} Bg Bu dc e₂
  h : Seq k (cm∘ k g ψ) u
  h = upχ k O f
  e₃ : Cv k (ext k Δ BΔ) (rx k (cm∘ k g ψ) B) (rx k ψ Bg)
  e₃ = compT k g ψ B
  e₄ : Cv k (ext k Δ BΔ) Bu (rx k (cm∘ k g ψ) B)
  e₄ = cv-sym k {Γ = ext k Δ BΔ} {rx k (cm∘ k g ψ) B} {Bu} (rxEq k h B)
  e′ : Cv k (ext k Δ BΔ) (rx k ψ Bg) Bu
  e′ = cv-trans k {Γ = ext k Δ BΔ} {rx k ψ Bg} {rx k (cm∘ k g ψ) B} {Bu}
         (cv-sym k {Γ = ext k Δ BΔ} {rx k (cm∘ k g ψ) B} {rx k ψ Bg} e₃) (rxEq k h B)

unlamoSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (B : DTw k (ext k Γ (rx k (!m k Γ) O)))
            (e : Cv k Δ (rx k f (ΠT k Γ (rx k (!m k Γ) O) B)) (ΠT k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B)))
            (t : DSec k Γ (ΠT k Γ (rx k (!m k Γ) O) B))
          → Teq k {Γ = ext k Δ (rx k (!m k Δ) O)} {rx k (upo k O f) B}
                (tx k (upo k O f) B (unlam k Γ (rx k (!m k Γ) O) B t))
                (unlam k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B)
                       (coeT k {Γ = Δ} {rx k f (ΠT k Γ (rx k (!m k Γ) O) B)} {ΠT k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B)} e
                             (tx k f (ΠT k Γ (rx k (!m k Γ) O) B) t)))
unlamoSub k {Δ = Δ} {Γ} O f B e t =
  teq-sym k {Γ = ext k Δ BΔ} {Bu}
    (teq-trans k (unlamC k Δ BΔ Bu (teq-sym k (coe-coe′ k ΠS PC e T)))
      (teq-trans k (unlamΠC k {Γ = Δ} {Bf} {BΔ} Bg Bu dc e₂ e′ S)
        (teq-trans k (coeC′ k e′ (txC k ψ Bg (teq-sym k (unlamSub k f BΓ B ΠS t))))
          (teq-trans k (coeC′ k e′ (tx∘ k g ψ B w e₃))
            (teq-trans k (coeC′ k e′ (coeC′ k e₃ (tx≈s k h B w e₄)))
              (coe3 k e₄ e₃ e′ (tx k u B w)))))))
  where
    open UO k {Δ = Δ} {Γ} O f B
    T = tx k f Π t
    S = coeT k {Γ = Δ} {rx k f Π} {ΠT k Δ Bf Bg} ΠS T
    w = unlam k Γ BΓ B t

------------------------------------------------------------------------
-- lamo[].

lamoSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (O : DTw k (ε k {d})) (f : CMap k Δ Γ) (B : DTw k (ext k Γ (rx k (!m k Γ) O)))
          (eL : Cv k Δ (ΠT k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B)) (rx k f (ΠT k Γ (rx k (!m k Γ) O) B)))
          (t : DSec k (ext k Γ (rx k (!m k Γ) O)) B)
        → Teq k {Γ = Δ} {rx k f (ΠT k Γ (rx k (!m k Γ) O) B)}
              (tx k f (ΠT k Γ (rx k (!m k Γ) O) B) (lam k Γ (rx k (!m k Γ) O) B t))
              (coeT k {Γ = Δ} {ΠT k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B)} {rx k f (ΠT k Γ (rx k (!m k Γ) O) B)} eL
                    (lam k Δ (rx k (!m k Δ) O) (rx k (upo k O f) B) (tx k (upo k O f) B t)))
lamoSub k {Δ = Δ} {Γ} O f B eL t =
  teqH-flip k {Γ = Δ} {rx k f Π} {ΠT k Δ BΔ Bu} P eL {X} {lam k Δ BΔ Bu tu}
    (teq-trans k {Γ = Δ} {ΠT k Δ BΔ Bu} (teq-sym k {Γ = Δ} {ΠT k Δ BΔ Bu} (lam-unlam k Δ BΔ Bu Y))
       (lamC k Δ BΔ Bu
          (teq-trans k {Γ = ext k Δ BΔ} {Bu}
             (teq-sym k {Γ = ext k Δ BΔ} {Bu} (unlamoSub k O f B P (lam k Γ BΓ B t)))
             (txC k u B (unlam-lam k Γ BΓ B t)))))
  where
    open UO k {Δ = Δ} {Γ} O f B
    P : Cv k Δ (rx k f Π) (ΠT k Δ BΔ Bu)
    P = cv-trans k {Γ = Δ} {rx k f Π} {ΠT k Δ Bf Bg} {ΠT k Δ BΔ Bu} ΠS PC
    X = tx k f Π (lam k Γ BΓ B t)
    Y = coeT k {Γ = Δ} {rx k f Π} {ΠT k Δ BΔ Bu} P X
    tu = tx k u B t
