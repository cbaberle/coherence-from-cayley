{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- How liftings of a substitution compose with each other, with extensions,
-- and with the context maps of conversions.
--
-- No face is involved.  For f : Δ → Γ, a type A over Γ, and a conversion
-- e : B ≈ A [f], the map
--
--   f ↑ ∘ χm e : Δ ▷ B → Γ ▷ A
--
-- (FaceRestriction.Step45's context step, without ι▷) is ⟨f ∘ wk , coe vz⟩
-- for any coercion of the variable (upχNF: ↑-def, ,∘, ,C along wkPm and a
-- term relation from coeTx and vzpm).  Hence, with every conversion free:
--
--   upχPm    (f ↑ ∘ χm e) ∘ ⟨g , s⟩ ≈s ⟨f ∘ g , coe s⟩;
--   upχC     f ≈s f′ ⊢ f ↑ ∘ χm e ≈s f′ ↑ ∘ χm e′;
--   upχ∘     (f ↑ ∘ χm e) ∘ (g ↑ ∘ χm e′) ≈s (f ∘ g) ↑ ∘ χm e″;
--   χmUpχ    χm dc ∘ (g ↑ ∘ χm e) ≈s g ↑ ∘ χm e′;
--   upmχ     f ↑ ≈s f ↑ ∘ χm e (e : A [f] ≈ A [f]);
--
-- and for the object extension (Model.ObjectPairing):
--
--   upoPmo   f ↑o ∘ (g ,o a) ≈s (f ∘ g) ,o a  (,o∘, wko∘,o, oz,o);
--   upoUpo   f ↑o ∘ g ↑o ≈s (f ∘ g) ↑o;
--   upoC     f ≈s g ⊢ f ↑o ≈s g ↑o;
--   upoB     fstᵉ (f ↑o) ≈s (fstᵉ f) ↑o, one level down: judgmental,
--            but checked as such it takes 50 s at K = 4 (Agda compares the
--            whnfs of the two spellings); as ,oC and ,oCo along three
--            cheap ≡ᵉ, instant (seqOf: ≡ᵉ gives ≈s).
--
-- Term relations over abstract data (the coercions all free, so every
-- step is coe-coe′, coeC′ and one model rule):
--
--   coe3m, coe4m  n coercions in a row are any one;
--   tmPm     the pairing clause's term relation (coeTx, the hypothesis);
--   tmSm     ⟨coe a′⟩'s against a′'s hypothesis;
--   tmRefl   the reflV clause's: rflC′ along the hypothesis (IdCv),
--            rfl[]′ along ι (IdSub), the restriction of refl given.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step48 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; suc ; _≡ᵉ_ ; reflᵉ)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ)
open import Cayley.Comparison.Model.Contexts using (CTw ; DTw)
open import Cayley.Comparison.Model.Terms using (ε ; ext ; DSec)
open import Cayley.Comparison.Model.Reindexing using (CMap ; rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Substitution using (wkm ; vz ; tx)
open import Cayley.Comparison.Model.MapComposition using (cm∘ ; upm)
open import Cayley.Comparison.Model.ObjectPairing using (pmo ; upo)
open import Cayley.Comparison.Model.IdentityTypes using (IdT)
open import Cayley.Comparison.Model.Reflexivity using (reflT)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; coeT ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; Teq ; TeqH ; rxEq ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (compT ; seq-refl ; seq-sym ; seq-trans ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (pmC ; pm∘ ; upDef ; ∘C)
open import Cayley.Comparison.Model.Conversions.Step04 using (pmoC ; pmo∘ ; wkoPmo)
open import Cayley.Comparison.Model.Conversions.Step06 using (pmoCo ; ozPmo)
open import Cayley.Comparison.Model.Conversions.Step05 using (coe-coe′ ; coeC′ ; coeTx ; vzpm ; txC ; teqH-flip)
open import Cayley.Comparison.Model.Conversions.Step32 using (rfl[]′ ; rflC′)
open import Cayley.Comparison.Model.Conversions.Step21 using (IdSub)
open import Cayley.Comparison.Model.Conversions.Step23 using (IdCv)
open import Cayley.Comparison.Model.Conversions.Step25 using (χm)
open import Cayley.Comparison.Model.FaceRestriction.Step30 using (χmPm)

------------------------------------------------------------------------
-- Coercions in a row.

coe3m : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C D : DTw k Γ} (e : Cv k Γ A B) (c : Cv k Γ B C) (r : Cv k Γ C D)
        (z : Cv k Γ A D) (t : DSec k Γ A)
      → Teq k {Γ = Γ} {D} (coeT k {Γ = Γ} {C} {D} r (coeT k {Γ = Γ} {B} {C} c (coeT k {Γ = Γ} {A} {B} e t)))
            (coeT k {Γ = Γ} {A} {D} z t)
coe3m k {Γ = Γ} {A} {B} {C} {D} e c r z t =
  teq-trans k (coeC′ k r (coe-coe′ k e c (cv-trans k e c) t)) (coe-coe′ k (cv-trans k e c) r z t)

coe4m : (k : ℕᵉ) {d : ℕᵉ} {Γ : CTw k d} {A B C D E : DTw k Γ} (a : Cv k Γ A B) (b : Cv k Γ B C) (c : Cv k Γ C D)
        (r : Cv k Γ D E) (z : Cv k Γ A E) (t : DSec k Γ A)
      → Teq k {Γ = Γ} {E} (coeT k {Γ = Γ} {D} {E} r (coeT k {Γ = Γ} {C} {D} c (coeT k {Γ = Γ} {B} {C} b (coeT k {Γ = Γ} {A} {B} a t))))
            (coeT k {Γ = Γ} {A} {E} z t)
coe4m k {Γ = Γ} {A} {B} {C} {D} {E} a b c r z t =
  teq-trans k (coeC′ k r (coeC′ k c (coe-coe′ k a b (cv-trans k a b) t))) (coe3m k (cv-trans k a b) c r z t)

------------------------------------------------------------------------
-- The lifting along a conversion, in pairing form.

upχNF : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {B : DTw k Δ} (e : Cv k Δ B (rx k f A))
        (E : Cv k (ext k Δ B) (rx k (wkm k Δ B) B) (rx k (cm∘ k f (wkm k Δ B)) A))
      → Seq k (cm∘ k (upm k f A) (χm k {Γ = Δ} {B} {rx k f A} e))
              (pm k (cm∘ k f (wkm k Δ B)) A (coeT k E (vz k Δ B)))
upχNF k {Δ = Δ} {Γ} f A {B} e E =
  seq-trans k (∘C k (upDef k f A e₁) (seq-refl k χ))
    (seq-trans k (pm∘ k (cm∘ k f W) A (coeT k e₁ V) χ e₂)
      (pmC k h A tm))
  where
    Bf = rx k f A
    W = wkm k Δ Bf
    V = vz k Δ Bf
    WB = wkm k Δ B
    z = vz k Δ B
    R : Cv k (ext k Δ B) (rx k WB B) (rx k WB Bf)
    R = rxCv k WB {B} {Bf} e
    t : DSec k (ext k Δ B) (rx k WB Bf)
    t = coeT k R z
    χ : CMap k (ext k Δ B) (ext k Δ Bf)
    χ = χm k {Γ = Δ} {B} {Bf} e
    e₁ : Cv k (ext k Δ Bf) (rx k W Bf) (rx k (cm∘ k f W) A)
    e₁ = cv-sym k (compT k f W A)
    e₂ : Cv k (ext k Δ B) (rx k χ (rx k (cm∘ k f W) A)) (rx k (cm∘ k (cm∘ k f W) χ) A)
    e₂ = cv-sym k (compT k (cm∘ k f W) χ A)
    h : Seq k (cm∘ k (cm∘ k f W) χ) (cm∘ k f WB)
    h = seq-trans k (∘assoc k f W χ) (∘C k (seq-refl k f) (wkPm k WB Bf t))
    e₃ : Cv k (ext k Δ B) (rx k χ (rx k W Bf)) (rx k χ (rx k (cm∘ k f W) A))
    e₃ = rxCv k χ e₁
    e₄ : Cv k (ext k Δ B) (rx k WB Bf) (rx k χ (rx k W Bf))
    e₄ = cv-trans k (cv-sym k (rxEq k (wkPm k WB Bf t) Bf)) (compT k W χ Bf)
    tm : Teq k (coeT k (rxEq k h A) (coeT k e₂ (tx k χ (rx k (cm∘ k f W) A) (coeT k e₁ V)))) (coeT k E z)
    tm = teq-trans k (coeC′ k (rxEq k h A) (coeC′ k e₂ (coeTx k χ e₁ V e₃)))
           (teq-trans k (coeC′ k (rxEq k h A) (coeC′ k e₂ (coeC′ k e₃ (vzpm k WB Bf t e₄))))
             (teq-trans k (coeC′ k (rxEq k h A) (coeC′ k e₂ (coeC′ k e₃ (coe-coe′ k R e₄ (cv-trans k R e₄) z))))
               (coe4m k (cv-trans k R e₄) e₃ e₂ (rxEq k h A) E z)))

-- (f ↑ ∘ χm e) ∘ ⟨g , s⟩ ≈s ⟨f ∘ g , coe s⟩.
upχPm : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {B : DTw k Δ} (e : Cv k Δ B (rx k f A))
        (g : CMap k Θ Δ) (s : DSec k Θ (rx k g B)) (E : Cv k Θ (rx k g B) (rx k (cm∘ k f g) A))
      → Seq k (cm∘ k (cm∘ k (upm k f A) (χm k {Γ = Δ} {B} {rx k f A} e)) (pm k g B s))
              (pm k (cm∘ k f g) A (coeT k E s))
upχPm k {Θ = Θ} {Δ} {Γ} f A {B} e g s E =
  seq-trans k (∘C k (upχNF k f A e E₁) (seq-refl k p))
    (seq-trans k (pm∘ k (cm∘ k f WB) A (coeT k E₁ z) p e₂)
      (pmC k h A tm))
  where
    WB = wkm k Δ B
    z = vz k Δ B
    p = pm k g B s
    E₁ : Cv k (ext k Δ B) (rx k WB B) (rx k (cm∘ k f WB) A)
    E₁ = cv-trans k (rxCv k WB e) (cv-sym k (compT k f WB A))
    e₂ : Cv k Θ (rx k p (rx k (cm∘ k f WB) A)) (rx k (cm∘ k (cm∘ k f WB) p) A)
    e₂ = cv-sym k (compT k (cm∘ k f WB) p A)
    h : Seq k (cm∘ k (cm∘ k f WB) p) (cm∘ k f g)
    h = seq-trans k (∘assoc k f WB p) (∘C k (seq-refl k f) (wkPm k g B s))
    e₃ : Cv k Θ (rx k p (rx k WB B)) (rx k p (rx k (cm∘ k f WB) A))
    e₃ = rxCv k p E₁
    e₄ : Cv k Θ (rx k g B) (rx k p (rx k WB B))
    e₄ = cv-trans k (cv-sym k (rxEq k (wkPm k g B s) B)) (compT k WB p B)
    tm : Teq k (coeT k (rxEq k h A) (coeT k e₂ (tx k p (rx k (cm∘ k f WB) A) (coeT k E₁ z)))) (coeT k E s)
    tm = teq-trans k (coeC′ k (rxEq k h A) (coeC′ k e₂ (coeTx k p E₁ z e₃)))
           (teq-trans k (coeC′ k (rxEq k h A) (coeC′ k e₂ (coeC′ k e₃ (vzpm k g B s e₄))))
             (coe4m k e₄ e₃ e₂ (rxEq k h A) E s))

-- Congruence in the map, with the conversions free.
upχC : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f f' : CMap k Δ Γ} (hf : Seq k f f') (A : DTw k Γ) {B : DTw k Δ}
       (e : Cv k Δ B (rx k f A)) (e' : Cv k Δ B (rx k f' A))
     → Seq k (cm∘ k (upm k f A) (χm k {Γ = Δ} {B} {rx k f A} e))
             (cm∘ k (upm k f' A) (χm k {Γ = Δ} {B} {rx k f' A} e'))
upχC k {Δ = Δ} {Γ} {f} {f'} hf A {B} e e' =
  seq-trans k (upχNF k f A e E)
    (seq-trans k (pmC k h A (coe-coe′ k E (rxEq k h A) E' z)) (seq-sym k (upχNF k f' A e' E')))
  where
    WB = wkm k Δ B
    z = vz k Δ B
    E : Cv k (ext k Δ B) (rx k WB B) (rx k (cm∘ k f WB) A)
    E = cv-trans k (rxCv k WB e) (cv-sym k (compT k f WB A))
    E' : Cv k (ext k Δ B) (rx k WB B) (rx k (cm∘ k f' WB) A)
    E' = cv-trans k (rxCv k WB e') (cv-sym k (compT k f' WB A))
    h : Seq k (cm∘ k f WB) (cm∘ k f' WB)
    h = ∘C k hf (seq-refl k WB)

-- Composition.
upχ∘ : (k : ℕᵉ) {d : ℕᵉ} {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) {B : DTw k Δ} (e : Cv k Δ B (rx k f A))
       (g : CMap k Θ Δ) {C : DTw k Θ} (e' : Cv k Θ C (rx k g B)) (e'' : Cv k Θ C (rx k (cm∘ k f g) A))
     → Seq k (cm∘ k (cm∘ k (upm k f A) (χm k {Γ = Δ} {B} {rx k f A} e)) (cm∘ k (upm k g B) (χm k {Γ = Θ} {C} {rx k g B} e')))
             (cm∘ k (upm k (cm∘ k f g) A) (χm k {Γ = Θ} {C} {rx k (cm∘ k f g) A} e''))
upχ∘ k {Θ = Θ} {Δ} {Γ} f A {B} e g {C} e' e'' =
  seq-trans k (∘C k (seq-refl k X) (upχNF k g B e' E₂))
    (seq-trans k (upχPm k f A e (cm∘ k g WC) (coeT k E₂ z) E₃)
      (seq-trans k (pmC k h A (coe3m k E₂ E₃ (rxEq k h A) E₄ z)) (seq-sym k (upχNF k (cm∘ k f g) A e'' E₄))))
  where
    X = cm∘ k (upm k f A) (χm k {Γ = Δ} {B} {rx k f A} e)
    WC = wkm k Θ C
    z = vz k Θ C
    E₂ : Cv k (ext k Θ C) (rx k WC C) (rx k (cm∘ k g WC) B)
    E₂ = cv-trans k (rxCv k WC e') (cv-sym k (compT k g WC B))
    E₃ : Cv k (ext k Θ C) (rx k (cm∘ k g WC) B) (rx k (cm∘ k f (cm∘ k g WC)) A)
    E₃ = cv-trans k (rxCv k (cm∘ k g WC) e) (cv-sym k (compT k f (cm∘ k g WC) A))
    E₄ : Cv k (ext k Θ C) (rx k WC C) (rx k (cm∘ k (cm∘ k f g) WC) A)
    E₄ = cv-trans k (rxCv k WC e'') (cv-sym k (compT k (cm∘ k f g) WC A))
    h : Seq k (cm∘ k f (cm∘ k g WC)) (cm∘ k (cm∘ k f g) WC)
    h = seq-sym k (∘assoc k f g WC)

-- A conversion's map absorbed into a lifting.
χmUpχ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {C C' : DTw k Γ} (dc : Cv k Γ C C') (g : CMap k Δ Γ) {B : DTw k Δ}
        (e : Cv k Δ B (rx k g C)) (e' : Cv k Δ B (rx k g C'))
      → Seq k (cm∘ k (χm k {Γ = Γ} {C} {C'} dc) (cm∘ k (upm k g C) (χm k {Γ = Δ} {B} {rx k g C} e)))
              (cm∘ k (upm k g C') (χm k {Γ = Δ} {B} {rx k g C'} e'))
χmUpχ k {Δ = Δ} {Γ} {C} {C'} dc g {B} e e' =
  seq-trans k (∘C k (seq-refl k (χm k {Γ = Γ} {C} {C'} dc)) (upχNF k g C e E))
    (seq-trans k (χmPm k (cm∘ k g WB) dc {coeT k E z} {coeT k E' z} (coe-coe′ k E (rxCv k (cm∘ k g WB) dc) E' z))
      (seq-sym k (upχNF k g C' e' E')))
  where
    WB = wkm k Δ B
    z = vz k Δ B
    E : Cv k (ext k Δ B) (rx k WB B) (rx k (cm∘ k g WB) C)
    E = cv-trans k (rxCv k WB e) (cv-sym k (compT k g WB C))
    E' : Cv k (ext k Δ B) (rx k WB B) (rx k (cm∘ k g WB) C')
    E' = cv-trans k (rxCv k WB e') (cv-sym k (compT k g WB C'))

-- f ↑ is f ↑ ∘ χm e at any e : A [f] ≈ A [f].
upmχ : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (e : Cv k Δ (rx k f A) (rx k f A))
     → Seq k (upm k f A) (cm∘ k (upm k f A) (χm k {Γ = Δ} {rx k f A} {rx k f A} e))
upmχ k {Δ = Δ} f A e = seq-trans k (upDef k f A e₁) (seq-sym k (upχNF k f A e e₁))
  where
    e₁ : Cv k (ext k Δ (rx k f A)) (rx k (wkm k Δ (rx k f A)) (rx k f A)) (rx k (cm∘ k f (wkm k Δ (rx k f A))) A)
    e₁ = cv-sym k (compT k f (wkm k Δ (rx k f A)) A)

------------------------------------------------------------------------
-- The object extension.

upoPmo : (k : ℕᵉ) {d : ℕᵉ} (O : DTw k (ε k {d})) {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ)
         (a : CMap k Θ (ext k (ε k) O))
       → Seq k (cm∘ k (upo k O f) (pmo k O g a)) (pmo k O (cm∘ k f g) a)
upoPmo k O {Θ = Θ} {Δ} {Γ} f g a =
  seq-trans k (pmo∘ k O (cm∘ k f wko) oz (pmo k O g a))
    (seq-trans k (pmoC k O h (cm∘ k oz (pmo k O g a))) (pmoCo k O (cm∘ k f g) (ozPmo k O g a)))
  where
    wko = wkm k Δ (rx k (!m k Δ) O)
    oz = upm k (!m k Δ) O
    h : Seq k (cm∘ k (cm∘ k f wko) (pmo k O g a)) (cm∘ k f g)
    h = seq-trans k (∘assoc k f wko (pmo k O g a)) (∘C k (seq-refl k f) (wkoPmo k O g a))

upoUpo : (k : ℕᵉ) {d : ℕᵉ} (O : DTw k (ε k {d})) {Θ Δ Γ : CTw k d} (f : CMap k Δ Γ) (g : CMap k Θ Δ)
       → Seq k (cm∘ k (upo k O f) (upo k O g)) (upo k O (cm∘ k f g))
upoUpo k O {Θ = Θ} f g =
  seq-trans k (upoPmo k O f (cm∘ k g wkΘ) (upm k (!m k Θ) O))
    (pmoC k O (seq-sym k (∘assoc k f g wkΘ)) (upm k (!m k Θ) O))
  where wkΘ = wkm k Θ (rx k (!m k Θ) O)

upoC : (k : ℕᵉ) {d : ℕᵉ} (O : DTw k (ε k {d})) {Δ Γ : CTw k d} {f g : CMap k Δ Γ}
     → Seq k f g → Seq k (upo k O f) (upo k O g)
upoC k O {Δ = Δ} h = pmoC k O (∘C k h (seq-refl k (wkm k Δ (rx k (!m k Δ) O)))) (upm k (!m k Δ) O)

-- One level down.
seqOf : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} {f g : CMap k Δ Γ} → f ≡ᵉ g → Seq k f g
seqOf k {f = f} reflᵉ = seq-refl k f

upoB : (k : ℕᵉ) {d : ℕᵉ} (O : DTw (suc k) (ε (suc k) {d})) {Δ Γ : CTw (suc k) d} (σ : CMap (suc k) Δ Γ)
     → Seq k (fstᵉ (upo (suc k) O σ)) (upo k (fstᵉ O) (fstᵉ σ))
upoB k O {Δ} {Γ} σ =
  seq-trans k (seqOf k {f = fstᵉ (upo (suc k) O σ)} {pmo k O₀ F₀' a₀'} reflᵉ)
    (seq-trans k (pmoC k O₀ {F₀'} {F₀} (seqOf k {f = F₀'} {F₀} reflᵉ) a₀')
                 (pmoCo k O₀ F₀ {a₀'} {a₀} (seqOf k {f = a₀'} {a₀} reflᵉ)))
  where
    O₀ = fstᵉ O
    Δ₀ = fstᵉ Δ
    F₀' = fstᵉ (cm∘ (suc k) σ (wkm (suc k) Δ (rx (suc k) (!m (suc k) Δ) O)))
    a₀' = fstᵉ (upm (suc k) (!m (suc k) Δ) O)
    F₀ = cm∘ k (fstᵉ σ) (wkm k Δ₀ (rx k (!m k Δ₀) O₀))
    a₀ = upm k (!m k Δ₀) O₀

------------------------------------------------------------------------
-- Term relations.

-- The pairing clause: coe r (coe e₁ t′) ≈t coe e₅ ((coe c Y) [ι]), given
-- coe a t′ ≈t Y [ι].
tmPm : (k : ℕᵉ) {d : ℕᵉ} {Δ' RΔ : CTw k d} (ι : CMap k Δ' RΔ) {P Q : DTw k RΔ} (c : Cv k RΔ P Q) (Y : DSec k RΔ P)
       {A'' : DTw k Δ'} (t' : DSec k Δ' A'') (a : Cv k Δ' A'' (rx k ι P)) (ht : TeqH k a t' (tx k ι P Y))
       {T₁ T₂ : DTw k Δ'} (e₁ : Cv k Δ' A'' T₁) (r : Cv k Δ' T₁ T₂) (e₅ : Cv k Δ' (rx k ι Q) T₂)
     → Teq k {Γ = Δ'} {T₂} (coeT k {Γ = Δ'} {T₁} {T₂} r (coeT k {Γ = Δ'} {A''} {T₁} e₁ t'))
           (coeT k {Γ = Δ'} {rx k ι Q} {T₂} e₅ (tx k ι Q (coeT k {Γ = RΔ} {P} {Q} c Y)))
tmPm k {Δ' = Δ'} ι {P} {Q} c Y {A''} t' a ht {T₁} {T₂} e₁ r e₅ =
  teq-trans k (coe-coe′ k e₁ r Z t')
    (teq-sym k (teq-trans k (coeC′ k e₅ (coeTx k ι c Y (rxCv k ι c)))
                  (teq-trans k (coeC′ k e₅ (coeC′ k (rxCv k ι c) (teq-sym k ht)))
                     (coe3m k a (rxCv k ι c) e₅ Z t'))))
  where
    Z : Cv k Δ' A'' T₂
    Z = cv-trans k e₁ r

-- ⟨coe a′⟩'s term against a′'s hypothesis.
tmSm : (k : ℕᵉ) {d : ℕᵉ} {Γ' : CTw k d} {A' A'' B C : DTw k Γ'} (a' : DSec k Γ' A') (eA : Cv k Γ' A' A'')
       {b : DSec k Γ' A''} (ha : TeqH k eA a' b) (e : Cv k Γ' A' B) (c : Cv k Γ' B C) (r : Cv k Γ' C A'')
     → Teq k {Γ = Γ'} {A''} (coeT k {Γ = Γ'} {C} {A''} r (coeT k {Γ = Γ'} {B} {C} c (coeT k {Γ = Γ'} {A'} {B} e a'))) b
tmSm k a' eA ha e c r = teq-trans k (coe3m k e c r eA a') ha

-- The reflV clause: refl's coercions on both sides, given the
-- restriction of refl (hr) and the hypothesis on a′ (ha).
tmRefl : (k : ℕᵉ) {d : ℕᵉ} {Γ' RΓ : CTw k d} (ι : CMap k Γ' RΓ) {A' : DTw k Γ'} {RA : DTw k RΓ}
         (a' : DSec k Γ' A') (b₀ : DSec k RΓ RA) (eA : Cv k Γ' A' (rx k ι RA)) (ha : TeqH k eA a' (tx k ι RA b₀))
         {T : DTw k RΓ} (X : DSec k RΓ T) (er : Cv k RΓ T (IdT k RΓ RA b₀ b₀))
         (hr : Teq k {Γ = RΓ} {IdT k RΓ RA b₀ b₀} (coeT k {Γ = RΓ} {T} {IdT k RΓ RA b₀ b₀} er X) (reflT k RΓ RA b₀))
         {Q : DTw k RΓ} (c : Cv k RΓ T Q) {T₁ T₂ : DTw k Γ'} (E₁ : Cv k Γ' (IdT k Γ' A' a' a') T₁) (r : Cv k Γ' T₁ T₂)
         (e₅ : Cv k Γ' (rx k ι Q) T₂)
       → Teq k {Γ = Γ'} {T₂} (coeT k {Γ = Γ'} {T₁} {T₂} r (coeT k {Γ = Γ'} {IdT k Γ' A' a' a'} {T₁} E₁ (reflT k Γ' A' a')))
             (coeT k {Γ = Γ'} {rx k ι Q} {T₂} e₅ (tx k ι Q (coeT k {Γ = RΓ} {T} {Q} c X)))
tmRefl k {Γ' = Γ'} {RΓ} ι {A'} {RA} a' b₀ eA ha {T} X er hr {Q} c {T₁} {T₂} E₁ r e₅ =
  teq-trans k (teq-trans k (coeC′ k r (coeC′ k E₁ L1)) (coe3m k (cv-sym k E') E₁ r Z (reflT k Γ' (rx k ι RA) b)))
    (teq-sym k R)
  where
    b = tx k ι RA b₀
    IdR = IdT k RΓ RA b₀ b₀
    E' : Cv k Γ' (IdT k Γ' A' a' a') (IdT k Γ' (rx k ι RA) b b)
    E' = IdCv k eA ha ha
    L1 : Teq k (reflT k Γ' A' a') (coeT k (cv-sym k E') (reflT k Γ' (rx k ι RA) b))
    L1 = teqH-flip k E' (cv-sym k E') (rflC′ k eA E' ha)
    Z : Cv k Γ' (IdT k Γ' (rx k ι RA) b b) T₂
    Z = cv-trans k (cv-sym k E') (cv-trans k E₁ r)
    er⁻ : Cv k RΓ IdR T
    er⁻ = cv-sym k er
    ef : Cv k Γ' (IdT k Γ' (rx k ι RA) b b) (rx k ι IdR)
    ef = cv-sym k (IdSub k ι RA b₀ b₀)
    R : Teq k (coeT k e₅ (tx k ι Q (coeT k c X))) (coeT k Z (reflT k Γ' (rx k ι RA) b))
    R = teq-trans k (coeC′ k e₅ (coeTx k ι c X (rxCv k ι c)))
          (teq-trans k (coeC′ k e₅ (coeC′ k (rxCv k ι c) (txC k ι T (teqH-flip k er er⁻ hr))))
            (teq-trans k (coeC′ k e₅ (coeC′ k (rxCv k ι c) (coeTx k ι er⁻ (reflT k RΓ RA b₀) (rxCv k ι er⁻))))
              (teq-trans k (coeC′ k e₅ (coeC′ k (rxCv k ι c) (coeC′ k (rxCv k ι er⁻) (rfl[]′ k ι RA b₀ ef))))
                (coe4m k ef (rxCv k ι er⁻) (rxCv k ι c) e₅ Z (reflT k Γ' (rx k ι RA) b)))))
