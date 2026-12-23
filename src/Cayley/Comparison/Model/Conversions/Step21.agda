{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Identity types and based path types commute with substitution, the
-- conversions Id[] and IdV[]; the conversion reflV≈ also holds.
--
-- They follow from IdV↑ (Conversions.Step20) and facts about the map ⟨t⟩
-- that extends the identity by a term t.
--
--   wksmLc, sndsmLc, wkupsmLc
--                  by-cases coercion witnesses for the components of
--                  ⟨t⟩'s labels (cmk reflᶠ reflᶠ in both cases);
--   smPm           ⟨t⟩ ≈s ⟨id , coe e t⟩, any e (seqΣ; the boundary by
--                  idT-φ, coeT-dsk and cvS-inv);
--   pmUp           ⟨f , u⟩ ≈s f ↑ ∘ ⟨u⟩ (seqΣ; skeleta judgmental);
--   smNat          ⟨t⟩ ∘ f ≈s f ↑ ∘ ⟨t [f]⟩ (seqΣ; the boundary by
--                  tx-dsk, the label by txc);
--   IdSub          Id[] = [∘]T⁻¹ ; rxEq smNat ; [∘]T ; rxCv ⟨t[σ]⟩ IdV↑;
--   IdVSub         IdV[]: σ ≈s (wk ∘ σ) ↑ ∘ ⟨coe vz[σ]⟩ (id∘, ηs, pm∘,
--                  pmUp), then [∘]T and IdV↑ as in Id[];
--   reflVEq        reflV≈ at any E: pmC along smPm, the terms by
--                  coeT-irr.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Step21 where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; reflᵉ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ)
open import Cayley.Comparison.Model.OuterTransport using (_∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; DSec ; dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-∘ ; c-eq ; c-inv ; c-trF ; LvlM ; CMap ; cmS ; rx ; φ)
open import Cayley.Comparison.Model.SectionMaps using (pm)
open import Cayley.Comparison.Model.Substitution using (tx ; tx-dsk ; wkm ; wkL ; vz)
open import Cayley.Comparison.Model.MapComposition using (idm ; idLc ; cm∘ ; upm ; upL)
open import Cayley.Comparison.Model.BasedPaths using (P)
open import Cayley.Comparison.Model.IdentityTypes using (sm ; smL ; IdT)
open import Cayley.Comparison.Model.Reflexivity using (reflT ; reflV)
open import Cayley.Comparison.Model.Conversions.Base using (Cv ; cvS ; coeT ; coeT-dsk ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (Seq ; rxEq)
open import Cayley.Comparison.Model.Conversions.Step01 using (idT ; idT-φ ; compT ; seq-refl ; seq-sym ; seq-trans ; id∘)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkpmLc)
open import Cayley.Comparison.Model.Conversions.Step03 using (sndΣ ; seqΣ ; sndpmLc ; wk∘Lc ; snd∘Lc ; sndupLc ; cvS-inv ; pmC ; pm∘ ; ηs ; ∘C)
open import Cayley.Comparison.Model.Conversions.Step04 using (txc ; coeTc)
open import Cayley.Comparison.Model.Conversions.Step05 using (coeT-irr)
open import Cayley.Comparison.Model.Conversions.Step20 using (IdV↑)

------------------------------------------------------------------------
-- The components of ⟨t⟩'s labels, by cases.

wksmLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A)
         (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
       → CoeOf (wkL k Γ A σ (cmS k (sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t)) σ s) (smL k Γ A t σ s x)) x
wksmLc zero    Γ A t σ s x = cmk reflᶠ reflᶠ
wksmLc (suc k) Γ A t σ s x = cmk reflᶠ reflᶠ

sndsmLc : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw (suc k) d) (A : DTw (suc k) Γ) (t : DSec (suc k) Γ A)
          (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Γ) σ) (x : LvlR.CL (sndᵉ Γ) σ s)
        → CoeOf (sndΣ k Γ A σ (cmS k (sm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t)) σ s) (smL k Γ A t σ s x)) (sndᵉ t σ s x)
sndsmLc zero    Γ A t σ s x = cmk reflᶠ reflᶠ
sndsmLc (suc k) Γ A t σ s x = cmk reflᶠ reflᶠ

-- f ↑ at ⟨u⟩'s label, first component.
wkupsmLc : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw (suc k) d} (f : CMap (suc k) Δ Γ) (A : DTw (suc k) Γ)
           (u : DSec (suc k) Δ (rx (suc k) f A)) (σ : Thᵉ (suc k) (suc d)) (s : CS k (fstᵉ Δ) σ)
           (x : LvlR.CL (sndᵉ Δ) σ s)
         → CoeOf (wkL k Γ A σ (cmS k (upm k (fstᵉ f) (fstᵉ A)) σ (cmS k (sm k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (fstᵉ u)) σ s))
                      (upL k f A σ (cmS k (sm k (fstᵉ Δ) (rx k (fstᵉ f) (fstᵉ A)) (fstᵉ u)) σ s)
                           (smL k Δ (rx (suc k) f A) u σ s x)))
                 (LvlM.mL (sndᵉ f) σ s x)
wkupsmLc zero    f A u σ s x = cmk reflᶠ reflᶠ
wkupsmLc (suc k) f A u σ s x = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- ⟨t⟩ ≈s ⟨id , coe e t⟩.

smPm : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (t : DSec k Γ A) (e : Cv k Γ A (rx k (idm k Γ) A))
     → Seq k (sm k Γ A t) (pm k (idm k Γ) A (coeT k e t))
smPm zero    Γ A t e = record {}
smPm (suc k) Γ A t e =
  seqΣ k (sm (suc k) Γ A t) (pm (suc k) (idm (suc k) Γ) A u) (smPm k (fstᵉ Γ) (fstᵉ A) (fstᵉ t) (fstᵉ e))
    (λ σ s → reflᶠ)
    (λ σ s → c-inv (c-eq (symᶠ (idT-φ (suc k) Γ A σ s (dsk (suc k) Γ RI u σ s)
                                ∙ᶠ apᶠ (cvS (suc k) {Γ = Γ} {RI} {A} (idT (suc k) Γ A) σ s) (symᶠ (coeT-dsk (suc k) e t σ s))
                                ∙ᶠ cvS-inv (suc k) e (idT (suc k) Γ A) σ s (dsk (suc k) Γ A t σ s)))
                         (c-trF {S = λ i → CS (suc k) Γ i} (λ i c → DSk (suc k) Γ A i c) {i = σ} reflᵉ reflᶠ
                                (φ (suc k) (idm (suc k) Γ) A σ s (dsk (suc k) Γ RI u σ s)))))
    (λ σ s x → c-∘ (wkpmLc k (idm (suc k) Γ) A u σ s x) (c-∘ (idLc k Γ σ s x) (c-inv (wksmLc k Γ A t σ s x))))
    (λ σ s x → c-∘ (sndpmLc k (idm (suc k) Γ) A u σ s x) (c-∘ (coeTc k {Γ = Γ} {A} {RI} e t σ s x) (c-inv (sndsmLc k Γ A t σ s x))))
  where
    RI = rx (suc k) (idm (suc k) Γ) A
    u = coeT (suc k) {Γ = Γ} {A} {RI} e t

------------------------------------------------------------------------
-- ⟨f , u⟩ ≈s f ↑ ∘ ⟨u⟩.

pmUp : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (u : DSec k Δ (rx k f A))
     → Seq k (pm k f A u) (cm∘ k (upm k f A) (sm k Δ (rx k f A) u))
pmUp zero    f A u = record {}
pmUp (suc k) {Δ = Δ} {Γ} f A u =
  seqΣ k (pm (suc k) f A u) (cm∘ (suc k) (upm (suc k) f A) (sm (suc k) Δ RX u)) (pmUp k (fstᵉ f) (fstᵉ A) (fstᵉ u))
    (λ σ s → reflᶠ)
    (λ σ s → cmk reflᶠ reflᶠ)
    (λ σ s x → c-∘ (wk∘Lc k (upm (suc k) f A) (sm (suc k) Δ RX u) σ s x)
                   (c-∘ (wkupsmLc k f A u σ s x) (c-inv (wkpmLc k f A u σ s x))))
    (λ σ s x → c-∘ (snd∘Lc k (upm (suc k) f A) (sm (suc k) Δ RX u) σ s x)
                   (c-∘ (sndupLc k f A σ (cmS k (sm k (fstᵉ Δ) (fstᵉ RX) (fstᵉ u)) σ s) (smL k Δ RX u σ s x))
                        (c-∘ (sndsmLc k Δ RX u σ s x) (c-inv (sndpmLc k f A u σ s x)))))
  where
    RX = rx (suc k) f A

------------------------------------------------------------------------
-- ⟨t⟩ ∘ f ≈s f ↑ ∘ ⟨t [f]⟩.

smNat : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (t : DSec k Γ A)
      → Seq k (cm∘ k (sm k Γ A t) f) (cm∘ k (upm k f A) (sm k Δ (rx k f A) (tx k f A t)))
smNat zero    f A t = record {}
smNat (suc k) {Δ = Δ} {Γ} f A t =
  seqΣ k (cm∘ (suc k) (sm (suc k) Γ A t) f) (cm∘ (suc k) (upm (suc k) f A) (sm (suc k) Δ RX T))
    (smNat k (fstᵉ f) (fstᵉ A) (fstᵉ t))
    (λ σ s → reflᶠ)
    (λ σ s → c-eq (tx-dsk (suc k) f A t σ s) (cmk reflᶠ reflᶠ))
    (λ σ s x → c-∘ (wk∘Lc k (upm (suc k) f A) (sm (suc k) Δ RX T) σ s x)
                   (c-∘ (wkupsmLc k f A T σ s x)
                        (c-inv (c-∘ (wk∘Lc k (sm (suc k) Γ A t) f σ s x)
                                    (wksmLc k Γ A t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))))))
    (λ σ s x → c-∘ (snd∘Lc k (upm (suc k) f A) (sm (suc k) Δ RX T) σ s x)
                   (c-∘ (sndupLc k f A σ (cmS k (sm k (fstᵉ Δ) (fstᵉ RX) (fstᵉ T)) σ s) (smL k Δ RX T σ s x))
                        (c-∘ (sndsmLc k Δ RX T σ s x)
                             (c-∘ (txc k f A t σ s x)
                                  (c-inv (c-∘ (snd∘Lc k (sm (suc k) Γ A t) f σ s x)
                                              (sndsmLc k Γ A t σ (cmS k (fstᵉ f) σ s) (LvlM.mL (sndᵉ f) σ s x))))))))
  where
    RX = rx (suc k) f A
    T = tx (suc k) f A t

------------------------------------------------------------------------
-- Id[] : Id A s t [σ] ≈ Id (A [σ]) (s [σ]) (t [σ]).

IdSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (f : CMap k Δ Γ) (A : DTw k Γ) (s t : DSec k Γ A)
      → Cv k Δ (rx k f (IdT k Γ A s t)) (IdT k Δ (rx k f A) (tx k f A s) (tx k f A t))
IdSub k {Δ = Δ} {Γ} f A s t =
  cv-trans k {Γ = Δ} {rx k f (rx k St Ps)} {rx k (cm∘ k St f) Ps} {IdT k Δ (rx k f A) (tx k f A s) (tx k f A t)}
    (cv-sym k {Γ = Δ} {rx k (cm∘ k St f) Ps} {rx k f (rx k St Ps)} (compT k St f Ps))
    (cv-trans k {Γ = Δ} {rx k (cm∘ k St f) Ps} {rx k (cm∘ k U St') Ps} {IdT k Δ (rx k f A) (tx k f A s) (tx k f A t)}
      (rxEq k (smNat k f A t) Ps)
      (cv-trans k {Γ = Δ} {rx k (cm∘ k U St') Ps} {rx k St' (rx k U Ps)} {IdT k Δ (rx k f A) (tx k f A s) (tx k f A t)}
        (compT k U St' Ps)
        (rxCv k St' {rx k U Ps} {P k Δ (rx k f A) (tx k f A s)} (IdV↑ k f A s))))
  where
    St = sm k Γ A t
    Ps = P k Γ A s
    U = upm k f A
    St' = sm k Δ (rx k f A) (tx k f A t)

------------------------------------------------------------------------
-- IdV[] : IdV A a [σ] ≈ Id (A [wk ∘ σ]) (a [wk ∘ σ]) (coe [∘] (vz [σ])),
-- for σ : Δ → Γ ▷ A.

IdVSub : (k : ℕᵉ) {d : ℕᵉ} {Δ Γ : CTw k d} (A : DTw k Γ) (a : DSec k Γ A) (σ : CMap k Δ (ext k Γ A))
       → Cv k Δ (rx k σ (P k Γ A a))
              (IdT k Δ (rx k (cm∘ k (wkm k Γ A) σ) A) (tx k (cm∘ k (wkm k Γ A) σ) A a)
                   (coeT k {Γ = Δ} {rx k σ (rx k (wkm k Γ A) A)} {rx k (cm∘ k (wkm k Γ A) σ) A}
                         (cv-sym k {Γ = Δ} {rx k (cm∘ k (wkm k Γ A) σ) A} {rx k σ (rx k (wkm k Γ A) A)} (compT k (wkm k Γ A) σ A))
                         (tx k σ (rx k (wkm k Γ A) A) (vz k Γ A))))
IdVSub k {Δ = Δ} {Γ} A a σ =
  cv-trans k {Γ = Δ} {rx k σ Pa} {rx k (cm∘ k U Sv) Pa} {IdT k Δ (rx k W A) (tx k W A a) v}
    (rxEq k h Pa)
    (cv-trans k {Γ = Δ} {rx k (cm∘ k U Sv) Pa} {rx k Sv (rx k U Pa)} {IdT k Δ (rx k W A) (tx k W A a) v}
      (compT k U Sv Pa)
      (rxCv k Sv {rx k U Pa} {P k Δ (rx k W A) (tx k W A a)} (IdV↑ k W A a)))
  where
    Wk = wkm k Γ A
    W = cm∘ k Wk σ
    Pa = P k Γ A a
    e = cv-sym k {Γ = Δ} {rx k W A} {rx k σ (rx k Wk A)} (compT k Wk σ A)
    v = coeT k {Γ = Δ} {rx k σ (rx k Wk A)} {rx k W A} e (tx k σ (rx k Wk A) (vz k Γ A))
    U = upm k W A
    Sv = sm k Δ (rx k W A) v
    h : Seq k σ (cm∘ k U Sv)
    h = seq-trans k (seq-sym k (id∘ k σ))
          (seq-trans k (∘C k (ηs k Γ A) (seq-refl k σ))
            (seq-trans k (pm∘ k Wk A (vz k Γ A) σ e) (pmUp k W A v)))

------------------------------------------------------------------------
-- reflV≈ : reflV a ≈s ⟨⟨id , coe [id]⁻¹ a⟩ , coe E refl⟩, at any E.

reflVEq : (k : ℕᵉ) {d : ℕᵉ} (Γ : CTw k d) (A : DTw k Γ) (a : DSec k Γ A)
          (E : Cv k Γ (IdT k Γ A a a)
                      (rx k (pm k (idm k Γ) A (coeT k {Γ = Γ} {A} {rx k (idm k Γ) A} (cv-sym k {Γ = Γ} {rx k (idm k Γ) A} {A} (idT k Γ A)) a))
                          (P k Γ A a)))
        → Seq k (reflV k Γ A a)
                (pm k (pm k (idm k Γ) A (coeT k {Γ = Γ} {A} {rx k (idm k Γ) A} (cv-sym k {Γ = Γ} {rx k (idm k Γ) A} {A} (idT k Γ A)) a))
                    (P k Γ A a) (coeT k {Γ = Γ} {IdT k Γ A a a} {_} E (reflT k Γ A a)))
reflVEq k Γ A a E =
  pmC k h (P k Γ A a) {reflT k Γ A a} {coeT k {Γ = Γ} {IdT k Γ A a a} {_} E (reflT k Γ A a)}
      (coeT-irr k {Γ = Γ} {IdT k Γ A a a} {_} (rxEq k h (P k Γ A a)) E (reflT k Γ A a))
  where
    h = smPm k Γ A a (cv-sym k {Γ = Γ} {rx k (idm k Γ) A} {A} (idT k Γ A))
