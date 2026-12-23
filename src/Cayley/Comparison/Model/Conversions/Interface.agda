{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The conversion rules of the outer language, one by one, as statements
-- about the simplicial model, for use in the interpretation.
--
-- There is one definition for each constructor of Syntax.Base's _≈_, _≈s_,
-- and _≈t_, at the type that the constructor has under the model's clauses
-- (Conversions.Step32.ModelC), so that the interpretation of conversions
-- needs one clause for each:
--
--   A ≈ B   ↦ Cv A B     (data: the derivation's action on labels),
--   σ ≈s τ  ↦ Seq σ τ,
--   s ≈t t  ↦ Teq s t,
--
-- with each constructor's conversion arguments interpreted first, so a
-- rule whose statement mentions coe e is stated at the interpreted e
-- (the named ᴹ conversions below); every underlying lemma holds along
-- any conversion with the same ends (Conversions.Step03.cvS-irr), so nothing
-- depends on how a conversion was derived.
--
-- Objects.  Syntax.Base computes x [σ]o to a normal object, which the model
-- interprets (ozM, osM, osoM) only up to ≈s of the composite x ∘ σ.
-- So the two constructors whose statements mention _[_]o, hom[] and
-- ,o∘, are stated for any object ≈s-related to the composite (and ·[]
-- likewise, in Rules); the interpretation supplies the object-
-- substitution lemma ⟦x⟧ ∘ ⟦σ⟧ ≈s ⟦x [σ]o⟧, by recursion on Syntax.Base's
-- clauses for _[_]o, from ∘id, ∘∘, wk∘,, wko∘,o and the four clauses
-- below the term rules (oz,oᴹ, oz↑oᴹ, wk↑ᴹ).
--
-- The module Rules takes as parameters the rules that are proved in later
-- modules or depend on the graph, at Syntax.Base's shapes:
--   Id[], IdV[], IdV↑, IdC, reflV≈   (Conversions.Step34);
--   JN                               (Conversions.Main);
--   comp, its congruence, and its naturality under substitution, at related
--   objects                          (Interpretation.Composition).
-- rfl[] and rflC mention Id[] and IdC, so they are defined in Rules.
-- Jcβ is Conversions.Step32.ModelC.Jcβᴹ.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Conversions.Interface where

open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.Reindexing using (rx ; !m)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.Substitution using (wkm)
open import Cayley.Comparison.Model.MapComposition using (idm ; cm∘)
open import Cayley.Comparison.Model.Conversions.Base using (cv-refl ; cv-sym ; cv-trans)
open import Cayley.Comparison.Model.Conversions.Relations using (TeqH ; rxEq ; teq-refl ; teq-sym ; teq-trans)
open import Cayley.Comparison.Model.Conversions.Step01 using (idT ; compT ; seq-refl ; seq-sym ; seq-trans ; id∘ ; ∘id ; ∘assoc)
open import Cayley.Comparison.Model.Conversions.Step02 using (rxCv ; wkPm)
open import Cayley.Comparison.Model.Conversions.Step03 using (pmC ; pm∘ ; ηs ; upDef ; ∘C ; εη)
open import Cayley.Comparison.Model.Conversions.Step04 using (wkoPmo ; pmoC ; pmo∘ ; ηo ; upoDef)
open import Cayley.Comparison.Model.Conversions.Step05 using (coeT-irr ; coe-refl′ ; coe-coe′ ; coeC′ ; txC ; teqH-flip ; tx≈s ; txid ; tx∘ ;
                                      vzpm ; coeTx)
open import Cayley.Comparison.Model.Conversions.Step07 using (unlam-lam ; lam-unlam)
open import Cayley.Comparison.Model.Conversions.Step32 using (rfl[]′ ; rflC′ ; module ModelC)
open import Cayley.Comparison.Model.Conversions.Step28 using (lamC ; unlamC)
open import Cayley.Comparison.Model.Conversions.Step33 using (homSub ; homC)
open import Cayley.Comparison.Model.Conversions.Step24 using (ΠSub)
open import Cayley.Comparison.Model.Conversions.Step25 using (ΠC)
open import Cayley.Comparison.Model.Conversions.Step26 using (ΠE)
open import Cayley.Comparison.Model.Conversions.Step30 using (ΠoSub)
open import Cayley.Comparison.Model.Conversions.Step27 using (unlamΠC ; unlamSub)
open import Cayley.Comparison.Model.Conversions.Step29 using (lamSub ; unlamΠE)
open import Cayley.Comparison.Model.Conversions.Step31 using (unlamoSub ; lamoSub)
open import Cayley.Comparison.Model.Conversions.Step06 using (pmoCo ; ozPmo)

module ModelConv {K d : ℕᵉ} (O : DTw K (ε K {d})) (H : DTw K (prod K (ext K (ε K) O) (ext K (ε K) O))) where

  open ModelC O H public

  𝕆ᴹ : Conᴹ
  𝕆ᴹ = ext K (ε K) O

  ----------------------------------------------------------------------
  -- Type conversions.

  refl≈ᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} → _≈ᴹ_ {Γ} A A
  refl≈ᴹ {Γ} {A} = cv-refl K Γ A

  sym≈ᴹ : {Γ : Conᴹ} {A B : Tyᴹ Γ} → _≈ᴹ_ {Γ} A B → _≈ᴹ_ {Γ} B A
  sym≈ᴹ {Γ} {A} {B} e = cv-sym K {Γ = Γ} {A} {B} e

  tr≈ᴹ : {Γ : Conᴹ} {A B C : Tyᴹ Γ} → _≈ᴹ_ {Γ} A B → _≈ᴹ_ {Γ} B C → _≈ᴹ_ {Γ} A C
  tr≈ᴹ {Γ} {A} {B} {C} e e' = cv-trans K {Γ = Γ} {A} {B} {C} e e'

  []≈ᴹ : {Γ Δ : Conᴹ} {A B : Tyᴹ Γ} {σ : Subᴹ Δ Γ} → _≈ᴹ_ {Γ} A B → _≈ᴹ_ {Δ} (A [ σ ]Tᴹ) (B [ σ ]Tᴹ)
  []≈ᴹ {A = A} {B} {σ} e = rxCv K σ {A} {B} e

  [≈s]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {σ τ : Subᴹ Δ Γ} → _≈sᴹ_ {Δ} {Γ} σ τ → _≈ᴹ_ {Δ} (A [ σ ]Tᴹ) (A [ τ ]Tᴹ)
  [≈s]ᴹ {A = A} h = rxEq K h A

  [id]ᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} → _≈ᴹ_ {Γ} (A [ idᴹ {Γ} ]Tᴹ) A
  [id]ᴹ {Γ} {A} = idT K Γ A

  [∘]ᴹ : {Γ Δ Θ : Conᴹ} {A : Tyᴹ Γ} {σ : Subᴹ Δ Γ} {τ : Subᴹ Θ Δ}
       → _≈ᴹ_ {Θ} ((A [ σ ]Tᴹ) [ τ ]Tᴹ) (A [ σ ∘ᴹ τ ]Tᴹ)
  [∘]ᴹ {Θ = Θ} {A} {σ} {τ} = cv-sym K {Γ = Θ} {rx K (cm∘ K σ τ) A} {rx K τ (rx K σ A)} (compT K σ τ A)

  -- hom[], at any objects related to the composites (a′ is ⟦a [σ]o⟧).
  hom[]ᴹ : {Γ Δ : Conᴹ} {a b : ObjM Γ} {σ : Subᴹ Δ Γ} {a' b' : ObjM Δ}
         → _≈sᴹ_ {Δ} {𝕆ᴹ} (a [ σ ]oM) a' → _≈sᴹ_ {Δ} {𝕆ᴹ} (b [ σ ]oM) b'
         → _≈ᴹ_ {Δ} (homM a b [ σ ]Tᴹ) (homM a' b')
  hom[]ᴹ {Δ = Δ} {a} {b} {σ} {a'} {b'} ha hb =
    cv-trans K {Γ = Δ} {rx K σ (rx K (pr K a b) H)} {rx K (pr K (cm∘ K a σ) (cm∘ K b σ)) H} {rx K (pr K a' b') H}
      (homSub K H a b σ) (homC K H ha hb)

  Π[]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {σ : Subᴹ Δ Γ}
       → _≈ᴹ_ {Δ} (Πᴹ A B [ σ ]Tᴹ) (Πᴹ (A [ σ ]Tᴹ) (B [ _↑ᴹ {A = A} σ ]Tᴹ))
  Π[]ᴹ {A = A} {B} {σ} = ΠSub K σ A B

  Πo[]ᴹ : {Γ Δ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {σ : Subᴹ Δ Γ}
        → _≈ᴹ_ {Δ} (Πoᴹ {Γ} B [ σ ]Tᴹ) (Πoᴹ {Δ} (B [ σ ↑oᴹ ]Tᴹ))
  Πo[]ᴹ {B = B} {σ} = ΠoSub K O σ B

  -- ⟨ wk , coe ([]≈ dc) vz ⟩, the context conversion in ΠC and unlam-ΠC.
  χᴹ : {Γ : Conᴹ} {A A' : Tyᴹ Γ} → _≈ᴹ_ {Γ} A A' → Subᴹ (Γ ▷ᴹ A) (Γ ▷ᴹ A')
  χᴹ {Γ} {A} {A'} dc =
    _,ᴹ_ {A = A'} (wkᴹ {Γ} {A}) (coeᴹ {Γ ▷ᴹ A} {A [ wkᴹ {Γ} {A} ]Tᴹ} {A' [ wkᴹ {Γ} {A} ]Tᴹ} ([]≈ᴹ {σ = wkᴹ {Γ} {A}} dc) (vzᴹ {Γ} {A}))

  ΠCᴹ : {Γ : Conᴹ} {A A' : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {B' : Tyᴹ (Γ ▷ᴹ A')} (dc : _≈ᴹ_ {Γ} A A')
      → _≈ᴹ_ {Γ ▷ᴹ A} B (B' [ χᴹ dc ]Tᴹ) → _≈ᴹ_ {Γ} (Πᴹ A B) (Πᴹ A' B')
  ΠCᴹ {Γ} {A} {A'} {B} {B'} dc e = ΠC K {Γ = Γ} {A} {A'} B B' dc e

  ΠoCᴹ : {Γ : Conᴹ} {B B' : Tyᴹ (Γ ▷oᴹ)} → _≈ᴹ_ {Γ ▷oᴹ} B B' → _≈ᴹ_ {Γ} (Πoᴹ {Γ} B) (Πoᴹ {Γ} B')
  ΠoCᴹ {Γ} {B} {B'} e = ΠE K {Γ = Γ} {rx K (!m K Γ) O} B B' e

  ----------------------------------------------------------------------
  -- Substitution conversions (all but reflV≈, in Rules).

  refl≈sᴹ : {Δ Γ : Conᴹ} {σ : Subᴹ Δ Γ} → _≈sᴹ_ σ σ
  refl≈sᴹ {σ = σ} = seq-refl K σ

  sym≈sᴹ : {Δ Γ : Conᴹ} {σ τ : Subᴹ Δ Γ} → _≈sᴹ_ σ τ → _≈sᴹ_ τ σ
  sym≈sᴹ h = seq-sym K h

  tr≈sᴹ : {Δ Γ : Conᴹ} {σ τ ρ : Subᴹ Δ Γ} → _≈sᴹ_ σ τ → _≈sᴹ_ τ ρ → _≈sᴹ_ σ ρ
  tr≈sᴹ h h' = seq-trans K h h'

  ∘Cᴹ : {Γ Δ Θ : Conᴹ} {σ σ' : Subᴹ Δ Γ} {τ τ' : Subᴹ Θ Δ} → _≈sᴹ_ σ σ' → _≈sᴹ_ τ τ' → _≈sᴹ_ (σ ∘ᴹ τ) (σ' ∘ᴹ τ')
  ∘Cᴹ h h' = ∘C K h h'

  id∘ᴹ : {Δ Γ : Conᴹ} {σ : Subᴹ Δ Γ} → _≈sᴹ_ (idᴹ {Γ} ∘ᴹ σ) σ
  id∘ᴹ {σ = σ} = id∘ K σ

  ∘idᴹ : {Δ Γ : Conᴹ} {σ : Subᴹ Δ Γ} → _≈sᴹ_ (σ ∘ᴹ idᴹ {Δ}) σ
  ∘idᴹ {σ = σ} = ∘id K σ

  ∘∘ᴹ : {Γ Δ Θ Ξ : Conᴹ} {σ : Subᴹ Δ Γ} {τ : Subᴹ Θ Δ} {ρ : Subᴹ Ξ Θ} → _≈sᴹ_ ((σ ∘ᴹ τ) ∘ᴹ ρ) (σ ∘ᴹ (τ ∘ᴹ ρ))
  ∘∘ᴹ {σ = σ} {τ} {ρ} = ∘assoc K σ τ ρ

  wk∘,ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {σ : Subᴹ Δ Γ} {t : Tmᴹ Δ (A [ σ ]Tᴹ)}
        → _≈sᴹ_ (wkᴹ {Γ} {A} ∘ᴹ _,ᴹ_ {A = A} σ t) σ
  wk∘,ᴹ {A = A} {σ} {t} = wkPm K σ A t

  wko∘,oᴹ : {Γ Δ : Conᴹ} {σ : Subᴹ Δ Γ} {a : ObjM Δ} → _≈sᴹ_ (wkoᴹ {Γ} ∘ᴹ (σ ,oᴹ a)) σ
  wko∘,oᴹ {σ = σ} {a} = wkoPmo K O σ a

  ,∘ᴹ : {Γ Δ Θ : Conᴹ} {A : Tyᴹ Γ} {σ : Subᴹ Δ Γ} {t : Tmᴹ Δ (A [ σ ]Tᴹ)} {τ : Subᴹ Θ Δ}
      → _≈sᴹ_ (_,ᴹ_ {A = A} σ t ∘ᴹ τ)
              (_,ᴹ_ {A = A} (σ ∘ᴹ τ) (coeᴹ {Θ} {(A [ σ ]Tᴹ) [ τ ]Tᴹ} {A [ σ ∘ᴹ τ ]Tᴹ} ([∘]ᴹ {A = A} {σ} {τ})
                                            (_[_]tᴹ {A = A [ σ ]Tᴹ} t τ)))
  ,∘ᴹ {A = A} {σ} {t} {τ} = pm∘ K σ A t τ ([∘]ᴹ {A = A} {σ} {τ})

  -- ,o∘, at any object related to the composite (a′ is ⟦a [τ]o⟧).
  ,o∘ᴹ : {Γ Δ Θ : Conᴹ} {σ : Subᴹ Δ Γ} {a : ObjM Δ} {τ : Subᴹ Θ Δ} {a' : ObjM Θ}
       → _≈sᴹ_ {Θ} {𝕆ᴹ} (a [ τ ]oM) a' → _≈sᴹ_ ((σ ,oᴹ a) ∘ᴹ τ) ((σ ∘ᴹ τ) ,oᴹ a')
  ,o∘ᴹ {σ = σ} {a} {τ} h = seq-trans K (pmo∘ K O σ a τ) (pmoCo K O (cm∘ K σ τ) h)

  ηᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} → _≈sᴹ_ (idᴹ {Γ ▷ᴹ A}) (_,ᴹ_ {A = A} (wkᴹ {Γ} {A}) (vzᴹ {Γ} {A}))
  ηᴹ {Γ} {A} = ηs K Γ A

  ηoᴹ : {Γ : Conᴹ} → _≈sᴹ_ (idᴹ {Γ ▷oᴹ}) (wkoᴹ {Γ} ,oᴹ ozM {Γ})
  ηoᴹ {Γ} = ηo K Γ O

  εηᴹ : {Δ : Conᴹ} {σ : Subᴹ Δ εᴹ} → _≈sᴹ_ σ (εSᴹ {Δ})
  εηᴹ {σ = σ} = εη K σ

  ,Cᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {σ σ' : Subᴹ Δ Γ} {t : Tmᴹ Δ (A [ σ ]Tᴹ)} {t' : Tmᴹ Δ (A [ σ' ]Tᴹ)}
        (h : _≈sᴹ_ σ σ') → _≈tᴹ_ {Δ} {A [ σ' ]Tᴹ} (coeᴹ {Δ} {A [ σ ]Tᴹ} {A [ σ' ]Tᴹ} ([≈s]ᴹ {A = A} h) t) t'
      → _≈sᴹ_ (_,ᴹ_ {A = A} σ t) (_,ᴹ_ {A = A} σ' t')
  ,Cᴹ {A = A} h p = pmC K h A p

  ,oCᴹ : {Γ Δ : Conᴹ} {σ σ' : Subᴹ Δ Γ} {a : ObjM Δ} → _≈sᴹ_ σ σ' → _≈sᴹ_ (σ ,oᴹ a) (σ' ,oᴹ a)
  ,oCᴹ {a = a} h = pmoC K O h a

  ↑-defᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {σ : Subᴹ Δ Γ}
         → _≈sᴹ_ (_↑ᴹ {A = A} σ)
                 (_,ᴹ_ {A = A} (σ ∘ᴹ wkᴹ {Δ} {A [ σ ]Tᴹ})
                       (coeᴹ ([∘]ᴹ {A = A} {σ} {wkᴹ {Δ} {A [ σ ]Tᴹ}}) (vzᴹ {Δ} {A [ σ ]Tᴹ})))
  ↑-defᴹ {Δ = Δ} {A} {σ} = upDef K σ A ([∘]ᴹ {A = A} {σ} {wkᴹ {Δ} {A [ σ ]Tᴹ}})

  ↑o-defᴹ : {Γ Δ : Conᴹ} {σ : Subᴹ Δ Γ} → _≈sᴹ_ (σ ↑oᴹ) ((σ ∘ᴹ wkoᴹ {Δ}) ,oᴹ ozM {Δ})
  ↑o-defᴹ {σ = σ} = upoDef K O σ

  ----------------------------------------------------------------------
  -- Term conversions (all but ·[], ·C, rfl[], rflC, JN, in Rules; Jcβ
  -- is Jcβᴹ).

  refl≈tᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {t : Tmᴹ Γ A} → _≈tᴹ_ {Γ} {A} t t
  refl≈tᴹ {t = t} = teq-refl K t

  sym≈tᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {s t : Tmᴹ Γ A} → _≈tᴹ_ {Γ} {A} s t → _≈tᴹ_ {Γ} {A} t s
  sym≈tᴹ h = teq-sym K h

  tr≈tᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {s t u : Tmᴹ Γ A} → _≈tᴹ_ {Γ} {A} s t → _≈tᴹ_ {Γ} {A} t u → _≈tᴹ_ {Γ} {A} s u
  tr≈tᴹ h h' = teq-trans K h h'

  coe-irrᴹ : {Γ : Conᴹ} {A B : Tyᴹ Γ} (e e' : _≈ᴹ_ {Γ} A B) {t : Tmᴹ Γ A}
           → _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e t) (coeᴹ {Γ} {A} {B} e' t)
  coe-irrᴹ e e' {t} = coeT-irr K e e' t

  coe-reflᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {t : Tmᴹ Γ A} → _≈tᴹ_ {Γ} {A} (coeᴹ {Γ} {A} {A} (refl≈ᴹ {Γ} {A}) t) t
  coe-reflᴹ {Γ} {A} {t} = coe-refl′ K (cv-refl K Γ A) t

  coe-coeᴹ : {Γ : Conᴹ} {A B C : Tyᴹ Γ} {e : _≈ᴹ_ {Γ} A B} {e' : _≈ᴹ_ {Γ} B C} {t : Tmᴹ Γ A}
           → _≈tᴹ_ {Γ} {C} (coeᴹ {Γ} {B} {C} e' (coeᴹ {Γ} {A} {B} e t)) (coeᴹ {Γ} {A} {C} (tr≈ᴹ {Γ} {A} {B} {C} e e') t)
  coe-coeᴹ {Γ} {A} {B} {C} {e} {e'} {t} = coe-coe′ K e e' (cv-trans K {Γ = Γ} {A} {B} {C} e e') t

  coeCᴹ : {Γ : Conᴹ} {A B : Tyᴹ Γ} {e : _≈ᴹ_ {Γ} A B} {t t' : Tmᴹ Γ A}
        → _≈tᴹ_ {Γ} {A} t t' → _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e t) (coeᴹ {Γ} {A} {B} e t')
  coeCᴹ {e = e} h = coeC′ K e h

  []tCᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {t t' : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
        → _≈tᴹ_ {Γ} {A} t t' → _≈tᴹ_ {Δ} {A [ σ ]Tᴹ} (_[_]tᴹ {A = A} t σ) (_[_]tᴹ {A = A} t' σ)
  []tCᴹ {A = A} {σ = σ} h = txC K σ A h

  [≈s]tᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {t : Tmᴹ Γ A} {σ τ : Subᴹ Δ Γ} (h : _≈sᴹ_ σ τ)
         → _≈tᴹ_ {Δ} {A [ σ ]Tᴹ} (_[_]tᴹ {A = A} t σ)
                 (coeᴹ {Δ} {A [ τ ]Tᴹ} {A [ σ ]Tᴹ} ([≈s]ᴹ {A = A} (sym≈sᴹ h)) (_[_]tᴹ {A = A} t τ))
  [≈s]tᴹ {A = A} {t} h = tx≈s K h A t (rxEq K (seq-sym K h) A)

  [id]tᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {t : Tmᴹ Γ A}
         → _≈tᴹ_ {Γ} {A [ idᴹ {Γ} ]Tᴹ} (_[_]tᴹ {A = A} t (idᴹ {Γ}))
                 (coeᴹ {Γ} {A} {A [ idᴹ {Γ} ]Tᴹ} (sym≈ᴹ ([id]ᴹ {Γ} {A})) t)
  [id]tᴹ {Γ} {A} {t} = txid K Γ A t (cv-sym K {Γ = Γ} {rx K (idm K Γ) A} {A} (idT K Γ A))

  [∘]tᴹ : {Γ Δ Θ : Conᴹ} {A : Tyᴹ Γ} {t : Tmᴹ Γ A} {σ : Subᴹ Δ Γ} {τ : Subᴹ Θ Δ}
        → _≈tᴹ_ {Θ} {(A [ σ ]Tᴹ) [ τ ]Tᴹ} (_[_]tᴹ {A = A [ σ ]Tᴹ} (_[_]tᴹ {A = A} t σ) τ)
                (coeᴹ {Θ} {A [ σ ∘ᴹ τ ]Tᴹ} {(A [ σ ]Tᴹ) [ τ ]Tᴹ} (sym≈ᴹ ([∘]ᴹ {A = A} {σ} {τ})) (_[_]tᴹ {A = A} t (σ ∘ᴹ τ)))
  [∘]tᴹ {A = A} {t} {σ} {τ} = tx∘ K σ τ A t (sym≈ᴹ ([∘]ᴹ {A = A} {σ} {τ}))

  vz[,]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {σ : Subᴹ Δ Γ} {t : Tmᴹ Δ (A [ σ ]Tᴹ)}
         → _≈tᴹ_ {Δ} {(A [ wkᴹ {Γ} {A} ]Tᴹ) [ _,ᴹ_ {A = A} σ t ]Tᴹ}
                 (_[_]tᴹ {A = A [ wkᴹ {Γ} {A} ]Tᴹ} (vzᴹ {Γ} {A}) (_,ᴹ_ {A = A} σ t))
                 (coeᴹ {Δ} {A [ σ ]Tᴹ} {(A [ wkᴹ {Γ} {A} ]Tᴹ) [ _,ᴹ_ {A = A} σ t ]Tᴹ}
                       (sym≈ᴹ (tr≈ᴹ ([∘]ᴹ {A = A} {wkᴹ {Γ} {A}} {_,ᴹ_ {A = A} σ t}) ([≈s]ᴹ {A = A} (wk∘,ᴹ {A = A} {σ} {t})))) t)
  vz[,]ᴹ {Γ} {A = A} {σ} {t} =
    vzpm K σ A t (sym≈ᴹ (tr≈ᴹ ([∘]ᴹ {A = A} {wkᴹ {Γ} {A}} {_,ᴹ_ {A = A} σ t}) ([≈s]ᴹ {A = A} (wk∘,ᴹ {A = A} {σ} {t}))))

  coe[]ᴹ : {Γ Δ : Conᴹ} {A B : Tyᴹ Γ} {e : _≈ᴹ_ {Γ} A B} {t : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
         → _≈tᴹ_ {Δ} {B [ σ ]Tᴹ} (_[_]tᴹ {A = B} (coeᴹ {Γ} {A} {B} e t) σ)
                 (coeᴹ {Δ} {A [ σ ]Tᴹ} {B [ σ ]Tᴹ} ([]≈ᴹ {A = A} {B} {σ} e) (_[_]tᴹ {A = A} t σ))
  coe[]ᴹ {A = A} {B} {e} {t} {σ} = coeTx K σ e t (rxCv K σ {A} {B} e)

  unlam-lamᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {t : Tmᴹ (Γ ▷ᴹ A) B}
             → _≈tᴹ_ {Γ ▷ᴹ A} {B} (unlamᴹ {Γ} {A} {B} (lamᴹ {Γ} {A} {B} t)) t
  unlam-lamᴹ {Γ} {A} {B} {t} = unlam-lam K Γ A B t

  lam-unlamᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {t : Tmᴹ Γ (Πᴹ A B)}
             → _≈tᴹ_ {Γ} {Πᴹ A B} (lamᴹ {Γ} {A} {B} (unlamᴹ {Γ} {A} {B} t)) t
  lam-unlamᴹ {Γ} {A} {B} {t} = lam-unlam K Γ A B t

  unlamo-lamoᴹ : {Γ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {t : Tmᴹ (Γ ▷oᴹ) B}
               → _≈tᴹ_ {Γ ▷oᴹ} {B} (unlamoᴹ {Γ} {B} (lamoᴹ {Γ} {B} t)) t
  unlamo-lamoᴹ {Γ} {B} {t} = unlam-lam K Γ (rx K (!m K Γ) O) B t

  lamo-unlamoᴹ : {Γ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {t : Tmᴹ Γ (Πoᴹ {Γ} B)}
               → _≈tᴹ_ {Γ} {Πoᴹ {Γ} B} (lamoᴹ {Γ} {B} (unlamoᴹ {Γ} {B} t)) t
  lamo-unlamoᴹ {Γ} {B} {t} = lam-unlam K Γ (rx K (!m K Γ) O) B t

  lam[]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {t : Tmᴹ (Γ ▷ᴹ A) B} {σ : Subᴹ Δ Γ}
         → _≈tᴹ_ {Δ} {Πᴹ A B [ σ ]Tᴹ} (_[_]tᴹ {A = Πᴹ A B} (lamᴹ {Γ} {A} {B} t) σ)
                 (coeᴹ {Δ} {Πᴹ (A [ σ ]Tᴹ) (B [ _↑ᴹ {A = A} σ ]Tᴹ)} {Πᴹ A B [ σ ]Tᴹ} (sym≈ᴹ (Π[]ᴹ {A = A} {B} {σ}))
                       (lamᴹ {Δ} {A [ σ ]Tᴹ} {B [ _↑ᴹ {A = A} σ ]Tᴹ} (_[_]tᴹ {A = B} t (_↑ᴹ {A = A} σ))))
  lam[]ᴹ {A = A} {B} {t} {σ} = lamSub K σ A B (sym≈ᴹ (Π[]ᴹ {A = A} {B} {σ})) t

  lamo[]ᴹ : {Γ Δ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {t : Tmᴹ (Γ ▷oᴹ) B} {σ : Subᴹ Δ Γ}
          → _≈tᴹ_ {Δ} {Πoᴹ {Γ} B [ σ ]Tᴹ} (_[_]tᴹ {A = Πoᴹ {Γ} B} (lamoᴹ {Γ} {B} t) σ)
                  (coeᴹ {Δ} {Πoᴹ {Δ} (B [ σ ↑oᴹ ]Tᴹ)} {Πoᴹ {Γ} B [ σ ]Tᴹ} (sym≈ᴹ (Πo[]ᴹ {B = B} {σ}))
                        (lamoᴹ {Δ} {B [ σ ↑oᴹ ]Tᴹ} (_[_]tᴹ {A = B} t (σ ↑oᴹ))))
  lamo[]ᴹ {B = B} {t} {σ} = lamoSub K O σ B (sym≈ᴹ (Πo[]ᴹ {B = B} {σ})) t

  unlam[]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {t : Tmᴹ Γ (Πᴹ A B)} {σ : Subᴹ Δ Γ}
           → _≈tᴹ_ {Δ ▷ᴹ (A [ σ ]Tᴹ)} {B [ _↑ᴹ {A = A} σ ]Tᴹ}
                   (_[_]tᴹ {A = B} (unlamᴹ {Γ} {A} {B} t) (_↑ᴹ {A = A} σ))
                   (unlamᴹ {Δ} {A [ σ ]Tᴹ} {B [ _↑ᴹ {A = A} σ ]Tᴹ}
                           (coeᴹ {Δ} {Πᴹ A B [ σ ]Tᴹ} {Πᴹ (A [ σ ]Tᴹ) (B [ _↑ᴹ {A = A} σ ]Tᴹ)} (Π[]ᴹ {A = A} {B} {σ})
                                 (_[_]tᴹ {A = Πᴹ A B} t σ)))
  unlam[]ᴹ {A = A} {B} {t} {σ} = unlamSub K σ A B (Π[]ᴹ {A = A} {B} {σ}) t

  unlamo[]ᴹ : {Γ Δ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {t : Tmᴹ Γ (Πoᴹ {Γ} B)} {σ : Subᴹ Δ Γ}
            → _≈tᴹ_ {Δ ▷oᴹ} {B [ σ ↑oᴹ ]Tᴹ}
                    (_[_]tᴹ {A = B} (unlamoᴹ {Γ} {B} t) (σ ↑oᴹ))
                    (unlamoᴹ {Δ} {B [ σ ↑oᴹ ]Tᴹ}
                             (coeᴹ {Δ} {Πoᴹ {Γ} B [ σ ]Tᴹ} {Πoᴹ {Δ} (B [ σ ↑oᴹ ]Tᴹ)} (Πo[]ᴹ {B = B} {σ})
                                   (_[_]tᴹ {A = Πoᴹ {Γ} B} t σ)))
  unlamo[]ᴹ {B = B} {t} {σ} = unlamoSub K O σ B (Πo[]ᴹ {B = B} {σ}) t

  unlam-ΠCᴹ : {Γ : Conᴹ} {A A' : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {B' : Tyᴹ (Γ ▷ᴹ A')} (dc : _≈ᴹ_ {Γ} A A')
              (e : _≈ᴹ_ {Γ ▷ᴹ A} B (B' [ χᴹ dc ]Tᴹ)) (e' : _≈ᴹ_ {Γ ▷ᴹ A'} (B [ χᴹ (sym≈ᴹ dc) ]Tᴹ) B')
              {s : Tmᴹ Γ (Πᴹ A B)}
            → _≈tᴹ_ {Γ ▷ᴹ A'} {B'} (unlamᴹ {Γ} {A'} {B'} (coeᴹ {Γ} {Πᴹ A B} {Πᴹ A' B'} (ΠCᴹ {B = B} {B'} dc e) s))
                    (coeᴹ {Γ ▷ᴹ A'} {B [ χᴹ (sym≈ᴹ dc) ]Tᴹ} {B'} e'
                          (_[_]tᴹ {A = B} (unlamᴹ {Γ} {A} {B} s) (χᴹ (sym≈ᴹ dc))))
  unlam-ΠCᴹ {Γ} {A} {A'} {B} {B'} dc e e' {s} = unlamΠC K {Γ = Γ} {A} {A'} B B' dc e e' s

  unlamo-ΠoCᴹ : {Γ : Conᴹ} {B B' : Tyᴹ (Γ ▷oᴹ)} (e : _≈ᴹ_ {Γ ▷oᴹ} B B') {s : Tmᴹ Γ (Πoᴹ {Γ} B)}
              → _≈tᴹ_ {Γ ▷oᴹ} {B'} (unlamoᴹ {Γ} {B'} (coeᴹ {Γ} {Πoᴹ {Γ} B} {Πoᴹ {Γ} B'} (ΠoCᴹ {B = B} {B'} e) s))
                      (coeᴹ {Γ ▷oᴹ} {B} {B'} e (unlamoᴹ {Γ} {B} s))
  unlamo-ΠoCᴹ {Γ} {B} {B'} e {s} = unlamΠE K {Γ = Γ} {rx K (!m K Γ) O} B B' e s

  lamCᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {t t' : Tmᴹ (Γ ▷ᴹ A) B}
        → _≈tᴹ_ {Γ ▷ᴹ A} {B} t t' → _≈tᴹ_ {Γ} {Πᴹ A B} (lamᴹ {Γ} {A} {B} t) (lamᴹ {Γ} {A} {B} t')
  lamCᴹ {Γ} {A} {B} h = lamC K Γ A B h

  unlamCᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {B : Tyᴹ (Γ ▷ᴹ A)} {t t' : Tmᴹ Γ (Πᴹ A B)}
          → _≈tᴹ_ {Γ} {Πᴹ A B} t t' → _≈tᴹ_ {Γ ▷ᴹ A} {B} (unlamᴹ {Γ} {A} {B} t) (unlamᴹ {Γ} {A} {B} t')
  unlamCᴹ {Γ} {A} {B} h = unlamC K Γ A B h

  lamoCᴹ : {Γ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {t t' : Tmᴹ (Γ ▷oᴹ) B}
         → _≈tᴹ_ {Γ ▷oᴹ} {B} t t' → _≈tᴹ_ {Γ} {Πoᴹ {Γ} B} (lamoᴹ {Γ} {B} t) (lamoᴹ {Γ} {B} t')
  lamoCᴹ {Γ} {B} h = lamC K Γ (rx K (!m K Γ) O) B h

  unlamoCᴹ : {Γ : Conᴹ} {B : Tyᴹ (Γ ▷oᴹ)} {t t' : Tmᴹ Γ (Πoᴹ {Γ} B)}
           → _≈tᴹ_ {Γ} {Πoᴹ {Γ} B} t t' → _≈tᴹ_ {Γ ▷oᴹ} {B} (unlamoᴹ {Γ} {B} t) (unlamoᴹ {Γ} {B} t')
  unlamoCᴹ {Γ} {B} h = unlamC K Γ (rx K (!m K Γ) O) B h

  ----------------------------------------------------------------------
  -- Object substitution: the clauses of ⟦x⟧ ∘ ⟦σ⟧ ≈s ⟦x [σ]o⟧ beyond the
  -- ≈s rules above (oz [σ ,o a]o = a, oz [σ ↑o]o = oz, and os x [σ ↑]o
  -- through wk ∘ σ ↑ ≈s σ ∘ wk).

  oz,oᴹ : {Γ Δ : Conᴹ} {σ : Subᴹ Δ Γ} {a : ObjM Δ} → _≈sᴹ_ {Δ} {𝕆ᴹ} (ozM {Γ} [ σ ,oᴹ a ]oM) a
  oz,oᴹ {σ = σ} {a} = ozPmo K O σ a

  oz↑oᴹ : {Γ Δ : Conᴹ} {σ : Subᴹ Δ Γ} → _≈sᴹ_ {Δ ▷oᴹ} {𝕆ᴹ} (ozM {Γ} [ σ ↑oᴹ ]oM) (ozM {Δ})
  oz↑oᴹ {Δ = Δ} {σ} = ozPmo K O (σ ∘ᴹ wkoᴹ {Δ}) (ozM {Δ})

  wk↑ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {σ : Subᴹ Δ Γ}
       → _≈sᴹ_ (wkᴹ {Γ} {A} ∘ᴹ _↑ᴹ {A = A} σ) (σ ∘ᴹ wkᴹ {Δ} {A [ σ ]Tᴹ})
  wk↑ᴹ {Γ} {Δ} {A} {σ} =
    seq-trans K (∘C K (seq-refl K (wkm K Γ A)) (↑-defᴹ {A = A} {σ}))
      (wkPm K (cm∘ K σ (wkm K Δ (rx K σ A))) A
            (coeᴹ ([∘]ᴹ {A = A} {σ} {wkᴹ {Δ} {A [ σ ]Tᴹ}}) (vzᴹ {Δ} {A [ σ ]Tᴹ})))

  ----------------------------------------------------------------------
  -- The substitution in JN's conclusion, named once:
  -- (σ ∘ (wk ∘ wk) , coe X (vz [ wk ]t)) , coe Y vz.

  wk2ᴹ : {Δ : Conᴹ} {A' : Tyᴹ Δ} (a' : Tmᴹ Δ A') → Subᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a') Δ
  wk2ᴹ {Δ} {A'} a' = wkᴹ {Δ} {A'} ∘ᴹ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'}

  vz1ᴹ : {Δ : Conᴹ} {A' : Tyᴹ Δ} (a' : Tmᴹ Δ A')
       → Tmᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a') ((A' [ wkᴹ {Δ} {A'} ]Tᴹ) [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
  vz1ᴹ {Δ} {A'} a' = _[_]tᴹ {A = A' [ wkᴹ {Δ} {A'} ]Tᴹ} (vzᴹ {Δ} {A'}) (wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'})

  JN₁ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {A' : Tyᴹ Δ} (a' : Tmᴹ Δ A') (σ : Subᴹ Δ Γ)
       → _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} ((A' [ wkᴹ {Δ} {A'} ]Tᴹ) [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ) (A [ σ ∘ᴹ wk2ᴹ a' ]Tᴹ)
       → Subᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a') (Γ ▷ᴹ A)
  JN₁ᴹ {A = A} {A'} a' σ X =
    _,ᴹ_ {A = A} (σ ∘ᴹ wk2ᴹ a')
         (coeᴹ {_} {(A' [ wkᴹ ]Tᴹ) [ wkᴹ {_} {IdVᴹ A' a'} ]Tᴹ} {A [ σ ∘ᴹ wk2ᴹ a' ]Tᴹ} X (vz1ᴹ a'))

  JN₂ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} (a : Tmᴹ Γ A) {A' : Tyᴹ Δ} (a' : Tmᴹ Δ A') (σ : Subᴹ Δ Γ)
         (X : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} ((A' [ wkᴹ {Δ} {A'} ]Tᴹ) [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
                   (A [ σ ∘ᴹ wk2ᴹ a' ]Tᴹ))
       → _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} (IdVᴹ A' a' [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ) (IdVᴹ A a [ JN₁ᴹ {A = A} a' σ X ]Tᴹ)
       → Subᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a') ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)
  JN₂ᴹ {Δ = Δ} {A} a {A'} a' σ X Y =
    _,ᴹ_ {A = IdVᴹ A a} (JN₁ᴹ {A = A} a' σ X)
         (coeᴹ {_} {IdVᴹ A' a' [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ} {IdVᴹ A a [ JN₁ᴹ {A = A} a' σ X ]Tᴹ} Y
               (vzᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'}))

  ----------------------------------------------------------------------
  -- The rules that need the Id group or the composition family, over
  -- those as parameters at Syntax.Base's shapes.

  module Rules
    -- Composition (Syntax.Base's _·_ ↦ comp ⟦a⟧ ⟦b⟧ ⟦c⟧), its congruence, and its
    -- naturality along σ at objects related to the composites.
    (comp : {Γ : Conᴹ} (a b c : ObjM Γ) → Tmᴹ Γ (homM b c) → Tmᴹ Γ (homM a b) → Tmᴹ Γ (homM a c))
    (compC : {Γ : Conᴹ} (a b c : ObjM Γ) {s s' : Tmᴹ Γ (homM b c)} {t t' : Tmᴹ Γ (homM a b)}
           → _≈tᴹ_ {Γ} {homM b c} s s' → _≈tᴹ_ {Γ} {homM a b} t t'
           → _≈tᴹ_ {Γ} {homM a c} (comp a b c s t) (comp a b c s' t'))
    (compN : {Δ Γ : Conᴹ} (σ : Subᴹ Δ Γ) (a b c : ObjM Γ) {a' b' c' : ObjM Δ}
             (ha : _≈sᴹ_ {Δ} {𝕆ᴹ} (a [ σ ]oM) a') (hb : _≈sᴹ_ {Δ} {𝕆ᴹ} (b [ σ ]oM) b')
             (hc : _≈sᴹ_ {Δ} {𝕆ᴹ} (c [ σ ]oM) c') (s : Tmᴹ Γ (homM b c)) (t : Tmᴹ Γ (homM a b))
           → TeqH K {Γ = Δ} {homM a c [ σ ]Tᴹ} {homM a' c'} (hom[]ᴹ {a = a} {c} {σ} ha hc)
                  (_[_]tᴹ {A = homM a c} (comp a b c s t) σ)
                  (comp a' b' c'
                        (coeᴹ {Δ} {homM b c [ σ ]Tᴹ} {homM b' c'} (hom[]ᴹ {a = b} {c} {σ} hb hc) (_[_]tᴹ {A = homM b c} s σ))
                        (coeᴹ {Δ} {homM a b [ σ ]Tᴹ} {homM a' b'} (hom[]ᴹ {a = a} {b} {σ} ha hb) (_[_]tᴹ {A = homM a b} t σ))))
    -- The Id group.
    (Id[]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {s t : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
           → _≈ᴹ_ {Δ} (Idᴹ A s t [ σ ]Tᴹ) (Idᴹ (A [ σ ]Tᴹ) (_[_]tᴹ {A = A} s σ) (_[_]tᴹ {A = A} t σ)))
    (IdV[]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {σ : Subᴹ Δ (Γ ▷ᴹ A)}
            → _≈ᴹ_ {Δ} (IdVᴹ A a [ σ ]Tᴹ)
                   (Idᴹ (A [ wkᴹ {Γ} {A} ∘ᴹ σ ]Tᴹ) (_[_]tᴹ {A = A} a (wkᴹ {Γ} {A} ∘ᴹ σ))
                        (coeᴹ {Δ} {(A [ wkᴹ {Γ} {A} ]Tᴹ) [ σ ]Tᴹ} {A [ wkᴹ {Γ} {A} ∘ᴹ σ ]Tᴹ}
                              ([∘]ᴹ {A = A} {wkᴹ {Γ} {A}} {σ}) (_[_]tᴹ {A = A [ wkᴹ {Γ} {A} ]Tᴹ} (vzᴹ {Γ} {A}) σ))))
    (IdV↑ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
           → _≈ᴹ_ {Δ ▷ᴹ (A [ σ ]Tᴹ)} (IdVᴹ A a [ _↑ᴹ {A = A} σ ]Tᴹ) (IdVᴹ (A [ σ ]Tᴹ) (_[_]tᴹ {A = A} a σ)))
    (IdCᴹ : {Γ : Conᴹ} {A B : Tyᴹ Γ} {s t : Tmᴹ Γ A} {s' t' : Tmᴹ Γ B} (e : _≈ᴹ_ {Γ} A B)
          → _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e s) s' → _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e t) t'
          → _≈ᴹ_ {Γ} (Idᴹ A s t) (Idᴹ B s' t'))
    (reflV≈ᴹ : {Γ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A}
               (E : _≈ᴹ_ {Γ} (Idᴹ A a a)
                             (IdVᴹ A a [ _,ᴹ_ {A = A} (idᴹ {Γ}) (coeᴹ {Γ} {A} {A [ idᴹ {Γ} ]Tᴹ} (sym≈ᴹ ([id]ᴹ {Γ} {A})) a) ]Tᴹ))
             → _≈sᴹ_ (reflVᴹ {Γ} {A} a)
                     (_,ᴹ_ {A = IdVᴹ A a} (_,ᴹ_ {A = A} (idᴹ {Γ}) (coeᴹ {Γ} {A} {A [ idᴹ {Γ} ]Tᴹ} (sym≈ᴹ ([id]ᴹ {Γ} {A})) a))
                           (coeᴹ {Γ} {Idᴹ A a a} {_} E (rflᴹ {Γ} {A} a))))
    -- J along a morphism of based path spaces.
    (JNᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {C : Tyᴹ ((Γ ▷ᴹ A) ▷ᴹ IdVᴹ A a)}
           {D : Tyᴹ Γ} {e₀ : _≈ᴹ_ {Γ} D (C [ reflVᴹ {Γ} {A} a ]Tᴹ)} {d : Tmᴹ Γ D}
           {A' : Tyᴹ Δ} {a' : Tmᴹ Δ A'} {C' : Tyᴹ ((Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a')}
           {D' : Tyᴹ Δ} {e₀' : _≈ᴹ_ {Δ} D' (C' [ reflVᴹ {Δ} {A'} a' ]Tᴹ)} {d' : Tmᴹ Δ D'}
           {σ : Subᴹ Δ Γ} (eA : _≈ᴹ_ {Δ} A' (A [ σ ]Tᴹ))
           (ea : _≈tᴹ_ {Δ} {A [ σ ]Tᴹ} (coeᴹ {Δ} {A'} {A [ σ ]Tᴹ} eA a') (_[_]tᴹ {A = A} a σ))
           (X : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} ((A' [ wkᴹ {Δ} {A'} ]Tᴹ) [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
                     (A [ σ ∘ᴹ wk2ᴹ a' ]Tᴹ))
           (Y : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} (IdVᴹ A' a' [ wkᴹ {Δ ▷ᴹ A'} {IdVᴹ A' a'} ]Tᴹ)
                     (IdVᴹ A a [ JN₁ᴹ {A = A} a' σ X ]Tᴹ))
           (eC : _≈ᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} C' (C [ JN₂ᴹ a a' σ X Y ]Tᴹ))
           (eD : _≈ᴹ_ {Δ} D' (D [ σ ]Tᴹ))
           (ed : _≈tᴹ_ {Δ} {D [ σ ]Tᴹ} (coeᴹ {Δ} {D'} {D [ σ ]Tᴹ} eD d') (_[_]tᴹ {A = D} d σ))
         → _≈tᴹ_ {(Δ ▷ᴹ A') ▷ᴹ IdVᴹ A' a'} {C [ JN₂ᴹ a a' σ X Y ]Tᴹ}
                 (coeᴹ {_} {C'} {C [ JN₂ᴹ a a' σ X Y ]Tᴹ} eC (Jcᴹ′ {Δ} {A'} {a'} C' {D'} e₀' d'))
                 (_[_]tᴹ {A = C} (Jcᴹ′ {Γ} {A} {a} C {D} e₀ d) (JN₂ᴹ a a' σ X Y)))
    where

    ·Cᴹ : {Γ : Conᴹ} {a b c : ObjM Γ} {s s' : Tmᴹ Γ (homM b c)} {t t' : Tmᴹ Γ (homM a b)}
        → _≈tᴹ_ {Γ} {homM b c} s s' → _≈tᴹ_ {Γ} {homM a b} t t'
        → _≈tᴹ_ {Γ} {homM a c} (comp a b c s t) (comp a b c s' t')
    ·Cᴹ {a = a} {b} {c} hs ht = compC a b c hs ht

    -- ·[] at ⟦a [σ]o⟧, ⟦b [σ]o⟧, ⟦c [σ]o⟧ (a′, b′, c′ here).
    ·[]ᴹ : {Γ Δ : Conᴹ} {a b c : ObjM Γ} {s : Tmᴹ Γ (homM b c)} {t : Tmᴹ Γ (homM a b)} {σ : Subᴹ Δ Γ}
           {a' b' c' : ObjM Δ} (ha : _≈sᴹ_ {Δ} {𝕆ᴹ} (a [ σ ]oM) a') (hb : _≈sᴹ_ {Δ} {𝕆ᴹ} (b [ σ ]oM) b')
           (hc : _≈sᴹ_ {Δ} {𝕆ᴹ} (c [ σ ]oM) c')
         → _≈tᴹ_ {Δ} {homM a c [ σ ]Tᴹ} (_[_]tᴹ {A = homM a c} (comp a b c s t) σ)
                 (coeᴹ {Δ} {homM a' c'} {homM a c [ σ ]Tᴹ} (sym≈ᴹ (hom[]ᴹ {a = a} {c} {σ} ha hc))
                       (comp a' b' c'
                             (coeᴹ {Δ} {homM b c [ σ ]Tᴹ} {homM b' c'} (hom[]ᴹ {a = b} {c} {σ} hb hc) (_[_]tᴹ {A = homM b c} s σ))
                             (coeᴹ {Δ} {homM a b [ σ ]Tᴹ} {homM a' b'} (hom[]ᴹ {a = a} {b} {σ} ha hb) (_[_]tᴹ {A = homM a b} t σ))))
    ·[]ᴹ {Δ = Δ} {a} {b} {c} {s} {t} {σ} {a'} {b'} {c'} ha hb hc =
      teqH-flip K {Γ = Δ} {homM a c [ σ ]Tᴹ} {homM a' c'} (hom[]ᴹ {a = a} {c} {σ} ha hc)
                (sym≈ᴹ (hom[]ᴹ {a = a} {c} {σ} ha hc)) (compN σ a b c ha hb hc s t)

    rfl[]ᴹ : {Γ Δ : Conᴹ} {A : Tyᴹ Γ} {a : Tmᴹ Γ A} {σ : Subᴹ Δ Γ}
           → _≈tᴹ_ {Δ} {Idᴹ A a a [ σ ]Tᴹ} (_[_]tᴹ {A = Idᴹ A a a} (rflᴹ {Γ} {A} a) σ)
                   (coeᴹ {Δ} {Idᴹ (A [ σ ]Tᴹ) (_[_]tᴹ {A = A} a σ) (_[_]tᴹ {A = A} a σ)} {Idᴹ A a a [ σ ]Tᴹ}
                         (sym≈ᴹ (Id[]ᴹ {A = A} {a} {a} {σ})) (rflᴹ {Δ} {A [ σ ]Tᴹ} (_[_]tᴹ {A = A} a σ)))
    rfl[]ᴹ {A = A} {a} {σ} = rfl[]′ K σ A a (sym≈ᴹ (Id[]ᴹ {A = A} {a} {a} {σ}))

    rflCᴹ : {Γ : Conᴹ} {A B : Tyᴹ Γ} {u : Tmᴹ Γ A} {u' : Tmᴹ Γ B} (e : _≈ᴹ_ {Γ} A B)
            (p : _≈tᴹ_ {Γ} {B} (coeᴹ {Γ} {A} {B} e u) u')
          → _≈tᴹ_ {Γ} {Idᴹ B u' u'} (coeᴹ {Γ} {Idᴹ A u u} {Idᴹ B u' u'} (IdCᴹ {s = u} {u} {u'} {u'} e p p) (rflᴹ {Γ} {A} u))
                  (rflᴹ {Γ} {B} u')
    rflCᴹ {u = u} {u'} e p = rflC′ K e (IdCᴹ {s = u} {u} {u'} {u'} e p p) p
