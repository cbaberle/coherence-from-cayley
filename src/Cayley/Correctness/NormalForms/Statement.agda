{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The statement that interpretation at the collage commutes with normal
-- forms, for every context, type, and term of the language.
--
-- A glue value is a value in the target together with, to the extent that p
-- holds, a value in the source that is related to it.  Its normal form is a
-- value at the collage.  The proof is in NormalForms.Main.
--
-- Fix F : H → K, compositions m, m', a functoriality witness φ, and
-- p : hProp.  Three interpretations of Syntax.Base are in play: the collage
-- interpretation Ip = Interp (GIG F p) μ at ΘInv's normal-form composition
-- μ, the target interpretation I₂ = Interp K m', and the relational model
-- RelModel H K m m' F φ over I₁ and I₂.  The glue interpretation of a type A
-- at (γ₂ , u) is
--
--   GlT A (γ₂ , u) = Σ (a₂ : I₂.⟦ A ⟧T γ₂). PartT A u a₂,
--   PartT A u a₂   = (π : ⟨ p ⟩) → Σ a₁. ⟦ A ⟧Tᴿ (snd (u π)) a₁ a₂,
--
-- a codomain part and, to the extent that p holds, a source value with a
-- relational value.  It is a glue type in the sense of the paper, with
-- codomain part I₂.⟦ A ⟧T and relation ⟦ A ⟧Tᴿ.  At hom it is the collage GI
-- (F a b) p itself.
--
-- The statement is a displayed model, as Syntax.IdentityExtension is for
-- identity extension: evidence that a collage value is the normal form of a
-- glue value, that is, a relation between Ip and the glue interpretation
-- (D3Model):
--
--   NFC Γ γp γ₂ u            the collage point γp is the normal form of
--                            (γ₂ , u);
--   NFT A e ap a₂ v          the collage value ap is the normal form of
--                            (a₂ , v), over e;
--   NFo, NFS, NFt            objects, substitutions, and terms preserve
--                            it: in particular every term t interprets,
--                            at a normal-form point, to the normal form
--                            of (I₂.⟦ t ⟧t γ₂ , λ π → (I₁.⟦ t ⟧t γ₁ ,
--                            ⟦ t ⟧tᴿ γᵣ)), the fundamental lemma;
--
-- with the clauses of Syntax.RelationalModel one level up: as equivalences,
-- ε, ▷ and ▷o are Σ's (objects are shared: the collage object is the target
-- object); hom is the glue element itself (along the object
-- identifications); Id and IdV are paths over a path (PathOver2), the glue
-- side's path built from the target path and the partial path-overs
-- (glPath); substitution is reindexing.  Π and Πo are maps: normal-form
-- functions send normal-form arguments to normal-form results.  (They are
-- not equivalences in general: in the proof, NormalForms.Main, the evidence
-- is the target relation with, at each π, the source relation and a
-- triangle, so the evidence of a function's target part does not depend on
-- the arguments' source parts.  Where the domain's evidence is contractible
-- layer by layer, as at hom and at objects, the converse holds up to
-- contraction; cellContr uses exactly that.) And, as theorems of the model:
--
--   oto        at every identity tower over hom, NFT is a one-to-one
--              correspondence between collage values and glue values: so
--              the collage interpretation of a cell body is the glue
--              type, on both sides;
--   cellContr  at every cell type Aₖ k (Π over a word into a tower),
--              the normal-form cells over a glue value form a
--              contractible type (from oto at hom and at the body, and
--              the Π, Πo clauses);
--   pr⊤, pr⊥   at the two ends, the collage projections (strictly
--              functorial out of μ) relate a normal-form point to its
--              source and to its target point.
--
-- The induction uses it in the form of NormalForms.Interface (toNFI): the
-- section of the explicit base at level k carries NFC evidence at Γₖ k
-- (NFsec in Induction.Interface), and the strict end data are pr⊤, pr⊥ of it
-- (Ends, there).  The base at level k + 1 has as its section the pair of the
-- one at level k and the centre of cellContr at that evidence and the glue
-- value (c' , λ _ → (c , r)); its NFC evidence at Γₖ (k+1) is the pair, by
-- NFC-▷.
------------------------------------------------------------------------

module Cayley.Correctness.NormalForms.Statement where

open import Cayley.Foundations.Prelude
open import Cayley.Collage.Base using (module Graphs ; GI)
import Cayley.Recursion.Step as RC
import Cayley.LowLevels.Level1 as L1
import Cayley.LowLevels.Level3.IdentityPrinciple1 as LS
import Cayley.LowLevels.Level3.Base0 as LB
import Cayley.Correctness.Evaluation.ExplicitTower as T
open import Cayley.Correctness.Translation.Levels using (Γₖ ; Aₖ)
open import Cayley.Correctness.Syntax.Base using (module Syntax ; module Interp)
open Syntax
open import Cayley.Correctness.Translation.Words using (ℕᵉ)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2 ; module RelModel)
open import Cayley.Correctness.Translation.CellShapes using (Tw)
open import Cayley.Correctness.Syntax.IdentityExtensionStatements using (isOTO)
open import Cayley.Correctness.NormalForms.Interface using (NFI)

------------------------------------------------------------------------
-- Generic: paths in a glue type, from a codomain path and partial
-- paths over it.

glPath : {P A₂ : Set} {X : P → Set} (R : (π : P) → X π → A₂ → Set) {a₂ b₂ : A₂} (q₂ : a₂ ≡ b₂)
         {xa xb : (π : P) → X π} {ra : (π : P) → R π (xa π) a₂} {rb : (π : P) → R π (xb π) b₂}
       → ((π : P) → Σ (xa π ≡ xb π) (λ q₁ → PathOver2 (R π) q₁ q₂ (ra π) (rb π)))
       → _≡_ {A = Σ A₂ (λ y → (π : P) → Σ (X π) (λ x → R π x y))}
             (a₂ , λ π → xa π , ra π) (b₂ , λ π → xb π , rb π)
glPath R refl {xa} {xb} {ra} {rb} w = ap (λ f → _ , f) (funext (λ π → pt π (fst (w π)) (snd (w π))))
  where
    pt : (π : _) {x x' : _} {r : R π x _} {r' : R π x' _} (q₁ : x ≡ x') → PathOver2 (R π) q₁ refl r r'
       → _≡_ {A = Σ _ (λ x₀ → R π x₀ _)} (x , r) (x' , r')
    pt π refl refl = refl

------------------------------------------------------------------------
-- The data at a collage.

module D3At {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
            (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp) where

  open RelModel H K m m' F φ public

  μp : RC.Comp Ob (Graphs.GIG Ob F p)
  μp = T.μ Ob F m m' φ p

  module Ip = Interp (Graphs.GIG Ob F p) μp

  -- Partial relational data over target points and values.
  PartC : (Γ : Con) → I₂.⟦ Γ ⟧C → Set
  PartC Γ γ₂ = ⟨ p ⟩ → Σ (I₁.⟦ Γ ⟧C) (λ γ₁ → ⟦ Γ ⟧Cᴿ γ₁ γ₂)

  PartT : {Γ : Con} (A : Ty Γ) {γ₂ : I₂.⟦ Γ ⟧C} → PartC Γ γ₂ → I₂.⟦ A ⟧T γ₂ → Set
  PartT A u a₂ = (π : ⟨ p ⟩) → Σ (I₁.⟦ A ⟧T (fst (u π))) (λ a₁ → ⟦ A ⟧Tᴿ (snd (u π)) a₁ a₂)

  -- The glue interpretation of a type.
  GlT : {Γ : Con} (A : Ty Γ) (γ₂ : I₂.⟦ Γ ⟧C) → PartC Γ γ₂ → Set
  GlT A γ₂ u = Σ (I₂.⟦ A ⟧T γ₂) (PartT A u)

  -- Partial data along context extension, and of terms and substitutions.
  -- (The type A is explicit: the interpretation is not injective, so it
  -- cannot be inferred from the partial data's type.)
  uΓ : {Γ : Con} (A : Ty Γ) {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂} → PartC (Γ ▷ A) (γ₂ , a₂) → PartC Γ γ₂
  uΓ A u π = fst (fst (u π)) , fst (snd (u π))

  uA : {Γ : Con} (A : Ty Γ) {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂} (u : PartC (Γ ▷ A) (γ₂ , a₂)) → PartT A (uΓ A u) a₂
  uA A u π = snd (fst (u π)) , snd (snd (u π))

  uΓo : {Γ : Con} {γ₂ : I₂.⟦ Γ ⟧C} {o₂ : Ob} → PartC (Γ ▷o) (γ₂ , o₂) → PartC Γ γ₂
  uΓo u π = fst (fst (u π)) , fst (snd (u π))

  ext : {Γ : Con} (A : Ty Γ) {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂} (u : PartC Γ γ₂) → PartT A u a₂ → PartC (Γ ▷ A) (γ₂ , a₂)
  ext A u v π = (fst (u π) , fst (v π)) , (snd (u π) , snd (v π))

  exto : {Γ : Con} {γ₂ : I₂.⟦ Γ ⟧C} (u : PartC Γ γ₂) (o : Ob) → PartC (Γ ▷o) (γ₂ , o)
  exto u o π = (fst (u π) , o) , (snd (u π) , refl)

  glt : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γ₂ : I₂.⟦ Γ ⟧C} (u : PartC Γ γ₂) → PartT A u (I₂.⟦ t ⟧t γ₂)
  glt t u π = I₁.⟦ t ⟧t (fst (u π)) , ⟦ t ⟧tᴿ (snd (u π))

  gls : {Δ Γ : Con} (σ : Sub Δ Γ) {δ₂ : I₂.⟦ Δ ⟧C} (u : PartC Δ δ₂) → PartC Γ (I₂.⟦ σ ⟧S δ₂)
  gls σ u π = I₁.⟦ σ ⟧S (fst (u π)) , ⟦ σ ⟧Sᴿ (snd (u π))

  -- A source letter with its relation, as a fibre point of F.
  homFib : {A₁ A₂ B₁ B₂ : Ob} (pa : A₁ ≡ A₂) (pb : B₁ ≡ B₂) {y : K A₂ B₂} (x : H A₁ B₁)
         → homR pa pb x y → fib (F A₂ B₂) y
  homFib refl refl x r = x , r

  ----------------------------------------------------------------------
  -- The statement: the normal-form evidence model.

  record D3Model : SSet₁ where
    field
      NFC : (Γ : Con) → Ip.⟦ Γ ⟧C → (γ₂ : I₂.⟦ Γ ⟧C) → PartC Γ γ₂ → Set
      NFT : {Γ : Con} (A : Ty Γ) {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
          → NFC Γ γp γ₂ u → Ip.⟦ A ⟧T γp → (a₂ : I₂.⟦ A ⟧T γ₂) → PartT A u a₂ → Set
      NFo : {Γ : Con} (x : Obj Γ) {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
          → NFC Γ γp γ₂ u → Ip.⟦ x ⟧o γp ≡ I₂.⟦ x ⟧o γ₂
      NFS : {Δ Γ : Con} (σ : Sub Δ Γ) {δp : Ip.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} {u : PartC Δ δ₂}
          → NFC Δ δp δ₂ u → NFC Γ (Ip.⟦ σ ⟧S δp) (I₂.⟦ σ ⟧S δ₂) (gls σ u)
      -- The fundamental lemma.
      NFt : {Γ : Con} {A : Ty Γ} (t : Tm Γ A) {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
            (e : NFC Γ γp γ₂ u) → NFT A e (Ip.⟦ t ⟧t γp) (I₂.⟦ t ⟧t γ₂) (glt t u)

      -- Contexts.
      NFC-ε  : {u : PartC ε tt} → NFC ε tt tt u ≃ ⊤
      NFC-▷  : {Γ : Con} {A : Ty Γ} {γp : Ip.⟦ Γ ⟧C} {ap : Ip.⟦ A ⟧T γp} {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂}
               {u : PartC (Γ ▷ A) (γ₂ , a₂)}
             → NFC (Γ ▷ A) (γp , ap) (γ₂ , a₂) u ≃ Σ (NFC Γ γp γ₂ (uΓ A u)) (λ e → NFT A e ap a₂ (uA A u))
      NFC-▷o : {Γ : Con} {γp : Ip.⟦ Γ ⟧C} {o : Ob} {γ₂ : I₂.⟦ Γ ⟧C} {o₂ : Ob} {u : PartC (Γ ▷o) (γ₂ , o₂)}
             → NFC (Γ ▷o) (γp , o) (γ₂ , o₂) u ≃ (NFC Γ γp γ₂ (uΓo u) × (o ≡ o₂))

      -- Types.
      NFT-hom : {Γ : Con} {a b : Obj Γ} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
                (e : NFC Γ γp γ₂ u) {ap : Ip.⟦ hom a b ⟧T γp} {a₂ : I₂.⟦ hom a b ⟧T γ₂} {v : PartT (hom a b) u a₂}
              → NFT (hom a b) e ap a₂ v
              ≃ (tr₂ (λ A B → GI (F A B) p) (NFo a e) (NFo b e) ap
                 ≡ (a₂ , λ π → homFib (⟦ a ⟧oᴿ (snd (u π))) (⟦ b ⟧oᴿ (snd (u π))) (fst (v π)) (snd (v π))))
      NFT-Id  : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
                (e : NFC Γ γp γ₂ u) {qp : Ip.⟦ Id A s t ⟧T γp} {q₂ : I₂.⟦ Id A s t ⟧T γ₂}
                {w : PartT (Id A s t) u q₂}
              → NFT (Id A s t) e qp q₂ w
              ≃ PathOver2 (λ ap (g : GlT A γ₂ u) → NFT A e ap (fst g) (snd g))
                          qp (glPath (λ π → ⟦ A ⟧Tᴿ (snd (u π))) q₂ w) (NFt s e) (NFt t e)
      NFT-IdV : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {γp : Ip.⟦ Γ ⟧C} {ap : Ip.⟦ A ⟧T γp}
                {γ₂ : I₂.⟦ Γ ⟧C} {a₂ : I₂.⟦ A ⟧T γ₂} {u : PartC (Γ ▷ A) (γ₂ , a₂)}
                (e : NFC (Γ ▷ A) (γp , ap) (γ₂ , a₂) u) {qp : Ip.⟦ IdV A a ⟧T (γp , ap)}
                {q₂ : I₂.⟦ IdV A a ⟧T (γ₂ , a₂)} {w : PartT (IdV A a) u q₂}
              → NFT (IdV A a) e qp q₂ w
              ≃ PathOver2 (λ ap' (g : GlT A γ₂ (uΓ A u)) → NFT A (fst (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e)) ap' (fst g) (snd g))
                          qp (glPath (λ π → ⟦ A ⟧Tᴿ (fst (snd (u π)))) q₂ w)
                          (NFt a (fst (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e)))
                          (snd (fst (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {u}) e))
      NFT-Π   : {Γ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
                (e : NFC Γ γp γ₂ u) {fp : Ip.⟦ Π A B ⟧T γp} {f₂ : I₂.⟦ Π A B ⟧T γ₂} {v : PartT (Π A B) u f₂}
              → NFT (Π A B) e fp f₂ v
              → ((ap : Ip.⟦ A ⟧T γp) (a₂ : I₂.⟦ A ⟧T γ₂) (va : PartT A u a₂) (ea : NFT A e ap a₂ va)
                 → NFT B (inv (NFC-▷ {Γ} {A} {γp} {ap} {γ₂} {a₂} {ext A u va}) (e , ea)) (fp ap) (f₂ a₂)
                         (λ π → fst (v π) (fst (va π)) , snd (v π) (fst (va π)) a₂ (snd (va π))))
      NFT-Πo  : {Γ : Con} {B : Ty (Γ ▷o)} {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂}
                (e : NFC Γ γp γ₂ u) {fp : Ip.⟦ Πo B ⟧T γp} {f₂ : I₂.⟦ Πo B ⟧T γ₂} {v : PartT (Πo B) u f₂}
              → NFT (Πo B) e fp f₂ v
              → ((o : Ob) → NFT B (inv (NFC-▷o {Γ} {γp} {o} {γ₂} {o} {exto u o}) (e , refl)) (fp o) (f₂ o)
                                (λ π → fst (v π) o , snd (v π) o o refl))
      NFT-[]  : {Γ Δ : Con} {A : Ty Γ} (σ : Sub Δ Γ) {δp : Ip.⟦ Δ ⟧C} {δ₂ : I₂.⟦ Δ ⟧C} {u : PartC Δ δ₂}
                (e : NFC Δ δp δ₂ u) {ap : Ip.⟦ A [ σ ]T ⟧T δp} {a₂ : I₂.⟦ A [ σ ]T ⟧T δ₂} {v : PartT (A [ σ ]T) u a₂}
              → NFT (A [ σ ]T) e ap a₂ v ≃ NFT A (NFS σ e) ap a₂ v

      -- Theorems of the model.
      oto       : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A
                → {γp : Ip.⟦ Γ ⟧C} {γ₂ : I₂.⟦ Γ ⟧C} {u : PartC Γ γ₂} (e : NFC Γ γp γ₂ u)
                → isOTO (λ ap (g : GlT A γ₂ u) → NFT A e ap (fst g) (snd g))
      cellContr : (k : ℕᵉ) {γp : Ip.⟦ Γₖ k ⟧C} {γ₂ : I₂.⟦ Γₖ k ⟧C} {u : PartC (Γₖ k) γ₂}
                  (e : NFC (Γₖ k) γp γ₂ u) (c₂ : I₂.⟦ Aₖ k ⟧T γ₂) (v : PartT (Aₖ k) u c₂)
                → isContr (Σ (Ip.⟦ Aₖ k ⟧T γp) (λ cp → NFT (Aₖ k) e cp c₂ v))

------------------------------------------------------------------------
-- The model at every collage, with the projections at the two ends.

record D3 : SSet₁ where
  field
    model : {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
            (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (p : hProp)
          → D3At.D3Model F m m' φ p

    pr⊤ : {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
          (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (Γ : Con)
          {γp : D3At.Ip.⟦_⟧C F m m' φ ⊤ₚ Γ} {γ₂ : Interp.⟦_⟧C K m' Γ} {u : D3At.PartC F m m' φ ⊤ₚ Γ γ₂}
        → D3At.D3Model.NFC (model F m m' φ ⊤ₚ) Γ γp γ₂ u
        → RelModel.⟦_⟧Cᴿ (Graphs.GIG Ob F ⊤ₚ) H (T.μ Ob F m m' φ ⊤ₚ) m (LS.fE Ob (LB.Eᵀ Ob F))
                         (λ a b c g f → refl) Γ γp (fst (u tt))

    pr⊥ : {Ob : Set} {H K : Ob → Ob → Set} (F : (a b : Ob) → H a b → K a b)
          (m : RC.Comp Ob H) (m' : RC.Comp Ob K) (φ : L1.isFunctor Ob F m m') (Γ : Con)
          {γp : D3At.Ip.⟦_⟧C F m m' φ ⊥ₚ Γ} {γ₂ : Interp.⟦_⟧C K m' Γ} {u : D3At.PartC F m m' φ ⊥ₚ Γ γ₂}
        → D3At.D3Model.NFC (model F m m' φ ⊥ₚ) Γ γp γ₂ u
        → RelModel.⟦_⟧Cᴿ (Graphs.GIG Ob F ⊥ₚ) K (T.μ Ob F m m' φ ⊥ₚ) m' (LS.fE Ob (LB.Eᴮ Ob F))
                         (λ a b c g f → refl) Γ γp γ₂

-- What the interface consumes: the statement at the signature contexts.
toNFI : D3 → NFI
toNFI d = record
  { NFC  = λ k F m m' φ p γp γ₂ u → D3At.D3Model.NFC (D3.model d F m m' φ p) (Γₖ k) γp γ₂ u
  ; NFC₀ = λ F m m' φ p u → inv (D3At.D3Model.NFC-ε (D3.model d F m m' φ p) {u = u}) tt
  ; pr⊤  = λ k F m m' φ ev → D3.pr⊤ d F m m' φ (Γₖ k) ev
  ; pr⊥  = λ k F m m' φ ev → D3.pr⊥ d F m m' φ (Γₖ k) ev
  }
