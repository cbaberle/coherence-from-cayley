{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- What it means for the simplicial model at an edge to agree with the
-- naturality relation, and agreement for the empty context, extension by a
-- variable, and Π.
--
-- The edge ed is any edge of the model over a triangle of graphs
-- (Triangle.Model).  This agreement is called FL₁; Statement asks for it at
-- each of the three edges.
--
-- The edge's graph data are the model's at ed: vertex objects
-- X (ed ⊙ v), the moved map ι := g ed ν₁′, letters Hv, compositions
-- mv, and NatI's package (Se ed, Sme ed), so that at the three closed
-- edges e01, e12, e02 they reduce to NatTri's N₁₂, N₂₃, N₁₃.  The
-- accessors C0 … Sm1 read levels 0 and 1 at ed and its vertices
-- ed ⊙ v₁, ed ⊙ v₂.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Triangle.EdgeStatement where

open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
open import Agda.Builtin.Unit
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ ; Thᵉ ; done ; keep ; skip ; _⊙ᵉ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts using (CS ; module LvlR)
open import Cayley.Comparison.Model.Reindexing using (module LvlM)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base using (ν₁' ; module NvIx)
open NvIx
open import Cayley.Comparison.Model.Nerve.Chains using (g)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Model.Triangle.Model using (module Md)
open import Cayley.Comparison.Model.IdentityTypes using (sm)
open import Cayley.Comparison.Model.Reflexivity using (reflT)
open import Cayley.Comparison.Model.ObjectPairing using (tA)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Correctness.Syntax.RelationalModel using (ΣR ; RelF ; TmR ; PathOver2 ; JR ; hap5) renaming (rx to rxR)
import Cayley.Correctness.Syntax.Base as Sy
open import Cayley.Comparison.Model.Triangle.Generic

module FL {Ob₁ Ob₂ Ob₃ : Set} (ι₁ : Ob₁ → Ob₂) (ι₂ : Ob₂ → Ob₃)
          (H₁ : Ob₁ → Ob₁ → Set) (H₂ : Ob₂ → Ob₂ → Set) (H₃ : Ob₃ → Ob₃ → Set)
          (μ₁ : (a b c : Ob₁) → H₁ b c → H₁ a b → H₁ a c) (μ₂ : (a b c : Ob₂) → H₂ b c → H₂ a b → H₂ a c)
          (μ₃ : (a b c : Ob₃) → H₃ b c → H₃ a b → H₃ a c)
          (S₁ : (a b : Ob₁) → H₁ a b → H₂ (ι₁ a) (ι₁ b) → Set)
          (Sm₁ : (a b c : Ob₁) {g' : H₁ b c} {g : H₂ (ι₁ b) (ι₁ c)} {f' : H₁ a b} {f : H₂ (ι₁ a) (ι₁ b)}
               → S₁ b c g' g → S₁ a b f' f → S₁ a c (μ₁ a b c g' f') (μ₂ (ι₁ a) (ι₁ b) (ι₁ c) g f))
          (S₂ : (a b : Ob₂) → H₂ a b → H₃ (ι₂ a) (ι₂ b) → Set)
          (Sm₂ : (a b c : Ob₂) {g' : H₂ b c} {g : H₃ (ι₂ b) (ι₂ c)} {f' : H₂ a b} {f : H₃ (ι₂ a) (ι₂ b)}
               → S₂ b c g' g → S₂ a b f' f → S₂ a c (μ₂ a b c g' f') (μ₃ (ι₂ a) (ι₂ b) (ι₂ c) g f))
          (S₁₃ : (a b : Ob₁) → H₁ a b → H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) → Set)
          (Sm₁₃ : (a b c : Ob₁) {g' : H₁ b c} {g : H₃ (ι₂ (ι₁ b)) (ι₂ (ι₁ c))} {f' : H₁ a b} {f : H₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b))}
                → S₁₃ b c g' g → S₁₃ a b f' f → S₁₃ a c (μ₁ a b c g' f') (μ₃ (ι₂ (ι₁ a)) (ι₂ (ι₁ b)) (ι₂ (ι₁ c)) g f))
          (Tl : (a b : Ob₁) → Tri (S₁ a b) (S₂ (ι₁ a) (ι₁ b)) (S₁₃ a b))
          (Tlm : TlmTy ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl)
          (ed : Thᵉ ₑ2 ₑ3) where

  open Md ι₁ ι₂ H₁ H₂ H₃ μ₁ μ₂ μ₃ S₁ Sm₁ S₂ Sm₂ S₁₃ Sm₁₃ Tl Tlm public using (X ; ch ; Hv ; mv ; Se ; Sme ; O₃ ; H₃w ; module M)
  open M public using (Conᴹ ; Tyᴹ ; Tmᴹ ; Subᴹ ; ObjM)

  -- The edge's graph data.
  Ob' Ob : Set
  Ob' = X (ed ⊙ᵉ ν₀ ₑ1)
  Ob  = X (ed ⊙ᵉ ν₁')

  ι : Ob' → Ob
  ι = g ₑ2 X ch ed ν₁'

  H' : Ob' → Ob' → Set
  H' = Hv (ed ⊙ᵉ ν₀ ₑ1)

  H : Ob → Ob → Set
  H = Hv (ed ⊙ᵉ ν₁')

  m' : (a b c : Ob') → H' b c → H' a b → H' a c
  m' = mv (ed ⊙ᵉ ν₀ ₑ1)

  m : (a b c : Ob) → H b c → H a b → H a c
  m = mv (ed ⊙ᵉ ν₁')

  open NatI ι H' H m' m (Se ed) (Sme ed) public using (homN ; compN)

  σ₁ : Thᵉ ₑ2 ₑ3
  σ₁ = ed

  v₁ v₂ : Thᵉ ₑ1 ₑ2
  v₁ = keep (skip done)
  v₂ = skip (keep done)

  ----------------------------------------------------------------------
  -- Semantic data.

  record Cx : SSet₁ where
    constructor cx
    field
      cM : Conᴹ
      c₁ : Set
      c₂ : Set
      cR : c₁ → c₂ → Set
  open Cx public

  record TyS (Γ : Cx) : SSet₁ where
    constructor ty
    field
      tM : Tyᴹ (cM Γ)
      t₁ : c₁ Γ → Set
      t₂ : c₂ Γ → Set
      tR : RelF (cR Γ) t₁ t₂
  open TyS public

  record TmS (Γ : Cx) (A : TyS Γ) : SSet where
    constructor tmˢ
    field
      mM : Tmᴹ (cM Γ) (tM A)
      m₁ : (γ : c₁ Γ) → t₁ A γ
      m₂ : (γ : c₂ Γ) → t₂ A γ
      mR : TmR (cR Γ) (tR A) m₁ m₂
  open TmS public

  record SubS (Δ Γ : Cx) : SSet where
    constructor sb
    field
      sM : Subᴹ (cM Δ) (cM Γ)
      s₁ : c₁ Δ → c₁ Γ
      s₂ : c₂ Δ → c₂ Γ
      sR : (δ₁ : c₁ Δ) (δ₂ : c₂ Δ) → cR Δ δ₁ δ₂ → cR Γ (s₁ δ₁) (s₂ δ₂)
  open SubS public

  record ObjS (Γ : Cx) : SSet where
    constructor ob
    field
      oM : ObjM (cM Γ)
      o₁ : c₁ Γ → Ob'
      o₂ : c₂ Γ → Ob
      oR : (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) → cR Γ γ₁ γ₂ → ι (o₁ γ₁) ≡ o₂ γ₂
  open ObjS public

  ----------------------------------------------------------------------
  -- The semantic constructors: the model's, Interp's and NatI's clauses.

  εˢ : Cx
  εˢ = cx M.εᴹ ⊤ ⊤ (λ _ _ → ⊤)

  infixl 5 _▷ˢ_
  _▷ˢ_ : (Γ : Cx) → TyS Γ → Cx
  Γ ▷ˢ A = cx (cM Γ M.▷ᴹ tM A) (Σ (c₁ Γ) (t₁ A)) (Σ (c₂ Γ) (t₂ A)) (ΣR (cR Γ) (tR A))

  Πˢ : {Γ : Cx} (A : TyS Γ) → TyS (Γ ▷ˢ A) → TyS Γ
  Πˢ {Γ} A B = ty (M.Πᴹ {cM Γ} (tM A) (tM B)) (λ γ → (a : t₁ A γ) → t₁ B (γ , a)) (λ γ → (a : t₂ A γ) → t₂ B (γ , a))
              (λ γ₁ γ₂ γᵣ f₁ f₂ → (a₁ : t₁ A γ₁) (a₂ : t₂ A γ₂) (aᵣ : tR A γ₁ γ₂ γᵣ a₁ a₂)
                                → tR B (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ) (f₁ a₁) (f₂ a₂))

  infixl 8 _[_]ˢ
  _[_]ˢ : {Γ Δ : Cx} → TyS Γ → SubS Δ Γ → TyS Δ
  _[_]ˢ {Γ} {Δ} A σ = ty (M._[_]Tᴹ {cM Γ} {cM Δ} (tM A) (sM σ)) (λ δ → t₁ A (s₁ σ δ)) (λ δ → t₂ A (s₂ σ δ))
                (λ δ₁ δ₂ δᵣ → tR A (s₁ σ δ₁) (s₂ σ δ₂) (sR σ δ₁ δ₂ δᵣ))

  Idˢ : {Γ : Cx} (A : TyS Γ) → TmS Γ A → TmS Γ A → TyS Γ
  Idˢ {Γ} A s t = ty (M.Idᴹ {cM Γ} (tM A) (mM s) (mM t)) (λ γ → m₁ s γ ≡ m₁ t γ) (λ γ → m₂ s γ ≡ m₂ t γ)
                 (λ γ₁ γ₂ γᵣ p₁ p₂ → PathOver2 (tR A γ₁ γ₂ γᵣ) p₁ p₂ (mR s γ₁ γ₂ γᵣ) (mR t γ₁ γ₂ γᵣ))

  IdVˢ : {Γ : Cx} (A : TyS Γ) → TmS Γ A → TyS (Γ ▷ˢ A)
  IdVˢ {Γ} A a = ty (M.IdVᴹ {cM Γ} (tM A) (mM a)) (λ γ → m₁ a (fst γ) ≡ snd γ) (λ γ → m₂ a (fst γ) ≡ snd γ)
                (λ γ₁ γ₂ γᵣ q₁ q₂ → PathOver2 (tR A (fst γ₁) (fst γ₂) (fst γᵣ)) q₁ q₂ (mR a (fst γ₁) (fst γ₂) (fst γᵣ)) (snd γᵣ))

  -- The object type, and objects.
  Oˢ : TyS εˢ
  Oˢ = ty O₃ (λ _ → Ob') (λ _ → Ob) (λ _ _ _ o₁ o₂ → ι o₁ ≡ o₂)

  𝕆ˢ : Cx
  𝕆ˢ = εˢ ▷ˢ Oˢ

  εSˢ : {Δ : Cx} → SubS Δ εˢ
  εSˢ {Δ} = sb (M.εSᴹ {cM Δ}) (λ _ → tt) (λ _ → tt) (λ _ _ _ → tt)

  O!ˢ : (Γ : Cx) → TyS Γ
  O!ˢ Γ = Oˢ [ εSˢ {Γ} ]ˢ

  homˢ : {Γ : Cx} → ObjS Γ → ObjS Γ → TyS Γ
  homˢ {Γ} a b = ty (M.homM {cM Γ} (oM a) (oM b)) (λ γ → H' (o₁ a γ) (o₁ b γ)) (λ γ → H (o₂ a γ) (o₂ b γ))
                (λ γ₁ γ₂ γᵣ u₁ u₂ → homN (oR a γ₁ γ₂ γᵣ) (oR b γ₁ γ₂ γᵣ) u₁ u₂)

  -- An object as a map into 𝕆.
  toSub : {Γ : Cx} → ObjS Γ → SubS Γ 𝕆ˢ
  toSub x = sb (oM x) (λ γ → tt , o₁ x γ) (λ γ → tt , o₂ x γ) (λ γ₁ γ₂ γᵣ → tt , oR x γ₁ γ₂ γᵣ)

  -- Substitutions.
  idˢ : {Γ : Cx} → SubS Γ Γ
  idˢ {Γ} = sb (M.idᴹ {cM Γ}) (λ γ → γ) (λ γ → γ) (λ _ _ γᵣ → γᵣ)

  infixl 7 _∘ˢ_
  _∘ˢ_ : {Γ Δ Θ : Cx} → SubS Δ Γ → SubS Θ Δ → SubS Θ Γ
  _∘ˢ_ {Γ} {Δ} {Θ} σ τ = sb (M._∘ᴹ_ {cM Γ} {cM Δ} {cM Θ} (sM σ) (sM τ)) (λ γ → s₁ σ (s₁ τ γ)) (λ γ → s₂ σ (s₂ τ γ))
              (λ δ₁ δ₂ δᵣ → sR σ (s₁ τ δ₁) (s₂ τ δ₂) (sR τ δ₁ δ₂ δᵣ))

  wkˢ : {Γ : Cx} {A : TyS Γ} → SubS (Γ ▷ˢ A) Γ
  wkˢ {Γ} {A} = sb (M.wkᴹ {cM Γ} {tM A}) fst fst (λ _ _ δᵣ → fst δᵣ)

  _,ˢ_ : {Γ Δ : Cx} {A : TyS Γ} (σ : SubS Δ Γ) → TmS Δ (A [ σ ]ˢ) → SubS Δ (Γ ▷ˢ A)
  _,ˢ_ {Γ} {Δ} {A} σ t = sb (M._,ᴹ_ {cM Γ} {cM Δ} {tM A} (sM σ) (mM t)) (λ δ → s₁ σ δ , m₁ t δ) (λ δ → s₂ σ δ , m₂ t δ)
                        (λ δ₁ δ₂ δᵣ → sR σ δ₁ δ₂ δᵣ , mR t δ₁ δ₂ δᵣ)

  _↑ˢ : {Γ Δ : Cx} {A : TyS Γ} (σ : SubS Δ Γ) → SubS (Δ ▷ˢ A [ σ ]ˢ) (Γ ▷ˢ A)
  _↑ˢ {Γ} {Δ} {A} σ = sb (M._↑ᴹ {cM Γ} {cM Δ} {tM A} (sM σ)) (λ δ → s₁ σ (fst δ) , snd δ) (λ δ → s₂ σ (fst δ) , snd δ)
                     (λ δ₁ δ₂ δᵣ → sR σ (fst δ₁) (fst δ₂) (fst δᵣ) , snd δᵣ)

  -- The term of O [!Γ] [σ] read off an object a over Δ.
  tAˢ : {Γ Δ : Cx} (σ : SubS Δ Γ) (a : ObjS Δ) → TmS Δ (O!ˢ Γ [ σ ]ˢ)
  tAˢ {Γ} {Δ} σ a = tmˢ (tA ₑ3 {ₑ2} {cM Δ} {cM Γ} O₃ (sM σ) (oM a)) (o₁ a) (o₂ a) (oR a)

  -- The section map ⟨id , a⟩ and reflV.
  smˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → SubS Γ (Γ ▷ˢ A)
  smˢ {Γ} {A} a = sb (sm ₑ3 (cM Γ) (tM A) (mM a)) (λ γ → γ , m₁ a γ) (λ γ → γ , m₂ a γ)
                     (λ γ₁ γ₂ γᵣ → γᵣ , mR a γ₁ γ₂ γᵣ)

  reflTˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → TmS Γ (IdVˢ A a [ smˢ a ]ˢ)
  reflTˢ {Γ} {A} a = tmˢ (reflT ₑ3 (cM Γ) (tM A) (mM a)) (λ _ → refl) (λ _ → refl) (λ _ _ _ → refl)

  -- reflV, with the model's own reflVᴹ (judgmentally ⟨sm a , reflT a⟩,
  -- stated by name as for ,o and ↑o).
  reflVˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → SubS Γ ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)
  reflVˢ {Γ} {A} a = sb (M.reflVᴹ {cM Γ} {tM A} (mM a)) (λ γ → (γ , m₁ a γ) , refl) (λ γ → (γ , m₂ a γ) , refl)
                        (λ γ₁ γ₂ γᵣ → (γᵣ , mR a γ₁ γ₂ γᵣ) , refl)

  -- Terms.
  vzˢ : {Γ : Cx} {A : TyS Γ} → TmS (Γ ▷ˢ A) (A [ wkˢ ]ˢ)
  vzˢ {Γ} {A} = tmˢ (M.vzᴹ {cM Γ} {tM A}) snd snd (λ _ _ γᵣ → snd γᵣ)

  _[_]tˢ : {Γ Δ : Cx} {A : TyS Γ} → TmS Γ A → (σ : SubS Δ Γ) → TmS Δ (A [ σ ]ˢ)
  _[_]tˢ {Γ} {Δ} {A} t σ = tmˢ (M._[_]tᴹ {cM Γ} {cM Δ} {tM A} (mM t) (sM σ)) (λ δ → m₁ t (s₁ σ δ)) (λ δ → m₂ t (s₂ σ δ))
                           (λ δ₁ δ₂ δᵣ → mR t (s₁ σ δ₁) (s₂ σ δ₂) (sR σ δ₁ δ₂ δᵣ))

  lamˢ : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} → TmS (Γ ▷ˢ A) B → TmS Γ (Πˢ A B)
  lamˢ {Γ} {A} {B} t = tmˢ (M.lamᴹ {cM Γ} {tM A} {tM B} (mM t)) (λ γ a → m₁ t (γ , a)) (λ γ a → m₂ t (γ , a))
                           (λ γ₁ γ₂ γᵣ a₁ a₂ aᵣ → mR t (γ₁ , a₁) (γ₂ , a₂) (γᵣ , aᵣ))

  unlamˢ : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} → TmS Γ (Πˢ A B) → TmS (Γ ▷ˢ A) B
  unlamˢ {Γ} {A} {B} t = tmˢ (M.unlamᴹ {cM Γ} {tM A} {tM B} (mM t)) (λ γ → m₁ t (fst γ) (snd γ)) (λ γ → m₂ t (fst γ) (snd γ))
                             (λ γ₁ γ₂ γᵣ → mR t (fst γ₁) (fst γ₂) (fst γᵣ) (snd γ₁) (snd γ₂) (snd γᵣ))

  rflˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) → TmS Γ (Idˢ A a a)
  rflˢ {Γ} {A} a = tmˢ (M.rflᴹ {cM Γ} {tM A} (mM a)) (λ _ → refl) (λ _ → refl) (λ _ _ _ → refl)

  -- Coercion along a conversion: the model's, Interp's and NatI's.
  coeˢ : {Γ : Cx} {A B : TyS Γ} (e : M._≈ᴹ_ {cM Γ} (tM A) (tM B)) (e₁ : t₁ A Sy.≡ᶠ t₁ B) (e₂ : t₂ A Sy.≡ᶠ t₂ B)
         (eᴺ : tR A Sy.≡ᶠ rxR e₁ e₂ (tR B)) → TmS Γ A → TmS Γ B
  coeˢ {Γ} {A} {B} e e₁ e₂ eᴺ t =
    tmˢ (M.coeᴹ {cM Γ} {tM A} {tM B} e (mM t)) (λ γ → Sy.coeᶠ (Sy.hap e₁ γ) (m₁ t γ)) (λ γ → Sy.coeᶠ (Sy.hap e₂ γ) (m₂ t γ))
        (λ γ₁ γ₂ γᵣ → Sy.coeᶠ (hap5 eᴺ γ₁ γ₂ γᵣ (m₁ t γ₁) (m₂ t γ₂)) (mR t γ₁ γ₂ γᵣ))

  -- The J-term at a conversion D ≈ C [reflV a].
  Jˢ : {Γ : Cx} {A : TyS Γ} (a : TmS Γ A) (C : TyS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a)) {D : TyS Γ}
       (e : M._≈ᴹ_ {cM Γ} (tM D) (tM (C [ reflVˢ a ]ˢ)))
       (e₁ : t₁ D Sy.≡ᶠ t₁ (C [ reflVˢ a ]ˢ)) (e₂ : t₂ D Sy.≡ᶠ t₂ (C [ reflVˢ a ]ˢ))
       (eᴺ : tR D Sy.≡ᶠ rxR e₁ e₂ (tR (C [ reflVˢ a ]ˢ))) → TmS Γ D → TmS ((Γ ▷ˢ A) ▷ˢ IdVˢ A a) C
  Jˢ {Γ} {A} a C {D} e e₁ e₂ eᴺ d =
    tmˢ (M.Jcᴹ′ {cM Γ} {tM A} {mM a} (tM C) {tM D} e (mM d))
        (λ x → Sy.Jstd (λ z r → t₁ C ((fst (fst x) , z) , r))
                       (Sy.coeᶠ (Sy.hap {F = t₁ D} {G = λ γ' → t₁ C ((γ' , m₁ a γ') , refl)} e₁ (fst (fst x)))
                                (m₁ d (fst (fst x)))) (snd x))
        (λ x → Sy.Jstd (λ z r → t₂ C ((fst (fst x) , z) , r))
                       (Sy.coeᶠ (Sy.hap {F = t₂ D} {G = λ γ' → t₂ C ((γ' , m₂ a γ') , refl)} e₂ (fst (fst x)))
                                (m₂ d (fst (fst x)))) (snd x))
        (λ γ₁ γ₂ γᵣ →
          JR (tR A (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))) (mR a (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)))
             (λ z r → t₁ C ((fst (fst γ₁) , z) , r)) (λ z r → t₂ C ((fst (fst γ₂) , z) , r))
             (λ z₁ z₂ zᵣ r₁ r₂ rᵣ c₁' c₂' → tR C ((fst (fst γ₁) , z₁) , r₁) ((fst (fst γ₂) , z₂) , r₂) ((fst (fst γᵣ) , zᵣ) , rᵣ) c₁' c₂')
             (Sy.coeᶠ (hap5 {R = tR D}
                            {R' = rxR e₁ e₂ (λ x₁ x₂ xᵣ → tR C ((x₁ , m₁ a x₁) , refl) ((x₂ , m₂ a x₂) , refl)
                                                                 ((xᵣ , mR a x₁ x₂ xᵣ) , refl))}
                            eᴺ (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ)) (m₁ d (fst (fst γ₁))) (m₂ d (fst (fst γ₂))))
                      (mR d (fst (fst γ₁)) (fst (fst γ₂)) (fst (fst γᵣ))))
             (snd γ₁) (snd γ₂) (snd γᵣ))

  -- Composition, from a model composition family.
  compˢ : (comp : M.CompTy) {Γ : Cx} (a b c : ObjS Γ) → TmS Γ (homˢ b c) → TmS Γ (homˢ a b) → TmS Γ (homˢ a c)
  compˢ comp {Γ} a b c s t =
    tmˢ (comp {cM Γ} (oM a) (oM b) (oM c) (mM s) (mM t))
        (λ γ → m' (o₁ a γ) (o₁ b γ) (o₁ c γ) (m₁ s γ) (m₁ t γ)) (λ γ → m (o₂ a γ) (o₂ b γ) (o₂ c γ) (m₂ s γ) (m₂ t γ))
        (λ γ₁ γ₂ γᵣ → compN (oR a γ₁ γ₂ γᵣ) (oR b γ₁ γ₂ γᵣ) (oR c γ₁ γ₂ γᵣ) (mR s γ₁ γ₂ γᵣ) (mR t γ₁ γ₂ γᵣ))

  ----------------------------------------------------------------------
  -- The model's data at the closed edge.

  C0 : Cx → Thᵉ ₑ1 ₑ2 → Set
  C0 Γ v = LvlR.CL (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) (σ₁ ⊙ᵉ v) tt

  C1s : Cx → Set
  C1s Γ = CS ₑ1 (fstᵉ (fstᵉ (cM Γ))) σ₁

  lb₁ : (Γ : Cx) → C1s Γ → C0 Γ v₁
  lb₁ Γ s = LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₁ s v₁

  lb₂ : (Γ : Cx) → C1s Γ → C0 Γ v₂
  lb₂ Γ s = LvlR.lab (sndᵉ (fstᵉ (fstᵉ (cM Γ)))) σ₁ s v₂

  C1x : (Γ : Cx) → C1s Γ → Set
  C1x Γ s = LvlR.CL (sndᵉ (fstᵉ (cM Γ))) σ₁ s

  T0 : {Γ : Cx} (A : TyS Γ) (v : Thᵉ ₑ1 ₑ2) → C0 Γ v → Set
  T0 A v x = sndᵉ (fstᵉ (fstᵉ (tM A))) (σ₁ ⊙ᵉ v) tt x tt

  T1 : {Γ : Cx} (A : TyS Γ) (s : C1s Γ) → C1x Γ s → T0 A v₁ (lb₁ Γ s) → T0 A v₂ (lb₂ Γ s) → Set
  T1 A s x a₁ a₂ = sndᵉ (fstᵉ (tM A)) σ₁ s x (tt , (a₁ , (a₂ , tt)))

  Tm0 : {Γ : Cx} {A : TyS Γ} (t : TmS Γ A) (v : Thᵉ ₑ1 ₑ2) (x : C0 Γ v) → T0 A v x
  Tm0 t v x = sndᵉ (fstᵉ (fstᵉ (mM t))) (σ₁ ⊙ᵉ v) tt x

  Tm1 : {Γ : Cx} {A : TyS Γ} (t : TmS Γ A) (s : C1s Γ) (x : C1x Γ s) → T1 A s x (Tm0 t v₁ (lb₁ Γ s)) (Tm0 t v₂ (lb₂ Γ s))
  Tm1 t s x = sndᵉ (fstᵉ (mM t)) σ₁ s x

  Sm0 : {Δ Γ : Cx} (σ : SubS Δ Γ) (v : Thᵉ ₑ1 ₑ2) → C0 Δ v → C0 Γ v
  Sm0 σ v y = LvlM.mL (sndᵉ (fstᵉ (fstᵉ (sM σ)))) (σ₁ ⊙ᵉ v) tt y

  Sms : {Δ Γ : Cx} (σ : SubS Δ Γ) → C1s Δ → C1s Γ
  Sms σ s = LvlM.mS (sndᵉ (fstᵉ (fstᵉ (sM σ)))) σ₁ s

  Sm1 : {Δ Γ : Cx} (σ : SubS Δ Γ) (s : C1s Δ) → C1x Δ s → C1x Γ (Sms σ s)
  Sm1 σ s x = LvlM.mL (sndᵉ (fstᵉ (sM σ))) σ₁ s x

  ----------------------------------------------------------------------
  -- FL₁.

  record FLC (Γ : Cx) : SSet₁ where
    field
      c0₁ : C0 Γ v₁ ≡ᶠ c₁ Γ
      c0₂ : C0 Γ v₂ ≡ᶠ c₂ Γ
      c1  : (s : C1s Γ) (γ₁ : c₁ Γ) (γ₂ : c₂ Γ) → lb₁ Γ s ≅ᶠ γ₁ → lb₂ Γ s ≅ᶠ γ₂ → C1x Γ s ≡ᶠ cR Γ γ₁ γ₂
  open FLC public

  record FLT {Γ : Cx} (A : TyS Γ) : SSet₁ where
    field
      t0₁ : Fam≅ (T0 A v₁) (t₁ A)
      t0₂ : Fam≅ (T0 A v₂) (t₂ A)
      t1  : (s : C1s Γ) (x : C1x Γ s) (a₁ : T0 A v₁ (lb₁ Γ s)) (a₂ : T0 A v₂ (lb₂ Γ s))
            {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} (γᵣ : cR Γ γ₁ γ₂) (b₁ : t₁ A γ₁) (b₂ : t₂ A γ₂)
          → lb₁ Γ s ≅ᶠ γ₁ → lb₂ Γ s ≅ᶠ γ₂ → x ≅ᶠ γᵣ → a₁ ≅ᶠ b₁ → a₂ ≅ᶠ b₂
          → T1 A s x a₁ a₂ ≡ᶠ tR A γ₁ γ₂ γᵣ b₁ b₂
  open FLT public

  record FLTm {Γ : Cx} {A : TyS Γ} (t : TmS Γ A) : SSet₁ where
    field
      m0₁ : (x : C0 Γ v₁) (γ : c₁ Γ) → x ≅ᶠ γ → Tm0 t v₁ x ≅ᶠ m₁ t γ
      m0₂ : (x : C0 Γ v₂) (γ : c₂ Γ) → x ≅ᶠ γ → Tm0 t v₂ x ≅ᶠ m₂ t γ
      m1  : (s : C1s Γ) (x : C1x Γ s) {γ₁ : c₁ Γ} {γ₂ : c₂ Γ} (γᵣ : cR Γ γ₁ γ₂)
          → lb₁ Γ s ≅ᶠ γ₁ → lb₂ Γ s ≅ᶠ γ₂ → x ≅ᶠ γᵣ → Tm1 t s x ≅ᶠ mR t γ₁ γ₂ γᵣ
  open FLTm public

  record FLS {Δ Γ : Cx} (σ : SubS Δ Γ) : SSet₁ where
    field
      s0₁ : (y : C0 Δ v₁) (δ : c₁ Δ) → y ≅ᶠ δ → Sm0 σ v₁ y ≅ᶠ s₁ σ δ
      s0₂ : (y : C0 Δ v₂) (δ : c₂ Δ) → y ≅ᶠ δ → Sm0 σ v₂ y ≅ᶠ s₂ σ δ
      s1  : (s : C1s Δ) (x : C1x Δ s) {δ₁ : c₁ Δ} {δ₂ : c₂ Δ} (δᵣ : cR Δ δ₁ δ₂)
          → lb₁ Δ s ≅ᶠ δ₁ → lb₂ Δ s ≅ᶠ δ₂ → x ≅ᶠ δᵣ → Sm1 σ s x ≅ᶠ sR σ δ₁ δ₂ δᵣ
  open FLS public

  -- Objects: FL₁ of the map into 𝕆.
  FLO : {Γ : Cx} → ObjS Γ → SSet₁
  FLO x = FLS (toSub x)

  ----------------------------------------------------------------------
  -- ε, ▷, Π.

  flε : FLC εˢ
  flε = record { c0₁ = reflᶠ ; c0₂ = reflᶠ ; c1 = λ s γ₁ γ₂ r₁ r₂ → reflᶠ }

  fl▷ : {Γ : Cx} {A : TyS Γ} → FLC Γ → FLT A → FLC (Γ ▷ˢ A)
  fl▷ {Γ} {A} C T = record
    { c0₁ = ΣC (c0₁ C) (t0₁ T)
    ; c0₂ = ΣC (c0₂ C) (t0₂ T)
    ; c1  = λ { (s , (_ , (a₁ , (a₂ , _)))) (γ₁ , b₁) (γ₂ , b₂) r₁ r₂ →
                ΣC (c1 C s γ₁ γ₂ (≅fst (c0₁ C) (t0₁ T) r₁) (≅fst (c0₂ C) (t0₂ T) r₂))
                   (λ x γᵣ rx → t1 T s x a₁ a₂ γᵣ b₁ b₂ (≅fst (c0₁ C) (t0₁ T) r₁) (≅fst (c0₂ C) (t0₂ T) r₂) rx
                                   (≅snd (c0₁ C) (t0₁ T) r₁) (≅snd (c0₂ C) (t0₂ T) r₂)) } }

  flΠ : {Γ : Cx} {A : TyS Γ} {B : TyS (Γ ▷ˢ A)} → FLC Γ → FLT A → FLT B → FLT (Πˢ A B)
  flΠ {Γ} {A} {B} C TA TB = record
    { t0₁ = λ x γ r → ΠC (t0₁ TA x γ r) (λ a a' ra → t0₁ TB (x , a) (γ , a') (≅pair (c0₁ C) (t0₁ TA) r ra))
    ; t0₂ = λ x γ r → ΠC (t0₂ TA x γ r) (λ a a' ra → t0₂ TB (x , a) (γ , a') (≅pair (c0₂ C) (t0₂ TA) r ra))
    ; t1  = λ s x f₁ f₂ {γ₁} {γ₂} γᵣ g₁ g₂ r₁ r₂ rx rf₁ rf₂ →
        ΠC (t0₁ TA _ _ r₁) λ a₁ b₁ ra₁ → ΠC (t0₂ TA _ _ r₂) λ a₂ b₂ ra₂ →
        ΠC (t1 TA s x a₁ a₂ γᵣ b₁ b₂ r₁ r₂ rx ra₁ ra₂) λ aᵣ bᵣ raᵣ →
        t1 TB (s , (tt , (a₁ , (a₂ , tt)))) (x , aᵣ) (f₁ a₁) (f₂ a₂) (γᵣ , bᵣ) (g₁ b₁) (g₂ b₂)
           (≅pair (c0₁ C) (t0₁ TA) r₁ ra₁) (≅pair (c0₂ C) (t0₂ TA) r₂ ra₂)
           (≅pair (c1 C s γ₁ γ₂ r₁ r₂) (λ x' γᵣ' rx' → t1 TA s x' a₁ a₂ γᵣ' b₁ b₂ r₁ r₂ rx' ra₁ ra₂) rx raᵣ)
           (≅app (t0₁ TA _ _ r₁) (λ a b r → t0₁ TB (lb₁ Γ s , a) (γ₁ , b) (≅pair (c0₁ C) (t0₁ TA) r₁ r)) rf₁ ra₁)
           (≅app (t0₂ TA _ _ r₂) (λ a b r → t0₂ TB (lb₂ Γ s , a) (γ₂ , b) (≅pair (c0₂ C) (t0₂ TA) r₂ r)) rf₂ ra₂) }
