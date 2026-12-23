{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- A cell over a face of the simplex is determined by its restriction to the
-- face without the first vertex, under hypotheses on objects and arrows
-- there.
--
-- We write UC for this property, and FC for the property of being determined
-- by the value at the first vertex.  The hypotheses (HypAt) are FC for
-- objects and arrows, and that restriction to the face without the first
-- vertex is an embedding on arrows.
--
-- Over a Reedy graph (O, H) and any parameters of the interpretation
-- (Interpretation.Base.IntM.Interp comp compC compN JNᴹ), at one face σ of
-- dimension ≥ 1, with the hypotheses HypAt σ on the graph at σ, at every
-- closure:
--
--   fcO, fcH     FC of O and H in per-level form (FCid);
--   embH         ∂ is an embedding on H's sections.  It follows from FC of H
--                at σ, at its edge σ ⊙ ε₀₁, and at its base face σ ⊙ δ₀, and
--                the same embedding property at the edge (hypAt-FC, by
--                Uniqueness.Step07.EmbFC).  FC of H may also be given in
--                per-level form (hypAt-FCid, by Uniqueness.Step08);
--
-- and UCT A, EmbT A: UCat, Emb∂ of ⟦A⟧ at σ at every closure of ⟦Γ⟧,
--
--   ucΠo, ucΠh   UC at the two binders: UC-Π with FCid transferred
--                along !m and ⟨a , b⟩ (FCid-rx); ⟦Πo B⟧, ⟦Π (hom a b) B⟧
--                and ⟦hom a b⟧ are Πo, ΠT, and H [⟨⟦a⟧, ⟦b⟧⟩]
--                judgmentally;
--   ucΠW         UC(⟦ΠW n B⟧) from UC(⟦B⟧), by recursion on the word;
--   embTw        Emb∂ along an identity tower (Translation.CellShapes.Tw):
--                hom at the bottom (Emb-rx of embH), UC-Id then UC→Emb∂ at
--                each Id, Emb-cv at each conversion;
--   ucTop        UC at the top of an IdTop tower: UC-Id at idTop, UC-cv
--                at convTop (Uniqueness.Step10);
--   ucA k        UC(⟦Aₖ k⟧) = ucΠW over ucTop (bodyIdTop k).
------------------------------------------------------------------------

module Cayley.Comparison.Model.Uniqueness.Main where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; Thᵉ ; _⊙ᵉ_)
open import Cayley.Comparison.Model.Contexts
import Cayley.Comparison.Model.Terms as Sig
open import Cayley.Comparison.Model.Terms using (⊤ₒ)
open import Cayley.Comparison.Model.Reindexing using (rx ; !m ; cmS)
open import Cayley.Comparison.Model.SectionMaps using (prod ; pr)
open import Cayley.Comparison.Model.ObjectBinders using (module Graph)
open import Cayley.Comparison.Model.Uniqueness.Statement
open import Cayley.Comparison.Model.Uniqueness.Step02 using (Emb-rx)
open import Cayley.Comparison.Model.Uniqueness.Step07 using (module EmbFC ; ε₀₁)
open import Cayley.Comparison.Model.Uniqueness.Step11 using (UC-Id)
open import Cayley.Comparison.Model.Uniqueness.Step05 using (UC-Π)
open import Cayley.Comparison.Model.Uniqueness.Step06 using (FCid ; FCid-rx)
open import Cayley.Comparison.Model.Uniqueness.Step09 using (UC→Emb∂)
open import Cayley.Comparison.Model.Uniqueness.Step10 using (UC-cv ; Emb-cv)
open import Cayley.Comparison.Model.Uniqueness.Step08 using (FCat-vertex ; FCid→FCat)
open import Cayley.Comparison.Model.Interpretation.Base using (module IntM)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open import Cayley.Correctness.Translation.Words using (_▷W_ ; fstW ; ΠW) renaming (ℕᵉ to ℕʷ ; zero to zeroʷ ; suc to sucʷ)
open import Cayley.Correctness.Translation.CellShapes using (Tw ; twHom ; twId ; twConv)
open import Cayley.Comparison.CayleySide.SetValuedCoordinates using (IdTop ; idTop ; convTop ; bodyIdTop)
open import Cayley.Correctness.Translation.Tower using (module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Aₖ)

module UCW {K d : ℕᵉ} (O : DTw K (Sig.ε K {d}))
           (H : DTw K (prod K (Sig.ext K (Sig.ε K) O) (Sig.ext K (Sig.ε K) O)))
           (comp : IntM.CompTy O H) (compC : IntM.CompCTy O H comp) (compN : IntM.CompNTy O H comp)
           (JNᴹ : IntM.JNTy O H) where

  open IntM.Interp O H comp compC compN JNᴹ
  open Syntax

  𝕆 : CTw K d
  𝕆 = Graph.𝕆 O

  ℍ : CTw K d
  ℍ = prod K 𝕆 𝕆

  ----------------------------------------------------------------------
  -- The hypotheses on the graph at a face σ.

  record HypAt {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) : SSet where
    constructor hyp
    field
      fcO  : (c : CS K (Sig.ε K) σ) → FCid K (Sig.ε K) O σ c
      fcH  : (c : CS K ℍ σ) → FCid K ℍ H σ c
      embH : (c : CS K ℍ σ) → Emb∂ K ℍ H σ c

  -- embH from FC of H at σ, at the edge and at the base face, and EmbP.
  hypAt-FC : {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
           → ((c : CS K (Sig.ε K) σ) → FCid K (Sig.ε K) O σ c)
           → ((c : CS K ℍ σ) → FCid K ℍ H σ c)
           → ((c : CS K ℍ σ) → FCat K ℍ H σ c)
           → ((c : CS K ℍ σ) → FCat K ℍ H (σ ⊙ᵉ ε₀₁ n) (res K ℍ σ (ε₀₁ n) c))
           → ((c : CS K ℍ σ) → FCat K ℍ H (σ ⊙ᵉ δ₀ n) (res K ℍ σ (δ₀ n) c))
           → ((c : CS K ℍ σ) → Emb∂ K ℍ H (σ ⊙ᵉ ε₀₁ n) (res K ℍ σ (ε₀₁ n) c))
           → HypAt σ
  hypAt-FC σ fcO fcH fσ fε fδ mε =
    hyp fcO fcH (λ c → EmbFC.Emb∂-FC K ℍ H σ c (fσ c) (fε c) (fδ c) (mε c))

  -- The same from FC of H in per-level form only: at σ, at its edge, and
  -- at its base face when that has dimension ≥ 1 (FCb); a vertex needs
  -- nothing (Uniqueness.Step08).
  FCb : (n : ℕᵉ) (σ : Thᵉ (suc (suc n)) (suc d)) → SSet
  FCb zero    σ = ⊤ₒ
  FCb (suc n) σ = (c : CS K ℍ σ) → FCid K ℍ H (σ ⊙ᵉ δ₀ (suc n)) (res K ℍ σ (δ₀ (suc n)) c)

  fδ : (n : ℕᵉ) (σ : Thᵉ (suc (suc n)) (suc d)) → FCb n σ
     → (c : CS K ℍ σ) → FCat K ℍ H (σ ⊙ᵉ δ₀ n) (res K ℍ σ (δ₀ n) c)
  fδ zero    σ _ c = FCat-vertex K ℍ H (σ ⊙ᵉ δ₀ zero) (res K ℍ σ (δ₀ zero) c)
  fδ (suc n) σ h c = FCid→FCat K ℍ H (σ ⊙ᵉ δ₀ (suc n)) (res K ℍ σ (δ₀ (suc n)) c) (h c)

  hypAt-FCid : {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d))
             → ((c : CS K (Sig.ε K) σ) → FCid K (Sig.ε K) O σ c)
             → ((c : CS K ℍ σ) → FCid K ℍ H σ c)
             → ((c : CS K ℍ σ) → FCid K ℍ H (σ ⊙ᵉ ε₀₁ n) (res K ℍ σ (ε₀₁ n) c))
             → FCb n σ
             → ((c : CS K ℍ σ) → Emb∂ K ℍ H (σ ⊙ᵉ ε₀₁ n) (res K ℍ σ (ε₀₁ n) c))
             → HypAt σ
  hypAt-FCid {n} σ fcO fcH fcε fcb mε =
    hypAt-FC σ fcO fcH (λ c → FCid→FCat K ℍ H σ c (fcH c))
             (λ c → FCid→FCat K ℍ H (σ ⊙ᵉ ε₀₁ n) (res K ℍ σ (ε₀₁ n) c) (fcε c)) (fδ n σ fcb) mε

  ----------------------------------------------------------------------
  -- UC of the cells at one face.

  module At {n : ℕᵉ} (σ : Thᵉ (suc (suc n)) (suc d)) (h : HypAt σ) where

    open HypAt h

    UCT : {Γ : Con} → Ty Γ → Set
    UCT {Γ} A = (γ : CS K ⟦ Γ ⟧C σ) → UCat K ⟦ Γ ⟧C ⟦ A ⟧T σ γ

    EmbT : {Γ : Con} → Ty Γ → Set
    EmbT {Γ} A = (γ : CS K ⟦ Γ ⟧C σ) → Emb∂ K ⟦ Γ ⟧C ⟦ A ⟧T σ γ

    -- The two binders.
    ucΠo : {Γ : Con} (B : Ty (Γ ▷o)) → UCT B → UCT (Πo B)
    ucΠo {Γ} B ucB γ =
      UC-Π K ⟦ Γ ⟧C (rx K (!m K ⟦ Γ ⟧C) O) ⟦ B ⟧T σ γ _ (λ q → q)
           (FCid-rx K (!m K ⟦ Γ ⟧C) O σ γ (fcO (cmS K (!m K ⟦ Γ ⟧C) σ γ)))
           (λ q → ucB (Sig.pairCS K ⟦ Γ ⟧C (rx K (!m K ⟦ Γ ⟧C) O) σ γ q))

    ucΠh : {Γ : Con} (a b : Obj Γ) (B : Ty (Γ ▷ hom a b)) → UCT B → UCT (Π (hom a b) B)
    ucΠh {Γ} a b B ucB γ =
      UC-Π K ⟦ Γ ⟧C (rx K (pr K ⟦ a ⟧o ⟦ b ⟧o) H) ⟦ B ⟧T σ γ _ (λ q → q)
           (FCid-rx K (pr K ⟦ a ⟧o ⟦ b ⟧o) H σ γ (fcH (cmS K (pr K ⟦ a ⟧o ⟦ b ⟧o) σ γ)))
           (λ q → ucB (Sig.pairCS K ⟦ Γ ⟧C (rx K (pr K ⟦ a ⟧o ⟦ b ⟧o) H) σ γ q))

    -- The Π-closure over a word.
    ucΠW : {Γ : Con} (m : ℕʷ) (B : Ty (Γ ▷W m)) → UCT B → UCT (ΠW m B)
    ucΠW zeroʷ B ucB =
      ucΠo (Πo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))))
        (ucΠo (Πo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B)))
          (ucΠo (Π (hom (oso oz) oz) (Π (hom (os (oso (oso oz))) (os (oso oz))) B))
            (ucΠh (oso oz) oz (Π (hom (os (oso (oso oz))) (os (oso oz))) B)
              (ucΠh (os (oso (oso oz))) (os (oso oz)) B ucB))))
    ucΠW (sucʷ m) B ucB =
      ucΠW m (Πo (Π (hom oz (oso (fstW m))) B)) (ucΠo (Π (hom oz (oso (fstW m))) B) (ucΠh oz (oso (fstW m)) B ucB))

    -- Along an identity tower: Emb∂ at every stage.
    embTw : {Γ : Con} {r : Obj Γ} {A : Ty Γ} → Tw r A → EmbT A
    embTw {Γ} (twHom a b _) γ =
      Emb-rx K (pr K ⟦ a ⟧o ⟦ b ⟧o) H σ γ (embH (cmS K (pr K ⟦ a ⟧o ⟦ b ⟧o) σ γ))
    embTw {Γ} (twId {A} t s u) γ =
      UC→Emb∂ K ⟦ Γ ⟧C ⟦ Id A s u ⟧T σ γ (UC-Id K ⟦ Γ ⟧C ⟦ A ⟧T ⟦ s ⟧t ⟦ u ⟧t σ (embTw t) γ)
    embTw {Γ} (twConv e t) γ = Emb-cv K ⟦ e ⟧≈ σ γ (embTw t γ)

    -- At the top of an IdTop tower: UC.
    ucTop : {Γ : Con} {r : Obj Γ} {A : Ty Γ} {t : Tw r A} → IdTop t → UCT A
    ucTop {Γ} (idTop {A} t s u) γ = UC-Id K ⟦ Γ ⟧C ⟦ A ⟧T ⟦ s ⟧t ⟦ u ⟧t σ (embTw t) γ
    ucTop {Γ} (convTop e it) γ    = UC-cv K ⟦ e ⟧≈ σ γ (ucTop it γ)

    -- The cells of level k.
    ucA : (k : ℕʷ) → UCT (Aₖ k)
    ucA k = ucΠW (Lvl.m (tower k)) (Lvl.B (tower k)) (ucTop (bodyIdTop k))
