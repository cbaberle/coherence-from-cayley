{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The core lemma at every level: homomorphisms between fillers of the next
-- cell, over an explicit homomorphism of the structures below, are the
-- relational cells.
--
-- At levels 2 and 3 the relational cells are the hexagon and the
-- multiplihedron J₄ (Level2.CoreLemma and Level3.CoreLemma).
--
-- Given the interface at level k (P in Induction.Interface), for F : H → K,
-- structures u, v, relational data ρ, and cells c, c',
--
--   core : RelCell k F ρ (lower c) (lower c')
--          ≃ HomD (CellF k) F (Θ ρ) c c'
--
-- whose forward map sends r to the dependent hom whose section at p is the
-- normal form (cellContr in NormalForms.Main, at the evidence of Θ's
-- section) of the cell-level glue value (c' , λ _ → (c , r)).  Its ends are,
-- by construction, the ones that the interface at k + 1 asks for (Ends in
-- Induction.Interface): inv SIP (k+1) of the strict data of the two collage
-- projections.
--
--   * The sections (nfE): sections over p : hProp of the collage cell type
--     over Θ's normal-form section are the normal forms of cell-level glue
--     values G = Σ c₂ c₁. RelCell ρ c₁ c₂, by cellCyl in
--     Induction.CylinderLemma at the trivial cylinder (PA enters there,
--     once).
--   * The ends (w⊤, w⊥): for a glue value g = (c₂ , c₁ , r), the ⊤-end of
--     the normal form of g is c₁ and its ⊥-end is c₂.  The paths are read
--     off SIP (k+1) at the strict relational data str⊤, str⊥ of the normal
--     form (pr⊤, pr⊥ at Γₖ (k+1)), whose first component is that of Θ's
--     ends at level k (SIP-fst, Θ-ends).  No relation is ever computed:
--     the end paths are the inverse images under SIP of the data that
--     Θ-ends at k + 1 asks for.
--   * The core lemma (core): HomD ≃ Σ (g : G). (ends) by nfE, the ends
--     against c and c' by pre-composition with w⊤, w⊥, and the singletons
--     contracted (S1).  The proofs of equivalence of nfE and core are
--     opaque (nfE-eq, core-eq), and their forward maps transparent: the
--     reading of a top cell applies the core lemma's inverse, which must
--     never be unfolded (Induction.ClauseCompatibility).
--   * For the base at level k + 1: the evidence that its section is in
--     normal form (nfs, by NFC-▷) and its ends (end⊤, end⊥).
------------------------------------------------------------------------

open import Cayley.Correctness.NormalForms.Interface using (NFI ; module NFI)

module Cayley.Correctness.Induction.CoreLemma (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
import Cayley.Collage.HomSigma as HS
open import Cayley.LowLevels.Level1 Ob using (graph-ua-idtoeqv)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level3.Base0 Ob using (Eᵀ ; Eᴮ)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (GEquiv)
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Correctness.Evaluation.ExplicitTower Ob
open import Cayley.Correctness.Induction.Interface Ob NC.nfi
open import Cayley.Correctness.Induction.CylinderLemma using (Cyl ; cyl ; N ; Sec ; nfS ; cellCyl)
open import Cayley.Foundations.SigmaSplitting using (≃-htpy)
open NFI NC.nfi using (NFC ; pr⊤ ; pr⊥)

------------------------------------------------------------------------
-- Generic lemmas.

-- The cell type at an interpreted point.
CellAt : (k : ℕᵉ) {G : Graph} → 𝔸 k G → Set
CellAt k {G} x = Interp.⟦_⟧T G (fst x) (Aₖ k) (snd x)

-- A point of the next level, from a path of points and a cell.
pairP : (k : ℕᵉ) {G : Graph} {x y : 𝔸 k G} (q : x ≡ y) (c : CellAt k y)
      → _≡_ {A = 𝔸 (suc k) G} (fst x , (snd x , inv (trE (CellAt k) q) c)) (fst y , (snd y , c))
pairP k refl c = refl

-- Dropping the last relational cell of relational data.
dropP : (k : ℕᵉ) {H K : Graph} {F : GMap H K} {x : 𝔸 (suc k) H} {z : 𝔸 (suc k) K}
      → RelPair (suc k) F x z → RelPair k F (fst x , fst (snd x)) (fst z , fst (snd z))
dropP k w = fst w , fst (snd w)

dropTr : (k : ℕᵉ) {H K : Graph} {F : GMap H K} {x y : 𝔸 k H} (q : x ≡ y) (c : CellAt k y) {z : 𝔸 (suc k) K}
         (d : RelPair (suc k) F (fst y , (snd y , c)) z)
       → dropP k {F = F} (tr (λ x' → RelPair (suc k) F x' z) (sym (pairP k q c)) d)
       ≡ tr (λ x' → RelPair k F x' (fst z , fst (snd z))) (sym q) (dropP k {F = F} d)
dropTr k refl c d = refl

-- Dropping commutes with transport along a path of graph equivalences.
dropTrE : (k : ℕᵉ) {G H : Graph} {u : E (suc k) G} {w : E (suc k) H} {E₁ E₂ : GEquiv G H} (P : E₁ ≡ E₂)
          (d : RHom (suc k) (fE E₁) u w)
        → drop k (fst (trE (λ E'' → RHom (suc k) (fE E'') u w) P) d)
        ≡ fst (trE (λ E'' → RHom k (fE E'') (fst u) (fst w)) P) (drop k d)
dropTrE k refl d = refl

-- The first component of SIP (k+1), along a graph equivalence, is SIP k.
SIP-fst : (k : ℕᵉ) {G H : Graph} (E' : GEquiv G H) (u : E k G) (c : CellF k G u) (w : E (suc k) H)
          (q : tr (E (suc k)) (graph-ua E') (u , c) ≡ w)
        → drop k (fst (SIP (suc k) E' (u , c) w) q)
        ≡ fst (SIP k E' u (fst w)) (fst (fst (HS.endE Ob (CellF k) (graph-ua E') u c {s = fst w} {t = snd w}) q))
SIP-fst k E' u c w q =
    dropTrE k {u = u , c} {w = w} (graph-ua-idtoeqv E') (fst (SIPᴾ (suc k) (graph-ua E') (u , c) w) q)
  ∙ ap (fst (trE (λ E'' → RHom k (fE E'') u (fst w)) (graph-ua-idtoeqv E')))
       (SIP-fstᴾ k (graph-ua E') u c w q)

-- A pair with its first component moved along a path.
pairTrΣ : {A : Set ℓ} (B : A → Set ℓ') {q e : A} (qe : q ≡ e) (t : B q)
        → _≡_ {A = Σ A B} (e , tr B qe t) (q , t)
pairTrΣ B refl t = refl

-- Relational data at the cells, as glue values with prescribed ends.
S1 : {A₁ A₂ : Set} (R : A₁ → A₂ → Set) (c : Lift₁ A₁) (c' : Lift₁ A₂)
   → R (lower c) (lower c')
   ≃ Σ (Σ A₂ (λ c₂ → Σ A₁ (λ c₁ → R c₁ c₂))) (λ g → (lift (fst (snd g)) ≡ c) × (lift (fst g) ≡ c'))
S1 R c c' = to , qinv→isEquiv from ft (tf c c')
  where
    to : R (lower c) (lower c') → Σ (Σ _ (λ c₂ → Σ _ (λ c₁ → R c₁ c₂))) (λ g → (lift (fst (snd g)) ≡ c) × (lift (fst g) ≡ c'))
    to r = (lower c' , lower c , r) , refl , refl
    from : Σ (Σ _ (λ c₂ → Σ _ (λ c₁ → R c₁ c₂))) (λ g → (lift (fst (snd g)) ≡ c) × (lift (fst g) ≡ c')) → R (lower c) (lower c')
    from ((c₂ , c₁ , r) , p , q) = tr₂ R (ap lower p) (ap lower q) r
    ft : (r : R (lower c) (lower c')) → from (to r) ≡ r
    ft r = refl
    tf : (c : Lift₁ _) (c' : Lift₁ _)
         (z : Σ (Σ _ (λ c₂ → Σ _ (λ c₁ → R c₁ c₂))) (λ g → (lift (fst (snd g)) ≡ c) × (lift (fst g) ≡ c')))
       → ((lower c' , lower c , tr₂ R (ap lower (fst (snd z))) (ap lower (snd (snd z))) (snd (snd (fst z)))) , refl , refl) ≡ z
    tf .(lift c₁) .(lift c₂) ((c₂ , c₁ , r) , refl , refl) = refl

------------------------------------------------------------------------
-- The core lemma at level k.

module Core (k : ℕᵉ) (ps : P k) {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v) where

  open P ps using (Θ ; Θ-σ ; Θ-ends)

  h : Hom (E k) F u v
  h = fst (Θ F u v) ρ

  σ : (p : hProp) → E k (GIG F p)
  σ = fst h

  -- Θ's normal-form section.
  γp : (p : hProp) → Ctx k (GIG F p) (μ F (mOf k u) (mOf k v) (fst ρ) p)
  γp p = fst (Θ-σ F u v ρ p)

  np : (p : hProp) → prj k (σ p) ≡ (μ F (mOf k u) (mOf k v) (fst ρ) p , γp p)
  np p = fst (snd (Θ-σ F u v ρ p))

  ep : (p : hProp) → NFC k F (mOf k u) (mOf k v) (fst ρ) p (γp p) (γOf k v) (λ _ → γOf k u , snd ρ)
  ep p = snd (snd (Θ-σ F u v ρ p))

  -- Cell-level glue values.
  G : Set
  G = Σ (CellT k v) (λ c₂ → Σ (CellT k u) (λ c₁ → RelCell k F ρ c₁ c₂))

  -- The normal form of a glue value at p, its evidence, and the
  -- section's value.
  cc : (p : hProp) (g : G)
     → isContr (Σ (CellAt k {GIG F p} (μ F (mOf k u) (mOf k v) (fst ρ) p , γp p))
                  (λ cp → NC.Assembly.NFT F (mOf k u) (mOf k v) (fst ρ) p (Aₖ k) (ep p) cp (fst g) (λ _ → snd g)))
  cc p g = NC.Assembly.cellContr F (mOf k u) (mOf k v) (fst ρ) p k (ep p) (fst g) (λ _ → snd g)

  nf : (p : hProp) (g : G) → CellAt k {GIG F p} (μ F (mOf k u) (mOf k v) (fst ρ) p , γp p)
  nf p g = fst (fst (cc p g))

  τs : (p : hProp) (g : G) → CellF k (GIG F p) (σ p)
  τs p g = lift (inv (trE (CellAt k {GIG F p}) (np p)) (nf p g))

  ----------------------------------------------------------------------
  -- Sections are normal forms of glue values.

  private
    C₀ : Cyl F (mOf k u) (mOf k v) (fst ρ) (Γₖ k)
    C₀ = cyl ⊤ (λ _ → ⊤) (λ _ → γOf k v) (λ _ _ → γOf k u) (λ _ _ → snd ρ) (λ p _ _ → γp p) (λ p _ _ → ep p)

    GNe : G ≃ N F (mOf k u) (mOf k v) (fst ρ) C₀ (Aₖ k)
    GNe = (λ g → (λ _ → fst g) , (λ _ _ → snd g))
       , qinv→isEquiv (λ n → fst n tt , snd n tt tt) (λ _ → refl) (λ _ → refl)

    SNe : Sec F (mOf k u) (mOf k v) (fst ρ) C₀ (Aₖ k)
       ≃ ((p : hProp) → CellAt k {GIG F p} (μ F (mOf k u) (mOf k v) (fst ρ) p , γp p))
    SNe = (λ s p → s p tt (λ _ → tt)) , qinv→isEquiv (λ t p y w → t p) (λ _ → refl) (λ _ → refl)

    SCe : ((p : hProp) → CellAt k {GIG F p} (μ F (mOf k u) (mOf k v) (fst ρ) p , γp p))
       ≃ ((p : hProp) → CellF k (GIG F p) (σ p))
    SCe = Π-fib (λ p → ≃-sym (trE (CellAt k {GIG F p}) (np p)) ● liftE)

    gA : (p : hProp) → NC.Assembly.Good F (mOf k u) (mOf k v) (fst ρ) p (Aₖ k)
    gA p = NC.Assembly.cellContr F (mOf k u) (mOf k v) (fst ρ) p k

    chain : G ≃ ((p : hProp) → CellF k (GIG F p) (σ p))
    chain = GNe ● (nfS F (mOf k u) (mOf k v) (fst ρ) C₀ {Aₖ k} gA , cellCyl F (mOf k u) (mOf k v) (fst ρ) k gA C₀) ● SNe ● SCe

  -- (The proof of equivalence is opaque: its inverse would unfold the
  -- cylinder, Induction.CylinderLemma, wherever two spellings of it meet.)
  abstract
    nfE-eq : isEquiv (λ (g : G) (p : hProp) → τs p g)
    nfE-eq = ≃-htpy chain (λ _ → refl)

  nfE : G ≃ ((p : hProp) → CellF k (GIG F p) (σ p))
  nfE = (λ g p → τs p g) , nfE-eq

  ----------------------------------------------------------------------
  -- The normal-form section one level up, at a glue value.

  nfs : (p : hProp) (g : G)
      → NFsec (suc k) F (u , lift (fst (snd g))) (v , lift (fst g)) (fst ρ , (snd ρ , snd (snd g))) p (σ p , τs p g)
  nfs p g = (γp p , nf p g)
          , pairP k (np p) (nf p g)
          , inv (NC.Assembly.NFC-▷ F (mOf k u) (mOf k v) (fst ρ) p {Γₖ k} {Aₖ k} {γp p} {nf p g} {γOf k v} {fst g}
                   {λ _ → (γOf k u , fst (snd g)) , (snd ρ , snd (snd g))})
                (ep p , snd (fst (cc p g)))

  ----------------------------------------------------------------------
  -- The ends of a normal form.

  -- The strict data of the ⊤-end, one level up; its first component is
  -- the strict data of Θ's ⊤-end.
  str⊤' : (g : G) → RHom (suc k) (fE (Eᵀ F)) (σ ⊤ₚ , τs ⊤ₚ g) (u , lift (fst (snd g)))
  str⊤' g = str⊤ (suc k) F (u , lift (fst (snd g))) (v , lift (fst g)) (fst ρ , (snd ρ , snd (snd g)))
                 (σ ⊤ₚ , τs ⊤ₚ g) (nfs ⊤ₚ g)

  str⊥' : (g : G) → RHom (suc k) (fE (Eᴮ F)) (σ ⊥ₚ , τs ⊥ₚ g) (v , lift (fst g))
  str⊥' g = str⊥ (suc k) F (u , lift (fst (snd g))) (v , lift (fst g)) (fst ρ , (snd ρ , snd (snd g)))
                 (σ ⊥ₚ , τs ⊥ₚ g) (nfs ⊥ₚ g)

  dropStr⊤ : (g : G) → drop k (str⊤' g) ≡ str⊤ k F u v ρ (σ ⊤ₚ) (Θ-σ F u v ρ ⊤ₚ)
  dropStr⊤ g = dropTr k {F = fE (Eᵀ F)} (np ⊤ₚ) (nf ⊤ₚ g) ((λ a b c g' f → refl) , pr⊤ (suc k) F (mOf k u) (mOf k v) (fst ρ) (snd (snd (nfs ⊤ₚ g))))

  dropStr⊥ : (g : G) → drop k (str⊥' g) ≡ str⊥ k F u v ρ (σ ⊥ₚ) (Θ-σ F u v ρ ⊥ₚ)
  dropStr⊥ g = dropTr k {F = fE (Eᴮ F)} (np ⊥ₚ) (nf ⊥ₚ g) ((λ a b c g' f → refl) , pr⊥ (suc k) F (mOf k u) (mOf k v) (fst ρ) (snd (snd (nfs ⊥ₚ g))))

  -- The end paths that clause 2 at k + 1 asks for.
  X⊤ : (g : G) → tr (E (suc k)) (GIG-⊤ F) (σ ⊤ₚ , τs ⊤ₚ g) ≡ (u , lift (fst (snd g)))
  X⊤ g = inv (SIP (suc k) (Eᵀ F) (σ ⊤ₚ , τs ⊤ₚ g) (u , lift (fst (snd g)))) (str⊤' g)

  X⊥ : (g : G) → tr (E (suc k)) (GIG-⊥ F) (σ ⊥ₚ , τs ⊥ₚ g) ≡ (v , lift (fst g))
  X⊥ g = inv (SIP (suc k) (Eᴮ F) (σ ⊥ₚ , τs ⊥ₚ g) (v , lift (fst g))) (str⊥' g)

  endE⊤ : (g : G) {c : CellF k H u}
        → (tr (E (suc k)) (GIG-⊤ F) (σ ⊤ₚ , τs ⊤ₚ g) ≡ (u , c))
        ≃ Σ (tr (E k) (GIG-⊤ F) (σ ⊤ₚ) ≡ u) (λ q → tr (CellF k H) q (trD (CellF k) (GIG-⊤ F) (τs ⊤ₚ g)) ≡ c)
  endE⊤ g {c} = HS.endE Ob (CellF k) (GIG-⊤ F) (σ ⊤ₚ) (τs ⊤ₚ g) {s = u} {t = c}

  endE⊥ : (g : G) {c' : CellF k K v}
        → (tr (E (suc k)) (GIG-⊥ F) (σ ⊥ₚ , τs ⊥ₚ g) ≡ (v , c'))
        ≃ Σ (tr (E k) (GIG-⊥ F) (σ ⊥ₚ) ≡ v) (λ q → tr (CellF k K) q (trD (CellF k) (GIG-⊥ F) (τs ⊥ₚ g)) ≡ c')
  endE⊥ g {c'} = HS.endE Ob (CellF k) (GIG-⊥ F) (σ ⊥ₚ) (τs ⊥ₚ g) {s = v} {t = c'}

  -- The first components are Θ's ends.
  qe⊤ : (g : G) → fst (fst (endE⊤ g) (X⊤ g)) ≡ fst (snd h)
  qe⊤ g =
      sym (inv-η Sk (fst (fst (endE⊤ g) (X⊤ g))))
    ∙ ap (inv Sk) ( sym (SIP-fst k (Eᵀ F) (σ ⊤ₚ) (τs ⊤ₚ g) (u , lift (fst (snd g))) (X⊤ g))
                 ∙ ap (drop k) (inv-ε (SIP (suc k) (Eᵀ F) (σ ⊤ₚ , τs ⊤ₚ g) (u , lift (fst (snd g)))) (str⊤' g))
                 ∙ dropStr⊤ g)
    ∙ sym (fst (Θ-ends F u v ρ))
    where Sk = SIP k (Eᵀ F) (σ ⊤ₚ) u

  qe⊥ : (g : G) → fst (fst (endE⊥ g) (X⊥ g)) ≡ snd (snd h)
  qe⊥ g =
      sym (inv-η Sk (fst (fst (endE⊥ g) (X⊥ g))))
    ∙ ap (inv Sk) ( sym (SIP-fst k (Eᴮ F) (σ ⊥ₚ) (τs ⊥ₚ g) (v , lift (fst g)) (X⊥ g))
                 ∙ ap (drop k) (inv-ε (SIP (suc k) (Eᴮ F) (σ ⊥ₚ , τs ⊥ₚ g) (v , lift (fst g))) (str⊥' g))
                 ∙ dropStr⊥ g)
    ∙ sym (snd (Θ-ends F u v ρ))
    where Sk = SIP k (Eᴮ F) (σ ⊥ₚ) v

  -- The ends of the normal form of g are its source and target cells.
  w⊤ : (g : G) → tr (CellF k H) (fst (snd h)) (trD (CellF k) (GIG-⊤ F) (τs ⊤ₚ g)) ≡ lift (fst (snd g))
  w⊤ g = tr (λ q → tr (CellF k H) q (trD (CellF k) (GIG-⊤ F) (τs ⊤ₚ g)) ≡ lift (fst (snd g)))
            (qe⊤ g) (snd (fst (endE⊤ g) (X⊤ g)))

  w⊥ : (g : G) → tr (CellF k K) (snd (snd h)) (trD (CellF k) (GIG-⊥ F) (τs ⊥ₚ g)) ≡ lift (fst g)
  w⊥ g = tr (λ q → tr (CellF k K) q (trD (CellF k) (GIG-⊥ F) (τs ⊥ₚ g)) ≡ lift (fst g))
            (qe⊥ g) (snd (fst (endE⊥ g) (X⊥ g)))

  ----------------------------------------------------------------------
  -- The core lemma.

  module _ (c : CellF k H u) (c' : CellF k K v) where

    Ends' : ((p : hProp) → CellF k (GIG F p) (σ p)) → Set₁
    Ends' τ' = (tr (CellF k H) (fst (snd h)) (trD (CellF k) (GIG-⊤ F) (τ' ⊤ₚ)) ≡ c)
             × (tr (CellF k K) (snd (snd h)) (trD (CellF k) (GIG-⊥ F) (τ' ⊥ₚ)) ≡ c')

    core₀ : RelCell k F ρ (lower c) (lower c') ≃ HS.HomD Ob (CellF k) F h c c'
    core₀ = S1 (RelCell k F ρ) c c'
          ● Σ-fib (λ g → ×-equiv (pre∙ (w⊤ g)) (pre∙ (w⊥ g)))
          ● Σ-base nfE Ends'

    -- The core lemma: core₀'s forward map, with the proof of equivalence
    -- opaque (its inverse, in clause 2's reading, is never unfolded).
    abstract
      core-eq : isEquiv (fst core₀)
      core-eq = snd core₀

    core : RelCell k F ρ (lower c) (lower c') ≃ HS.HomD Ob (CellF k) F h c c'
    core = fst core₀ , core-eq

  ----------------------------------------------------------------------
  -- Clause 2 at k + 1 for Θnext with this core: the ends.

  -- The ⊤-end of the hom with section τs at r and ends from core.
  end⊤ : (g : G) → inv (endE⊤ g {lift (fst (snd g))}) (fst (snd h) , fst (pre∙ (w⊤ g)) refl) ≡ X⊤ g
  end⊤ g =
      ap (inv (endE⊤ g {lift (fst (snd g))}))
         ( ap (λ t → fst (snd h) , t) (pre∙-β (w⊤ g) refl ∙ ∙-unitʳ (w⊤ g))
         ∙ pairTrΣ (λ q → tr (CellF k H) q (trD (CellF k) (GIG-⊤ F) (τs ⊤ₚ g)) ≡ lift (fst (snd g)))
                   (qe⊤ g) (snd (fst (endE⊤ g) (X⊤ g))))
    ∙ inv-η (endE⊤ g {lift (fst (snd g))}) (X⊤ g)

  end⊥ : (g : G) → inv (endE⊥ g {lift (fst g)}) (snd (snd h) , fst (pre∙ (w⊥ g)) refl) ≡ X⊥ g
  end⊥ g =
      ap (inv (endE⊥ g {lift (fst g)}))
         ( ap (λ t → snd (snd h) , t) (pre∙-β (w⊥ g) refl ∙ ∙-unitʳ (w⊥ g))
         ∙ pairTrΣ (λ q → tr (CellF k K) q (trD (CellF k) (GIG-⊥ F) (τs ⊥ₚ g)) ≡ lift (fst g))
                   (qe⊥ g) (snd (fst (endE⊥ g) (X⊥ g))))
    ∙ inv-η (endE⊥ g {lift (fst g)}) (X⊥ g)
