{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The explicit structures of every level, a composition law with fillers of
-- the cells, with the relational homomorphisms between them and the
-- structure identity principle for them.
--
-- These are the coordinates in which the induction for the correctness
-- theorem is stated.
--
-- Level k refers to the tower of Translation.Tower: its signature context
-- Γₖ k (cells c₃ … c_{k+2}; ε at k = 0) and its cell type Aₖ k (K_{k+3};
-- associativity, Assocᴸ, at k = 0).
--
--   * E k G, the explicit level-k structures: E 0 G = Comp G (lifted, so
--     that it is S₀ G = S 0 G on the nose), and E (k+1) G is
--     Collage.HomSigma's ΣS of the cell family CellF k over E k,
--     judgmentally, so that Hom-Σ and Top-Σ apply to it without transport.
--     The cell family reads the lower data through prj k : E k G → Σ m.
--     ⟦ Γₖ k ⟧C, which computes on pairs: prj (k+1) (u , c) = (m , (γ , c))
--     with (m , γ) = prj k u.  So the interpretation's right-nested contexts
--     and Collage.HomSigma's left-nested levels meet in prj, and eΣ k
--     (forward map prj k, judgmentally) is the comparison.
--   * RHom k F u v = Σ (φ : isFunctor F m m') ⟦ Γₖ k ⟧Cᴿ γ γ' (RelPair at
--     prj u, prj v), and RHomS: RHom (k+1) is Σ (RHom k) (the relational
--     cell type) up to the reassociation of the clause for ▷ in
--     Syntax.RelationalModel, with both maps the identity on components.
--   * eNext: the correctness equivalence at level k + 1 from the one at
--     level k and a description of the top cells (S (k+1) is Σ (S k) Top).
--   * Θnext: the explicit base one level up, from the one at level k and a
--     core lemma, through Hom-Σ.
--   * SIP k: (tr (E k) (graph-ua E) u ≡ v) ≃ RHom k (fE E) u v, by path
--     induction on the graph path, as in Level3.IdentityPrinciple1 and
--     Level3.IdentityPrinciple2; at the identity, by the fundamental
--     theorem of identity types, from the one-to-one property and the
--     reflexive points of Syntax.IdentityExtensionStatements (OTO-C, rC)
--     at Γₖ k.  SIP-fstᴾ: the first component of SIP (k+1) is SIP k, by
--     refl after path induction.
--
-- Every definition is generic in k.
------------------------------------------------------------------------

module Cayley.Correctness.Evaluation.ExplicitTower (Ob : Set) where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
open import Cayley.Recursion.Structures Ob
import Cayley.Collage.HomSigma as HS
open import Cayley.LowLevels.Level1 Ob using (isFunctor ; CompPathE ; graph-ua-idtoeqv)
open import Cayley.LowLevels.Level2.AssociatorTransport Ob using (GEquiv ; gid)
open import Cayley.LowLevels.Level3.IdentityPrinciple1 Ob using (fE)
open import Cayley.LowLevels.Level2.Base Ob using (sec ; nφ)
open import Cayley.Correctness.Syntax.Base using (module Interp)
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Correctness.Syntax.RelationalModel using (module RelModel)
open import Cayley.Correctness.Syntax.IdentityExtensionStatements using (module IdExtC ; idsys ; contr-≃ ; Σ-isContr ; Σ-swap₂)

------------------------------------------------------------------------
-- The levels (Translation.Levels: ⌈_⌉, Γₖ, Aₖ, independent of Ob).

open import Cayley.Correctness.Translation.Levels public

-- Interpreted signature points (the coordinates of a structure), and
-- the A_{k+2}-structures of the paper (𝔸).
Ctx : (k : ℕᵉ) (G : Graph) → Comp G → Set
Ctx k G m = Interp.⟦_⟧C G m (Γₖ k)

𝔸 : ℕᵉ → Graph → Set
𝔸 k G = Σ (Comp G) (Ctx k G)

------------------------------------------------------------------------
-- The explicit tower.

mutual
  E : ℕᵉ → Graph → Set₁
  E zero    G = Lift₁ (Comp G)
  E (suc k) G = HS.ΣS Ob {S = E k} (CellF k) G

  CellF : (k : ℕᵉ) (G : Graph) → E k G → Set₁
  CellF k G u = Lift₁ (Interp.⟦_⟧T G (fst (prj k u)) (Aₖ k) (snd (prj k u)))

  prj : (k : ℕᵉ) {G : Graph} → E k G → 𝔸 k G
  prj zero    u       = lower u , tt
  prj (suc k) (u , c) = fst (prj k u) , (snd (prj k u) , lower c)

mOf : (k : ℕᵉ) {G : Graph} → E k G → Comp G
mOf k u = fst (prj k u)

γOf : (k : ℕᵉ) {G : Graph} (u : E k G) → Ctx k G (mOf k u)
γOf k u = snd (prj k u)

-- The cell type at a structure's coordinates (unlifted).
CellT : (k : ℕᵉ) {G : Graph} → E k G → Set
CellT k {G} u = Interp.⟦_⟧T G (mOf k u) (Aₖ k) (γOf k u)

-- The comparison with the interpretation: its forward map is prj,
-- judgmentally.
private
  reassoc : (k : ℕᵉ) (G : Graph)
          → Σ (𝔸 k G) (λ w → Lift₁ (Interp.⟦_⟧T G (fst w) (Aₖ k) (snd w))) ≃ 𝔸 (suc k) G
  reassoc k G = (λ w → fst (fst w) , (snd (fst w) , lower (snd w)))
              , qinv→isEquiv (λ w → (fst w , fst (snd w)) , lift (snd (snd w))) (λ _ → refl) (λ _ → refl)

prj-isEquiv : (k : ℕᵉ) {G : Graph} → isEquiv (prj k {G})
prj-isEquiv zero    {G} = qinv→isEquiv (λ w → lift (fst w)) (λ _ → refl) (λ _ → refl)
prj-isEquiv (suc k) {G} =
  snd (Σ-base (prj k , prj-isEquiv k) (λ w → Lift₁ (Interp.⟦_⟧T G (fst w) (Aₖ k) (snd w))) ● reassoc k G)

eΣ : (k : ℕᵉ) {G : Graph} → E k G ≃ 𝔸 k G
eΣ k = prj k , prj-isEquiv k

------------------------------------------------------------------------
-- Relational homs.

-- Relational data between two interpreted points.
RelPair : (k : ℕᵉ) {H K : Graph} (F : GMap H K) → 𝔸 k H → 𝔸 k K → Set
RelPair k {H} {K} F x y =
  Σ (isFunctor F (fst x) (fst y))
    (λ φ → RelModel.⟦_⟧Cᴿ H K (fst x) (fst y) F φ (Γₖ k) (snd x) (snd y))

RHom : (k : ℕᵉ) {H K : Graph} (F : GMap H K) → E k H → E k K → Set
RHom k F u v = RelPair k F (prj k u) (prj k v)

-- The relational cell type over relational data.
RelCell : (k : ℕᵉ) {H K : Graph} (F : GMap H K) {u : E k H} {v : E k K}
        → RHom k F u v → CellT k u → CellT k v → Set
RelCell k {H} {K} F {u} {v} ρ c c' =
  RelModel.⟦_⟧Tᴿ H K (mOf k u) (mOf k v) F (fst ρ) (Aₖ k) (snd ρ) c c'

-- RHom (k+1) is Σ RHom_k (relational cell), up to reassociation.
RHomS : (k : ℕᵉ) {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (c : CellF k H u) (c' : CellF k K v)
      → RHom (suc k) F (u , c) (v , c') ≃ Σ (RHom k F u v) (λ ρ → RelCell k F ρ (lower c) (lower c'))
RHomS k F u v c c' =
    (λ w → (fst w , fst (snd w)) , snd (snd w))
  , qinv→isEquiv (λ w → fst (fst w) , (snd (fst w) , snd w)) (λ _ → refl) (λ _ → refl)

-- Dropping the last relational cell.
drop : (k : ℕᵉ) {H K : Graph} {F : GMap H K} {u : E (suc k) H} {v : E (suc k) K}
     → RHom (suc k) F u v → RHom k F (fst u) (fst v)
drop k w = fst w , fst (snd w)

-- The normal-form composition at the collage (Level2.Base, ΘInv's).
μ : {H K : Graph} (F : GMap H K) (m : Comp H) (m' : Comp K) → isFunctor F m m' → (p : hProp) → Comp (GIG F p)
μ F m m' φ p = lower (sec F (nφ F m m' φ) p)

------------------------------------------------------------------------
-- e_{k+1} from e_k and T_k.

eNext : (k : ℕᵉ) (e : {G : Graph} → S ⌈ k ⌉ G ≃ E k G)
        (T : {G : Graph} (s : S ⌈ k ⌉ G) → Top (Stage∞ ⌈ k ⌉) s ≃ CellT k (fst e s))
      → {G : Graph} → S ⌈ suc k ⌉ G ≃ E (suc k) G
eNext k e T {G} = Σ-fib (λ s → T s ● liftE) ● Σ-base e (CellF k G)

------------------------------------------------------------------------
-- Θ_{k+1} from Θ_k and a core lemma.

module _ (k : ℕᵉ)
         (Θ : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) → RHom k F u v ≃ Hom (E k) F u v)
         (Core : {H K : Graph} (F : GMap H K) (u : E k H) (v : E k K) (ρ : RHom k F u v)
                 (c : CellF k H u) (c' : CellF k K v)
               → RelCell k F ρ (lower c) (lower c') ≃ HS.HomD Ob (CellF k) F (fst (Θ F u v) ρ) c c') where

  Θnext : {H K : Graph} (F : GMap H K) (u : E (suc k) H) (v : E (suc k) K)
        → RHom (suc k) F u v ≃ Hom (E (suc k)) F u v
  Θnext F (u , c) (v , c') =
      RHomS k F u v c c'
    ● Σ-fib (λ ρ → Core F u v ρ c c')
    ● Σ-base (Θ F u v) (λ h → HS.HomD Ob (CellF k) F h c c')
    ● ≃-sym (HS.Hom-Σ Ob (CellF k) F {s = u} {t = c} {s' = v} {t' = c'})

------------------------------------------------------------------------
-- Clause 4: the structure identity principle along graph equivalences.

module _ {G : Graph} where

  -- The identity relational datum: refl functoriality, and the
  -- reflexive point of identity extension (Syntax.IdentityExtensionStatements.rC).
  rId : (k : ℕᵉ) (x : 𝔸 k G) → RelPair k (λ a b z → z) x x
  rId k x = (λ a b c g f → refl) , fst (IdExtC.rC G (fst x) (Γₖ k) (snd x))

  private
    -- Compositions with functoriality witnesses along the identity.
    compContr : (m : Comp G) → isContr (Σ (Comp G) (λ m' → isFunctor (λ a b z → z) m m'))
    compContr m = contr-≃ (Σ-fib (λ m' → ≃-sym (CompPathE {c = m} {c' = m'}))) (singl-contr m)

    -- Contractibility at one point of a contractible base, everywhere.
    contr-tr : {A : Set} (B : A → Set) {a x : A} → a ≡ x → isContr (B a) → isContr (B x)
    contr-tr B refl c = c

    contrRP : (k : ℕᵉ) (x : 𝔸 k G) → isContr (Σ (𝔸 k G) (RelPair k (λ a b z → z) x))
    contrRP k (m , γ) =
      contr-≃ Σ-swap₂
        (Σ-isContr (compContr m)
           (λ mφ → contr-tr (λ mφ' → Σ (Ctx k G (fst mφ'))
                                          (λ γ' → RelModel.⟦_⟧Cᴿ G G m (fst mφ') (λ a b z → z) (snd mφ') (Γₖ k) γ γ'))
                            (sym (snd (compContr m) (m , λ a b c g f → refl)) ∙ snd (compContr m) mφ)
                            (IdExtC.OTO-C G m (Γₖ k) γ)))

  -- At the identity graph map: the fundamental theorem of identity types.
  SIPid : (k : ℕᵉ) (u v : E k G) → (u ≡ v) ≃ RHom k (λ a b z → z) u v
  SIPid k u v = apE (eΣ k) ● idsys (RelPair k (λ a b z → z) (prj k u)) (rId k (prj k u)) (contrRP k (prj k u)) (prj k v)

-- Along a path of graphs, then along a graph equivalence.
SIPᴾ : (k : ℕᵉ) {G H : Graph} (P : G ≡ H) (u : E k G) (v : E k H)
     → (tr (E k) P u ≡ v) ≃ RHom k (fE (gid P)) u v
SIPᴾ k refl u v = SIPid k u v

SIP : (k : ℕᵉ) {G H : Graph} (E' : GEquiv G H) (u : E k G) (v : E k H)
    → (tr (E k) (graph-ua E') u ≡ v) ≃ RHom k (fE E') u v
SIP k E' u v =
    SIPᴾ k (graph-ua E') u v
  ● trE (λ E'' → RHom k (fE E'') u v) (graph-ua-idtoeqv E')

-- The first component of SIP (k+1) is SIP k.
SIP-fstᴾ : (k : ℕᵉ) {G H : Graph} (P : G ≡ H) (u : E k G) (c : CellF k G u) (w : E (suc k) H)
           (q : tr (E (suc k)) P (u , c) ≡ w)
         → drop k (fst (SIPᴾ (suc k) P (u , c) w) q)
         ≡ fst (SIPᴾ k P u (fst w)) (fst (fst (HS.endE Ob (CellF k) P u c {s = fst w} {t = snd w}) q))
SIP-fstᴾ k refl u c .(u , c) refl = refl
