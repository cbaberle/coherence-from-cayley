{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- If the strict restriction of a cone is related to the cone along faces and
-- along pairs of faces, then the same holds along faces one level up.
--
-- The setting is abstract.  At level j we have cones CS with a comparison eS
-- to the dependent side, a strict restriction restr that commutes with eS, a
-- relation Inv between a cone and its possible restrictions along a face,
-- with exactly one restriction for each cone, and a relation Tri on the
-- three edges of a composable pair of faces.  We write R(j, 1) and R(j, 2)
-- for the statements R1 and R2 that restr satisfies Inv and Tri.  In the
-- application Inv and Tri are the relations of (C), and R(j, 1) is (C) at
-- level j.
--
-- Level j (module Lev), over cones CS with strict restriction restr (Rᶠ and
-- compatᶠ are outer equalities, as Joint.Step02.OStep needs):
--
--   Inv θ c c'   the relation along a face θ, from c to c'; ic says that its
--                total space over c' is contractible;
--   Tri          the relation on the three edges of a pair of faces;
--   R1, R2       R(j, 1) and R(j, 2): restr is Inv-related along every face,
--                and R1 along a composable pair, with R1 of the composite
--                moved along Rᶠ, satisfies Tri.
--
--   ρ, nat       the restriction given by the centre of ic, and its equality
--                with restr, from R1 alone.
--
-- Level j+1 (module Next, over labels X with their boundary cones):
--
--   C'       the Cayley cones in split form (Assembly.ConeStepBase.split): a
--            cone of level j and, at each face, a label and an Inv-relation
--            to the label's cone;
--   O, coneE'
--            the table cones that Joint.Step02.OStep builds, and the map
--            C' → O.CS', at each face the equivalence fundE at R1;
--
--   Inv'     the relation at level j+1 in split form: Inv ψ on the lower
--            cones and, at each face σ, a triangle (TriL).  Step04
--            identifies it with the actual relation of level j+1;
--   R1'      R(j+1, 1) in split form: the strictly restricted table cone,
--            read back, is Inv'-related to the cone.  It follows from R1,
--            R2, and contractibility, by path induction (coreG).
--
-- Module Contr, given that triangles have unique fillers (fill): the total
-- spaces of Inv' are contractible (ic').
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Relations.Level where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.IteratedIdentity using (contr-≃)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Assembly.Joint.Step02 using (module OStep)
open import Cayley.Comparison.Coherence.Relations.Step01 using (fundE ; fundE-at ; contrJ ; tabPath ; tabix ; Σ-contr ; ΠThΣ-contr)

------------------------------------------------------------------------
-- Level j.

module Lev (k : ℕᵉ) (D : Dep< k)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (n : ℕᵉ) (h : k ≤ᵉ n) → CS n h → Sk k D n)
  (eSq : (n : ℕᵉ) (h : k ≤ᵉ n) → isEquiv (eS n h))
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  (compatᶠ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
           → res k D θ (eS n hn c) ≡ᶠ eS m hm (restr θ hm hn c))
  (Rᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn) → restr (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr υ hl hm (restr θ hm hn c))
  -- the simplicial model, d = 1
  (Inv : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm → Set)
  (ic : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
      → isContr (Σ (CS m hm) (Inv θ hm hn c)))
  -- the simplicial model, d = 2: the top cells over the three edges
  (Tri : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS n hn} {c' : CS m hm} {c'' : CS l hl}
       → Inv θ hm hn c c' → Inv υ hl hm c' c'' → Inv (θ ⊙ᵉ υ) hl hn c c'' → Set)
  -- reflexivity sections, d = 1 and d = 2
  (R1 : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → Inv θ hm hn c (restr θ hm hn c))
  (R2 : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn)
      → Tri θ υ hl hm hn (R1 θ hm hn c) (R1 υ hl hm (restr θ hm hn c))
              (coeᶠ (apᶠ (Inv (θ ⊙ᵉ υ) hl hn c) (Rᶠ θ υ hl hm hn c)) (R1 (θ ⊙ᵉ υ) hl hn c)))
  where

  ----------------------------------------------------------------------
  -- Level 0: (C) from R1.

  -- The Cayley restriction is the strict one, by contractibility.
  ρ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm
  ρ θ hm hn c = fst (fst (ic θ hm hn c))

  nat : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → ρ θ hm hn c ≡ restr θ hm hn c
  nat θ hm hn c = ap fst (snd (ic θ hm hn c) (restr θ hm hn c , R1 θ hm hn c))

  ----------------------------------------------------------------------
  -- Level 1.

  module Next (X : Set) (cone : X → CS k ≤r) where

    -- Dep's next family (Dep.famMapInv's fibres, Face.Qf) and the table
    -- cones' per-face data.
    Q : Sk k D k → Set
    Q r = Σ X (λ t → r ≡ eS k ≤r (cone t))

    Y : CS k ≤r → Set
    Y z = Σ X (λ t → z ≡ cone t)

    Φ : (z : CS k ≤r) (r : Sk k D k) → r ≡ eS k ≤r z → Y z → Q r
    Φ z r π (t , q) = t , (π ∙ ap (eS k ≤r) q)

    module O = OStep k D Q CS eS restr Y Φ compatᶠ Rᶠ

    -- The Cayley cones of level j+1, split form.
    W : {n : ℕᵉ} (hn : k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) → CS n hn → Set
    W hn θ c = Σ X (λ t → Inv θ ≤r hn c (cone t))

    C' : (n : ℕᵉ) → suc k ≤ᵉ n → Set
    C' n h = Σ (CS n (≤p h)) (λ c → ΠTh (suc k) (suc n) (λ θ → W (≤p h) θ c))

    -- The identification with table cones, per face (fundE at R1).
    fwf : {n : ℕᵉ} (hn : k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS n hn) → W hn θ c → Y (restr θ ≤r hn c)
    fwf hn θ c (t , d) = t , fst (fundE (R1 θ ≤r hn c) (ic θ ≤r hn c) (cone t)) d

    fwi : {n : ℕᵉ} (hn : k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS n hn) → Y (restr θ ≤r hn c) → W hn θ c
    fwi hn θ c (t , q) = t , tr (Inv θ ≤r hn c) q (R1 θ ≤r hn c)

    fw-ε : {n : ℕᵉ} (hn : k ≤ᵉ n) (θ : Thᵉ (suc k) (suc n)) (c : CS n hn) (y : Y (restr θ ≤r hn c))
         → fwf hn θ c (fwi hn θ c y) ≡ y
    fw-ε hn θ c (t , q) = ap (λ u → t , u) (inv-ε (fundE (R1 θ ≤r hn c) (ic θ ≤r hn c) (cone t)) q)

    coneE' : (n : ℕᵉ) (h : suc k ≤ᵉ n) → C' n h → O.CS' n h
    coneE' n h (c , w) =
      c , tab {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) c)} (λ θ → fwf (≤p h) θ c (ix {suc k} {suc n} {λ θ → W (≤p h) θ c} w θ))

    coneE⁻ : (n : ℕᵉ) (h : suc k ≤ᵉ n) → O.CS' n h → C' n h
    coneE⁻ n h (x , tw) =
      x , tab {suc k} {suc n} {λ θ → W (≤p h) θ x} (λ θ → fwi (≤p h) θ x (ix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) x)} tw θ))

    coneE-ε : (n : ℕᵉ) (h : suc k ≤ᵉ n) (y : O.CS' n h) → coneE' n h (coneE⁻ n h y) ≡ y
    coneE-ε n h (x , tw) =
      ap (λ u → x , u)
         (tabPath {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) x)}
                  (λ θ → ≡ᶠ→≡ (apᶠ (fwf (≤p h) θ x)
                                    (ix-tab {suc k} {suc n} {λ θ → W (≤p h) θ x}
                                            (λ θ → fwi (≤p h) θ x (ix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) x)} tw θ)) θ))
                         ∙ fw-ε (≤p h) θ x (ix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) x)} tw θ))
          ∙ tabix {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p h) x)} tw)

    ----------------------------------------------------------------------
    -- The simplicial model at level j+1, d = 1, in split form (RS(j,1)), and
    -- R1 there.

    TriL : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
           {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') → W hm σ c' → W hn (ψ ⊙ᵉ σ) c → Set
    TriL ψ σ hm hn {c} {c'} i (t' , d') (t , d) =
      Σ (t' ≡ t) (λ e → Tri ψ σ ≤r hm hn i (tr (λ s → Inv σ ≤r hm c' (cone s)) e d') d)

    Inv' : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) → C' n hn → C' m hm → Set
    Inv' {m} {n} ψ hm hn (c , w) (c' , w') =
      Σ (Inv ψ (≤p hm) (≤p hn) c c') (λ i →
        ΠTh (suc k) (suc m) (λ σ → TriL ψ σ (≤p hm) (≤p hn) i (ix {suc k} {suc m} {λ σ → W (≤p hm) σ c'} w' σ)
                                                              (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ))))

    -- The core: R2 and contractibility give the per-face cell, by J.
    coreG : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
            {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c')
            {a b : CS k ≤r} (Ee : a ≡ᶠ b)
            (k₀ : Inv (ψ ⊙ᵉ σ) ≤r hn c a) (j₀ : Inv σ ≤r hm c' b)
            (cK : isContr (Σ (CS k ≤r) (Inv (ψ ⊙ᵉ σ) ≤r hn c)))
            (tri₀ : Tri ψ σ ≤r hm hn i j₀ (coeᶠ (apᶠ (Inv (ψ ⊙ᵉ σ) ≤r hn c) Ee) k₀))
            (t : X) (d : Inv (ψ ⊙ᵉ σ) ≤r hn c (cone t))
          → TriL ψ σ hm hn i
                 (fst (coeᶠ (apᶠ Y Ee) (t , fst (fundE k₀ cK (cone t)) d)) ,
                  tr (Inv σ ≤r hm c') (snd (coeᶠ (apᶠ Y Ee) (t , fst (fundE k₀ cK (cone t)) d))) j₀)
                 (t , d)
    coreG ψ σ hm hn {c} {c'} i reflᶠ k₀ j₀ cK tri₀ t d =
      refl ,
      contrJ cK (λ z d' → Tri ψ σ ≤r hm hn i (tr (Inv σ ≤r hm c') (fst (fundE k₀ cK z) d') j₀) d')
             (tr (λ q → Tri ψ σ ≤r hm hn i (tr (Inv σ ≤r hm c') q j₀) k₀) (sym (fundE-at k₀ cK)) tri₀)
             (cone t) d

    R1' : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : C' n hn)
        → Inv' ψ hm hn cw (coneE⁻ m hm (O.restr' ψ hm hn (coneE' n hn cw)))
    R1' {m} {n} ψ hm hn (c , w) =
      R1 ψ (≤p hm) (≤p hn) c ,
      tab {suc k} {suc m} {λ σ → TriL ψ σ (≤p hm) (≤p hn) (R1 ψ (≤p hm) (≤p hn) c)
                                       (ix {suc k} {suc m} {λ σ → W (≤p hm) σ x} (tab {suc k} {suc m} {λ σ → W (≤p hm) σ x} F) σ)
                                       (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ))}
          (λ σ → coeᶠ (apᶠ (λ v → TriL ψ σ (≤p hm) (≤p hn) (R1 ψ (≤p hm) (≤p hn) c) v
                                        (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ)))
                           (symᶠ (trᶠ (ix-tab {suc k} {suc m} {λ σ → W (≤p hm) σ x} F σ)
                                      (apᶠ (fwi (≤p hm) σ x)
                                           (trᶠ (ix-tab {suc k} {suc m} {λ σ → Y (restr σ ≤r (≤p hm) x)} Gs σ)
                                                (apᶠ (coeᶠ (apᶠ Y (Rᶠ ψ σ ≤r (≤p hm) (≤p hn) c)))
                                                     (ix-tab {suc k} {suc n} {λ θ → Y (restr θ ≤r (≤p hn) c)} G (ψ ⊙ᵉ σ))))))))
                      (coreG ψ σ (≤p hm) (≤p hn) (R1 ψ (≤p hm) (≤p hn) c) (Rᶠ ψ σ ≤r (≤p hm) (≤p hn) c)
                             (R1 (ψ ⊙ᵉ σ) ≤r (≤p hn) c) (R1 σ ≤r (≤p hm) x) (ic (ψ ⊙ᵉ σ) ≤r (≤p hn) c)
                             (R2 ψ σ ≤r (≤p hm) (≤p hn) c)
                             (fst (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ)))
                             (snd (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ)))))
      where
        x : CS m (≤p hm)
        x = restr ψ (≤p hm) (≤p hn) c
        G : (θ : Thᵉ (suc k) (suc n)) → Y (restr θ ≤r (≤p hn) c)
        G θ = fwf (≤p hn) θ c (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w θ)
        Gs : (σ : Thᵉ (suc k) (suc m)) → Y (restr σ ≤r (≤p hm) x)
        Gs = O.Gs ψ hm hn (coneE' n hn (c , w))
        F : (σ : Thᵉ (suc k) (suc m)) → W (≤p hm) σ x
        F σ = fwi (≤p hm) σ x (ix {suc k} {suc m} {λ σ → Y (restr σ ≤r (≤p hm) x)} (tab {suc k} {suc m} {λ σ → Y (restr σ ≤r (≤p hm) x)} Gs) σ)

    ----------------------------------------------------------------------
    -- Level j+1 has level j's d = 1 shape: Inv' has contractible totals
    -- (from ic and the d = 2 fillers, i.e. UC at the triangle), so the
    -- Cayley restriction at level j+1 is the strict one read back, by
    -- contractibility (nat').

    module Contr
      (fill : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
              {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') {z : CS k ≤r} (d : Inv (ψ ⊙ᵉ σ) ≤r hn c z)
            → isContr (Σ (Inv σ ≤r hm c' z) (λ j → Tri ψ σ ≤r hm hn i j d)))
      where

      TriL-contr : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
                   {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') (u : W hn (ψ ⊙ᵉ σ) c)
                 → isContr (Σ (W hm σ c') (λ v → TriL ψ σ hm hn i v u))
      TriL-contr ψ σ hm hn {c} {c'} i (t , d) =
        ((t , fst (fst F)) , refl , snd (fst F)) , λ { ((t' , d') , e , tri) → lem t' d' e tri }
        where
          F = fill ψ σ hm hn i d
          lem : (t' : X) (d' : Inv σ ≤r hm c' (cone t')) (e : t' ≡ t)
                (tri : Tri ψ σ ≤r hm hn i (tr (λ s → Inv σ ≤r hm c' (cone s)) e d') d)
              → _≡_ {A = Σ (W hm σ c') (λ v → TriL ψ σ hm hn i v (t , d))}
                    ((t , fst (fst F)) , refl , snd (fst F)) ((t' , d') , e , tri)
          lem .t d' refl tri =
            ap (λ (q : Σ (Inv σ ≤r hm c' (cone t)) (λ j → Tri ψ σ ≤r hm hn i j d)) → (t , fst q) , refl , snd q)
               (snd F (d' , tri))

      ic' : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : C' n hn)
          → isContr (Σ (C' m hm) (Inv' ψ hm hn cw))
      ic' {m} {n} ψ hm hn (c , w) =
        contr-≃ {A = Σ (C' m hm) (Inv' ψ hm hn (c , w))} {B = Σ (Σ (CS m (≤p hm)) (Inv ψ (≤p hm) (≤p hn) c)) Fib}
                ((λ { ((c' , w') , (i , p)) → (c' , i) , (w' , p) }) ,
                 qinv→isEquiv (λ { ((c' , i) , (w' , p)) → (c' , w') , (i , p) }) (λ _ → refl) (λ _ → refl))
                (Σ-contr (ic ψ (≤p hm) (≤p hn) c)
                         (λ { (c' , i) → ΠThΣ-contr {suc k} {suc m} {λ σ → W (≤p hm) σ c'}
                                                    {λ σ v → TriL ψ σ (≤p hm) (≤p hn) i v (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ))}
                                                    (λ σ → TriL-contr ψ σ (≤p hm) (≤p hn) i (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ))) }))
        where
          Fib : Σ (CS m (≤p hm)) (Inv ψ (≤p hm) (≤p hn) c) → Set
          Fib (c' , i) = Σ (ΠTh (suc k) (suc m) (λ σ → W (≤p hm) σ c'))
                           (λ w' → ΠTh (suc k) (suc m) (λ σ → TriL ψ σ (≤p hm) (≤p hn) i (ix {suc k} {suc m} {λ σ → W (≤p hm) σ c'} w' σ)
                                                                  (ix {suc k} {suc n} {λ θ → W (≤p hn) θ c} w (ψ ⊙ᵉ σ))))
