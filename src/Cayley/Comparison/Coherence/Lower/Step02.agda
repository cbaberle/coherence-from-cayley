{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The relation of the next level splits, in the sense of Relations.Step04,
-- for every family of labels, once two conditions hold at the representable
-- family.
--
-- The conditions are that the lower parts of the two restrictions agree
-- (lowRep), and that at each new face the two labels are equal as points of
-- the representable family (tR ≡ tS).  Parametricity extends both to every
-- family, by Step01.  Steps 04 to 08 prove the two conditions.
--
-- The inputs are those of Relations.Level at level j, with unique fillers of
-- triangles (fill), and with the labels of level j+1 as a family Q over the
-- label cones Z = CS k ≤r (any labels with their cones are of this form, up
-- to univalence).  For every Q there is a relation Inv₁ Q of level j+1 with
-- contractible total spaces ic₁ Q.  At a cone with lower part c:
--
--   coneQ Q a   the cone with lower part c whose label at θ is the point
--               a ⌜θ⌝ of Q at θ's boundary ρ θ c (inner index,
--               Loops.Step03.lw/fromΠ); coneQ-η: every cone with lower
--               part c is one (ptsOf);
--   low₁, lowQ  the lower part of the restriction ρ₁ that Inv₁ gives does
--               not see the labels (FreeFam.famConst), so Lower is needed
--               only at the representable family (lowRep);
--   r, r'       at a face σ of [m]: the label, with its section, of ρ₁
--               (coneQ Q a), moved to c' = ρ ψ c; and the one that the split
--               relation gives, the centre of Lev.Contr.TriL-contr at the
--               horn (i₀, the cone's datum at ψ ⊙ σ);
--   tR, tS      both as points of Q at b₀ = ρ σ c' (PtAt: a label with
--               its section is a point of Q at the centre, by ic);
--   rr'         PA (Lower.Step01.FreePt.agree): r ≡ r' for every Q, a,
--               once tR ≡ tS at the representable family;
--   faceTri     hence TriL at the datum of Inv₁, over the lower edge moved
--               along lowQ;
--   link        the whole centre compatibility Inv' ψ (coneQ Q a) (ρ₁ …)
--               (Relations.Step04.N.Act's link); linkAll at every cone (c,
--               wv);
--   rsAll       RS(j, 1) there: Relations.Step04.At.N.Act.rs1, applied
--               inline (its N.C' is Fam.C' Q on the nose);
--   pinS        the split side's face index at the representable family is
--               ⌜ ψ ⊙ σ ⌝ (by computation: ix-tab, ixFrom);
--   pinOf, loopPin
--               so tR ≡ tS at σ follows if the face index on the side of
--               Inv₁ is also ⌜ ψ ⊙ σ ⌝ (we call this eR), and a loop at b₀
--               is refl (it is polymorphic in the lower data: Loops.Step05).
--
-- Two conditions on how the relations are given are used here: the relation
-- of level j does not depend on the labels of level j+1 (famPt fixes the
-- parameters of Lev while Q varies), and Inv₁ exists for every family Q.
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Lower.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Thinnings using (Th)
open import Cayley.Comparison.DependentSide.Tower
open import Cayley.Comparison.DependentSide.ThinningProducts using (⌜_⌝)
open import Cayley.Comparison.Assembly.Interface using (_≤ᵉ_ ; ≤r ; ≤p ; ≡ᶠ→≡)
open import Cayley.Comparison.Coherence.Relations.Level using (module Lev)
open import Cayley.Comparison.Coherence.Loops.Step01 using (module FreeFam)
open import Cayley.Comparison.Coherence.Loops.Step03 using (lw ; toΠ ; fromΠ ; from-to ; lw-⌜⌝ ; ixFrom)
open import Cayley.Comparison.Coherence.Relations.Step01 using (tabPath ; tabix)
import Cayley.Comparison.Coherence.Relations.Step04 as RS1
open import Cayley.Comparison.Coherence.Lower.Step01 using (module FreePt)

------------------------------------------------------------------------
-- Generic: a label with its section is a point of the family at the
-- centre.

ΣcEq : {A : Set} {B : A → Set} (cA : isContr A) (u v : Σ A B)
     → tr B (sym (snd cA (fst u))) (snd u) ≡ tr B (sym (snd cA (fst v))) (snd v) → u ≡ v
ΣcEq {A} {B} (a₀ , h) (a , b) (a' , b') e = lem (h a) (h a') e
  where
    lem : {x y : A} (p : a₀ ≡ x) (q : a₀ ≡ y) {bx : B x} {by : B y}
        → tr B (sym p) bx ≡ tr B (sym q) by → _≡_ {A = Σ A B} (x , bx) (y , by)
    lem refl refl e' = ap (λ z → a₀ , z) e'

module PtAt {Z : Set} (J : Z → Set) (cJ : isContr (Σ Z J)) (Q : Z → Set) where

  ptAt : Σ (Σ Z Q) (λ t → J (fst t)) → Q (fst (fst cJ))
  ptAt ((z , y) , j) = tr (λ a → Q (fst a)) (sym (snd cJ (z , j))) y

  ptAt-inj : (u v : Σ (Σ Z Q) (λ t → J (fst t))) → ptAt u ≡ ptAt v → u ≡ v
  ptAt-inj ((z , y) , j) ((z' , y') , j') e =
    ap (λ r → (fst (fst r) , snd r) , snd (fst r))
       (ΣcEq {Σ Z J} {λ a → Q (fst a)} cJ ((z , j) , y) ((z' , j') , y') e)

  -- the centre's own contraction is refl
  hc-refl : snd cJ (fst cJ) ≡ refl
  hc-refl = lem (snd cJ (fst cJ)) ∙ ∙-invˡ (snd cJ (fst cJ))
    where
      lem : {x : Σ Z J} (p : fst cJ ≡ x) → p ≡ sym (snd cJ (fst cJ)) ∙ snd cJ x
      lem refl = sym (∙-invˡ (snd cJ (fst cJ)))

  ptAt-centre : (y : Q (fst (fst cJ))) → ptAt ((fst (fst cJ) , y) , snd (fst cJ)) ≡ y
  ptAt-centre y = ap (λ p → tr (λ a → Q (fst a)) (sym p) y) hc-refl

-- The face index survives transport in the representable family.
module RepFst {Z S : Set} (w : S → Z) where

  Rep : Z → Set
  Rep b = Σ S (λ s → w s ≡ b)

  trFst : {A : Set} (f : A → Z) {a a' : A} (p : a ≡ a') (y : Rep (f a)) → fst (tr (λ x → Rep (f x)) p y) ≡ fst y
  trFst f refl y = refl

  coeFst : {x y : Z} (E : x ≡ᶠ y) (r : Rep x) → fst (coeᶠ (apᶠ Rep E) r) ≡ᶠ fst r
  coeFst reflᶠ r = reflᶠ

------------------------------------------------------------------------
-- At Lev.

module At (k : ℕᵉ) (D : Dep< k)
  (CS : (n : ℕᵉ) → k ≤ᵉ n → Set)
  (eS : (n : ℕᵉ) (h : k ≤ᵉ n) → CS n h → Sk k D n)
  (eSq : (n : ℕᵉ) (h : k ≤ᵉ n) → isEquiv (eS n h))
  (restr : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm)
  (compatᶠ : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
           → res k D θ (eS n hn c) ≡ᶠ eS m hm (restr θ hm hn c))
  (Rᶠ : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn) → restr (θ ⊙ᵉ υ) hl hn c ≡ᶠ restr υ hl hm (restr θ hm hn c))
  (Inv : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) → CS n hn → CS m hm → Set)
  (ic : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn)
      → isContr (Σ (CS m hm) (Inv θ hm hn c)))
  (Tri : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
         {c : CS n hn} {c' : CS m hm} {c'' : CS l hl}
       → Inv θ hm hn c c' → Inv υ hl hm c' c'' → Inv (θ ⊙ᵉ υ) hl hn c c'' → Set)
  (R1 : {m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n) (c : CS n hn) → Inv θ hm hn c (restr θ hm hn c))
  (R2 : {l m n : ℕᵉ} (θ : Thᵉ (suc m) (suc n)) (υ : Thᵉ (suc l) (suc m)) (hl : k ≤ᵉ l) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
        (c : CS n hn)
      → Tri θ υ hl hm hn (R1 θ hm hn c) (R1 υ hl hm (restr θ hm hn c))
              (coeᶠ (apᶠ (Inv (θ ⊙ᵉ υ) hl hn c) (Rᶠ θ υ hl hm hn c)) (R1 (θ ⊙ᵉ υ) hl hn c)))
  (fill : {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (σ : Thᵉ (suc k) (suc m)) (hm : k ≤ᵉ m) (hn : k ≤ᵉ n)
          {c : CS n hn} {c' : CS m hm} (i : Inv ψ hm hn c c') {z : CS k ≤r} (d : Inv (ψ ⊙ᵉ σ) ≤r hn c z)
        → isContr (Σ (Inv σ ≤r hm c' z) (λ j → Tri ψ σ ≤r hm hn i j d)))
  where

  open Lev k D CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2

  Z : Set
  Z = CS k ≤r

  -- Level j+1 with its labels in family form.
  module Fam (Q : Z → Set) = Next (Σ Z Q) (λ t → fst t)
  module FC (Q : Z → Set) = Fam.Contr Q fill

  -- The simplicial model at level j+1, for every family of labels.
  module Pol
    (Inv₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
          → Fam.C' Q n hn → Fam.C' Q m hm → Set)
    (ic₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (cw : Fam.C' Q n hn)
         → isContr (Σ (Fam.C' Q m hm) (Inv₁ Q ψ hm hn cw)))
    where

    ρ₁ : (Q : Z → Set) {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n)
       → Fam.C' Q n hn → Fam.C' Q m hm
    ρ₁ Q ψ hm hn cw = fst (fst (ic₁ Q ψ hm hn cw))

    module AtCone {m n : ℕᵉ} (ψ : Thᵉ (suc m) (suc n)) (hm : suc k ≤ᵉ m) (hn : suc k ≤ᵉ n) (c : CS n (≤p hn)) where

      -- the faces' boundaries, inner-indexed
      wO : Thᵉ (suc k) (suc n) → Z
      wO θ = ρ θ ≤r (≤p hn) c

      S : Set
      S = Th ⌈ suc k ⌉ ⌈ suc n ⌉

      w : S → Z
      w = lw (suc k) (suc n) wO

      open FreeFam w using (Pts ; Rep ; rep ; famConst)

      coneQ : (Q : Z → Set) → Pts Q → Fam.C' Q n hn
      coneQ Q a =
        c , tab {suc k} {suc n} {λ θ → Fam.W Q (≤p hn) θ c}
                (λ θ → (wO θ , ix {suc k} {suc n} {λ θ' → Q (wO θ')} (fromΠ (suc k) (suc n) Q wO a) θ) ,
                       snd (fst (ic θ ≤r (≤p hn) c)))

      c' : CS m (≤p hm)
      c' = ρ ψ (≤p hm) (≤p hn) c

      i₀ : Inv ψ (≤p hm) (≤p hn) c c'
      i₀ = snd (fst (ic ψ (≤p hm) (≤p hn) c))

      low₁ : (Q : Z → Set) → Pts Q → CS m (≤p hm)
      low₁ Q a = fst (ρ₁ Q ψ hm hn (coneQ Q a))

      moveTriL : (Q : Z → Set) (σ : Thᵉ (suc k) (suc m)) {x₀ : CS m (≤p hm)} (p : c' ≡ x₀)
                 (v : Fam.W Q (≤p hm) σ x₀) {u' : Fam.W Q (≤p hn) (ψ ⊙ᵉ σ) c}
               → Fam.TriL Q ψ σ (≤p hm) (≤p hn) i₀ (tr (λ x → Fam.W Q (≤p hm) σ x) (sym p) v) u'
               → Fam.TriL Q ψ σ (≤p hm) (≤p hn) (tr (Inv ψ (≤p hm) (≤p hn) c) p i₀) v u'
      moveTriL Q σ refl v t = t

      -- Every cone with lower part c is a coneQ.
      ptsOf : (Q : Z → Set) → ΠTh (suc k) (suc n) (λ θ → Fam.W Q (≤p hn) θ c) → Pts Q
      ptsOf Q wv =
        toΠ (suc k) (suc n) Q wO
            (tab {suc k} {suc n} {λ θ → Q (wO θ)}
                 (λ θ → PtAt.ptAt (Inv θ ≤r (≤p hn) c) (ic θ ≤r (≤p hn) c) Q
                                  (ix {suc k} {suc n} {λ θ' → Fam.W Q (≤p hn) θ' c} wv θ)))

      coneQ-η : (Q : Z → Set) (wv : ΠTh (suc k) (suc n) (λ θ → Fam.W Q (≤p hn) θ c))
              → coneQ Q (ptsOf Q wv) ≡ (c , wv)
      coneQ-η Q wv =
        ap (λ v → c , v)
           (tabPath {suc k} {suc n} {λ θ → Fam.W Q (≤p hn) θ c} face
            ∙ tabix {suc k} {suc n} {λ θ → Fam.W Q (≤p hn) θ c} wv)
        where
          g : (θ : Thᵉ (suc k) (suc n)) → Q (wO θ)
          g θ = PtAt.ptAt (Inv θ ≤r (≤p hn) c) (ic θ ≤r (≤p hn) c) Q (ix {suc k} {suc n} {λ θ' → Fam.W Q (≤p hn) θ' c} wv θ)

          face : (θ : Thᵉ (suc k) (suc n))
               → ((wO θ , ix {suc k} {suc n} {λ θ' → Q (wO θ')}
                             (fromΠ (suc k) (suc n) Q wO (toΠ (suc k) (suc n) Q wO (tab {suc k} {suc n} {λ θ' → Q (wO θ')} g))) θ) ,
                  snd (fst (ic θ ≤r (≤p hn) c)))
                 ≡ ix {suc k} {suc n} {λ θ' → Fam.W Q (≤p hn) θ' c} wv θ
          face θ =
            ap (λ p → (wO θ , ix {suc k} {suc n} {λ θ' → Q (wO θ')} p θ) , snd (fst (ic θ ≤r (≤p hn) c)))
               (from-to (suc k) (suc n) Q wO (tab {suc k} {suc n} {λ θ' → Q (wO θ')} g))
            ∙ ap (λ y → (wO θ , y) , snd (fst (ic θ ≤r (≤p hn) c))) (≡ᶠ→≡ (ix-tab {suc k} {suc n} {λ θ' → Q (wO θ')} g θ))
            ∙ PtAt.ptAt-inj (Inv θ ≤r (≤p hn) c) (ic θ ≤r (≤p hn) c) Q _ _
                (PtAt.ptAt-centre (Inv θ ≤r (≤p hn) c) (ic θ ≤r (≤p hn) c) Q (g θ))

      -- Lower is needed at the representable family only.
      module WithLow (lowRep : c' ≡ low₁ Rep rep) where

        lowQ : (Q : Z → Set) (a : Pts Q) → c' ≡ low₁ Q a
        lowQ Q a = lowRep ∙ sym (famConst low₁ Q a)

        module Face (σ : Thᵉ (suc k) (suc m)) where

          module P (Q : Z → Set) = PtAt (Inv σ ≤r (≤p hm) c') (ic σ ≤r (≤p hm) c') Q

          b₀ : Z
          b₀ = ρ σ ≤r (≤p hm) c'

          -- the simplicial model's datum at σ, moved to c'
          w₁ : (Q : Z → Set) (a : Pts Q) → Fam.W Q (≤p hm) σ (low₁ Q a)
          w₁ Q a = ix {suc k} {suc m} {λ σ' → Fam.W Q (≤p hm) σ' (low₁ Q a)} (snd (ρ₁ Q ψ hm hn (coneQ Q a))) σ

          r : (Q : Z → Set) → Pts Q → Fam.W Q (≤p hm) σ c'
          r Q a = tr (λ x → Fam.W Q (≤p hm) σ x) (sym (lowQ Q a)) (w₁ Q a)

          -- the split relation's centre: the completion of the horn
          u : (Q : Z → Set) → Pts Q → Fam.W Q (≤p hn) (ψ ⊙ᵉ σ) c
          u Q a = ix {suc k} {suc n} {λ θ → Fam.W Q (≤p hn) θ c} (snd (coneQ Q a)) (ψ ⊙ᵉ σ)

          r' : (Q : Z → Set) → Pts Q → Fam.W Q (≤p hm) σ c'
          r' Q a = fst (fst (FC.TriL-contr Q ψ σ (≤p hm) (≤p hn) i₀ (u Q a)))

          tR tS : (Q : Z → Set) → Pts Q → Q b₀
          tR Q a = P.ptAt Q (r Q a)
          tS Q a = P.ptAt Q (r' Q a)

          module F = FreePt w b₀

          -- PA: agreement at the representable family is agreement everywhere.
          rr' : tR Rep rep ≡ tS Rep rep → (Q : Z → Set) (a : Pts Q) → r Q a ≡ r' Q a
          rr' pin Q a = P.ptAt-inj Q (r Q a) (r' Q a) (F.agree tR tS pin Q a)

          faceTri : tR Rep rep ≡ tS Rep rep → (Q : Z → Set) (a : Pts Q)
                  → Fam.TriL Q ψ σ (≤p hm) (≤p hn) (tr (Inv ψ (≤p hm) (≤p hn) c) (lowQ Q a) i₀) (w₁ Q a) (u Q a)
          faceTri pin Q a =
            moveTriL Q σ (lowQ Q a) (w₁ Q a)
              (tr (λ v → Fam.TriL Q ψ σ (≤p hm) (≤p hn) i₀ v (u Q a)) (sym (rr' pin Q a))
                  (snd (fst (FC.TriL-contr Q ψ σ (≤p hm) (≤p hn) i₀ (u Q a)))))

          -- The split side's face index at the representable is ⌜ ψ ⊙ σ ⌝.
          module RF = RepFst w

          pinS : fst (tS Rep rep) ≡ ⌜ ψ ⊙ᵉ σ ⌝
          pinS =
              RF.trFst (λ a → fst a) (sym (snd (ic σ ≤r (≤p hm) c') (fst (fst (r' Rep rep)) , snd (r' Rep rep))))
                       (snd (fst (r' Rep rep)))
            ∙ ≡ᶠ→≡ (trᶠ (apᶠ (λ v → fst (snd (fst v)))
                             (ix-tab {suc k} {suc n} {λ θ → Fam.W Rep (≤p hn) θ c}
                                     (λ θ → (wO θ , ix {suc k} {suc n} {λ θ' → Rep (wO θ')} (fromΠ (suc k) (suc n) Rep wO rep) θ) ,
                                            snd (fst (ic θ ≤r (≤p hn) c)))
                                     (ψ ⊙ᵉ σ)))
                        (trᶠ (apᶠ fst (ixFrom Rep wO rep (ψ ⊙ᵉ σ)))
                             (RF.coeFst (lw-⌜⌝ wO (ψ ⊙ᵉ σ)) (rep ⌜ ψ ⊙ᵉ σ ⌝))))

          -- The pin, componentwise: the simplicial model's face index at the
          -- representable, and the boundary paths (a loop at b₀).
          pinOf : (eR : fst (tR Rep rep) ≡ ⌜ ψ ⊙ᵉ σ ⌝)
                → tr (λ s → w s ≡ b₀) (eR ∙ sym pinS) (snd (tR Rep rep)) ≡ snd (tS Rep rep)
                → tR Rep rep ≡ tS Rep rep
          pinOf eR l = Σ-path (eR ∙ sym pinS) l

          -- The boundary-path condition is a loop at b₀ being refl (PL).
          trPath : {s s' : S} (e : s ≡ s') (p : w s ≡ b₀) → tr (λ s₁ → w s₁ ≡ b₀) e p ≡ sym (ap w e) ∙ p
          trPath refl p = refl

          loopPin : (eR : fst (tR Rep rep) ≡ ⌜ ψ ⊙ᵉ σ ⌝)
                  → sym (snd (tS Rep rep)) ∙ (sym (ap w (eR ∙ sym pinS)) ∙ snd (tR Rep rep)) ≡ refl
                  → tR Rep rep ≡ tS Rep rep
          loopPin eR L = pinOf eR (trPath (eR ∙ sym pinS) (snd (tR Rep rep)) ∙ unloop _ _ L)
            where
              unloop : {x : Z} (p q : x ≡ b₀) → sym q ∙ p ≡ refl → p ≡ q
              unloop p refl L' = L'

        -- The centre compatibility at every family of labels.
        link : ((σ : Thᵉ (suc k) (suc m)) → Face.tR σ Rep rep ≡ Face.tS σ Rep rep)
             → (Q : Z → Set) (a : Pts Q) → Fam.Inv' Q ψ hm hn (coneQ Q a) (ρ₁ Q ψ hm hn (coneQ Q a))
        link pin Q a =
          tr (Inv ψ (≤p hm) (≤p hn) c) (lowQ Q a) i₀ ,
          tab {suc k} {suc m}
              {λ σ → Fam.TriL Q ψ σ (≤p hm) (≤p hn) (tr (Inv ψ (≤p hm) (≤p hn) c) (lowQ Q a) i₀)
                       (ix {suc k} {suc m} {λ σ' → Fam.W Q (≤p hm) σ' (low₁ Q a)} (snd (ρ₁ Q ψ hm hn (coneQ Q a))) σ)
                       (ix {suc k} {suc n} {λ θ → Fam.W Q (≤p hn) θ c} (snd (coneQ Q a)) (ψ ⊙ᵉ σ))}
              (λ σ → Face.faceTri σ (pin σ) Q a)

        -- At every cone with lower part c.
        linkAll : ((σ : Thᵉ (suc k) (suc m)) → Face.tR σ Rep rep ≡ Face.tS σ Rep rep)
                → (Q : Z → Set) (wv : ΠTh (suc k) (suc n) (λ θ → Fam.W Q (≤p hn) θ c))
                → Fam.Inv' Q ψ hm hn (c , wv) (ρ₁ Q ψ hm hn (c , wv))
        linkAll pin Q wv =
          tr (λ cw → Fam.Inv' Q ψ hm hn cw (ρ₁ Q ψ hm hn cw)) (coneQ-η Q wv) (link pin Q (ptsOf Q wv))

        -- RS(j, 1) there (Relations.Step04's Act.rs1).
        module RS (Q : Z → Set) =
          RS1.At.N.Act k D CS eS eSq restr compatᶠ Rᶠ Inv ic Tri R1 R2 (Σ Z Q) (λ t → fst t) fill (Inv₁ Q) (ic₁ Q)

        rsAll : ((σ : Thᵉ (suc k) (suc m)) → Face.tR σ Rep rep ≡ Face.tS σ Rep rep)
              → (Q : Z → Set) (wv : ΠTh (suc k) (suc n) (λ θ → Fam.W Q (≤p hn) θ c)) (x : Fam.C' Q m hm)
              → Fam.Inv' Q ψ hm hn (c , wv) x ≃ Inv₁ Q ψ hm hn (c , wv) x
        rsAll pin Q wv = RS.rs1 Q ψ hm hn (c , wv) (linkAll pin Q wv)
