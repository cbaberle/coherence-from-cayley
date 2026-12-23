{-# OPTIONS --two-level --without-K --termination-depth=3 --lossy-unification #-}

------------------------------------------------------------------------
-- The J rule of the simplicial model at triangles, in the form of the
-- ternary naturality relation, with its base case and β-law.
--
-- It is stated over the J at vertices and edges.  In Model.J's mutual block,
-- Jlab 2 is T2.L1.At.B.Jlab2, and Jβlab 2 is built from T2.L1.Jlab2-β.
--
--   PF2s-unf        PF2s is PF2b (the one opaque step of closed reducts);
--   cong-tri        a congruence for the C-label over the three edge
--                   P-components, the triangle path-over and the three
--                   boundary edges;
--   T2 Γ A a C b0   J₀₀: Jt 1's reduct over the vertex bases b0;
--   T2.L1 b1        J₀: Jt 2's reduct over the edge bases b1 (in the
--                   mutual block, with b0, b1 := b₀ 0, b₀ 1, J₀ is Jt 2
--                   judgmentally);
--   L1.At σ c x     the triangle at a closure: the three edge modules
--                   E01, E12, E02 (literal copies, one per closed edge
--                   thinning: at a variable one the restricted closure is
--                   stuck), the motives, Cᵀ (the C-label
--                   at the closure built from JT's variables, its label a
--                   two-step coercion), and the base
--                   pieces: d_e := dυ coerced along ct-ty; the reflD
--                   boundary's edges are coercions of dυ (jrr); reflD's
--                   edge components equal Cᵀ's base ones (c-same);
--   L1.At.B b       dᵀ := b coerced (cong-tri at reflD); Jlab2 := JTpre
--                   coerced (jrdl at the edges); dᵀ and Jlab2 are opaque
--                   values with CoeOf β-lemmas dᵀ-c, Jlab2-c; pre-β: at data
--                   that is a coercion of the base data, Jlab2 is a coercion
--                   of b;
--   L1.Jlab2-β      at the reflD closure, Jlab2 is a coercion of b.
------------------------------------------------------------------------

module Cayley.Comparison.Model.JTriangles where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; done ; keep ; skip ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; coeᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; fstᵉ ; sndᵉ ; _,ᵉ_)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ext ; CLΣ ; DSec ; dsk ; dres-dsk)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-inv ; c-same)
open import Cayley.Comparison.Model.OuterPairs using (coe-sym′)
open import Cayley.Comparison.Model.JUpToEquality using (coe-sym)
open import Cayley.Correctness.Syntax.Base using (Jstd)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri ; PO3 ; JT)
open import Cayley.Correctness.Syntax.RelationalModel using (PathOver2 ; JR)
open import Cayley.Comparison.Model.IdentityLayers using (PF2s ; PF2b ; ap3ᶠ)
open import Cayley.Comparison.Model.BasedPaths using (P ; reflD ; crefl ; Plab)
open import Cayley.Comparison.Model.JPieces

ₑ1 ₑ2 ₑ3 : ℕᵉ
ₑ1 = suc zero
ₑ2 = suc ₑ1
ₑ3 = suc ₑ2

e01 e12 e02 : Thᵉ ₑ2 ₑ3
e01 = keep (keep (skip done))
e12 = skip (keep (keep done))
e02 = keep (skip (keep done))
v₀ v₁ v₂ : Thᵉ ₑ1 ₑ3
v₀ = keep (skip (skip done))
v₁ = skip (keep (skip done))
v₂ = skip (skip (keep done))
w₀ w₁ : Thᵉ ₑ1 ₑ2
w₀ = keep (skip done)
w₁ = skip (keep done)

-- PF2s is PF2b (opaque step).
opaque
  unfolding PF2s
  PF2s-unf : {d : ℕᵉ} (Γ : CTw ₑ3 d) (A : DTw ₑ3 Γ) (a : DSec ₑ3 Γ A) (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 (fstᵉ Γ) σ)
             (q : DSk ₑ2 (fstᵉ Γ) (fstᵉ A) σ s) (γ : LvlR.CL (sndᵉ Γ) σ s) (y : sndᵉ A σ s γ q) (r : _)
           → PF2s Γ A a σ s q γ y r ≡ᶠ PF2b Γ A a σ s q γ y r
  PF2s-unf Γ A a σ s q γ y r = reflᶠ

-- A congruence for the C-label over the three edge P-components, the
-- triangle path-over and the three boundary edges.
cong-tri : {X₀₁ X₁₂ X₀₂ : Set} (Pl : X₀₁ → X₁₂ → X₀₂ → Set) (B₀₁ : X₀₁ → Set) (B₁₂ : X₁₂ → Set) (B₀₂ : X₀₂ → Set)
           (G : (u : X₀₁) (v : X₁₂) (w : X₀₂) → Pl u v w → B₀₁ u → B₁₂ v → B₀₂ w → Set)
           {u u' : X₀₁} {v v' : X₁₂} {w w' : X₀₂} → u ≡ᶠ u' → v ≡ᶠ v' → w ≡ᶠ w' →
           {p : Pl u v w} {p' : Pl u' v' w'} → CoeOf p' p →
           {b : B₀₁ u} {b' : B₀₁ u'} → CoeOf b' b → {k : B₁₂ v} {k' : B₁₂ v'} → CoeOf k' k →
           {h : B₀₂ w} {h' : B₀₂ w'} → CoeOf h' h
         → G u v w p b k h ≡ᶠ G u' v' w' p' b' k' h'
cong-tri Pl B₀₁ B₁₂ B₀₂ G reflᶠ reflᶠ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = reflᶠ

module T2 {d : ℕᵉ} (Γ : CTw ₑ3 d) (A : DTw ₑ3 Γ) (a : DSec ₑ3 Γ A) (C : DTw ₑ3 (ext ₑ3 (ext ₑ3 Γ A) (P ₑ3 Γ A a)))
          (b0 : (i : Thᵉ ₑ1 (suc d)) (s' : CS zero (fstᵉ (fstᵉ (fstᵉ Γ))) i) (γ' : LvlR.CL (sndᵉ (fstᵉ (fstᵉ Γ))) i s')
              → JM.B₀ zero (fstᵉ (fstᵉ Γ)) (fstᵉ (fstᵉ A)) (fstᵉ (fstᵉ a)) (fstᵉ (fstᵉ C)) (record {}) i s' γ') where

  Γ₀ = fstᵉ Γ
  Γ₁ = fstᵉ Γ₀
  A₀ = fstᵉ A
  Av = fstᵉ A₀
  a₀ = fstᵉ a
  av = fstᵉ a₀
  C₀ = fstᵉ C
  C₀₀ = fstᵉ C₀
  Γ'₁ = ext ₑ1 Γ₁ Av
  Γ''₀ = ext ₑ2 (ext ₑ2 Γ₀ A₀) (P ₑ2 Γ₀ A₀ a₀)
  Γ''₁ = fstᵉ Γ''₀

  -- Jt 1's reduct over the vertex bases (Model.J's Jlab zero).
  J₀₀ : DSec ₑ1 (ext ₑ1 (ext ₑ1 Γ₁ Av) (P ₑ1 Γ₁ Av av)) C₀₀
  J₀₀ = record {} ,ᵉ (λ σ c x → Jstd (λ z r → sndᵉ C₀₀ σ tt ((fst (fst x) , z) , r) tt) (b0 σ tt (fst (fst x))) (snd x))

  module L1 (b1 : (i : Thᵉ ₑ2 (suc d)) (s' : CS ₑ1 Γ₁ i) (γ' : LvlR.CL (sndᵉ Γ₀) i s') → JM.B₀ ₑ1 Γ₀ A₀ a₀ C₀ J₀₀ i s' γ') where

    -- Jt 2's reduct over the edge bases (Model.J's Jlab (suc zero)).
    J₀ : DSec ₑ2 Γ''₀ C₀
    J₀ = J₀₀ ,ᵉ (λ σ c x →
      JR (λ z₀ z₁ → sndᵉ A₀ σ (fst (fst c)) (fst (fst x)) (tt , (z₀ , (z₁ , tt)))) (sndᵉ a₀ σ (fst (fst c)) (fst (fst x)))
         (λ z r → sndᵉ C₀₀ (σ ⊙ᵉ keep (skip done)) tt ((LvlR.lab (sndᵉ Γ₁) σ (fst (fst c)) (keep (skip done)) , z) , r) tt)
         (λ z r → sndᵉ C₀₀ (σ ⊙ᵉ skip (keep done)) tt ((LvlR.lab (sndᵉ Γ₁) σ (fst (fst c)) (skip (keep done)) , z) , r) tt)
         (λ z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ → sndᵉ C₀ σ ((fst (fst c) , (tt , (z₀ , (z₁ , tt)))) , (tt , (r₀ , (r₁ , tt))))
                                             ((fst (fst x) , zᵣ) , rᵣ) (tt , (c₀ , (c₁ , tt))))
         (b1 σ (fst (fst c)) (fst (fst x)))
         (fst (snd (snd c))) (fst (snd (snd (snd c)))) (snd x))

    module At (σ : Thᵉ ₑ3 (suc d)) (c : CS ₑ2 Γ''₀ σ) (x : CLΣ ₑ2 (ext ₑ3 Γ A) (P ₑ3 Γ A a) σ c) where
      s = fst (fst c)
      q = snd (fst c)
      r = snd c
      γ = fst (fst x)
      y = snd (fst x)
      p = snd x
      s₁ = LvlR.dec (sndᵉ Γ₀) σ s
      dc = LvlR.dec (sndᵉ Γ''₀) σ c

      CLf : Thᵉ ₑ1 (suc d) → ⊤ → Set
      CLf i c = LvlR.CL (sndᵉ Γ₁) i c
      aff : (i : Thᵉ ₑ1 (suc d)) (γ' : CLf i tt) → sndᵉ Av i tt γ' tt
      aff i γ' = sndᵉ av i tt γ'
      Dm : (i : Thᵉ ₑ1 (suc d)) (γ' : CLf i tt) → sndᵉ C₀₀ i tt ((γ' , aff i γ') , refl) tt
      Dm i γ' = b0 i tt γ'

      module E01 where
        RDat : (w : Thᵉ ₑ1 ₑ2) → RD CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm _ _ _ _
        RDat w =
          rd (symᵉ (⊙ᵉ-assoc σ (keep (keep (skip done))) w)) (Pth zero Γ₁ σ (keep (keep (skip done))) w s₁) (Pth zero Γ'₁ σ (keep (keep (skip done))) w (s₁ , fst q)) (Pth zero Γ''₁ σ (keep (keep (skip done))) w dc)
             (LvlR.lab-res (sndᵉ Γ₁) σ (keep (keep (skip done))) w s₁ (Pth zero Γ₁ σ (keep (keep (skip done))) w s₁))
             (LvlR.lab-res (sndᵉ Γ₁) σ (keep (keep (skip done))) w s₁ (Pth zero Γ'₁ σ (keep (keep (skip done))) w (s₁ , fst q)))
             (LvlR.lab-res (sndᵉ Γ₁) σ (keep (keep (skip done))) w s₁ (Pth zero Γ''₁ σ (keep (keep (skip done))) w dc))
             (dpu zero Γ₁ (fstᵉ Av) σ (keep (keep (skip done))) w s₁ tt) (dpu zero Γ'₁ ttᵉ σ (keep (keep (skip done))) w (s₁ , fst q) tt) (dpu zero Γ''₁ ttᵉ σ (keep (keep (skip done))) w dc tt)
        c' = res ₑ1 Γ''₁ σ (keep (keep (skip done))) dc
        x' = LvlR.lab (sndᵉ Γ''₀) σ c (keep (keep (skip done)))
        R = sndᵉ A₀ (σ ⊙ᵉ (keep (keep (skip done)))) (res ₑ1 Γ₁ σ (keep (keep (skip done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (keep (skip done))))
        aυ = sndᵉ a₀ (σ ⊙ᵉ (keep (keep (skip done)))) (res ₑ1 Γ₁ σ (keep (keep (skip done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (keep (skip done))))
        hd = dres-dsk ₑ1 Γ₁ Av av σ (keep (keep (skip done))) s₁
        Cυ = λ z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ → sndᵉ C₀ (σ ⊙ᵉ (keep (keep (skip done)))) ((fst (fst c') , (tt , (z₀ , (z₁ , tt)))) , (tt , (r₀ , (r₁ , tt))))
                                                ((fst (fst x') , zᵣ) , rᵣ) (tt , (c₀ , (c₁ , tt)))
        dυ = b1 (σ ⊙ᵉ (keep (keep (skip done)))) (fst (fst c')) (fst (fst x'))
        open Edge CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (RDat w₀) (RDat w₁) R hd aυ Cυ public

      module E12 where
        RDat : (w : Thᵉ ₑ1 ₑ2) → RD CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm _ _ _ _
        RDat w =
          rd (symᵉ (⊙ᵉ-assoc σ (skip (keep (keep done))) w)) (Pth zero Γ₁ σ (skip (keep (keep done))) w s₁) (Pth zero Γ'₁ σ (skip (keep (keep done))) w (s₁ , fst q)) (Pth zero Γ''₁ σ (skip (keep (keep done))) w dc)
             (LvlR.lab-res (sndᵉ Γ₁) σ (skip (keep (keep done))) w s₁ (Pth zero Γ₁ σ (skip (keep (keep done))) w s₁))
             (LvlR.lab-res (sndᵉ Γ₁) σ (skip (keep (keep done))) w s₁ (Pth zero Γ'₁ σ (skip (keep (keep done))) w (s₁ , fst q)))
             (LvlR.lab-res (sndᵉ Γ₁) σ (skip (keep (keep done))) w s₁ (Pth zero Γ''₁ σ (skip (keep (keep done))) w dc))
             (dpu zero Γ₁ (fstᵉ Av) σ (skip (keep (keep done))) w s₁ tt) (dpu zero Γ'₁ ttᵉ σ (skip (keep (keep done))) w (s₁ , fst q) tt) (dpu zero Γ''₁ ttᵉ σ (skip (keep (keep done))) w dc tt)
        c' = res ₑ1 Γ''₁ σ (skip (keep (keep done))) dc
        x' = LvlR.lab (sndᵉ Γ''₀) σ c (skip (keep (keep done)))
        R = sndᵉ A₀ (σ ⊙ᵉ (skip (keep (keep done)))) (res ₑ1 Γ₁ σ (skip (keep (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (skip (keep (keep done))))
        aυ = sndᵉ a₀ (σ ⊙ᵉ (skip (keep (keep done)))) (res ₑ1 Γ₁ σ (skip (keep (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (skip (keep (keep done))))
        hd = dres-dsk ₑ1 Γ₁ Av av σ (skip (keep (keep done))) s₁
        Cυ = λ z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ → sndᵉ C₀ (σ ⊙ᵉ (skip (keep (keep done)))) ((fst (fst c') , (tt , (z₀ , (z₁ , tt)))) , (tt , (r₀ , (r₁ , tt))))
                                                ((fst (fst x') , zᵣ) , rᵣ) (tt , (c₀ , (c₁ , tt)))
        dυ = b1 (σ ⊙ᵉ (skip (keep (keep done)))) (fst (fst c')) (fst (fst x'))
        open Edge CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (RDat w₀) (RDat w₁) R hd aυ Cυ public

      module E02 where
        RDat : (w : Thᵉ ₑ1 ₑ2) → RD CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm _ _ _ _
        RDat w =
          rd (symᵉ (⊙ᵉ-assoc σ (keep (skip (keep done))) w)) (Pth zero Γ₁ σ (keep (skip (keep done))) w s₁) (Pth zero Γ'₁ σ (keep (skip (keep done))) w (s₁ , fst q)) (Pth zero Γ''₁ σ (keep (skip (keep done))) w dc)
             (LvlR.lab-res (sndᵉ Γ₁) σ (keep (skip (keep done))) w s₁ (Pth zero Γ₁ σ (keep (skip (keep done))) w s₁))
             (LvlR.lab-res (sndᵉ Γ₁) σ (keep (skip (keep done))) w s₁ (Pth zero Γ'₁ σ (keep (skip (keep done))) w (s₁ , fst q)))
             (LvlR.lab-res (sndᵉ Γ₁) σ (keep (skip (keep done))) w s₁ (Pth zero Γ''₁ σ (keep (skip (keep done))) w dc))
             (dpu zero Γ₁ (fstᵉ Av) σ (keep (skip (keep done))) w s₁ tt) (dpu zero Γ'₁ ttᵉ σ (keep (skip (keep done))) w (s₁ , fst q) tt) (dpu zero Γ''₁ ttᵉ σ (keep (skip (keep done))) w dc tt)
        c' = res ₑ1 Γ''₁ σ (keep (skip (keep done))) dc
        x' = LvlR.lab (sndᵉ Γ''₀) σ c (keep (skip (keep done)))
        R = sndᵉ A₀ (σ ⊙ᵉ (keep (skip (keep done)))) (res ₑ1 Γ₁ σ (keep (skip (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (skip (keep done))))
        aυ = sndᵉ a₀ (σ ⊙ᵉ (keep (skip (keep done)))) (res ₑ1 Γ₁ σ (keep (skip (keep done))) s₁) (LvlR.lab (sndᵉ Γ₀) σ s (keep (skip (keep done))))
        hd = dres-dsk ₑ1 Γ₁ Av av σ (keep (skip (keep done))) s₁
        Cυ = λ z₀ z₁ zᵣ r₀ r₁ rᵣ c₀ c₁ → sndᵉ C₀ (σ ⊙ᵉ (keep (skip (keep done)))) ((fst (fst c') , (tt , (z₀ , (z₁ , tt)))) , (tt , (r₀ , (r₁ , tt))))
                                                ((fst (fst x') , zᵣ) , rᵣ) (tt , (c₀ , (c₁ , tt)))
        dυ = b1 (σ ⊙ᵉ (keep (skip (keep done)))) (fst (fst c')) (fst (fst x'))
        open Edge CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (RDat w₀) (RDat w₁) R hd aυ Cυ public

      Cv : (v : Thᵉ ₑ1 ₑ3) (z : sndᵉ Av (σ ⊙ᵉ v) tt (LvlR.lab (sndᵉ Γ₁) σ s₁ v) tt) → aff (σ ⊙ᵉ v) (LvlR.lab (sndᵉ Γ₁) σ s₁ v) ≡ z → Set
      Cv v z r' = sndᵉ C₀₀ (σ ⊙ᵉ v) tt ((LvlR.lab (sndᵉ Γ₁) σ s₁ v , z) , r') tt
    
      Aᵀ : Tri E01.Rt E12.Rt E02.Rt
      Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ = sndᵉ A σ s γ ((tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt))))
    
      -- The C-label at the closure built from JT's variables.
      γv : (v : Thᵉ ₑ1 ₑ3) → CLf (σ ⊙ᵉ v) tt
      γv v = LvlR.lab (sndᵉ Γ₁) σ s₁ v
      Vv : (v : Thᵉ ₑ1 ₑ3) → Set
      Vv v = sndᵉ Av (σ ⊙ᵉ v) tt (γv v) tt
    
      Cᵀ : (z₀ : Vv v₀) (z₁ : Vv v₁) (z₂ : Vv v₂) (z₀₁ : E01.Rt z₀ z₁) (z₁₂ : E12.Rt z₁ z₂) (z₀₂ : E02.Rt z₀ z₂)
           (zᵀ : Aᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂)
           (r₀ : aff (σ ⊙ᵉ v₀) (γv v₀) ≡ z₀) (r₁ : aff (σ ⊙ᵉ v₁) (γv v₁) ≡ z₁) (r₂ : aff (σ ⊙ᵉ v₂) (γv v₂) ≡ z₂)
           (r₀₁ : PathOver2 E01.Rt r₀ r₁ E01.at z₀₁) (r₁₂ : PathOver2 E12.Rt r₁ r₂ E12.at z₁₂) (r₀₂ : PathOver2 E02.Rt r₀ r₂ E02.at z₀₂)
         → PO3 Aᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ (sndᵉ a σ s γ) zᵀ
         → (c₀ : Cv v₀ z₀ r₀) (c₁ : Cv v₁ z₁ r₁) (c₂ : Cv v₂ z₂ r₂)
         → E01.Ct z₀ z₁ z₀₁ r₀ r₁ r₀₁ c₀ c₁ → E12.Ct z₁ z₂ z₁₂ r₁ r₂ r₁₂ c₁ c₂ → E02.Ct z₀ z₂ z₀₂ r₀ r₂ r₀₂ c₀ c₂ → Set
      Cᵀ z₀ z₁ z₂ z₀₁ z₁₂ z₀₂ zᵀ r₀ r₁ r₂ r₀₁ r₁₂ r₀₂ rᵀ c₀ c₁ c₂ c₀₁ c₁₂ c₀₂ =
        sndᵉ C σ ((s , qZ) , rZ) ((γ , zᵀ) , coeᶠ (symᶠ (PF2s-unf Γ A a σ s qZ γ zᵀ rZ)) (coeᶠ (symᶠ unfP) rᵀ))
             ((tt , (c₀ , (c₁ , (c₂ , tt)))) , ((c₀₁ , (c₀₂ , tt)) , ((c₁₂ , tt) , (tt , tt))))
        where
          qZ = (tt , (z₀ , (z₁ , (z₂ , tt)))) , ((z₀₁ , (z₀₂ , tt)) , ((z₁₂ , tt) , (tt , tt)))
          rZ = (tt , (r₀ , (r₁ , (r₂ , tt)))) ,
               ((coeᶠ (symᶠ (E01.cvq r₀ r₁ z₀₁)) r₀₁ , (coeᶠ (symᶠ (E02.cvq r₀ r₂ z₀₂)) r₀₂ , tt)) ,
                ((coeᶠ (symᶠ (E12.cvq r₁ r₂ z₁₂)) r₁₂ , tt) , (tt , tt)))
          unfP = ap3ᶠ (λ k₀₁ k₁₂ k₀₂ → PO3 Aᵀ r₀ r₁ r₂ k₀₁ k₁₂ k₀₂ (sndᵉ a σ s γ) zᵀ)
                      (coe-sym (E01.cvq r₀ r₁ z₀₁) r₀₁) (coe-sym (E12.cvq r₁ r₂ z₁₂) r₁₂) (coe-sym (E02.cvq r₀ r₂ z₀₂) r₀₂)
    
      -- The actual data.
      g₀ = fst (snd (fst r))
      g₁ = fst (snd (snd (fst r)))
      g₂ = fst (snd (snd (snd (fst r))))
      z01 = fst (fst (snd q))
      z12 = fst (fst (snd (snd q)))
      z02 = fst (snd (fst (snd q)))
      Re01 = fst (fst (snd r))
      Re12 = fst (fst (snd (snd r)))
      Re02 = fst (snd (fst (snd r)))
      cv01 = coeᶠ (E01.cvq g₀ g₁ z01) Re01
      cv12 = coeᶠ (E12.cvq g₁ g₂ z12) Re12
      cv02 = coeᶠ (E02.cvq g₀ g₂ z02) Re02
      p' = coeᶠ (PF2s-unf Γ A a σ s q γ y r) p
      bd = dsk ₑ2 Γ''₀ C₀ J₀ σ c

      -- The base point: a's labels, the reflexive diagram, J₀'s boundary there.
      aT = sndᵉ a σ s γ
      dk = dsk ₑ2 Γ₀ A₀ a₀ σ s
      rD = reflD ₑ2 Γ₀ A₀ a₀ σ s
      bd⁰ = dsk ₑ2 Γ''₀ C₀ J₀ σ ((s , dk) , rD)
      ya₀ = aff (σ ⊙ᵉ v₀) (γv v₀)
      ya₁ = aff (σ ⊙ᵉ v₁) (γv v₁)
      ya₂ = aff (σ ⊙ᵉ v₂) (γv v₂)
      dm₀ = Dm (σ ⊙ᵉ v₀) (γv v₀)
      dm₁ = Dm (σ ⊙ᵉ v₁) (γv v₁)
      dm₂ = Dm (σ ⊙ᵉ v₂) (γv v₂)

      -- The edge bases: dυ coerced along ct-ty.
      d01 : E01.Ct ya₀ ya₁ E01.at refl refl refl dm₀ dm₁
      d01 = coeᶠ (ct-ty CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) (E01.RDat w₁) E01.R E01.hd E01.aυ E01.Cυ) E01.dυ
      d12 : E12.Ct ya₁ ya₂ E12.at refl refl refl dm₁ dm₂
      d12 = coeᶠ (ct-ty CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) (E12.RDat w₁) E12.R E12.hd E12.aυ E12.Cυ) E12.dυ
      d02 : E02.Ct ya₀ ya₂ E02.at refl refl refl dm₀ dm₂
      d02 = coeᶠ (ct-ty CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) (E02.RDat w₁) E02.R E02.hd E02.aυ E02.Cυ) E02.dυ
      h01 : CoeOf d01 E01.dυ
      h01 = c-co _ E01.dυ
      h12 : CoeOf d12 E12.dυ
      h12 = c-co _ E12.dυ
      h02 : CoeOf d02 E02.dυ
      h02 = c-co _ E02.dυ

      -- reflD's edge components are coercions of refl at a's edge labels.
      u01⁰ = fst (fst (snd rD))
      u12⁰ = fst (fst (snd (snd rD)))
      u02⁰ = fst (snd (fst (snd rD)))
      cu01 : CoeOf u01⁰ (refl {x = E01.aυ})
      cu01 = c-∘ (c-co _ _) (crefl ₑ1 Γ₀ A₀ a₀ σ s e01)
      cu12 : CoeOf u12⁰ (refl {x = E12.aυ})
      cu12 = c-∘ (c-co _ _) (crefl ₑ1 Γ₀ A₀ a₀ σ s e12)
      cu02 : CoeOf u02⁰ (refl {x = E02.aυ})
      cu02 = c-∘ (c-co _ _) (crefl ₑ1 Γ₀ A₀ a₀ σ s e02)
      cat01 : CoeOf (refl {x = E01.aυ}) (refl {x = E01.at})
      cat01 = c-rf (c-inv (c-co (apᶠ E01.R (symᶠ E01.hd)) E01.aυ))
      cat12 : CoeOf (refl {x = E12.aυ}) (refl {x = E12.at})
      cat12 = c-rf (c-inv (c-co (apᶠ E12.R (symᶠ E12.hd)) E12.aυ))
      cat02 : CoeOf (refl {x = E02.aυ}) (refl {x = E02.at})
      cat02 = c-rf (c-inv (c-co (apᶠ E02.R (symᶠ E02.hd)) E02.aυ))

      -- They equal Cᵀ's base edge components.
      eu01 : u01⁰ ≡ᶠ coeᶠ (symᶠ (E01.cvq refl refl E01.at)) (refl {x = E01.at})
      eu01 = c-same cu01 (c-∘ (c-co (symᶠ (E01.cvq refl refl E01.at)) refl) (c-inv cat01))
      eu12 : u12⁰ ≡ᶠ coeᶠ (symᶠ (E12.cvq refl refl E12.at)) (refl {x = E12.at})
      eu12 = c-same cu12 (c-∘ (c-co (symᶠ (E12.cvq refl refl E12.at)) refl) (c-inv cat12))
      eu02 : u02⁰ ≡ᶠ coeᶠ (symᶠ (E02.cvq refl refl E02.at)) (refl {x = E02.at})
      eu02 = c-same cu02 (c-∘ (c-co (symᶠ (E02.cvq refl refl E02.at)) refl) (c-inv cat02))

      -- The reflD boundary's edges are coercions of the edge bases dυ.
      cb01 : CoeOf (fst (fst (snd bd⁰))) E01.dυ
      cb01 = c-∘ (c-co _ _) (jrr CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) (E01.RDat w₁) E01.R E01.hd E01.aυ E01.Cυ E01.dυ
                                 reflᶠ reflᶠ (fst (snd (fst rD))) (fst (snd (snd (fst rD)))) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
                                 (c-co _ _) u01⁰ cu01)
      cb12 : CoeOf (fst (fst (snd (snd bd⁰)))) E12.dυ
      cb12 = c-∘ (c-co _ _) (jrr CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) (E12.RDat w₁) E12.R E12.hd E12.aυ E12.Cυ E12.dυ
                                 reflᶠ reflᶠ (fst (snd (snd (fst rD)))) (fst (snd (snd (snd (fst rD))))) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
                                 (c-co _ _) u12⁰ cu12)
      cb02 : CoeOf (fst (snd (fst (snd bd⁰)))) E02.dυ
      cb02 = c-∘ (c-co _ _) (jrr CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) (E02.RDat w₁) E02.R E02.hd E02.aυ E02.Cυ E02.dυ
                                 reflᶠ reflᶠ (fst (snd (fst rD))) (fst (snd (snd (snd (fst rD))))) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
                                 (c-co _ _) u02⁰ cu02)

      -- cong-tri at reflD: the type of b against Cᵀ at the base.
      Pl⁰ = λ u v w → PF2s Γ A a σ s dk γ aT (fst rD , ((u , (w , tt)) , ((v , tt) , (tt , tt))))
      B01⁰ = λ u → E01.Cυ (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) ya₀) (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₁) ya₁) E01.at
                          (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) ya₀ refl) (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₁) ya₁ refl) u
                          (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) ya₀ refl dm₀) (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₁) ya₁ refl dm₁)
      B12⁰ = λ u → E12.Cυ (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) ya₁) (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₁) ya₂) E12.at
                          (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) ya₁ refl) (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₁) ya₂ refl) u
                          (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) ya₁ refl dm₁) (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₁) ya₂ refl dm₂)
      B02⁰ = λ u → E02.Cυ (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) ya₀) (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₁) ya₂) E02.at
                          (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) ya₀ refl) (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₁) ya₂ refl) u
                          (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) ya₀ refl dm₀) (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₁) ya₂ refl dm₂)
      G⁰ = λ u v w pp bb kk hh → sndᵉ C σ ((s , dk) , (fst rD , ((u , (w , tt)) , ((v , tt) , (tt , tt))))) ((γ , aT) , pp)
                                     (fst bd⁰ , ((bb , (hh , tt)) , ((kk , tt) , (tt , tt))))

      z₀ = fst (snd (fst q))
      z₁ = fst (snd (snd (fst q)))
      z₂ = fst (snd (snd (snd (fst q))))

      module B (b : JM.B₀ ₑ2 Γ A a C J₀ σ s γ) where

        dᵀᵗ : Cᵀ ya₀ ya₁ ya₂ E01.at E12.at E02.at aT refl refl refl refl refl refl refl dm₀ dm₁ dm₂ d01 d12 d02
        dᵀᵗ = coeᶠ (cong-tri Pl⁰ B01⁰ B12⁰ B02⁰ G⁰ eu01 eu12 eu02 (c-∘ (c-∘ (c-co _ _) (c-co _ refl)) (c-inv (c-co _ refl)))
                           (c-∘ h01 (c-inv cb01)) (c-∘ h12 (c-inv cb12)) (c-∘ h02 (c-inv cb02)))
                  b

        -- Opaque, so that closed instances do not normalise the coercion.
        opaque
          dᵀ : Cᵀ ya₀ ya₁ ya₂ E01.at E12.at E02.at aT refl refl refl refl refl refl refl dm₀ dm₁ dm₂ d01 d12 d02
          dᵀ = dᵀᵗ
          dᵀ-c : CoeOf dᵀ b
          dᵀ-c = c-co _ b

        JTpre = JT Aᵀ (sndᵉ a σ s γ) (Cv v₀) (Cv v₁) (Cv v₂) E01.Ct E12.Ct E02.Ct Cᵀ dᵀ g₀ g₁ g₂ cv01 cv12 cv02 p'
    
        k01 : CoeOf (fst (fst (snd bd))) (JR E01.Rt E01.at (Cv v₀) (Cv v₁) E01.Ct d01 g₀ g₁ cv01)
        k01 = c-∘ (c-co _ _) (jrdl CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) (E01.RDat w₁) E01.R E01.hd E01.aυ E01.Cυ E01.dυ d01 h01 g₀ g₁ Re01)
        k12 : CoeOf (fst (fst (snd (snd bd)))) (JR E12.Rt E12.at (Cv v₁) (Cv v₂) E12.Ct d12 g₁ g₂ cv12)
        k12 = c-∘ (c-co _ _) (jrdl CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) (E12.RDat w₁) E12.R E12.hd E12.aυ E12.Cυ E12.dυ d12 h12 g₁ g₂ Re12)
        k02 : CoeOf (fst (snd (fst (snd bd)))) (JR E02.Rt E02.at (Cv v₀) (Cv v₂) E02.Ct d02 g₀ g₂ cv02)
        k02 = c-∘ (c-co _ _) (jrdl CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) (E02.RDat w₁) E02.R E02.hd E02.aυ E02.Cυ E02.dυ d02 h02 g₀ g₂ Re02)
    
        -- The final coercion: the edge P-components and the triangle path-over
        -- back from the triangle's form, and the boundary edges by jrdl.
        VT = snd (fst bd)
        Jv₀ = Jstd (Cv v₀) (Dm (σ ⊙ᵉ v₀) (γv v₀)) g₀
        Jv₁ = Jstd (Cv v₁) (Dm (σ ⊙ᵉ v₁) (γv v₁)) g₁
        Jv₂ = Jstd (Cv v₂) (Dm (σ ⊙ᵉ v₂) (γv v₂)) g₂
        B₀₁ = λ u → E01.Cυ (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) z₀) (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₁) z₁) z01
                           (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) z₀ g₀) (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₁) z₁ g₁) u
                           (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₀) z₀ g₀ Jv₀) (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E01.RDat w₁) z₁ g₁ Jv₁)
        B₁₂ = λ u → E12.Cυ (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) z₁) (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₁) z₂) z12
                           (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) z₁ g₁) (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₁) z₂ g₂) u
                           (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₀) z₁ g₁ Jv₁) (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E12.RDat w₁) z₂ g₂ Jv₂)
        B₀₂ = λ u → E02.Cυ (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) z₀) (rV CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₁) z₂) z02
                           (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) z₀ g₀) (rP CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₁) z₂ g₂) u
                           (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₀) z₀ g₀ Jv₀) (rC CLf (sndᵉ Av) aff (sndᵉ C₀₀) Dm (E02.RDat w₁) z₂ g₂ Jv₂)
        Pl = λ u v w → PF2s Γ A a σ s q γ y (fst r , ((u , (w , tt)) , ((v , tt) , (tt , tt))))
        G = λ u v w pp b k h → sndᵉ C σ ((s , q) , (fst r , ((u , (w , tt)) , ((v , tt) , (tt , tt))))) ((γ , y) , pp)
                                      ((tt , VT) , ((b , (h , tt)) , ((k , tt) , (tt , tt))))
    
        Jlab2ᵗ : sndᵉ C σ c x bd
        Jlab2ᵗ = coeᶠ (cong-tri Pl B₀₁ B₁₂ B₀₂ G (coe-sym′ (E01.cvq g₀ g₁ z01) Re01) (coe-sym′ (E12.cvq g₁ g₂ z12) Re12)
                               (coe-sym′ (E02.cvq g₀ g₂ z02) Re02)
                               (c-∘ (c-inv (c-co (PF2s-unf Γ A a σ s q γ y r) p)) (c-inv (c-∘ (c-co _ _) (c-co _ p')))) k01 k12 k02)
                     JTpre

        opaque
          Jlab2 : sndᵉ C σ c x bd
          Jlab2 = Jlab2ᵗ
          Jlab2-c : CoeOf Jlab2 JTpre
          Jlab2-c = c-co _ JTpre

        -- At data that is a coercion of the base data, Jlab2 is a coercion of b.
        pre-β : z₀ ≡ᶠ ya₀ → z₁ ≡ᶠ ya₁ → z₂ ≡ᶠ ya₂ → CoeOf z01 E01.at → CoeOf z12 E12.at → CoeOf z02 E02.at → CoeOf y aT
              → CoeOf g₀ (refl {x = ya₀}) → CoeOf g₁ (refl {x = ya₁}) → CoeOf g₂ (refl {x = ya₂})
              → CoeOf cv01 (refl {x = E01.at}) → CoeOf cv12 (refl {x = E12.at}) → CoeOf cv02 (refl {x = E02.at})
              → CoeOf p' (refl {x = aT}) → CoeOf Jlab2 b
        pre-β e₀ e₁ e₂ c01 c12 c02 cT cg₀ cg₁ cg₂ cr01 cr12 cr02 cp =
          c-∘ Jlab2-c
              (c-∘ (JT-c Aᵀ {a₁ = ya₀} {ya₁} {ya₂} {E01.at} {E12.at} {E02.at} aT (Cv v₀) (Cv v₁) (Cv v₂) E01.Ct E12.Ct E02.Ct Cᵀ
                         {dm₀} {dm₁} {dm₂} {d01} {d12} {d02} dᵀ {z₀} {z₁} {z₂} e₀ e₁ e₂ {z01} {z12} {z02} c01 c12 c02 {y} cT
                         g₀ g₁ g₂ cg₀ cg₁ cg₂ cv01 cv12 cv02 cr01 cr12 cr02 p' cp)
                   dᵀ-c)

    -- At the reflD closure (the reflV point), Jlab2 is a coercion of b.
    Jlab2-β : (σ : Thᵉ ₑ3 (suc d)) (s : CS ₑ2 Γ₀ σ) (γ : LvlR.CL (sndᵉ Γ) σ s) (b : JM.B₀ ₑ2 Γ A a C J₀ σ s γ)
              {r : DSk ₑ2 (ext ₑ2 Γ₀ A₀) (P ₑ2 Γ₀ A₀ a₀) σ (s , dsk ₑ2 Γ₀ A₀ a₀ σ s)} → r ≡ᶠ reflD ₑ2 Γ₀ A₀ a₀ σ s
            → {p : Plab ₑ2 Γ A a σ (s , dsk ₑ2 Γ₀ A₀ a₀ σ s) (γ , sndᵉ a σ s γ) r} → CoeOf p (refl {x = sndᵉ a σ s γ})
            → CoeOf (At.B.Jlab2 σ ((s , dsk ₑ2 Γ₀ A₀ a₀ σ s) , r) ((γ , sndᵉ a σ s γ) , p) b) b
    Jlab2-β σ s γ b reflᶠ {p} ep =
      M.B.pre-β b reflᶠ reflᶠ reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
                (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
                (c-∘ (c-co _ M.u01⁰) (c-∘ M.cu01 M.cat01)) (c-∘ (c-co _ M.u12⁰) (c-∘ M.cu12 M.cat12))
                (c-∘ (c-co _ M.u02⁰) (c-∘ M.cu02 M.cat02))
                (c-∘ (c-co _ p) ep)
      where
        module M = At σ ((s , dsk ₑ2 Γ₀ A₀ a₀ σ s) , reflD ₑ2 Γ₀ A₀ a₀ σ s) ((γ , sndᵉ a σ s γ) , p)
