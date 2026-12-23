{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The type of arrows H in the simplicial model, over the object type: its
-- labels at vertices, edges, triangles, and faces of higher dimension.
--
-- H (the letter tower) lives over pairs of objects, ℍ = 𝕆 × 𝕆 with
-- 𝕆 = ε ▷ O, where O is the nerve of Nerve.Base for the data (X, g, gc,
-- cmp).  K counts levels: the label at level k sits at a face of dimension
-- k.  At an edge the label is the naturality relation's, at a triangle the
-- ternary relation's, so that the model can be compared with both
-- (Model.Triangle).
--
-- Data (module Lt and its submodules):
--   Hv, mv          a graph with composition at every vertex;
--   S, Sm           at every edge σ, a NatI package along the edge's own
--                   map g σ ν₁' (letter relation, closure);
--   cmp             at every 2-face σ, the moved 02 map equals the
--                   composite of the moved 01 and 12 maps (outer, as
--                   functions; reflᶠ at closed faces of a chain),
--                   Nerve.Base.Mv.CmpTy;
--   Tl, Tlm         at every 2-face σ, HomT's ternary relation and its
--                   closure over σ's package (TlTy, TlmTy);
--   Hi              above dimension 2, any label families over the lower
--                   tower (H as data); jext builds them by J from data at
--                   canonical object closures.
--
-- The labels:
--   L0              vertices: Hv;
--   L1              edges: NatI's homN at the edge's (g σ ν₁', S σ, Sm σ);
--   L2              2-faces: HomT's homT at σ's package (each edge's
--                   package moved to σ's vertices, Nerve.Coercions), the
--                   object paths moved likewise (P01, P12, P02), the
--                   nerve's triangle labels (TriO at P01, P12, P02 on the
--                   nose, the hybrid nerve; conv is the identity), and
--                   the boundary's edge letters by coeE/coeC;
--   Hi j            dimension 3 + j.
--
-- Every coercion is the identity at reflexive arguments, so at closed
-- faces L1 is NatI's homN and L2 NatTri's homT on the nose.
------------------------------------------------------------------------

module Cayley.Comparison.Model.Letters.Base where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᶠ_ ; symᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc)
open import Cayley.Comparison.Model.OuterTransport using (symᵉ ; trᵉ)
open import Cayley.Comparison.Model.OuterSigma using (ttᵉ ; _,ᵉ_ ; sndᵉ)
open import Cayley.Comparison.Model.Contexts
open import Cayley.Comparison.Model.Terms using (ε ; ext)
open import Cayley.Comparison.Model.SectionMaps using (prod)
open import Cayley.Comparison.Model.Uniqueness.Statement using (ν₀)
open import Cayley.Comparison.Model.Nerve.Base
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions

open NvIx public

module Lt {d : ℕᵉ} (X : Thᵉ ₑ1 (suc d) → Set)
          (g : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (v : Thᵉ ₑ1 (suc m)) → X (σ ⊙ᵉ ν₀ m) → X (σ ⊙ᵉ v))
          (gc : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d)) (τ : Thᵉ (suc l) (suc m)) (v : Thᵉ ₑ1 (suc l))
                (x : X (σ ⊙ᵉ ν₀ m))
              → trᵉ X (symᵉ (⊙ᵉ-assoc σ τ v)) (g σ (τ ⊙ᵉ v) x)
                ≡ᶠ g (σ ⊙ᵉ τ) v (trᵉ X (symᵉ (⊙ᵉ-assoc σ τ (ν₀ l))) (g σ (τ ⊙ᵉ ν₀ l) x)))
          (Hv : (v : Thᵉ ₑ1 (suc d)) → X v → X v → Set)
          (mv : (v : Thᵉ ₑ1 (suc d)) (a b c : X v) → Hv v b c → Hv v a b → Hv v a c)
          (S : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Rel X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁'))
          (Sm : (σ : Thᵉ ₑ2 (suc d)) → Pkg.Clo X Hv mv (σ ⊙ᵉ ν₀ ₑ1) (σ ⊙ᵉ ν₁') (g σ ν₁') (S σ))
          (cmp : Mv.CmpTy X g) where

  open Nerve X g gc cmp
  open Mv X g public
  module P = Pkg X Hv mv

  𝕆 : (K : ℕᵉ) → CTw K d
  𝕆 K = ext K (ε K) (O K)

  ℍ : (K : ℕᵉ) → CTw K d
  ℍ K = prod K (𝕆 K) (𝕆 K)

  ----------------------------------------------------------------------
  -- Label families above dimension 2, by J from canonical object closures
  -- ((φ a , φ b), fibre paths refl).

  HiTy : SSet₁
  HiTy = (j : ℕᵉ) (Y : DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))) (σ : Thᵉ (suc (suc (suc (suc j)))) (suc d))
         (c : CS (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) σ) → LvlR.CL (sndᵉ (ℍ (suc (suc (suc (suc j)))))) σ c
       → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) Y σ c → Set

  module _ (F : (j : ℕᵉ) (Y : DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))) (σ : Thᵉ (suc (suc (suc (suc j)))) (suc d))
                (a b : X (σ ⊙ᵉ ν₀ (suc (suc (suc j)))))
              → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) Y σ
                    ((tt , φ (suc (suc (suc j))) σ tt a) , (tt , φ (suc (suc (suc j))) σ tt b)) → Set) where

    jJ : (j : ℕᵉ) (Y : DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))) (σ : Thᵉ (suc (suc (suc (suc j)))) (suc d))
         (qa : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) σ tt) (a : X (σ ⊙ᵉ ν₀ (suc (suc (suc j)))))
       → φ (suc (suc (suc j))) σ tt a ≡ qa
       → (qb : DSk (suc (suc (suc j))) (ε (suc (suc (suc j)))) (O (suc (suc (suc j)))) σ tt) (b : X (σ ⊙ᵉ ν₀ (suc (suc (suc j)))))
       → φ (suc (suc (suc j))) σ tt b ≡ qb
       → DSk (suc (suc (suc j))) (ℍ (suc (suc (suc j)))) Y σ ((tt , qa) , (tt , qb)) → Set
    jJ j Y σ .(φ (suc (suc (suc j))) σ tt a) a refl .(φ (suc (suc (suc j))) σ tt b) b refl r = F j Y σ a b r

    jext : HiTy
    jext j Y σ c l r = jJ j Y σ (snd (fst c)) (fst (snd (fst l))) (snd (snd (fst l))) (snd (snd c)) (fst (snd (snd l))) (snd (snd (snd l))) r

  ----------------------------------------------------------------------
  -- Vertices and edges.

  L0 : (σ : Thᵉ ₑ1 (suc d)) (c : CS zero (ℍ zero) σ) → LvlR.CL (sndᵉ (ℍ ₑ1)) σ c → DSk zero (ℍ zero) ttᵉ σ c → Set
  L0 σ c l r = Hv σ (snd (fst l)) (snd (snd l))

  H1 : DTw ₑ1 (ℍ ₑ1)
  H1 = ttᵉ ,ᵉ L0

  L1 : (σ : Thᵉ ₑ2 (suc d)) (c : CS ₑ1 (ℍ ₑ1) σ) → LvlR.CL (sndᵉ (ℍ ₑ2)) σ c → DSk ₑ1 (ℍ ₑ1) H1 σ c → Set
  L1 σ c l r = NatI.homN (g σ ν₁') (Hv (σ ⊙ᵉ ν₀ ₑ1)) (Hv (σ ⊙ᵉ ν₁')) (mv _) (mv _) (S σ) (Sm σ)
                         (snd (fst l)) (snd (snd l)) (fst (snd r)) (fst (snd (snd r)))

  H2 : DTw ₑ2 (ℍ ₑ2)
  H2 = H1 ,ᵉ L1

  ----------------------------------------------------------------------
  -- The package of a 2-face σ: its edges' packages moved to σ's vertices.

  -- (a₀, a₁, ισ: Nerve.Base.Mv.)

  Sσ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → P.Rel (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)) (σ ⊙ᵉ (e ⊙ᵉ ν₁')) (ισ σ e)
  Sσ σ e = P.trS (a₀ σ e) (a₁ σ e) (g (σ ⊙ᵉ e) ν₁') (S (σ ⊙ᵉ e))

  Smσ : (σ : Thᵉ ₑ3 (suc d)) (e : Thᵉ ₑ2 ₑ3) → P.Clo (σ ⊙ᵉ (e ⊙ᵉ ν₀ ₑ1)) (σ ⊙ᵉ (e ⊙ᵉ ν₁')) (ισ σ e) (Sσ σ e)
  Smσ σ e = P.trSm (a₀ σ e) (a₁ σ e) (g (σ ⊙ᵉ e) ν₁') (S (σ ⊙ᵉ e)) (Sm (σ ⊙ᵉ e))

  -- (ι₁₃, the composite of the 01- and 12-maps, and CmpTy: Nerve.Base.Mv.)

  -- The object closure's vertex values and edge paths at σ, moved to σ.
  module _ (σ : Thᵉ ₑ3 (suc d)) (sε : CS ₑ2 (ε ₑ2) σ) where

    x₀ x₁ x₂ : DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε → _
    x₀ q = fst (snd (fst q))
    x₁ q = fst (snd (snd (fst q)))
    x₂ q = fst (snd (snd (snd (fst q))))

    P01 : (q : DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε) → ισ σ e01 (x₀ q) ≡ x₁ q
    P01 q = P.trp (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (fst (fst (snd q)))

    P12 : (q : DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε) → ισ σ e12 (x₁ q) ≡ x₂ q
    P12 q = P.trp (a₀ σ e12) (a₁ σ e12) (g (σ ⊙ᵉ e12) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (fst (fst (snd (snd q))))

    P02' : (q : DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε) → ισ σ e02 (x₀ q) ≡ x₂ q
    P02' q = P.trp (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (fst (snd (fst (snd q))))

  module Lt1 where

    S₁₃ : (σ : Thᵉ ₑ3 (suc d)) → P.Rel (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) (ι₁₃ σ)
    S₁₃ σ = P.trSc (cmp σ) (Sσ σ e02)

    Sm₁₃ : (σ : Thᵉ ₑ3 (suc d)) → P.Clo (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)) (σ ⊙ᵉ (e12 ⊙ᵉ ν₁')) (ι₁₃ σ) (S₁₃ σ)
    Sm₁₃ σ = P.trSmc (cmp σ) (Sσ σ e02) (Smσ σ e02)

    P02 : (σ : Thᵉ ₑ3 (suc d)) (sε : CS ₑ2 (ε ₑ2) σ) (q : DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε) → ι₁₃ σ (x₀ σ sε q) ≡ x₂ σ sε q
    P02 σ sε q = P.trpc (cmp σ) (P02' σ sε q)

    -- The nerve's triangle label is NatTri's TriO at P01, P12, P02 on the
    -- nose (Nerve.Base); base is its canonical label (the nerve's baseG),
    -- convJ reads a fibre as a TriO by J, and conv is the identity.
    module _ (σ : Thᵉ ₑ3 (suc d)) (sε : CS ₑ2 (ε ₑ2) σ) where
      open ObjT (ισ σ e01) (ισ σ e12)

      base : (a : X (σ ⊙ᵉ ν₀ ₑ2)) → TriO (P01 σ sε (φ ₑ2 σ sε a)) (P12 σ sε (φ ₑ2 σ sε a)) (P02 σ sε (φ ₑ2 σ sε a))
      base a = baseG σ _ _ _ _ _ _ (edgeP σ e01 a) (edgeP σ e12 a) (edgeP σ e02 a)

      conv : (q : DSk ₑ2 (ε ₑ2) (O ₑ2) σ sε) → Lab ₑ2 σ sε tt q → TriO (P01 σ sε q) (P12 σ sε q) (P02 σ sε q)
      conv q la = la

    TlTy : SSet₁
    TlTy = (σ : Thᵉ ₑ3 (suc d)) (a b : X (σ ⊙ᵉ (e01 ⊙ᵉ ν₀ ₑ1)))
         → Tri (Sσ σ e01 a b) (Sσ σ e12 (ισ σ e01 a) (ισ σ e01 b)) (S₁₃ σ a b)

    TlmTyσ : TlTy → SSet
    TlmTyσ Tl = (σ : Thᵉ ₑ3 (suc d)) → TlmTy (ισ σ e01) (ισ σ e12) (Hv _) (Hv _) (Hv _) (mv _) (mv _) (mv _)
                                              (Sσ σ e01) (Smσ σ e01) (Sσ σ e12) (Smσ σ e12) (S₁₃ σ) (Sm₁₃ σ) (Tl σ)

    module Lt2 (Tl : TlTy) (Tlm : TlmTyσ Tl) (Hi : HiTy) where

      module HT (σ : Thᵉ ₑ3 (suc d)) =
        HomT (ισ σ e01) (ισ σ e12) (Hv _) (Hv _) (Hv _) (mv _) (mv _) (mv _)
             (Sσ σ e01) (Smσ σ e01) (Sσ σ e12) (Smσ σ e12) (S₁₃ σ) (Sm₁₃ σ) (Tl σ) (Tlm σ)

      ------------------------------------------------------------------
      -- The triangle label.

      L2 : (σ : Thᵉ ₑ3 (suc d)) (c : CS ₑ2 (ℍ ₑ2) σ) → LvlR.CL (sndᵉ (ℍ ₑ3)) σ c → DSk ₑ2 (ℍ ₑ2) H2 σ c → Set
      L2 σ c l r = HT.homT σ (P01 σ sa qa) (P12 σ sa qa) (P02 σ sa qa) (conv σ sa qa (snd (fst l)))
                             (P01 σ sb qb) (P12 σ sb qb) (P02 σ sb qb) (conv σ sb qb (snd (snd l))) u₀ u₁ u₂ h01 h12 h02
        where
          sa = fst (fst c)
          qa = snd (fst c)
          sb = fst (snd c)
          qb = snd (snd c)
          u₀ = fst (snd (fst r))
          u₁ = fst (snd (snd (fst r)))
          u₂ = fst (snd (snd (snd (fst r))))
          h01 = P.coeE (a₀ σ e01) (a₁ σ e01) (g (σ ⊙ᵉ e01) ν₁') (S (σ ⊙ᵉ e01)) (Sm (σ ⊙ᵉ e01))
                       (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                       _ _ (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (fst (fst (snd r)))
          h12 = P.coeE (a₀ σ e12) (a₁ σ e12) (g (σ ⊙ᵉ e12) ν₁') (S (σ ⊙ᵉ e12)) (Sm (σ ⊙ᵉ e12))
                       (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                       _ _ (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (fst (fst (snd (snd r))))
          h02 = P.coeC (cmp σ) (Sσ σ e02) (Smσ σ e02) _ _
                  (P.coeE (a₀ σ e02) (a₁ σ e02) (g (σ ⊙ᵉ e02) ν₁') (S (σ ⊙ᵉ e02)) (Sm (σ ⊙ᵉ e02))
                          (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _)) (symᶠ (trG-cst X _ _ _ _ _))
                          _ _ (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (symᶠ (trG-H X Hv mv _ _ _ _ _ _ _)) (fst (snd (fst (snd r)))))

      ------------------------------------------------------------------
      -- The tower.

      H3 : DTw ₑ3 (ℍ ₑ3)
      H3 = H2 ,ᵉ L2

      Hhi : (j : ℕᵉ) → DTw (suc (suc (suc j))) (ℍ (suc (suc (suc j))))
      Hhi zero    = H3
      Hhi (suc j) = Hhi j ,ᵉ Hi j (Hhi j)

      H : (K : ℕᵉ) → DTw K (ℍ K)
      H zero                = ttᵉ
      H (suc zero)          = H1
      H (suc (suc zero))    = H2
      H (suc (suc (suc j))) = Hhi j
