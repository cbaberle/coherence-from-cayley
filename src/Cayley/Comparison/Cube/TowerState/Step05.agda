{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The data of the cube's three tetrahedra one cell up, and the two transfers
-- of triangles and the three tetrahedra that they give.
--
-- This is Step03 for all three chains at once.
--
-- The three chains, with base face, faces through the apex, and third face:
--
--   chain 1   (L, c, T, T′): base T_c = (c, T, T′), apex faces (L, c, T),
--             (L, c, T′), third face T_L = (L, T, T′);
--   chain 3   (L, U, U′, T′): base Xn = (U, U′, T′), apex faces (L, U, U′),
--             (L, U′, T′), third face (L, U, T′);
--   chain 2   (L, U, T, T′): base T_U = (U, T, T′), apex faces (L, U, T) and
--             (L, U, T′) (chain 3's third face, through the map br), third
--             face T_L.
--
-- One cell up, the data of each chain are the fibres over its tetrahedron,
-- as the parameters of Step03.RelTet, with the given edges κ, e₂, e₃ at L
-- and the labels of the apex faces.  The base and third labels of chains 1
-- and 2 depend on N_θ's cell relation n; nothing else does, since no other
-- face contains both T and T′.  The maps toB (from a naturality triangle to
-- a label of the model's base face) and fromY (from a label of the third
-- face to a naturality triangle) are part of the data.
--
--   Fib N TBc TBU TL
--                 all of it, as a record over the cell relations N and
--                 NatTri's cell labels (TetCell opens it);
--   luT, luT-tet  chain 3's third face (L, U, T′) and its tetrahedron
--                 (RelTet.third, RelTet.tet; no n);
--   P1, P2        TowerState.Step03.Read.P at chains 1 and 2:
--                 T_c(n) → T_L(n) and T_U(n) → T_L(n), chain 2 with the apex
--                 label br luT;
--   CellTet n tc tu tl
--                 the three cell-level tetrahedra over the given faces,
--                 the third faces of chains 1 and 2 read as tl;
--   cellTet       CellTet n tc tu (P1 n tc), given that the two chains'
--                 transfers agree on the shared face (L, T, T′):
--                 P2 n tu ≡ P1 n tc (the agreement hypothesis).
------------------------------------------------------------------------

module Cayley.Comparison.Cube.TowerState.Step05 where

open import Cayley.Foundations.Prelude
import Cayley.Comparison.Cube.TowerState.Step03 as KP0

record Fib (N : Set) (TBc TBU TL : N → Set) : Set₁ where
  field
    ----------------------------------------------------------------------
    -- chain 1: (L, c, T, T′)
    C₁ : Set
    E₂₁ E₃₁ : C₁ → Set
    LA₁  : (κ : C₁) → E₂₁ κ → Set
    LA'₁ : (κ : C₁) → E₃₁ κ → Set
    LY₁  : N → (κ : C₁) → E₂₁ κ → E₃₁ κ → Set
    LB₁ : N → Set
    LZ₁  : (n : N) (κ : C₁) (e₂ : E₂₁ κ) (e₃ : E₃₁ κ) → LA₁ κ e₂ → LA'₁ κ e₃ → LY₁ n κ e₂ e₃ → LB₁ n → Set
    uc01₁ : isContr C₁
    ucA₁  : isContr (Σ C₁ (λ κ → Σ (E₂₁ κ) (LA₁ κ)))
    ucA'₁ : isContr (Σ C₁ (λ κ → Σ (E₃₁ κ) (LA'₁ κ)))
    ucZ₁  : (n : N) (b : LB₁ n) → isContr (Σ C₁ (λ κ → Σ (E₂₁ κ) (λ e₂ → Σ (E₃₁ κ) (λ e₃ → Σ (LA₁ κ e₂) (λ a →
                 Σ (LA'₁ κ e₃) (λ a' → Σ (LY₁ n κ e₂ e₃) (λ y → LZ₁ n κ e₂ e₃ a a' y b)))))))
    κ₁ : C₁
    e₂₁ : E₂₁ κ₁
    e₃₁ : E₃₁ κ₁
    xB : LA₁ κ₁ e₂₁
    xB' : LA'₁ κ₁ e₃₁
    toB₁ : (n : N) → TBc n → LB₁ n
    fromY₁ : (n : N) → LY₁ n κ₁ e₂₁ e₃₁ → TL n
    ----------------------------------------------------------------------
    -- chain 3: (L, U, U′, T′), its base (U, U′, T′) fixed
    C₃ : Set
    E₂₃ E₃₃ : C₃ → Set
    LA₃  : (κ : C₃) → E₂₃ κ → Set
    LA'₃ : (κ : C₃) → E₃₃ κ → Set
    LY₃  : (κ : C₃) → E₂₃ κ → E₃₃ κ → Set
    LB₃ : Set
    LZ₃  : (κ : C₃) (e₂ : E₂₃ κ) (e₃ : E₃₃ κ) → LA₃ κ e₂ → LA'₃ κ e₃ → LY₃ κ e₂ e₃ → LB₃ → Set
    uc01₃ : isContr C₃
    ucA₃  : isContr (Σ C₃ (λ κ → Σ (E₂₃ κ) (LA₃ κ)))
    ucA'₃ : isContr (Σ C₃ (λ κ → Σ (E₃₃ κ) (LA'₃ κ)))
    ucZ₃  : (b : LB₃) → isContr (Σ C₃ (λ κ → Σ (E₂₃ κ) (λ e₂ → Σ (E₃₃ κ) (λ e₃ → Σ (LA₃ κ e₂) (λ a →
                 Σ (LA'₃ κ e₃) (λ a' → Σ (LY₃ κ e₂ e₃) (λ y → LZ₃ κ e₂ e₃ a a' y b)))))))
    κ₃ : C₃
    e₂₃ : E₂₃ κ₃
    e₃₃ : E₃₃ κ₃
    xD : LA₃ κ₃ e₂₃
    xPr' : LA'₃ κ₃ e₃₃
    bXn : LB₃
    ----------------------------------------------------------------------
    -- chain 2: (L, U, T, T′)
    C₂ : Set
    E₂₂ E₃₂ : C₂ → Set
    LA₂  : (κ : C₂) → E₂₂ κ → Set
    LA'₂ : (κ : C₂) → E₃₂ κ → Set
    LY₂  : N → (κ : C₂) → E₂₂ κ → E₃₂ κ → Set
    LB₂ : N → Set
    LZ₂  : (n : N) (κ : C₂) (e₂ : E₂₂ κ) (e₃ : E₃₂ κ) → LA₂ κ e₂ → LA'₂ κ e₃ → LY₂ n κ e₂ e₃ → LB₂ n → Set
    uc01₂ : isContr C₂
    ucA₂  : isContr (Σ C₂ (λ κ → Σ (E₂₂ κ) (LA₂ κ)))
    ucA'₂ : isContr (Σ C₂ (λ κ → Σ (E₃₂ κ) (LA'₂ κ)))
    ucZ₂  : (n : N) (b : LB₂ n) → isContr (Σ C₂ (λ κ → Σ (E₂₂ κ) (λ e₂ → Σ (E₃₂ κ) (λ e₃ → Σ (LA₂ κ e₂) (λ a →
                 Σ (LA'₂ κ e₃) (λ a' → Σ (LY₂ n κ e₂ e₃) (λ y → LZ₂ n κ e₂ e₃ a a' y b)))))))
    κ₂ : C₂
    e₂₂ : E₂₂ κ₂
    e₃₂ : E₃₂ κ₂
    xPr : LA₂ κ₂ e₂₂
    -- the shared face (L, U, T′): chain 3's third label as chain 2's apex label
    br : LY₃ κ₃ e₂₃ e₃₃ → LA'₂ κ₂ e₃₂
    toB₂ : (n : N) → TBU n → LB₂ n
    fromY₂ : (n : N) → LY₂ n κ₂ e₂₂ e₃₂ → TL n

module TetCell (N : Set) (TBc TBU TL : N → Set) (F : Fib N TBc TBU TL) where

  open Fib F

  ----------------------------------------------------------------------
  -- Chain 3: the apex face (L, U, T′) of chain 2.

  luT : LY₃ κ₃ e₂₃ e₃₃
  luT = KP0.RelTet.third C₃ E₂₃ E₃₃ LA₃ LA'₃ LY₃ LB₃ LZ₃ uc01₃ ucA₃ ucA'₃ ucZ₃ κ₃ e₂₃ e₃₃ xD xPr' bXn

  luT-tet : LZ₃ κ₃ e₂₃ e₃₃ xD xPr' luT bXn
  luT-tet = KP0.RelTet.tet C₃ E₂₃ E₃₃ LA₃ LA'₃ LY₃ LB₃ LZ₃ uc01₃ ucA₃ ucA'₃ ucZ₃ κ₃ e₂₃ e₃₃ xD xPr' bXn

  ----------------------------------------------------------------------
  -- The face transfers (TowerState.Step03.Read.P).

  P1 : (n : N) → TBc n → TL n
  P1 = KP0.Read.P N TBc TL C₁ E₂₁ E₃₁ LA₁ LA'₁ LY₁ LB₁ LZ₁ uc01₁ ucA₁ ucA'₁ ucZ₁ κ₁ e₂₁ e₃₁ xB xB' toB₁ fromY₁

  P2 : (n : N) → TBU n → TL n
  P2 = KP0.Read.P N TBU TL C₂ E₂₂ E₃₂ LA₂ LA'₂ LY₂ LB₂ LZ₂ uc01₂ ucA₂ ucA'₂ ucZ₂ κ₂ e₂₂ e₃₂ xPr (br luT) toB₂ fromY₂

  -- The third labels they read.
  y₁ : (n : N) → TBc n → LY₁ n κ₁ e₂₁ e₃₁
  y₁ n tc = KP0.RelTet.third C₁ E₂₁ E₃₁ LA₁ LA'₁ (LY₁ n) (LB₁ n) (LZ₁ n) uc01₁ ucA₁ ucA'₁ (ucZ₁ n) κ₁ e₂₁ e₃₁ xB xB' (toB₁ n tc)

  y₂ : (n : N) → TBU n → LY₂ n κ₂ e₂₂ e₃₂
  y₂ n tu = KP0.RelTet.third C₂ E₂₂ E₃₂ LA₂ LA'₂ (LY₂ n) (LB₂ n) (LZ₂ n) uc01₂ ucA₂ ucA'₂ (ucZ₂ n) κ₂ e₂₂ e₃₂ xPr (br luT) (toB₂ n tu)

  ----------------------------------------------------------------------
  -- The three cell-level tetrahedra over the given faces, the third
  -- faces of chains 1 and 2 read as tl.

  record CellTet (n : N) (tc : TBc n) (tu : TBU n) (tl : TL n) : Set where
    constructor cellT
    field
      z₁  : Σ (LY₁ n κ₁ e₂₁ e₃₁) (λ y → LZ₁ n κ₁ e₂₁ e₃₁ xB xB' y (toB₁ n tc))
      rd₁ : fromY₁ n (fst z₁) ≡ tl
      z₂  : Σ (LY₂ n κ₂ e₂₂ e₃₂) (λ y → LZ₂ n κ₂ e₂₂ e₃₂ xPr (br luT) y (toB₂ n tu))
      rd₂ : fromY₂ n (fst z₂) ≡ tl
      z₃  : LZ₃ κ₃ e₂₃ e₃₃ xD xPr' luT bXn

  -- Under the agreement on the shared face (L, T, T′), the tetrahedra
  -- over T_L(n) := P1 n tc.
  cellTet : (n : N) (tc : TBc n) (tu : TBU n) → P2 n tu ≡ P1 n tc → CellTet n tc tu (P1 n tc)
  cellTet n tc tu ag =
    cellT (y₁ n tc , KP0.RelTet.tet C₁ E₂₁ E₃₁ LA₁ LA'₁ (LY₁ n) (LB₁ n) (LZ₁ n) uc01₁ ucA₁ ucA'₁ (ucZ₁ n) κ₁ e₂₁ e₃₁ xB xB' (toB₁ n tc))
          refl
          (y₂ n tu , KP0.RelTet.tet C₂ E₂₂ E₃₂ LA₂ LA'₂ (LY₂ n) (LB₂ n) (LZ₂ n) uc01₂ ucA₂ ucA'₂ (ucZ₂ n) κ₂ e₂₂ e₃₂ xPr (br luT) (toB₂ n tu))
          ag
          luT-tet
