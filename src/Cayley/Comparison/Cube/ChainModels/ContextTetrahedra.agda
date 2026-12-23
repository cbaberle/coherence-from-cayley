{-# OPTIONS --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- What the cube uses of a chain model at a context: the points over the
-- tetrahedron and over four of its faces, with their restrictions, and how
-- they extend by a type.
--
-- The later folders work with this small interface instead of the model
-- itself.
--
--   Ch, Ch3        the data of one chain: the points Z over the tetrahedron,
--                  Fb over the base face, Fa and Fa' over two faces through
--                  the apex, and Fy over the third, with the restrictions
--                  rb, ra, ra', and ry; and the data of all three chains;
--   Ext, Ext3      the fibres one extension up: families over each face
--                  type and the restrictions of the fibres;
--   extCh, extCh3  the extended chain: every type the Σ of the old one and
--                  its fibre, every restriction the pair (this is the model
--                  at Γ ▷ A, on the nose);
--   Ch⊤, Ch⊤3      the chains at the empty context.
------------------------------------------------------------------------

module Cayley.Comparison.Cube.ChainModels.ContextTetrahedra where

open import Cayley.Foundations.Prelude

------------------------------------------------------------------------
-- A chain's model data at a context: the sections Z over its 3-face,
-- and their restrictions to the base, the two apex faces and the third
-- face.

record Ch : Set₁ where
  constructor mkCh
  field
    Z Fb Fa Fa' Fy : Set
    rb  : Z → Fb
    ra  : Z → Fa
    ra' : Z → Fa'
    ry  : Z → Fy

record Ch3 : Set₁ where
  constructor mkCh3
  field
    c₁ c₂ c₃ : Ch

------------------------------------------------------------------------
-- The extension interface: the fibres one context extension up.

record Ext (c : Ch) : Set₁ where
  constructor mkExt
  field
    FZ   : Ch.Z c → Set
    FFb  : Ch.Fb c → Set
    FFa  : Ch.Fa c → Set
    FFa' : Ch.Fa' c → Set
    FFy  : Ch.Fy c → Set
    fb   : (z : Ch.Z c) → FZ z → FFb (Ch.rb c z)
    fa   : (z : Ch.Z c) → FZ z → FFa (Ch.ra c z)
    fa'  : (z : Ch.Z c) → FZ z → FFa' (Ch.ra' c z)
    fy   : (z : Ch.Z c) → FZ z → FFy (Ch.ry c z)

record Ext3 (c : Ch3) : Set₁ where
  constructor mkExt3
  field
    e₁ : Ext (Ch3.c₁ c)
    e₂ : Ext (Ch3.c₂ c)
    e₃ : Ext (Ch3.c₃ c)

extCh : (c : Ch) → Ext c → Ch
extCh c e =
  mkCh (Σ (Ch.Z c) (Ext.FZ e)) (Σ (Ch.Fb c) (Ext.FFb e)) (Σ (Ch.Fa c) (Ext.FFa e))
       (Σ (Ch.Fa' c) (Ext.FFa' e)) (Σ (Ch.Fy c) (Ext.FFy e))
       (λ u → Ch.rb c (fst u) , Ext.fb e (fst u) (snd u))
       (λ u → Ch.ra c (fst u) , Ext.fa e (fst u) (snd u))
       (λ u → Ch.ra' c (fst u) , Ext.fa' e (fst u) (snd u))
       (λ u → Ch.ry c (fst u) , Ext.fy e (fst u) (snd u))

extCh3 : (c : Ch3) → Ext3 c → Ch3
extCh3 c e = mkCh3 (extCh (Ch3.c₁ c) (Ext3.e₁ e)) (extCh (Ch3.c₂ c) (Ext3.e₂ e)) (extCh (Ch3.c₃ c) (Ext3.e₃ e))

-- The empty context.
Ch⊤ : Ch
Ch⊤ = mkCh ⊤ ⊤ ⊤ ⊤ ⊤ (λ _ → tt) (λ _ → tt) (λ _ → tt) (λ _ → tt)

Ch⊤3 : Ch3
Ch⊤3 = mkCh3 Ch⊤ Ch⊤ Ch⊤
