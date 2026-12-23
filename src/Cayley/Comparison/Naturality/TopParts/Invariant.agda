{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- What the proof of (R2) carries from level to level: for every top simplex
-- x, the big model's cells and those of the cone over x are related along
-- the inclusion ι_x.
--
-- (R2) says that the part of the big model at the top object is the product,
-- over the top simplices x, of the same part of the cone over x.  The
-- invariant is needed at each level to state and prove this at the next.
-- The ∫-partner of a cell is the related cell over the category of elements
-- (Elements.Main).
--
-- At big data X, F, φ, the two (R1) towers with their relocations
-- (TopParts.TowerRelocation.TowerRelT: RX for the big tower, R⊤ for the ⊤
-- tower at a top simplex x, at TopParts.Inclusion's arguments), and at level
-- i the big point inv E (λ' , τX) and the ⊤ point inv E⊤ (λ' , τ⊤):
--
--   Inv x i    an Nx-relation γ₂₃ between the two points' ∫-partners
--              and a NatTri context triangle (TopParts.Triangle's NT at x)
--              at the canonical small partner, over the towers' relocated
--              relations R⊤.relNT (N₁₂) and RX.relNT (N₁₃);
--   stepX x    Inv x i at the projections, and the 2→3 relation at the
--              top-rooted words of the level-i cells (`top`, in
--              TopParts.Level's TopS form), give Inv x (suc i): the context
--              triangle moved along relNT-step (TopParts.Relocation.trTri),
--              then the cell triangle by division
--              (Squares.Division.Div.AtCell.divCell, with quotients from
--              Squares.IdentityTowers.twCD at the lower-rooted words);
--   InvAll     Inv at every x, opaque (inA, outA, and the β-law
--              outA-inA for consumers outside the block): comparing two
--              of them at different spellings of the ⊤ points unfolds Inv
--              and the inverse of Peel.E (suc i);
--   AtLvl.R2L  TopParts.Level.R2lev at a level's points, with the
--              invariant's data;
--   Step.step  InvAll one level up, given that the ⊤ points' top
--              components are R2L of the big point's: `top` from
--              nrelTopK, its hypothesis from the towers' topInv.
--
-- TopParts.Inclusion, TopParts.Triangle, TopParts.Level, Div and SqTw are
-- referenced with their parameters, never applied here; the only tower
-- applications are RX and R⊤.
------------------------------------------------------------------------

open import Cayley.Correctness.Translation.Words using (ℕᵉ ; suc)

module Cayley.Comparison.Naturality.TopParts.Invariant (j₀ : ℕᵉ) where

open import Cayley.Foundations.Prelude
open import Cayley.Instances.SemiSimplicialTypes using (fzero)
open import Cayley.Comparison.CayleySide.TruncatedData using (Ob)
open import Cayley.Correctness.Syntax.Base using (module Syntax)
open Syntax using (Con)
open import Cayley.Correctness.Translation.Tower using (Lvl ; module Lvl ; tower)
open import Cayley.Correctness.Translation.Levels using (Γₖ)
import Cayley.Correctness.NormalForms.Main as NC
open import Cayley.Comparison.Naturality.Squares.Division using (module Div ; module FsucIm)
open import Cayley.Comparison.Naturality.Squares.IdentityTowers using (module SqTw)
open import Cayley.Comparison.Naturality.Squares.Composites using (singl-contr')
open import Cayley.Comparison.Naturality.Squares.RestLevel using (notImTop)
open import Cayley.Comparison.Naturality.TopParts.Relocation using (trTri)
open import Cayley.Comparison.Naturality.TopParts.TowerRelocation using (module TowerRelT)
import Cayley.Comparison.Assembly.PeelingHypotheses as PHyp
import Cayley.Comparison.Assembly.LevelZeroSplit as LevelZeroSplit
import Cayley.Comparison.Assembly.ConeGraphs as ConeGraphs
import Cayley.Comparison.Assembly.Cones as Cones
open import Cayley.Comparison.Assembly.PeelingInstance using (module Models)
import Cayley.Comparison.Naturality.TopParts.Inclusion as R2X
import Cayley.Comparison.Naturality.TopParts.Triangle as R2T
import Cayley.Comparison.Naturality.TopParts.Level as WLev
open import Cayley.Comparison.Naturality.RestParts.Main j₀ using (noInB)

------------------------------------------------------------------------
-- At big data X, F, φ.  TopParts.Inclusion, TopParts.Triangle and
-- TopParts.Level are referenced with their parameters: applying them here
-- copies their towers; the only tower applications are RX and R⊤.

M : ℕ
M = PHyp.M j₀

module Sp = LevelZeroSplit M
module Mo = Models M
module Gn = ConeGraphs M (suc M)
module CN = Cones j₀

module AtX (X : Sp.ObB → Set) (F : Sp.BigF X) (φ : Sp.Bigφ X F)
           (nI : X fzero → (a : Ob (suc M)) → Gn.Gr a fzero → ⊥) where

  -- The cone's lower data, as TopParts.Inclusion spells them.
  module A = CN.AtL (suc M) (Mo.<-suc M) (Sp.rXs X) (Sp.rFs X F) (Sp.rφs X F φ)

  -- The big tower's relocation, with topInv.
  module RX = TowerRelT {M} Sp.B.Δ≤ Sp.B.Δ≤-comp Sp.B.Δ≤-isSet (Mo.Qof X) F φ noInB

  ----------------------------------------------------------------------
  -- At a top simplex x.

  module AtX₂ (x : X fzero) where

    -- The ⊤ tower's relocation at x, with topInv.
    module R⊤ = TowerRelT {M} Gn.Gr Gn.Gr-comp Gn.Gr-isSet A.Q⊤ (A.FT (Sp.rFt X F x))
                          (A.φT (Sp.rFt X F x) (Sp.rφt X F φ x)) (nI x)

    -- ι_x and its NatI relation (TopParts.Inclusion).
    NxC : (Γ : Con) → R⊤.T.Mb.I∫.⟦ Γ ⟧C → RX.T.Mb.I∫.⟦ Γ ⟧C → Set
    NxC Γ = R2X.AtX.AtTop.Nx.⟦_⟧Cᴺ j₀ X F φ nI x Γ

    -- NatTri's context triangles at x (TopParts.Triangle), referenced with their
    -- parameters.
    CT : (Γ : Con) → _
    CT Γ = R2T.AtX.AtTop'.NT.⟦_⟧Cᵀ j₀ X F φ nI x Γ

    -- The invariant at level i: the ⊤ point inv E⊤ (λ' , τ⊤) and the big
    -- point inv E (λ' , τX) have Nx-related ∫-partners, with a context
    -- triangle at the canonical small partner over the relocated (R1)
    -- relations.
    Inv : (i : ℕᵉ) (gbX : RX.T.Bb.G i) (gb⊤ : R⊤.T.Bb.G i) (gs : RX.T.Bs.G i) (λ' : RX.T.Ts.Pc i gs)
          (τX : RX.CP.Tops i gbX gs (RX.T.r1 i gbX gs) λ') (τ⊤ : R⊤.CP.Tops i gb⊤ gs (R⊤.T.r1 i gb⊤ gs) λ') → Set
    Inv i gbX gb⊤ gs λ' τX τ⊤ =
      Σ (NxC (Γₖ i) (fst (fst (R⊤.T.invN i gb⊤ gs (inv (R⊤.CP.E i gb⊤ gs (R⊤.T.r1 i gb⊤ gs)) (λ' , τ⊤)))))
                       (fst (fst (RX.T.invN i gbX gs (inv (RX.CP.E i gbX gs (RX.T.r1 i gbX gs)) (λ' , τX))))))
        (λ γ₂₃ → CT (Γₖ i) (fst (RX.can i gs λ'))
                    (fst (fst (R⊤.T.invN i gb⊤ gs (inv (R⊤.CP.E i gb⊤ gs (R⊤.T.r1 i gb⊤ gs)) (λ' , τ⊤)))))
                    (fst (fst (RX.T.invN i gbX gs (inv (RX.CP.E i gbX gs (RX.T.r1 i gbX gs)) (λ' , τX)))))
                    (R⊤.relNT i gb⊤ gs (λ' , τ⊤)) γ₂₃ (RX.relNT i gbX gs (λ' , τX)))

    -- One level up, given the 2→3 relation at the top-rooted words of
    -- the level-i cells.
    stepX : (i : ℕᵉ) (gbX : RX.T.Bb.G (suc i)) (gb⊤ : R⊤.T.Bb.G (suc i)) (gs : RX.T.Bs.G (suc i))
            (λ'' : RX.T.Ts.Pc (suc i) gs)
            (τX : RX.CP.Tops (suc i) gbX gs (RX.T.r1 (suc i) gbX gs) λ'')
            (τ⊤ : R⊤.CP.Tops (suc i) gb⊤ gs (R⊤.T.r1 (suc i) gb⊤ gs) λ'')
            (I : Inv i (RX.T.Bb.pr i gbX) (R⊤.T.Bb.pr i gb⊤) (RX.T.Bs.pr i gs) (fst λ'') (fst τX) (fst τ⊤))
          → WLev.AtX.AtX₁.TopS j₀ X F φ nI x (Lvl.m (tower i)) (Lvl.B (tower i)) (fst I)
              (snd (fst (fst (R⊤.T.invN (suc i) gb⊤ gs (inv (R⊤.CP.E (suc i) gb⊤ gs (R⊤.T.r1 (suc i) gb⊤ gs)) (λ'' , τ⊤))))))
              (snd (fst (fst (RX.T.invN (suc i) gbX gs (inv (RX.CP.E (suc i) gbX gs (RX.T.r1 (suc i) gbX gs)) (λ'' , τX))))))
          → Inv (suc i) gbX gb⊤ gs λ'' τX τ⊤
    stepX i gbX gb⊤ gs λ'' τX τ⊤ I top = (fst I , fst dc) , (carried , snd dc)
      where
        carried = trTri (CT (Γₖ i)) (sym (R⊤.relNT-step i gb⊤ gs (λ'' , τ⊤))) (sym (RX.relNT-step i gbX gs (λ'' , τX)))
                        (snd I)

        dc = Div.AtCell.divCell R⊤.T.R.ι (R2X.AtX.AtTop.ιx j₀ X F φ nI x) R⊤.T.Ms.∫H R⊤.T.Mb.∫H RX.T.Mb.∫H R⊤.T.Ms.∫m R⊤.T.Mb.∫m RX.T.Mb.∫m
               R⊤.T.R.S R⊤.T.R.Sm (R2X.AtX.AtTop.Sx j₀ X F φ nI x) (R2X.AtX.AtTop.Smx j₀ X F φ nI x) RX.T.R.S RX.T.R.Sm
               (R2T.AtX.AtTop'.Tl j₀ X F φ nI x) (R2T.AtX.AtTop'.Tlm j₀ X F φ nI x) (R2T.AtX.AtTop'.TlC j₀ X F φ nI x)
               (λ a b u₂ → singl-contr' u₂)
               (FsucIm.embF {suc M} (λ a → A.Q⊤ a tt))
               (FsucIm.cloF {suc M} (λ a → A.Q⊤ a tt) R⊤.T.Mb.∫H R⊤.T.noIn∫)
               (FsucIm.decF {suc M} (λ a → A.Q⊤ a tt))
               carried (Lvl.m (tower i)) (Lvl.B (tower i))
               (λ δᵀ → snd (SqTw.twCD R⊤.T.R.ι (R2X.AtX.AtTop.ιx j₀ X F φ nI x) R⊤.T.Ms.∫H R⊤.T.Mb.∫H RX.T.Mb.∫H R⊤.T.Ms.∫m R⊤.T.Mb.∫m RX.T.Mb.∫m
                                      R⊤.T.R.S R⊤.T.R.Sm (R2X.AtX.AtTop.Sx j₀ X F φ nI x) (R2X.AtX.AtTop.Smx j₀ X F φ nI x) RX.T.R.S RX.T.R.Sm
                                      (R2T.AtX.AtTop'.Tl j₀ X F φ nI x) (R2T.AtX.AtTop'.Tlm j₀ X F φ nI x)
                                      (R2T.AtX.AtTop'.TlC j₀ X F φ nI x) (R2T.AtX.AtTop'.TlD j₀ X F φ nI x)
                                      (NC.bodyTw i) δᵀ))
               (snd (fst (RX.can (suc i) gs λ'')))
               (snd (fst (fst (R⊤.T.invN (suc i) gb⊤ gs (inv (R⊤.CP.E (suc i) gb⊤ gs (R⊤.T.r1 (suc i) gb⊤ gs)) (λ'' , τ⊤))))))
               (snd (fst (fst (RX.T.invN (suc i) gbX gs (inv (RX.CP.E (suc i) gbX gs (RX.T.r1 (suc i) gbX gs)) (λ'' , τX))))))
               (snd (R⊤.relNT (suc i) gb⊤ gs (λ'' , τ⊤))) (snd (RX.relNT (suc i) gbX gs (λ'' , τX)))
               (λ w₂ w₃ w₂₃ nq → top w₂ w₃ w₂₃ (notImTop _ nq))

  ----------------------------------------------------------------------
  -- All the ⊤ towers at once.

  -- Opaque: comparing two InvAll at different spellings of the ⊤ points
  -- unfolds Inv and reduces the inverse of Peel.E (suc i) (past 120 s
  -- per comparison); as an abstract type it
  -- compares by its arguments.
  abstract
    InvAll : (i : ℕᵉ) (gbX : RX.T.Bb.G i) (gb⊤ : A.B⊤.G i) (gs : RX.T.Bs.G i) (λ' : RX.T.Ts.Pc i gs)
             (τX : RX.CP.Tops i gbX gs (RX.T.r1 i gbX gs) λ')
             (τ⊤ : (x : X fzero) → AtX₂.R⊤.CP.Tops x i gb⊤ gs (AtX₂.R⊤.T.r1 x i gb⊤ gs) λ') → Set
    InvAll i gbX gb⊤ gs λ' τX τ⊤ = (x : X fzero) → AtX₂.Inv x i gbX gb⊤ gs λ' τX (τ⊤ x)

    inA : {i : ℕᵉ} {gbX : RX.T.Bb.G i} {gb⊤ : A.B⊤.G i} {gs : RX.T.Bs.G i} {λ' : RX.T.Ts.Pc i gs}
          {τX : RX.CP.Tops i gbX gs (RX.T.r1 i gbX gs) λ'}
          {τ⊤ : (x : X fzero) → AtX₂.R⊤.CP.Tops x i gb⊤ gs (AtX₂.R⊤.T.r1 x i gb⊤ gs) λ'}
        → ((x : X fzero) → AtX₂.Inv x i gbX gb⊤ gs λ' τX (τ⊤ x)) → InvAll i gbX gb⊤ gs λ' τX τ⊤
    inA f = f

    outA : {i : ℕᵉ} {gbX : RX.T.Bb.G i} {gb⊤ : A.B⊤.G i} {gs : RX.T.Bs.G i} {λ' : RX.T.Ts.Pc i gs}
           {τX : RX.CP.Tops i gbX gs (RX.T.r1 i gbX gs) λ'}
           {τ⊤ : (x : X fzero) → AtX₂.R⊤.CP.Tops x i gb⊤ gs (AtX₂.R⊤.T.r1 x i gb⊤ gs) λ'}
         → InvAll i gbX gb⊤ gs λ' τX τ⊤ → (x : X fzero) → AtX₂.Inv x i gbX gb⊤ gs λ' τX (τ⊤ x)
    outA I = I

    -- The β-law, for consumers outside this block (no `unfolding`
    -- reaches an abstract block): used for the cube tower's Nx step.
    outA-inA : {i : ℕᵉ} {gbX : RX.T.Bb.G i} {gb⊤ : A.B⊤.G i} {gs : RX.T.Bs.G i} {λ' : RX.T.Ts.Pc i gs}
               {τX : RX.CP.Tops i gbX gs (RX.T.r1 i gbX gs) λ'}
               {τ⊤ : (x : X fzero) → AtX₂.R⊤.CP.Tops x i gb⊤ gs (AtX₂.R⊤.T.r1 x i gb⊤ gs) λ'}
               (f : (x : X fzero) → AtX₂.Inv x i gbX gb⊤ gs λ' τX (τ⊤ x))
             → outA {i} {gbX} {gb⊤} {gs} {λ'} {τX} {τ⊤} (inA f) ≡ f
    outA-inA f = refl

  -- At level i: the big base point one level up (for the level's top
  -- part), the small base point at level i, and the points (λ' , τX),
  -- (λ' , τ⊤ x) with the invariant.
  module AtLvl (i : ℕᵉ) (gbX : RX.T.Bb.G (suc i)) (gb⊤ : A.B⊤.G (suc i)) (gs : RX.T.Bs.G i)
               (λ' : RX.T.Ts.Pc i gs)
               (τX : RX.CP.Tops i (RX.T.Bb.pr i gbX) gs (RX.T.r1 i (RX.T.Bb.pr i gbX) gs) λ')
               (τ⊤ : (x : X fzero) → AtX₂.R⊤.CP.Tops x i (A.B⊤.pr i gb⊤) gs (AtX₂.R⊤.T.r1 x i (A.B⊤.pr i gb⊤) gs) λ')
               (I : InvAll i (RX.T.Bb.pr i gbX) (A.B⊤.pr i gb⊤) gs λ' τX τ⊤) where

    -- The level-i points and their data, as the invariant spells them.
    πX : RX.T.Tb.Pc i (RX.T.Bb.pr i gbX)
    πX = inv (RX.CP.E i (RX.T.Bb.pr i gbX) gs (RX.T.r1 i (RX.T.Bb.pr i gbX) gs)) (λ' , τX)

    π⊤ : (x : X fzero) → AtX₂.R⊤.T.Tb.Pc x i (A.B⊤.pr i gb⊤)
    π⊤ x = inv (AtX₂.R⊤.CP.E x i (A.B⊤.pr i gb⊤) gs (AtX₂.R⊤.T.r1 x i (A.B⊤.pr i gb⊤) gs)) (λ' , τ⊤ x)

    PX = fst (RX.T.invN i (RX.T.Bb.pr i gbX) gs πX)

    P⊤ : (x : X fzero) → WLev.AtX.AtX₁.DataL j₀ X F φ nI x i (A.B⊤.pr i gb⊤) (π⊤ x) (fst PX)
    P⊤ x = fst (AtX₂.R⊤.T.invN x i (A.B⊤.pr i gb⊤) gs (π⊤ x)) , fst (outA I x)

    -- (R2) at level i, at these points.
    R2L : RX.T.Tb.Top i gbX πX ≃ ((x : X fzero) → AtX₂.R⊤.T.Tb.Top x i gb⊤ (π⊤ x))
    R2L = WLev.AtX.R2lev j₀ X F φ nI i gbX gb⊤ πX π⊤ PX P⊤

  -- One level up.
  module Step (i : ℕᵉ) (gbX : RX.T.Bb.G (suc i)) (gb⊤ : A.B⊤.G (suc i)) (gs : RX.T.Bs.G (suc i))
              (λ'' : RX.T.Ts.Pc (suc i) gs)
              (τX : RX.CP.Tops (suc i) gbX gs (RX.T.r1 (suc i) gbX gs) λ'')
              (τ⊤ : (x : X fzero) → AtX₂.R⊤.CP.Tops x (suc i) gb⊤ gs (AtX₂.R⊤.T.r1 x (suc i) gb⊤ gs) λ'')
              (I : InvAll i (RX.T.Bb.pr i gbX) (A.B⊤.pr i gb⊤) (RX.T.Bs.pr i gs) (fst λ'') (fst τX) (λ x → fst (τ⊤ x))) where

    open AtLvl i gbX gb⊤ (RX.T.Bs.pr i gs) (fst λ'') (fst τX) (λ x → fst (τ⊤ x)) I

    -- If the ⊤ points' top components are R2L of the big point's, the
    -- invariant holds one level up.
    step : ((x : X fzero) → snd (τ⊤ x) ≡ fst R2L (snd τX) x) → InvAll (suc i) gbX gb⊤ gs λ'' τX τ⊤
    step hτ = inA λ x →
      AtX₂.stepX x i gbX gb⊤ gs λ'' τX (τ⊤ x) (outA I x)
        (WLev.AtX.nrelTopK j₀ X F φ nI i gbX gb⊤ πX π⊤ (fst PX) (snd PX) P⊤
           (snd (inv (RX.CP.E (suc i) gbX gs (RX.T.r1 (suc i) gbX gs)) (λ'' , τX))) x
           (snd (inv (AtX₂.R⊤.CP.E x (suc i) gb⊤ gs (AtX₂.R⊤.T.r1 x (suc i) gb⊤ gs)) (λ'' , τ⊤ x)))
           ( AtX₂.R⊤.topInv x i gb⊤ gs (λ'' , τ⊤ x)
           ∙ hτ x
           ∙ ap (λ z → fst R2L z x) (sym (RX.topInv i gbX gs (λ'' , τX)))))
