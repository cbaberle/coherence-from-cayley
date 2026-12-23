{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The data through a face depend on the new top simplices only through two
-- of their hypotheses: apart from these, they are the data over the empty
-- top.
--
-- This is step one towards moving the relation of (C) between data with the
-- same lower part.  It holds at arbitrary big data (X', F', φ'), and
-- compares them with Step02's empty top N0 over their restrictions.
--
-- The small modules read only the restrictions X' ∘ fsuc, F' (fsuc a) (fsuc
-- b), and φ' at fsuc's, which are those of the empty top over the
-- restrictions (Assembly.LevelZeroSplit.rXs, rFs, rφs) on the nose.
--
--   NmB       Transfer.Step02.Nm's names, at arbitrary big data;
--   twrEq     the second-peel tower, by outer induction, every step refl;
--   stTr, cμTr   the hypothesis StT and the cells moved to the empty top's
--             spelling (stTr along twrEq, cμTr the identity);
--   finEq, θuEq   the last levels of the data (Final) and the data Θu, at
--             the two spellings;
--   dgEq      Assembly.LayeredRelationWhole's DG at (X', F', φ') and
--             hypotheses hTG, WG, cells μ is DG at the empty top over the
--             restrictions, at hTG, WG moved by stTr, and μ by cμTr.
--
-- The big modules are never applied as modules (NmB applies their names
-- inline).
------------------------------------------------------------------------

module Cayley.Comparison.Coherence.Transfer.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Correctness.Translation.Words using (ℕᵉ ; zero ; suc)
open import Cayley.Instances.SemiSimplicialTypes using (_<_ ; Δ₊)
import Cayley.Comparison.Assembly.ConePeeling as ConePeeling
import Cayley.Comparison.Assembly.FaceRelation as KTh
import Cayley.Comparison.Assembly.LayeredRelationWhole as KAl
import Cayley.Comparison.Assembly.LevelZeroSplit as PS
import Cayley.Comparison.Coherence.Transfer.Step02 as P1a

module At (k : ℕᵉ) where

  open ConePeeling k using (M)
  module Sp = PS M

  module AtB (n : ℕ) (hn' : suc M < n) (hM : M < suc M)
             (X' : Sp.ObB → Set) (F' : Sp.BigF X') (φ' : Sp.Bigφ X' F') where

    Xs : Sp.ObS → Set
    Xs = Sp.rXs X'
    Fs : Sp.SmallF Xs
    Fs = Sp.rFs X' F'
    φs : Sp.Smallφ Xs Fs
    φs = Sp.rφs X' F' φ'

    -- Coherence.Transfer.Step02.Nm's names, at (X', F', φ').
    module NmB where
      Ftop = KTh.AtD.A.Sm.Ftop k n hn' X' F' φ' hM
      φtop = KTh.AtD.A.Sm.φtop k n hn' X' F' φ' hM
      R1c  = KTh.AtD.A.Sm.AtTop.R1c k n hn' X' F' φ' hM
      Pc   = KTh.AtD.A.Sm.TS.Pc k n hn' X' F' φ' hM k (KTh.AtD.A.Sm.gs k n hn' X' F' φ' hM)
      TFtop = KTh.AtD.A.Tp.Ftop k n hn' X' F' φ' hM
      Tφtop = KTh.AtD.A.Tp.φtop k n hn' X' F' φ' hM
      TR1c  = KTh.AtD.A.Tp.AtTop.R1c k n hn' X' F' φ' hM

      module AtC (t : Ftop) (p : φtop t) (ρs : R1c t p) (λs : Pc) where
        top = KTh.AtD.AtC.P.Sml.top k n hn' X' F' φ' hM t p ρs λs
        SP  = KTh.AtD.AtC.P.Sml.P k n hn' X' F' φ' hM t p ρs λs k
        SA  = KTh.AtD.AtC.P.Sml.A k n hn' X' F' φ' hM t p ρs λs k
        SGf  = KTh.AtD.AtC.P.Sml.G k n hn' X' F' φ' hM t p ρs λs
        Sprf = KTh.AtD.AtC.P.Sml.pr k n hn' X' F' φ' hM t p ρs λs
        SPf  = KTh.AtD.AtC.P.Sml.P k n hn' X' F' φ' hM t p ρs λs
        SAf  = KTh.AtD.AtC.P.Sml.A k n hn' X' F' φ' hM t p ρs λs
        Sstf = KTh.AtD.AtC.P.Sml.st k n hn' X' F' φ' hM t p ρs λs
        Szf  = KTh.AtD.AtC.P.Sml.z k n hn' X' F' φ' hM t p ρs λs

        Cμ : Set
        Cμ = Σ (SP top) (SA top)

        DG = KAl.AtD.AtC.KAll.DG k n hn' X' F' φ' hM t p ρs λs

        module AtZ (θ : Δ₊ (suc M) n) (tz : TFtop) (pz : Tφtop tz)
                   (q : KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' X' F' φ' hM) (KTh.AtD.A.F k n hn' X' F' φ' hM)
                                           (KTh.AtD.A.φ k n hn' X' F' φ' hM) t tz)
                   (rz : TR1c tz pz) where
          G    = KTh.AtD.AtC.ThG.G k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          pr   = KTh.AtD.AtC.ThG.pr k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Pm   = KTh.AtD.AtC.ThG.Pm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Am   = KTh.AtD.AtC.ThG.Am k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          stm  = KTh.AtD.AtC.ThG.stm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          zm   = KTh.AtD.AtC.ThG.zm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Topm = KTh.AtD.AtC.ThG.Topm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Restm = KTh.AtD.AtC.ThG.Restm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          splm = KTh.AtD.AtC.ThG.splm k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Q'   = KTh.AtD.AtC.ThG.Q' k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Tu   = KTh.AtD.AtC.ThG.Tu k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          bs   = KTh.AtD.AtC.ThG.bs k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          uOf  = KTh.AtD.AtC.ThG.uOf k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          gcQ  = KTh.AtD.AtC.ThG.gcQ k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          qT'  = KTh.AtD.AtC.ThG.qT' k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Stp  = KTh.AtD.AtC.ThG.Stp k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          rl   = KTh.AtD.AtC.ThG.rl k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          StT  = KTh.AtD.AtC.ThG.StT k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          topG = KTh.AtD.AtC.ThG.topG k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          uTop = KTh.AtD.AtC.ThG.uTop k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          Θu   = KTh.AtD.AtC.ThG.Θu k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          TR1  = KTh.AtD.AtC.ThG.T.R1 k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz
          TFinal = KTh.AtD.AtC.ThG.T.Final k n hn' X' F' φ' hM t p ρs λs θ tz pz q rz

    module N1 = NmB
    module N0 = P1a.At.AtS.N0 k n hn' hM Xs Fs φs

    module AtC (t : N0.Ftop) (p : N0.φtop t) (ρs : N0.R1c t p) (λs : N0.Pc) where

      module C₁ = N1.AtC t p ρs λs
      module C₀ = N0.AtC t p ρs λs

      -- the cells, at N0's spelling
      opaque
        unfolding ConePeeling.AtData.AtTP.Sml.top

        cμTr : C₁.Cμ → C₀.Cμ
        cμTr μ = μ

      module AtZ (θ : Δ₊ (suc M) n) (tz : N0.TFtop) (pz : N0.Tφtop tz)
                 (q : KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' N0.X' N0.F' N0.φ' hM) (KTh.AtD.A.F k n hn' N0.X' N0.F' N0.φ' hM)
                                         (KTh.AtD.A.φ k n hn' N0.X' N0.F' N0.φ' hM) t tz)
                 (rz : N0.TR1c tz pz) where

        module G1 = C₁.AtZ θ tz pz q rz
        module G0 = C₀.AtZ θ tz pz q rz

        -- the second-peel tower at a level, as a pair
        Ty₁ Ty₀ : ℕᵉ → Set₁
        Ty₁ i = Σ (G1.Q' i → Set) (λ S → (x : G1.Q' i) → S x → (τ : G1.Tu i x)
                  → G1.TR1 i (G1.bs i (fst x) (G1.uOf i x τ)) (G1.gcQ i (fst x)))
        Ty₀ i = Σ (G0.Q' i → Set) (λ S → (x : G0.Q' i) → S x → (τ : G0.Tu i x)
                  → G0.TR1 i (G0.bs i (fst x) (G0.uOf i x τ)) (G0.gcQ i (fst x)))

        twr₁ : (i : ℕᵉ) → Ty₁ i
        twr₁ i = G1.Stp i , G1.rl i

        twr₀ : (i : ℕᵉ) → Ty₀ i
        twr₀ i = G0.Stp i , G0.rl i

        -- one level of the tower, at N0's spelling
        step : (i : ℕᵉ) → Ty₀ i → Ty₀ (suc i)
        step i (S , r) =
          (λ x → Σ (S (G0.prQ' i x)) (λ w → (τ : G0.Tu i (G0.prQ' i x))
                   → G0.TRL i (G0.bs i (fst (G0.prQ' i x)) (G0.uOf i (G0.prQ' i x) τ)) (G0.gcQ i (fst (G0.prQ' i x)))
                            (r (G0.prQ' i x) w τ))) ,
          (λ x ws τ → r (G0.prQ' i x) (fst ws) (fst τ) , snd ws (fst τ))

        -- StT at the top, from the tower at level k
        stT : Ty₀ k → G0.R1T → Set
        stT (S , r) hT = Σ (S (G0.qT' hT)) (λ w → (τ : G0.Tu k (G0.qT' hT))
                           → G0.TRL k (G0.bs k (G0.qT hT) (G0.uOf k (G0.qT' hT) τ)) C₀.top (r (G0.qT' hT) w τ))

        -- Θu, from the tower at level k
        θF : (x : Ty₀ k) (hT : G0.R1T) → stT x hT → G0.Cells → C₀.Cμ → Set
        θF (S , r) hT W c μ = G0.TFinal k (G0.topG hT (G0.uTop c)) C₀.top (r (G0.qT' hT) (fst W) (fst c)) (snd W (fst c)) μ

        θJ : {x y : Ty₀ k} (e : x ≡ y) (hT : G0.R1T) (W : stT x hT) (c : G0.Cells) (μ : C₀.Cμ)
           → θF x hT W c μ ≡ θF y hT (tr (λ x' → stT x' hT) e W) c μ
        θJ refl hT W c μ = refl

        FinArg : Set
        FinArg = Σ (G0.G (suc k)) (λ gb → Σ (C₀.SGf k) (λ gs → Σ (G0.TR1 k (G0.pr k gb) gs) (λ h →
                   G0.TRL k (G0.pr k gb) gs h × Σ (C₀.SP gs) (C₀.SA gs))))

        FinTy : Set₁
        FinTy = (gb : G0.G (suc k)) (gs : C₀.SGf k) (h : G0.TR1 k (G0.pr k gb) gs) → G0.TRL k (G0.pr k gb) gs h
              → Σ (C₀.SP gs) (C₀.SA gs) → Set

        appF : FinTy → FinArg → Set
        appF F (gb , gs , h , r , μ) = F gb gs h r μ

        apF : {F F' : FinTy} → F ≡ F' → {a a' : FinArg} → a ≡ a' → appF F a ≡ appF F' a'
        apF refl refl = refl

        opaque
          unfolding ConePeeling.AtData.AtTP.Sml.top
                    KTh.AtD.AtC.ThG.Pm KTh.AtD.AtC.ThG.pt KTh.AtD.AtC.ThG.Am KTh.AtD.AtC.ThG.stm KTh.AtD.AtC.ThG.zm
                    KTh.AtD.AtC.ThG.Topm KTh.AtD.AtC.ThG.Restm KTh.AtD.AtC.ThG.splm cμTr

          tyEq : (i : ℕᵉ) → Ty₁ i ≡ Ty₀ i
          tyEq i = refl

          twrEq : (i : ℕᵉ) → tr (λ X → X) (tyEq i) (twr₁ i) ≡ twr₀ i
          twrEq zero    = refl
          twrEq (suc i) = ap (step i) (twrEq i)

          stTr : (hT : G0.R1T) → G1.StT hT → G0.StT hT
          stTr hT W = tr (λ x → stT x hT) (twrEq k) W

          fin₁ : FinTy
          fin₁ = G1.TFinal k

          finEq : fin₁ ≡ G0.TFinal k
          finEq = sym (P1a.FinalW-β (G1.G) (G1.pr) (C₁.SGf) (C₁.Sprf) (G1.Pm) (G1.Am) (G1.stm) (G1.zm) (C₁.SPf) (C₁.SAf) (C₁.Sstf) (C₁.Szf)
                                    (G1.Topm) (G1.Restm) (G1.splm) k)
                ∙ refl
                ∙ P1a.FinalW-β (G0.G) (G0.pr) (C₀.SGf) (C₀.Sprf) (G0.Pm) (G0.Am) (G0.stm) (G0.zm) (C₀.SPf) (C₀.SAf) (C₀.Sstf) (C₀.Szf)
                               (G0.Topm) (G0.Restm) (G0.splm) k

          θuEq : (hT : G0.R1T) (W : G1.StT hT) (c : G0.Cells) (μ : C₁.Cμ)
               → G1.Θu hT W c μ ≡ G0.Θu hT (stTr hT W) c (cμTr μ)
          θuEq hT W c μ =
              apF finEq argEq
            ∙ θJ (twrEq k) hT W c (cμTr μ)
            where
              argEq : _≡_ {A = FinArg}
                          (G1.topG hT (G1.uTop c) , C₁.top , G1.rl k (G1.qT' hT) (fst W) (fst c) , snd W (fst c) , μ)
                          (G0.topG hT (G0.uTop c) , C₀.top , G1.rl k (G0.qT' hT) (fst W) (fst c) , snd W (fst c) , cμTr μ)
              argEq = refl

      -- DG at (X', F', φ') is DG at the empty top over the restrictions.
      module KX₁ (θ : Δ₊ (suc M) n)
                 (rB : (tz : N0.TFtop) (pz : N0.Tφtop tz) → N0.TR1c tz pz)
                 (hTG : (tz : N0.TFtop) (pz : N0.Tφtop tz)
                        (q : KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' N0.X' N0.F' N0.φ' hM) (KTh.AtD.A.F k n hn' N0.X' N0.F' N0.φ' hM)
                                                (KTh.AtD.A.φ k n hn' N0.X' N0.F' N0.φ' hM) t tz)
                      → AtZ.G0.R1T θ tz pz q (rB tz pz))
                 (WG : (tz : N0.TFtop) (pz : N0.Tφtop tz)
                       (q : KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' N0.X' N0.F' N0.φ' hM) (KTh.AtD.A.F k n hn' N0.X' N0.F' N0.φ' hM)
                                               (KTh.AtD.A.φ k n hn' N0.X' N0.F' N0.φ' hM) t tz)
                     → AtZ.G1.StT θ tz pz q (rB tz pz) (hTG tz pz q))
                 (μ : C₁.Cμ) where

        WG₀ : (tz : N0.TFtop) (pz : N0.Tφtop tz)
              (q : KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' N0.X' N0.F' N0.φ' hM) (KTh.AtD.A.F k n hn' N0.X' N0.F' N0.φ' hM)
                                      (KTh.AtD.A.φ k n hn' N0.X' N0.F' N0.φ' hM) t tz)
            → AtZ.G0.StT θ tz pz q (rB tz pz) (hTG tz pz q)
        WG₀ tz pz q = AtZ.stTr θ tz pz q (rB tz pz) (hTG tz pz q) (WG tz pz q)

        dgEq : (z : N0.Cone rB λs) → C₁.DG θ rB hTG WG μ z ≡ C₀.DG θ rB hTG WG₀ (cμTr μ) z
        dgEq (tz , pz , cs) =
          ap (Σ (KTh.TTk.AtTheta.Qθ k n θ (KTh.AtD.A.X k n hn' N0.X' N0.F' N0.φ' hM) (KTh.AtD.A.F k n hn' N0.X' N0.F' N0.φ' hM)
                                        (KTh.AtD.A.φ k n hn' N0.X' N0.F' N0.φ' hM) t tz))
             (funext (λ q → AtZ.θuEq θ tz pz q (rB tz pz) (hTG tz pz q) (WG tz pz q) cs μ))
