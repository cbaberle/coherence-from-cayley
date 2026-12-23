{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- Restricting a boundary along a face of the simplex commutes with
-- restricting it to smaller faces, for boundaries with edges and triangles.
--
--   ρD₂-nat        the level-2 analogue of ρD₁-nat: ρD₂ commutes with
--                  dres, up to the transport along ⊙ᵉ-assoc τ σ υ.  The
--                  first components are both coercions of one level-1
--                  skeleton (ρD₁-nat, natCoe: φnS's pattern); each label
--                  is a coercion of one label of the given skeleton
--                  (D2.hY, dlab, ix-tab), compared by c-same;
--   D3.hY, ρD₃     the level-3 restriction: each triangle label of
--                  RτD₃ Y moved along ⊙ᵉ-assoc and along ρD₂-nat (this is
--                  where ρD₂'s coercion enters the labels);
--   ρD₃-nat        its naturality, as ρD₂-nat.
--
-- Each naturality proof is split (module At): the first component pa
-- and the labels pt, with their types stated, then assembled by pairD,
-- trG-tab and tab-cong.  --lossy-unification is needed: without it the
-- assembly of ρD₂-nat takes 24 s (the stated forms of pt, with
-- where-abbreviations, are compared with ρD₂'s and dres's unfoldings by
-- reducing dres, dlab and their coherence proofs); with it, 0.1 s.
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step03 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (ℕᵉ ; zero ; suc ; _≡ᵉ_ ; reflᵉ ; _≡ᶠ_ ; reflᶠ ; symᶠ ; apᶠ ; Thᵉ ; _⊙ᵉ_ ; ⊙ᵉ-assoc ; ΠTh ; ix ; tab ; ix-tab ; tab-cong)
open import Cayley.Comparison.Model.OuterTransport using (trᵉ ; trF ; trG ; _∙ᶠ_)
open import Cayley.Comparison.Model.OuterSigma using (fstᵉ ; sndᵉ ; trF⊤ ; pairD ; trG-tab)
open import Cayley.Comparison.Model.Contexts using (LvlR ; CTw ; CS ; res ; DTw ; DSk ; dres ; dlab ; dq₁ ; natCoe)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk ; c-co ; c-∘ ; c-eq ; c-same ; c-trF ; c-trG ; dlab-c)
open import Cayley.Comparison.Model.FaceRestriction.Restriction using (module Restr)

N1 N2 N3 : ℕᵉ
N1 = suc zero
N2 = suc N1
N3 = suc N2

module RI {d d' : ℕᵉ} (τ : Thᵉ (suc d') (suc d)) where
  open Restr τ

  ----------------------------------------------------------------------
  -- Level 2: naturality of ρD₂.

  module N2 (Γ : CTw N2 d) (Y : DTw N2 Γ) where
    private
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      Y₁ = sndᵉ Y
      module G = LvlR (sndᵉ Γ)
      module GR = LvlR (Ls.RL (sndᵉ Γ))
      RΓ₀ = Rτ₁ Γ₀
      RY₀ = RτD₁ Γ₀ Y₀

    hY-c : {i j : Thᵉ N2 (suc d)} (a : i ≡ᵉ j) {x : CS N1 Γ₀ i} (l : G.CL i x)
           {q₂ : DSk N1 Γ₀ Y₀ i x} (q₁ : DSk N1 Γ₀ Y₀ j (trᵉ (λ i → CS N1 Γ₀ i) a x))
           (P : trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ Y₀ i c) a reflᶠ q₂ ≡ᶠ q₁)
           (z : Y₁ j (trᵉ (λ i → CS N1 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁)
         → CoeOf (D2.hY Γ Y a l q₁ P z) z
    hY-c reflᵉ l q₁ reflᶠ z = cmk reflᶠ reflᶠ

    Gw : {n : ℕᵉ} (i : Thᵉ (suc n) (suc d)) (c : CS N2 Γ i) → DSk N1 Γ₀ Y₀ i (G.dec i c) → Thᵉ N2 (suc n) → Set
    Gw i c r w = Y₁ (i ⊙ᵉ w) (res N1 Γ₀ i w (G.dec i c)) (G.lab i c w) (dres N1 Γ₀ Y₀ i w (G.dec i c) r)

    module At {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N2 (Rτ₂ Γ) σ)
              (q₀ : DSk N1 RΓ₀ RY₀ σ (GR.dec σ s))
              (Q : ΠTh N2 (suc m) (λ υ' → sndᵉ (RτD₂ Γ Y) (σ ⊙ᵉ υ') (res N1 RΓ₀ σ υ' (GR.dec σ s)) (GR.lab σ s υ')
                                             (dres N1 RΓ₀ RY₀ σ υ' (GR.dec σ s) q₀))) where
      e = ⊙ᵉ-assoc τ σ υ
      s₀ = G.dec (τ ⊙ᵉ σ) s
      s' = GR.res' σ υ s
      r₀ = D1.ρD₁ Γ₀ Y₀ σ s₀ q₀
      a' = dq₁ N1 (Rτ₂ Γ) RY₀ σ υ s q₀
      F : Thᵉ N2 (suc m) → Set
      F = Gw (τ ⊙ᵉ σ) s r₀
      Fᴿ : Thᵉ N2 (suc m) → Set
      Fᴿ υ' = sndᵉ (RτD₂ Γ Y) (σ ⊙ᵉ υ') (res N1 RΓ₀ σ υ' s₀) (GR.lab σ s υ') (dres N1 RΓ₀ RY₀ σ υ' s₀ q₀)
      Fᴿ' : Thᵉ N2 (suc l) → Set
      Fᴿ' w = sndᵉ (RτD₂ Γ Y) ((σ ⊙ᵉ υ) ⊙ᵉ w) (res N1 RΓ₀ (σ ⊙ᵉ υ) w (GR.dec (σ ⊙ᵉ υ) s')) (GR.lab (σ ⊙ᵉ υ) s' w)
                    (dres N1 RΓ₀ RY₀ (σ ⊙ᵉ υ) w (GR.dec (σ ⊙ᵉ υ) s') a')
      Qf : (υ' : Thᵉ N2 (suc m)) → F υ'
      Qf υ' = D2.hY Γ Y (⊙ᵉ-assoc τ σ υ') (G.lab (τ ⊙ᵉ σ) s υ') _ (D1.ρD₁-nat Γ₀ Y₀ σ υ' s₀ q₀) (ix {N2} {suc m} {Fᴿ} Q υ')
      Q' = tab {N2} {suc m} {F} Qf
      bf : (w : Thᵉ N2 (suc l)) → Fᴿ' w
      bf w = dlab N1 (Rτ₂ Γ) RY₀ (sndᵉ (RτD₂ Γ Y)) σ υ w s q₀ (ix {N2} {suc m} {Fᴿ} Q (υ ⊙ᵉ w))
      D = dres N1 Γ₀ Y₀ (τ ⊙ᵉ σ) υ s₀ r₀
      DR = dres N1 RΓ₀ RY₀ σ υ s₀ q₀
      pa : trF {S = λ i → CS N2 Γ i} (λ i c → DSk N1 Γ₀ Y₀ i (G.dec i c)) e reflᶠ (dq₁ N1 Γ Y₀ (τ ⊙ᵉ σ) υ s r₀)
           ≡ᶠ D1.ρD₁ Γ₀ Y₀ (σ ⊙ᵉ υ) (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) s') a'
      pa = c-same
        (c-∘ (c-trF {S = λ i → CS N2 Γ i} (λ i c → DSk N1 Γ₀ Y₀ i (G.dec i c)) e reflᶠ (dq₁ N1 Γ Y₀ (τ ⊙ᵉ σ) υ s r₀))
             (c-co (apᶠ (DSk N1 Γ₀ Y₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ)) (symᶠ (G.dec-res (τ ⊙ᵉ σ) υ s))) D))
        (c-eq (natCoe (DSk N1 RΓ₀ RY₀ (σ ⊙ᵉ υ)) (DSk N1 Γ₀ Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ))) (D1.ρD₁ Γ₀ Y₀ (σ ⊙ᵉ υ))
                      (symᶠ (GR.dec-res σ υ s)) DR)
         (c-∘ (c-co (apᶠ (DSk N1 Γ₀ Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ))) (symᶠ (GR.dec-res σ υ s)))
                    (D1.ρD₁ Γ₀ Y₀ (σ ⊙ᵉ υ) (res N1 RΓ₀ σ υ s₀) DR))
              (c-eq (symᶠ (D1.ρD₁-nat Γ₀ Y₀ σ υ s₀ q₀))
                    (c-trF {S = λ i → CS N1 Γ₀ i} (λ i c → DSk N1 Γ₀ Y₀ i c) e reflᶠ D))))
      pt : (w : Thᵉ N2 (suc l))
         → trG {S = λ i → CS N2 Γ i} {T = λ i c → DSk N1 Γ₀ Y₀ i (G.dec i c)} {U = λ _ _ → ⊤}
               (λ i c r _ → Gw i c r w) e reflᶠ pa (trF⊤ {S = λ i → CS N2 Γ i} e {s = G.res' (τ ⊙ᵉ σ) υ s} reflᶠ)
               (dlab N1 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s r₀ (ix {N2} {suc m} {F} Q' (υ ⊙ᵉ w)))
           ≡ᶠ D2.hY Γ Y (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (G.lab (τ ⊙ᵉ (σ ⊙ᵉ υ)) s' w) _
                    (D1.ρD₁-nat Γ₀ Y₀ (σ ⊙ᵉ υ) w (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) s') a')
                    (ix {N2} {suc l} {Fᴿ'} (tab {N2} {suc l} {Fᴿ'} bf) w)
      pt w = c-same
        (c-∘ (c-trG {S = λ i → CS N2 Γ i} {T = λ i c → DSk N1 Γ₀ Y₀ i (G.dec i c)} {U = λ _ _ → ⊤}
                    (λ i c r _ → Gw i c r w) e reflᶠ pa (trF⊤ {S = λ i → CS N2 Γ i} e reflᶠ)
                    (dlab N1 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s r₀ (ix {N2} {suc m} {F} Q' (υ ⊙ᵉ w))))
         (c-∘ (dlab-c N1 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s r₀ (ix {N2} {suc m} {F} Q' (υ ⊙ᵉ w)))
          (c-eq (ix-tab {N2} {suc m} {F} Qf (υ ⊙ᵉ w))
                (hY-c (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (G.lab (τ ⊙ᵉ σ) s (υ ⊙ᵉ w)) _ (D1.ρD₁-nat Γ₀ Y₀ σ (υ ⊙ᵉ w) s₀ q₀)
                      (ix {N2} {suc m} {Fᴿ} Q (υ ⊙ᵉ w))))))
        (c-∘ (hY-c (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (G.lab (τ ⊙ᵉ (σ ⊙ᵉ υ)) s' w) _
                   (D1.ρD₁-nat Γ₀ Y₀ (σ ⊙ᵉ υ) w (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) s') a')
                   (ix {N2} {suc l} {Fᴿ'} (tab {N2} {suc l} {Fᴿ'} bf) w))
         (c-eq (ix-tab {N2} {suc l} {Fᴿ'} bf w)
               (dlab-c N1 (Rτ₂ Γ) RY₀ (sndᵉ (RτD₂ Γ Y)) σ υ w s q₀ (ix {N2} {suc m} {Fᴿ} Q (υ ⊙ᵉ w)))))

    ρD₂-nat : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N2 (Rτ₂ Γ) σ)
              (q : DSk N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ s)
            → trF {S = λ i → CS N2 Γ i} (λ i c → DSk N2 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
                  (dres N2 Γ Y (τ ⊙ᵉ σ) υ s (D2.ρD₂ Γ Y σ s q))
              ≡ᶠ D2.ρD₂ Γ Y (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ) σ υ s) (dres N2 (Rτ₂ Γ) (RτD₂ Γ Y) σ υ s q)
    ρD₂-nat {m} {l} σ υ s (q₀ , Q) =
      pairD {S = λ i → CS N2 Γ i} {A = λ i c → DSk N1 Γ₀ Y₀ i (G.dec i c)} {B = λ i c r → ΠTh N2 (suc l) (Gw i c r)}
            A.e reflᶠ A.pa
            (trG-tab {S = λ i → CS N2 Γ i} {T = λ i c → DSk N1 Γ₀ Y₀ i (G.dec i c)} Gw A.e reflᶠ A.pa
                     (λ w → dlab N1 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s A.r₀ (ix {N2} {suc m} {A.F} A.Q' (υ ⊙ᵉ w)))
             ∙ᶠ tab-cong {N2} {suc l} {Gw (τ ⊙ᵉ (σ ⊙ᵉ υ)) A.s' (D1.ρD₁ Γ₀ Y₀ (σ ⊙ᵉ υ) (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) A.s') A.a')} _ _ A.pt)
      where
        module A = At σ υ s q₀ Q

  ----------------------------------------------------------------------
  -- Level 3: the restriction ρD₃.

  module D3 (Γ : CTw N3 d) (Y : DTw N3 Γ) where
    private
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      Y₂ = sndᵉ Y
      module G = LvlR (sndᵉ Γ)

    hY : {i j : Thᵉ N3 (suc d)} (a : i ≡ᵉ j) {x : CS N2 Γ₀ i} (l : G.CL i x)
         {q₂ : DSk N2 Γ₀ Y₀ i x} (q₁ : DSk N2 Γ₀ Y₀ j (trᵉ (λ i → CS N2 Γ₀ i) a x))
       → trF {S = λ i → CS N2 Γ₀ i} (λ i c → DSk N2 Γ₀ Y₀ i c) a reflᶠ q₂ ≡ᶠ q₁
       → Y₂ j (trᵉ (λ i → CS N2 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁ → Y₂ i x l q₂
    hY reflᵉ l q₁ reflᶠ z = z

    hY-c : {i j : Thᵉ N3 (suc d)} (a : i ≡ᵉ j) {x : CS N2 Γ₀ i} (l : G.CL i x)
           {q₂ : DSk N2 Γ₀ Y₀ i x} (q₁ : DSk N2 Γ₀ Y₀ j (trᵉ (λ i → CS N2 Γ₀ i) a x))
           (P : trF {S = λ i → CS N2 Γ₀ i} (λ i c → DSk N2 Γ₀ Y₀ i c) a reflᶠ q₂ ≡ᶠ q₁)
           (z : Y₂ j (trᵉ (λ i → CS N2 Γ₀ i) a x) (Ls.hLB (sndᵉ Γ) a l) q₁)
         → CoeOf (hY a l q₁ P z) z
    hY-c reflᵉ l q₁ reflᶠ z = cmk reflᶠ reflᶠ

    ρD₃ : {m : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (s : CS N3 (Rτ₃ Γ) σ)
        → DSk N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ s → DSk N3 Γ Y (τ ⊙ᵉ σ) s
    ρD₃ {m} σ s (q , Q) =
      D2.ρD₂ Γ₀ Y₀ σ (G.dec (τ ⊙ᵉ σ) s) q ,
      tab {N3} {suc m}
          {λ υ → Y₂ ((τ ⊙ᵉ σ) ⊙ᵉ υ) (res N2 Γ₀ (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s)) (G.lab (τ ⊙ᵉ σ) s υ)
                    (dres N2 Γ₀ Y₀ (τ ⊙ᵉ σ) υ (G.dec (τ ⊙ᵉ σ) s) (D2.ρD₂ Γ₀ Y₀ σ (G.dec (τ ⊙ᵉ σ) s) q))}
          (λ υ → hY (⊙ᵉ-assoc τ σ υ) (G.lab (τ ⊙ᵉ σ) s υ) _ (N2.ρD₂-nat Γ₀ Y₀ σ υ (G.dec (τ ⊙ᵉ σ) s) q)
                    (ix {N3} {suc m} {Pᴿ} Q υ))
      where
        Pᴿ : Thᵉ N3 (suc m) → Set
        Pᴿ υ = sndᵉ (RτD₃ Γ Y) (σ ⊙ᵉ υ) (res N2 (Rτ₂ Γ₀) σ υ (G.dec (τ ⊙ᵉ σ) s)) (LvlR.lab (Ls.RL (sndᵉ Γ)) σ s υ)
                     (dres N2 (Rτ₂ Γ₀) (RτD₂ Γ₀ Y₀) σ υ (G.dec (τ ⊙ᵉ σ) s) q)

  ----------------------------------------------------------------------
  -- Level 3: naturality of ρD₃.

  module N3 (Γ : CTw N3 d) (Y : DTw N3 Γ) where
    private
      Γ₀ = fstᵉ Γ
      Y₀ = fstᵉ Y
      Y₁ = sndᵉ Y
      module G = LvlR (sndᵉ Γ)
      module GR = LvlR (Ls.RL (sndᵉ Γ))
      RΓ₀ = Rτ₂ Γ₀
      RY₀ = RτD₂ Γ₀ Y₀

    Gw : {n : ℕᵉ} (i : Thᵉ (suc n) (suc d)) (c : CS N3 Γ i) → DSk N2 Γ₀ Y₀ i (G.dec i c) → Thᵉ N3 (suc n) → Set
    Gw i c r w = Y₁ (i ⊙ᵉ w) (res N2 Γ₀ i w (G.dec i c)) (G.lab i c w) (dres N2 Γ₀ Y₀ i w (G.dec i c) r)

    module At {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N3 (Rτ₃ Γ) σ)
              (q₀ : DSk N2 RΓ₀ RY₀ σ (GR.dec σ s))
              (Q : ΠTh N3 (suc m) (λ υ' → sndᵉ (RτD₃ Γ Y) (σ ⊙ᵉ υ') (res N2 RΓ₀ σ υ' (GR.dec σ s)) (GR.lab σ s υ')
                                             (dres N2 RΓ₀ RY₀ σ υ' (GR.dec σ s) q₀))) where
      e = ⊙ᵉ-assoc τ σ υ
      s₀ = G.dec (τ ⊙ᵉ σ) s
      s' = GR.res' σ υ s
      r₀ = D2.ρD₂ Γ₀ Y₀ σ s₀ q₀
      a' = dq₁ N2 (Rτ₃ Γ) RY₀ σ υ s q₀
      F : Thᵉ N3 (suc m) → Set
      F = Gw (τ ⊙ᵉ σ) s r₀
      Fᴿ : Thᵉ N3 (suc m) → Set
      Fᴿ υ' = sndᵉ (RτD₃ Γ Y) (σ ⊙ᵉ υ') (res N2 RΓ₀ σ υ' s₀) (GR.lab σ s υ') (dres N2 RΓ₀ RY₀ σ υ' s₀ q₀)
      Fᴿ' : Thᵉ N3 (suc l) → Set
      Fᴿ' w = sndᵉ (RτD₃ Γ Y) ((σ ⊙ᵉ υ) ⊙ᵉ w) (res N2 RΓ₀ (σ ⊙ᵉ υ) w (GR.dec (σ ⊙ᵉ υ) s')) (GR.lab (σ ⊙ᵉ υ) s' w)
                    (dres N2 RΓ₀ RY₀ (σ ⊙ᵉ υ) w (GR.dec (σ ⊙ᵉ υ) s') a')
      Qf : (υ' : Thᵉ N3 (suc m)) → F υ'
      Qf υ' = D3.hY Γ Y (⊙ᵉ-assoc τ σ υ') (G.lab (τ ⊙ᵉ σ) s υ') _ (N2.ρD₂-nat Γ₀ Y₀ σ υ' s₀ q₀) (ix {N3} {suc m} {Fᴿ} Q υ')
      Q' = tab {N3} {suc m} {F} Qf
      bf : (w : Thᵉ N3 (suc l)) → Fᴿ' w
      bf w = dlab N2 (Rτ₃ Γ) RY₀ (sndᵉ (RτD₃ Γ Y)) σ υ w s q₀ (ix {N3} {suc m} {Fᴿ} Q (υ ⊙ᵉ w))
      D = dres N2 Γ₀ Y₀ (τ ⊙ᵉ σ) υ s₀ r₀
      DR = dres N2 RΓ₀ RY₀ σ υ s₀ q₀
      pa : trF {S = λ i → CS N3 Γ i} (λ i c → DSk N2 Γ₀ Y₀ i (G.dec i c)) e reflᶠ (dq₁ N2 Γ Y₀ (τ ⊙ᵉ σ) υ s r₀)
           ≡ᶠ D2.ρD₂ Γ₀ Y₀ (σ ⊙ᵉ υ) (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) s') a'
      pa = c-same
        (c-∘ (c-trF {S = λ i → CS N3 Γ i} (λ i c → DSk N2 Γ₀ Y₀ i (G.dec i c)) e reflᶠ (dq₁ N2 Γ Y₀ (τ ⊙ᵉ σ) υ s r₀))
             (c-co (apᶠ (DSk N2 Γ₀ Y₀ ((τ ⊙ᵉ σ) ⊙ᵉ υ)) (symᶠ (G.dec-res (τ ⊙ᵉ σ) υ s))) D))
        (c-eq (natCoe (DSk N2 RΓ₀ RY₀ (σ ⊙ᵉ υ)) (DSk N2 Γ₀ Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ))) (D2.ρD₂ Γ₀ Y₀ (σ ⊙ᵉ υ))
                      (symᶠ (GR.dec-res σ υ s)) DR)
         (c-∘ (c-co (apᶠ (DSk N2 Γ₀ Y₀ (τ ⊙ᵉ (σ ⊙ᵉ υ))) (symᶠ (GR.dec-res σ υ s)))
                    (D2.ρD₂ Γ₀ Y₀ (σ ⊙ᵉ υ) (res N2 RΓ₀ σ υ s₀) DR))
              (c-eq (symᶠ (N2.ρD₂-nat Γ₀ Y₀ σ υ s₀ q₀))
                    (c-trF {S = λ i → CS N2 Γ₀ i} (λ i c → DSk N2 Γ₀ Y₀ i c) e reflᶠ D))))
      pt : (w : Thᵉ N3 (suc l))
         → trG {S = λ i → CS N3 Γ i} {T = λ i c → DSk N2 Γ₀ Y₀ i (G.dec i c)} {U = λ _ _ → ⊤}
               (λ i c r _ → Gw i c r w) e reflᶠ pa (trF⊤ {S = λ i → CS N3 Γ i} e {s = G.res' (τ ⊙ᵉ σ) υ s} reflᶠ)
               (dlab N2 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s r₀ (ix {N3} {suc m} {F} Q' (υ ⊙ᵉ w)))
           ≡ᶠ D3.hY Γ Y (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (G.lab (τ ⊙ᵉ (σ ⊙ᵉ υ)) s' w) _
                    (N2.ρD₂-nat Γ₀ Y₀ (σ ⊙ᵉ υ) w (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) s') a')
                    (ix {N3} {suc l} {Fᴿ'} (tab {N3} {suc l} {Fᴿ'} bf) w)
      pt w = c-same
        (c-∘ (c-trG {S = λ i → CS N3 Γ i} {T = λ i c → DSk N2 Γ₀ Y₀ i (G.dec i c)} {U = λ _ _ → ⊤}
                    (λ i c r _ → Gw i c r w) e reflᶠ pa (trF⊤ {S = λ i → CS N3 Γ i} e reflᶠ)
                    (dlab N2 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s r₀ (ix {N3} {suc m} {F} Q' (υ ⊙ᵉ w))))
         (c-∘ (dlab-c N2 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s r₀ (ix {N3} {suc m} {F} Q' (υ ⊙ᵉ w)))
          (c-eq (ix-tab {N3} {suc m} {F} Qf (υ ⊙ᵉ w))
                (D3.hY-c Γ Y (⊙ᵉ-assoc τ σ (υ ⊙ᵉ w)) (G.lab (τ ⊙ᵉ σ) s (υ ⊙ᵉ w)) _ (N2.ρD₂-nat Γ₀ Y₀ σ (υ ⊙ᵉ w) s₀ q₀)
                      (ix {N3} {suc m} {Fᴿ} Q (υ ⊙ᵉ w))))))
        (c-∘ (D3.hY-c Γ Y (⊙ᵉ-assoc τ (σ ⊙ᵉ υ) w) (G.lab (τ ⊙ᵉ (σ ⊙ᵉ υ)) s' w) _
                   (N2.ρD₂-nat Γ₀ Y₀ (σ ⊙ᵉ υ) w (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) s') a')
                   (ix {N3} {suc l} {Fᴿ'} (tab {N3} {suc l} {Fᴿ'} bf) w))
         (c-eq (ix-tab {N3} {suc l} {Fᴿ'} bf w)
               (dlab-c N2 (Rτ₃ Γ) RY₀ (sndᵉ (RτD₃ Γ Y)) σ υ w s q₀ (ix {N3} {suc m} {Fᴿ} Q (υ ⊙ᵉ w)))))

    ρD₃-nat : {m l : ℕᵉ} (σ : Thᵉ (suc m) (suc d')) (υ : Thᵉ (suc l) (suc m)) (s : CS N3 (Rτ₃ Γ) σ)
              (q : DSk N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ s)
            → trF {S = λ i → CS N3 Γ i} (λ i c → DSk N3 Γ Y i c) (⊙ᵉ-assoc τ σ υ) reflᶠ
                  (dres N3 Γ Y (τ ⊙ᵉ σ) υ s (D3.ρD₃ Γ Y σ s q))
              ≡ᶠ D3.ρD₃ Γ Y (σ ⊙ᵉ υ) (res N3 (Rτ₃ Γ) σ υ s) (dres N3 (Rτ₃ Γ) (RτD₃ Γ Y) σ υ s q)
    ρD₃-nat {m} {l} σ υ s (q₀ , Q) =
      pairD {S = λ i → CS N3 Γ i} {A = λ i c → DSk N2 Γ₀ Y₀ i (G.dec i c)} {B = λ i c r → ΠTh N3 (suc l) (Gw i c r)}
            A.e reflᶠ A.pa
            (trG-tab {S = λ i → CS N3 Γ i} {T = λ i c → DSk N2 Γ₀ Y₀ i (G.dec i c)} Gw A.e reflᶠ A.pa
                     (λ w → dlab N2 Γ Y₀ Y₁ (τ ⊙ᵉ σ) υ w s A.r₀ (ix {N3} {suc m} {A.F} A.Q' (υ ⊙ᵉ w)))
             ∙ᶠ tab-cong {N3} {suc l} {Gw (τ ⊙ᵉ (σ ⊙ᵉ υ)) A.s' (D2.ρD₂ Γ₀ Y₀ (σ ⊙ᵉ υ) (G.dec (τ ⊙ᵉ (σ ⊙ᵉ υ)) A.s') A.a')} _ _ A.pt)
      where
        module A = At σ υ s q₀ Q
