{-# OPTIONS --two-level --without-K --termination-depth=2 --lossy-unification #-}

------------------------------------------------------------------------
-- The composition of arrows at vertices, edges, and triangles respects outer
-- equality in all its data.
--
-- The composition section of the letter tower (Composition.Main.C3S.mc₂)
-- has three label formers: the vertex composition mv (level 1), NatI's
-- compN (level 2) and HomT's compT (level 3, moved by Composition.Step04's
-- triCoe and by the transfer).  Each is compared relationally, as
-- FaceRestriction.Step01 does for the letter tower's homN and homT: the raw
-- data as one packed outer equality, every argument a coercion (CoeOf), and
-- the output a coercion of the other side's output.
--
--   PkVm, mv-c     level 1: (type of objects, graph, composition);
--   compN-c        level 2: NatI's nine parameters
--                  (FaceRestriction.Step01.PkN), six objects, three object
--                  paths, four vertex letters, the two NatI labels;
--   compT-c        level 3: HomT's nineteen parameters
--                  (FaceRestriction.Step01.PkT), nine objects, nine object
--                  paths, three TriO labels, six vertex letters, six NatI
--                  labels, the two HomT labels;
--   c-triCoe       triCoe is a coercion.
-- Each proof matches the pack first, then every coercion on reflᶠ (outer
-- K).
------------------------------------------------------------------------

module Cayley.Comparison.Model.FaceRestriction.Step02 where

open import Cayley.Foundations.Prelude
open import Cayley.Comparison.DependentSide.Tower using (_≡ᶠ_ ; reflᶠ)
open import Cayley.Comparison.Model.Reindexing using (CoeOf ; cmk)
open import Cayley.Comparison.Naturality.Relation using (module NatI)
open import Cayley.Comparison.Naturality.Triangles.Generic using (Tri)
open import Cayley.Comparison.Naturality.Triangles.Objects using (module ObjT)
open import Cayley.Comparison.Naturality.Triangles.Letters using (module HomT)
open import Cayley.Comparison.Model.Nerve.Coercions using (TlmTy)
open import Cayley.Comparison.Model.Letters.Composition.Step04 using (triCoe)
open import Cayley.Comparison.Model.FaceRestriction.Step01 using (Mt ; St ; Smt ; PkN ; PkT)

------------------------------------------------------------------------
-- triCoe is a coercion.

c-triCoe : {A₁ A₂ A₃ : Set} {A₁₂ : A₁ → A₂ → Set} {A₂₃ : A₂ → A₃ → Set} {A₁₃ : A₁ → A₃ → Set} (T : Tri A₁₂ A₂₃ A₁₃)
           {a₁ : A₁} {a₂ : A₂} {a₃ : A₃} {h h' : A₁₂ a₁ a₂} {k k' : A₂₃ a₂ a₃} {l l' : A₁₃ a₁ a₃}
           (eh : h ≡ᶠ h') (ek : k ≡ᶠ k') (el : l ≡ᶠ l') (t : T a₁ a₂ a₃ h k l)
         → CoeOf (triCoe T eh ek el t) t
c-triCoe T reflᶠ reflᶠ reflᶠ t = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Level 1.

PkVm : Set₁
PkVm = Σ Set (λ O → Σ (O → O → Set) (λ H → Mt O H))

mv-c : {Oᵃ Oᵇ : Set} {Hᵃ : Oᵃ → Oᵃ → Set} {Hᵇ : Oᵇ → Oᵇ → Set} {mᵃ : Mt Oᵃ Hᵃ} {mᵇ : Mt Oᵇ Hᵇ}
     → _≡ᶠ_ {A = PkVm} (Oᵃ , (Hᵃ , mᵃ)) (Oᵇ , (Hᵇ , mᵇ))
     → {a b c : Oᵃ} {a' b' c' : Oᵇ} → CoeOf a' a → CoeOf b' b → CoeOf c' c
     → {u : Hᵃ b c} {w : Hᵃ a b} {u' : Hᵇ b' c'} {w' : Hᵇ a' b'} → CoeOf u' u → CoeOf w' w
     → CoeOf (mᵇ a' b' c' u' w') (mᵃ a b c u w)
mv-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Level 2.

compN-c : {Oᵃ' Oᵃ : Set} {ιᵃ : Oᵃ' → Oᵃ} {Hᵃ' : Oᵃ' → Oᵃ' → Set} {Hᵃ : Oᵃ → Oᵃ → Set} {mᵃ' : Mt Oᵃ' Hᵃ'} {mᵃ : Mt Oᵃ Hᵃ}
          {Sᵃ : St ιᵃ Hᵃ' Hᵃ} {Smᵃ : Smt ιᵃ Hᵃ' Hᵃ mᵃ' mᵃ Sᵃ}
          {Oᵇ' Oᵇ : Set} {ιᵇ : Oᵇ' → Oᵇ} {Hᵇ' : Oᵇ' → Oᵇ' → Set} {Hᵇ : Oᵇ → Oᵇ → Set} {mᵇ' : Mt Oᵇ' Hᵇ'} {mᵇ : Mt Oᵇ Hᵇ}
          {Sᵇ : St ιᵇ Hᵇ' Hᵇ} {Smᵇ : Smt ιᵇ Hᵇ' Hᵇ mᵇ' mᵇ Sᵇ}
        → _≡ᶠ_ {A = PkN} (Oᵃ' , (Oᵃ , (ιᵃ , (Hᵃ' , (Hᵃ , (mᵃ' , (mᵃ , (Sᵃ , Smᵃ))))))))
                         (Oᵇ' , (Oᵇ , (ιᵇ , (Hᵇ' , (Hᵇ , (mᵇ' , (mᵇ , (Sᵇ , Smᵇ))))))))
        → {a₁ b₁ c₁ : Oᵃ'} {a₂ b₂ c₂ : Oᵃ} {a₁' b₁' c₁' : Oᵇ'} {a₂' b₂' c₂' : Oᵇ}
        → CoeOf a₁' a₁ → CoeOf b₁' b₁ → CoeOf c₁' c₁ → CoeOf a₂' a₂ → CoeOf b₂' b₂ → CoeOf c₂' c₂
        → {pa : ιᵃ a₁ ≡ a₂} {pb : ιᵃ b₁ ≡ b₂} {pc : ιᵃ c₁ ≡ c₂} {pa' : ιᵇ a₁' ≡ a₂'} {pb' : ιᵇ b₁' ≡ b₂'} {pc' : ιᵇ c₁' ≡ c₂'}
        → CoeOf pa' pa → CoeOf pb' pb → CoeOf pc' pc
        → {s₁ : Hᵃ' b₁ c₁} {s₂ : Hᵃ b₂ c₂} {t₁ : Hᵃ' a₁ b₁} {t₂ : Hᵃ a₂ b₂}
          {s₁' : Hᵇ' b₁' c₁'} {s₂' : Hᵇ b₂' c₂'} {t₁' : Hᵇ' a₁' b₁'} {t₂' : Hᵇ a₂' b₂'}
        → CoeOf s₁' s₁ → CoeOf s₂' s₂ → CoeOf t₁' t₁ → CoeOf t₂' t₂
        → {sᵣ : NatI.homN ιᵃ Hᵃ' Hᵃ mᵃ' mᵃ Sᵃ Smᵃ pb pc s₁ s₂} {tᵣ : NatI.homN ιᵃ Hᵃ' Hᵃ mᵃ' mᵃ Sᵃ Smᵃ pa pb t₁ t₂}
          {sᵣ' : NatI.homN ιᵇ Hᵇ' Hᵇ mᵇ' mᵇ Sᵇ Smᵇ pb' pc' s₁' s₂'} {tᵣ' : NatI.homN ιᵇ Hᵇ' Hᵇ mᵇ' mᵇ Sᵇ Smᵇ pa' pb' t₁' t₂'}
        → CoeOf sᵣ' sᵣ → CoeOf tᵣ' tᵣ
        → CoeOf (NatI.compN ιᵇ Hᵇ' Hᵇ mᵇ' mᵇ Sᵇ Smᵇ pa' pb' pc' sᵣ' tᵣ') (NatI.compN ιᵃ Hᵃ' Hᵃ mᵃ' mᵃ Sᵃ Smᵃ pa pb pc sᵣ tᵣ)
compN-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ

------------------------------------------------------------------------
-- Level 3.

compT-c : {O₁ᵃ O₂ᵃ O₃ᵃ : Set} {ι₁ᵃ : O₁ᵃ → O₂ᵃ} {ι₂ᵃ : O₂ᵃ → O₃ᵃ}
          {H₁ᵃ : O₁ᵃ → O₁ᵃ → Set} {H₂ᵃ : O₂ᵃ → O₂ᵃ → Set} {H₃ᵃ : O₃ᵃ → O₃ᵃ → Set}
          {m₁ᵃ : Mt O₁ᵃ H₁ᵃ} {m₂ᵃ : Mt O₂ᵃ H₂ᵃ} {m₃ᵃ : Mt O₃ᵃ H₃ᵃ}
          {S₁ᵃ : St ι₁ᵃ H₁ᵃ H₂ᵃ} {Sm₁ᵃ : Smt ι₁ᵃ H₁ᵃ H₂ᵃ m₁ᵃ m₂ᵃ S₁ᵃ}
          {S₂ᵃ : St ι₂ᵃ H₂ᵃ H₃ᵃ} {Sm₂ᵃ : Smt ι₂ᵃ H₂ᵃ H₃ᵃ m₂ᵃ m₃ᵃ S₂ᵃ}
          {S₁₃ᵃ : St (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ} {Sm₁₃ᵃ : Smt (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ m₁ᵃ m₃ᵃ S₁₃ᵃ}
          {Tlᵃ : (a b : O₁ᵃ) → Tri (S₁ᵃ a b) (S₂ᵃ (ι₁ᵃ a) (ι₁ᵃ b)) (S₁₃ᵃ a b)}
          {Tlmᵃ : TlmTy ι₁ᵃ ι₂ᵃ H₁ᵃ H₂ᵃ H₃ᵃ m₁ᵃ m₂ᵃ m₃ᵃ S₁ᵃ Sm₁ᵃ S₂ᵃ Sm₂ᵃ S₁₃ᵃ Sm₁₃ᵃ Tlᵃ}
          {O₁ᵇ O₂ᵇ O₃ᵇ : Set} {ι₁ᵇ : O₁ᵇ → O₂ᵇ} {ι₂ᵇ : O₂ᵇ → O₃ᵇ}
          {H₁ᵇ : O₁ᵇ → O₁ᵇ → Set} {H₂ᵇ : O₂ᵇ → O₂ᵇ → Set} {H₃ᵇ : O₃ᵇ → O₃ᵇ → Set}
          {m₁ᵇ : Mt O₁ᵇ H₁ᵇ} {m₂ᵇ : Mt O₂ᵇ H₂ᵇ} {m₃ᵇ : Mt O₃ᵇ H₃ᵇ}
          {S₁ᵇ : St ι₁ᵇ H₁ᵇ H₂ᵇ} {Sm₁ᵇ : Smt ι₁ᵇ H₁ᵇ H₂ᵇ m₁ᵇ m₂ᵇ S₁ᵇ}
          {S₂ᵇ : St ι₂ᵇ H₂ᵇ H₃ᵇ} {Sm₂ᵇ : Smt ι₂ᵇ H₂ᵇ H₃ᵇ m₂ᵇ m₃ᵇ S₂ᵇ}
          {S₁₃ᵇ : St (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ} {Sm₁₃ᵇ : Smt (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ m₁ᵇ m₃ᵇ S₁₃ᵇ}
          {Tlᵇ : (a b : O₁ᵇ) → Tri (S₁ᵇ a b) (S₂ᵇ (ι₁ᵇ a) (ι₁ᵇ b)) (S₁₃ᵇ a b)}
          {Tlmᵇ : TlmTy ι₁ᵇ ι₂ᵇ H₁ᵇ H₂ᵇ H₃ᵇ m₁ᵇ m₂ᵇ m₃ᵇ S₁ᵇ Sm₁ᵇ S₂ᵇ Sm₂ᵇ S₁₃ᵇ Sm₁₃ᵇ Tlᵇ}
        → _≡ᶠ_ {A = PkT} (O₁ᵃ , (O₂ᵃ , (O₃ᵃ , (ι₁ᵃ , (ι₂ᵃ , (H₁ᵃ , (H₂ᵃ , (H₃ᵃ , (m₁ᵃ , (m₂ᵃ , (m₃ᵃ ,
                          (S₁ᵃ , (Sm₁ᵃ , (S₂ᵃ , (Sm₂ᵃ , (S₁₃ᵃ , (Sm₁₃ᵃ , (Tlᵃ , Tlmᵃ))))))))))))))))))
                         (O₁ᵇ , (O₂ᵇ , (O₃ᵇ , (ι₁ᵇ , (ι₂ᵇ , (H₁ᵇ , (H₂ᵇ , (H₃ᵇ , (m₁ᵇ , (m₂ᵇ , (m₃ᵇ ,
                          (S₁ᵇ , (Sm₁ᵇ , (S₂ᵇ , (Sm₂ᵇ , (S₁₃ᵇ , (Sm₁₃ᵇ , (Tlᵇ , Tlmᵇ))))))))))))))))))
        -- the three objects a, b, c, each at the three vertices
        → {a₁ b₁ c₁ : O₁ᵃ} {a₂ b₂ c₂ : O₂ᵃ} {a₃ b₃ c₃ : O₃ᵃ} {a₁' b₁' c₁' : O₁ᵇ} {a₂' b₂' c₂' : O₂ᵇ} {a₃' b₃' c₃' : O₃ᵇ}
        → CoeOf a₁' a₁ → CoeOf a₂' a₂ → CoeOf a₃' a₃
        → CoeOf b₁' b₁ → CoeOf b₂' b₂ → CoeOf b₃' b₃
        → CoeOf c₁' c₁ → CoeOf c₂' c₂ → CoeOf c₃' c₃
        -- their edge paths and triangle labels
        → {pa₁₂ : ι₁ᵃ a₁ ≡ a₂} {pa₂₃ : ι₂ᵃ a₂ ≡ a₃} {pa₁₃ : ι₂ᵃ (ι₁ᵃ a₁) ≡ a₃}
          {pa₁₂' : ι₁ᵇ a₁' ≡ a₂'} {pa₂₃' : ι₂ᵇ a₂' ≡ a₃'} {pa₁₃' : ι₂ᵇ (ι₁ᵇ a₁') ≡ a₃'}
        → CoeOf pa₁₂' pa₁₂ → CoeOf pa₂₃' pa₂₃ → CoeOf pa₁₃' pa₁₃
        → {paᵀ : ObjT.TriO ι₁ᵃ ι₂ᵃ pa₁₂ pa₂₃ pa₁₃} {paᵀ' : ObjT.TriO ι₁ᵇ ι₂ᵇ pa₁₂' pa₂₃' pa₁₃'} → CoeOf paᵀ' paᵀ
        → {pb₁₂ : ι₁ᵃ b₁ ≡ b₂} {pb₂₃ : ι₂ᵃ b₂ ≡ b₃} {pb₁₃ : ι₂ᵃ (ι₁ᵃ b₁) ≡ b₃}
          {pb₁₂' : ι₁ᵇ b₁' ≡ b₂'} {pb₂₃' : ι₂ᵇ b₂' ≡ b₃'} {pb₁₃' : ι₂ᵇ (ι₁ᵇ b₁') ≡ b₃'}
        → CoeOf pb₁₂' pb₁₂ → CoeOf pb₂₃' pb₂₃ → CoeOf pb₁₃' pb₁₃
        → {pbᵀ : ObjT.TriO ι₁ᵃ ι₂ᵃ pb₁₂ pb₂₃ pb₁₃} {pbᵀ' : ObjT.TriO ι₁ᵇ ι₂ᵇ pb₁₂' pb₂₃' pb₁₃'} → CoeOf pbᵀ' pbᵀ
        → {pc₁₂ : ι₁ᵃ c₁ ≡ c₂} {pc₂₃ : ι₂ᵃ c₂ ≡ c₃} {pc₁₃ : ι₂ᵃ (ι₁ᵃ c₁) ≡ c₃}
          {pc₁₂' : ι₁ᵇ c₁' ≡ c₂'} {pc₂₃' : ι₂ᵇ c₂' ≡ c₃'} {pc₁₃' : ι₂ᵇ (ι₁ᵇ c₁') ≡ c₃'}
        → CoeOf pc₁₂' pc₁₂ → CoeOf pc₂₃' pc₂₃ → CoeOf pc₁₃' pc₁₃
        → {pcᵀ : ObjT.TriO ι₁ᵃ ι₂ᵃ pc₁₂ pc₂₃ pc₁₃} {pcᵀ' : ObjT.TriO ι₁ᵇ ι₂ᵇ pc₁₂' pc₂₃' pc₁₃'} → CoeOf pcᵀ' pcᵀ
        -- the vertex letters of s : b → c and t : a → b
        → {s₁ : H₁ᵃ b₁ c₁} {s₂ : H₂ᵃ b₂ c₂} {s₃ : H₃ᵃ b₃ c₃} {s₁' : H₁ᵇ b₁' c₁'} {s₂' : H₂ᵇ b₂' c₂'} {s₃' : H₃ᵇ b₃' c₃'}
        → CoeOf s₁' s₁ → CoeOf s₂' s₂ → CoeOf s₃' s₃
        → {t₁ : H₁ᵃ a₁ b₁} {t₂ : H₂ᵃ a₂ b₂} {t₃ : H₃ᵃ a₃ b₃} {t₁' : H₁ᵇ a₁' b₁'} {t₂' : H₂ᵇ a₂' b₂'} {t₃' : H₃ᵇ a₃' b₃'}
        → CoeOf t₁' t₁ → CoeOf t₂' t₂ → CoeOf t₃' t₃
        -- their edge labels
        → {s₁₂ : NatI.homN ι₁ᵃ H₁ᵃ H₂ᵃ m₁ᵃ m₂ᵃ S₁ᵃ Sm₁ᵃ pb₁₂ pc₁₂ s₁ s₂}
          {s₂₃ : NatI.homN ι₂ᵃ H₂ᵃ H₃ᵃ m₂ᵃ m₃ᵃ S₂ᵃ Sm₂ᵃ pb₂₃ pc₂₃ s₂ s₃}
          {s₁₃ : NatI.homN (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ m₁ᵃ m₃ᵃ S₁₃ᵃ Sm₁₃ᵃ pb₁₃ pc₁₃ s₁ s₃}
          {s₁₂' : NatI.homN ι₁ᵇ H₁ᵇ H₂ᵇ m₁ᵇ m₂ᵇ S₁ᵇ Sm₁ᵇ pb₁₂' pc₁₂' s₁' s₂'}
          {s₂₃' : NatI.homN ι₂ᵇ H₂ᵇ H₃ᵇ m₂ᵇ m₃ᵇ S₂ᵇ Sm₂ᵇ pb₂₃' pc₂₃' s₂' s₃'}
          {s₁₃' : NatI.homN (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ m₁ᵇ m₃ᵇ S₁₃ᵇ Sm₁₃ᵇ pb₁₃' pc₁₃' s₁' s₃'}
        → CoeOf s₁₂' s₁₂ → CoeOf s₂₃' s₂₃ → CoeOf s₁₃' s₁₃
        → {t₁₂ : NatI.homN ι₁ᵃ H₁ᵃ H₂ᵃ m₁ᵃ m₂ᵃ S₁ᵃ Sm₁ᵃ pa₁₂ pb₁₂ t₁ t₂}
          {t₂₃ : NatI.homN ι₂ᵃ H₂ᵃ H₃ᵃ m₂ᵃ m₃ᵃ S₂ᵃ Sm₂ᵃ pa₂₃ pb₂₃ t₂ t₃}
          {t₁₃ : NatI.homN (λ a → ι₂ᵃ (ι₁ᵃ a)) H₁ᵃ H₃ᵃ m₁ᵃ m₃ᵃ S₁₃ᵃ Sm₁₃ᵃ pa₁₃ pb₁₃ t₁ t₃}
          {t₁₂' : NatI.homN ι₁ᵇ H₁ᵇ H₂ᵇ m₁ᵇ m₂ᵇ S₁ᵇ Sm₁ᵇ pa₁₂' pb₁₂' t₁' t₂'}
          {t₂₃' : NatI.homN ι₂ᵇ H₂ᵇ H₃ᵇ m₂ᵇ m₃ᵇ S₂ᵇ Sm₂ᵇ pa₂₃' pb₂₃' t₂' t₃'}
          {t₁₃' : NatI.homN (λ a → ι₂ᵇ (ι₁ᵇ a)) H₁ᵇ H₃ᵇ m₁ᵇ m₃ᵇ S₁₃ᵇ Sm₁₃ᵇ pa₁₃' pb₁₃' t₁' t₃'}
        → CoeOf t₁₂' t₁₂ → CoeOf t₂₃' t₂₃ → CoeOf t₁₃' t₁₃
        -- the two triangle labels
        → {sᵀ : HomT.homT ι₁ᵃ ι₂ᵃ H₁ᵃ H₂ᵃ H₃ᵃ m₁ᵃ m₂ᵃ m₃ᵃ S₁ᵃ Sm₁ᵃ S₂ᵃ Sm₂ᵃ S₁₃ᵃ Sm₁₃ᵃ Tlᵃ Tlmᵃ
                               pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ s₁ s₂ s₃ s₁₂ s₂₃ s₁₃}
          {tᵀ : HomT.homT ι₁ᵃ ι₂ᵃ H₁ᵃ H₂ᵃ H₃ᵃ m₁ᵃ m₂ᵃ m₃ᵃ S₁ᵃ Sm₁ᵃ S₂ᵃ Sm₂ᵃ S₁₃ᵃ Sm₁₃ᵃ Tlᵃ Tlmᵃ
                               pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ t₁ t₂ t₃ t₁₂ t₂₃ t₁₃}
          {sᵀ' : HomT.homT ι₁ᵇ ι₂ᵇ H₁ᵇ H₂ᵇ H₃ᵇ m₁ᵇ m₂ᵇ m₃ᵇ S₁ᵇ Sm₁ᵇ S₂ᵇ Sm₂ᵇ S₁₃ᵇ Sm₁₃ᵇ Tlᵇ Tlmᵇ
                                pb₁₂' pb₂₃' pb₁₃' pbᵀ' pc₁₂' pc₂₃' pc₁₃' pcᵀ' s₁' s₂' s₃' s₁₂' s₂₃' s₁₃'}
          {tᵀ' : HomT.homT ι₁ᵇ ι₂ᵇ H₁ᵇ H₂ᵇ H₃ᵇ m₁ᵇ m₂ᵇ m₃ᵇ S₁ᵇ Sm₁ᵇ S₂ᵇ Sm₂ᵇ S₁₃ᵇ Sm₁₃ᵇ Tlᵇ Tlmᵇ
                                pa₁₂' pa₂₃' pa₁₃' paᵀ' pb₁₂' pb₂₃' pb₁₃' pbᵀ' t₁' t₂' t₃' t₁₂' t₂₃' t₁₃'}
        → CoeOf sᵀ' sᵀ → CoeOf tᵀ' tᵀ
        → CoeOf (HomT.compT ι₁ᵇ ι₂ᵇ H₁ᵇ H₂ᵇ H₃ᵇ m₁ᵇ m₂ᵇ m₃ᵇ S₁ᵇ Sm₁ᵇ S₂ᵇ Sm₂ᵇ S₁₃ᵇ Sm₁₃ᵇ Tlᵇ Tlmᵇ
                             pa₁₂' pa₂₃' pa₁₃' paᵀ' pb₁₂' pb₂₃' pb₁₃' pbᵀ' pc₁₂' pc₂₃' pc₁₃' pcᵀ' sᵀ' tᵀ')
                (HomT.compT ι₁ᵃ ι₂ᵃ H₁ᵃ H₂ᵃ H₃ᵃ m₁ᵃ m₂ᵃ m₃ᵃ S₁ᵃ Sm₁ᵃ S₂ᵃ Sm₂ᵃ S₁₃ᵃ Sm₁₃ᵃ Tlᵃ Tlmᵃ
                             pa₁₂ pa₂₃ pa₁₃ paᵀ pb₁₂ pb₂₃ pb₁₃ pbᵀ pc₁₂ pc₂₃ pc₁₃ pcᵀ sᵀ tᵀ)
compT-c reflᶠ (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ)
        (cmk reflᶠ reflᶠ) (cmk reflᶠ reflᶠ) = cmk reflᶠ reflᶠ
