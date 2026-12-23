{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The level-0 data factor through the restricted associator: dX ∘ κ₀ ≈ Ψ ∘
-- rst as substitutions.
--
-- Here κ₀ is the canonical substitution, dX sends the translated context to
-- V (LevelZero.Body), rst restricts the associator to the words that start
-- at the new root, and Ψ is the map of LevelZero.Step03.
--
-- Componentwise, against normal forms over X2 = Ξ ▷W 2 (the objects _ [
-- liftW 1 wk ∘ (wko ∘ wk) ]o and fstW 2, the letters gN, fN through liftW, h
-- and k Translation.CanonicalSubstitution's hvar 0 and kvar 0, the worlds
-- their composites, the lifts rfl, the values assocApp at the cell cellΞ):
--
--   E0, EL      L's objects (judgmentally), worlds and letters: through κ by
--               its components (Translation.CanonicalSubstitution.Base,
--               StepG) and natκ (Kp, Bf, Bg), through rst by liftW's word
--               part (LW, Yl);
--   Kĝ, Kf̂, Kĥ  the lifts through κ (𝒞t of a letter is a variable);
--   KPgf, …     the values through κ: LevelZero.Template.IL.P, assocApp-nat,
--               with the associator variable α7 read through the instance
--               and 𝒞b ∘ κ (CB, Bκ, from
--               Support.CanonicalSubstitutionBase.AtL.κ-base);
--   YPgf, …     the values through rst: AppRN.nat and Core.core (AppCore,
--               generic in the root);
--   e           dX ∘ Next.κ (tower zero) ≈s Ψ ∘ rst, one layer at a time
--               (layT, layOb).
--
-- κ is compared only as Translation.Tower.Next spells it: natκ is
-- instantiated generically in the level (NKL), and the core lemma
-- generically in the root (AppCore); instantiated directly, both comparisons
-- unfold κ or appR on both sides (past 2 minutes each).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step05 where

open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW ; hvar ; kvar ; wW ; lwk ; pvz2 ; pwk2)
import Cayley.Correctness.Translation.CanonicalSubstitution as SC
open import Cayley.Correctness.Translation.ConversionLemmas using (≈sV ; ,oˢ ; ≅substh)
open import Cayley.Correctness.Translation.Tower using (module Next ; tower ; Lvl)
open import Cayley.Correctness.Translation.Composition using ()
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Asc ; RT ; restC ; Ξ ; cellΞ ; r̂₀ ; rst)
open import Cayley.Comparison.FreeFace.LevelZero.Step03
open import Cayley.Comparison.Support.LevelZero.Body
  using (dL₀ ; dL ; dX ; module Sgf ; module Sfh ; module Sgfh ; module Sgfh')
open import Cayley.Correctness.Translation.Composition using (α7 ; s7 ; t7 ; wa7)
open import Cayley.Correctness.Translation.CanonicalPoint using (baseE ; prefS)
open import Cayley.Comparison.Support.CanonicalSubstitutionBase using (module AtL)
open import Cayley.Correctness.Translation.JExtensionBase using (≅rfl[])

------------------------------------------------------------------------
-- One layer of a comparison of two composites into a context extension.

layT : {Θ X Y Γ : Con} {A : Ty Γ} {d : Sub X Γ} {u : Tm X (A [ d ]T)} {k : Sub Θ X}
       {ψ : Sub Y Γ} {v : Tm Y (A [ ψ ]T)} {r : Sub Θ Y}
     → d ∘ k ≈s ψ ∘ r → u [ k ]t ≅ v [ r ]t → (d , u) ∘ k ≈s (ψ , v) ∘ r
layT e p = ≈sV (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s ∙s e ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘, refl≈s))
               (≅sym ≅[∘] ≅∙ ≅[] ≅vz ≅∙ p ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz))

layOb : {Θ X Y Γ : Con} {d : Sub X Γ} {o : Obj X} {k : Sub Θ X} {ψ : Sub Y Γ} {o' : Obj Y} {r : Sub Θ Y}
      → d ∘ k ≈s ψ ∘ r → o [ k ]o ≡ˢ o' [ r ]o → (d ,o o) ∘ k ≈s (ψ ,o o') ∘ r
layOb e p = ,o∘ ∙s ,oC e ∙s ,oˢ p ∙s sym≈s ,o∘

------------------------------------------------------------------------
-- The objects.

X2 : Con
X2 = Ξ ▷W suc (suc zero)

E0 : dL₀ ∘ Next.κ (tower zero) ≈s ΨL₀ ∘ rst
E0 = layOb (layOb (layOb (layOb (layOb (εη ∙s sym≈s εη) reflˢ) reflˢ) reflˢ) reflˢ) reflˢ

------------------------------------------------------------------------
-- The letters and the worlds.

κ1 : Sub X2 (𝒞C (ε ▷W suc zero))
κ1 = Next.κ (tower zero)

-- Translation.CanonicalSubstitution's modules at level 0, with their implicit
-- contexts spelled as in Translation.Tower.Next (Next.Ξ, the name): otherwise
-- every comparison with κ1 unfolds κ on both sides.
module B0 = SC.Base {Lvl.Γ (tower zero)} {Next.Ξ (tower zero)}
                    (Lvl.θ (tower zero)) (Lvl.yl (tower zero))
module NK = SC.NatK {Lvl.Γ (tower zero)} {Next.Ξ (tower zero)}
                    (Lvl.θ (tower zero)) (Lvl.yl (tower zero)) wk (Lvl.nθ (tower zero))

-- The word part of liftW (suc n) σ.
LW : {Γ Δ : Con} (n : ℕᵉ) (σ : Sub Δ Γ) → (wko ∘ wk) ∘ liftW (suc n) σ ≈s liftW n σ ∘ (wko ∘ wk)
LW n σ = ∘∘ ∙s ∘C refl≈s (∘C refl≈s (sym≈s ∘id) ∙s lwk ∙s ∘C refl≈s ∘id) ∙s sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘

-- vz through a lifted, converted substitution.
vzL : {Γ Δ : Con} {A : Ty Γ} {P : Sub Δ Γ} {A' : Ty Δ} {e : A' ≈ A [ P ]T} → vz [ P ↑ ∘ cc e ]t ≅ vz {A = A'}
vzL = ≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc

-- κ's word part (Translation.CanonicalSubstitution.NatK.natκ), generically in
-- the level and then at tower zero: instantiated directly, its κ is
-- elaborated with other implicit contexts than Translation.Tower.Next's, and
-- comparing the two unfolds κ (past 2 minutes); generically κ is stuck and
-- the comparison is cheap.
module NKL (Lv : Lvl) where
  open Lvl Lv
  Kp : 𝒞p (Γ ▷W m) ∘ Next.κ Lv ≈s liftW m wk ∘ (wko ∘ wk)
  Kp = SC.NatK.natκ θ yl wk nθ m

Kp : 𝒞p (ε ▷W suc zero) ∘ κ1 ≈s liftW (suc zero) wk ∘ (wko ∘ wk)
Kp = NKL.Kp (tower zero)

QL : (wko ∘ wk) ∘ SC.τ {Ξ} zero ≈s wW zero
QL = ∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o

QR : (wko ∘ wk) ∘ (liftW (suc zero) wk ∘ (wko ∘ wk)) ≈s liftW zero wk ∘ wW {Ξ} zero
QR = sym≈s ∘∘ ∙s ∘C (LW zero wk) refl≈s ∙s ∘∘ ∙s ∘C refl≈s ∘∘

-- κ₀'s letters f and g, moved along τ 0, are the word's (through liftW).
Bf : B0.f [ SC.τ zero ]t ≅ f₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t
Bf = ≅[] (≅sym ≅coe ≅∙ ≅sym pvz2 ≅∙ ≅[≈s] (NK.natκ zero)) ≅∙ ≅[∘]
     ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s QL ∙s sym≈s QR) ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[] ≅coe)

Bg : B0.g [ SC.τ zero ]t ≅ g₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t
Bg = ≅[] (≅sym ≅coe ≅∙ ≅sym pvz2 ≅∙ ≅[≈s] (sym≈s pwk2 ∙s ∘C refl≈s (NK.natκ zero))) ≅∙ ≅[∘]
     ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s (∘∘ ∙s ∘C refl≈s QL) ∙s sym≈s (∘∘ ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘ ∙s QR)))
     ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[] ≅coe)

-- The normal forms over X2: the letters through liftW, h and k the
-- variables, the worlds their composites.
fN : Tm X2 (hom (a₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o) (b₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o))
fN = coe hom[] (f₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t)
gN : Tm X2 (hom (b₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o) (c₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o))
gN = coe hom[] (g₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t)

-- The worlds through κ.
Ka : 𝒞w a₇ [ κ1 ]t ≅ hvar {Ξ} zero · kvar zero
Ka = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅sym ≅[∘]
     ≅∙ ≅[] (≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2
             ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh _ reflˢ)
     ≅∙ ≅vh ≅∙ ≅coe

Kx : 𝒞w x₇ [ κ1 ]t ≅ kvar {Ξ} zero
Kx = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh _ reflˢ

Kb : 𝒞w b₇ [ κ1 ]t ≅ fN · (hvar {Ξ} zero · kvar zero)
Kb = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅sym ≅[∘]
     ≅∙ ≅[] (≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh _ reflˢ)
     ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Bf ≅∙ ≅sym ≅coe) (≅coe ≅∙ ≅vh ≅∙ ≅coe)

Kc : 𝒞w c₇ [ κ1 ]t ≅ gN · (fN · (hvar {Ξ} zero · kvar zero))
Kc = ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wko2 ≅∙ ≅sym ≅[∘]
     ≅∙ ≅[] (≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅[] ≅wkh ≅∙ ≅wk2 ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅substh _ reflˢ)
     ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Bg ≅∙ ≅sym ≅coe)
                    (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Bf ≅∙ ≅sym ≅coe) (≅coe ≅∙ ≅vh ≅∙ ≅coe))

-- The letters and worlds through rst.
Yl : {a b : Obj (ε ▷W suc zero)} (u : Tm (ε ▷W suc zero) (hom a b))
   → wkh (wkh u (wko ∘ wk)) wk [ rst ]t ≅ u [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t
Yl u = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] (LW (suc zero) wk)

Hn : vh {a = oz} {oso (fstW zero)} [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t ≅ hvar {Ξ} zero
Hn = ≅sym ≅[∘] ≅∙ ≅[] (≅[] ≅coe ≅∙ vzL ≅∙ ≅sym ≅coe) ≅∙ ≅sym ≅wkh

Yk : kY [ rst ]t ≅ kvar {Ξ} zero
Yk = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] wk∘, ≅∙ ≅[] ≅coe ≅∙ vzL ≅∙ ≅sym ≅coe

Ya : waY [ rst ]t ≅ hvar {Ξ} zero · kvar zero
Ya = ≅·[] ≅∙ ≅· (≅coe ≅∙ Yl _ ≅∙ Hn) (≅coe ≅∙ Yk)

Yb : wbY [ rst ]t ≅ fN · (hvar {Ξ} zero · kvar zero)
Yb = ≅·[] ≅∙ ≅· (≅coe ≅∙ Yl _ ≅∙ ≅sym ≅coe) (≅coe ≅∙ Ya)

Yc : wcY [ rst ]t ≅ gN · (fN · (hvar {Ξ} zero · kvar zero))
Yc = ≅·[] ≅∙ ≅· (≅coe ≅∙ Yl _ ≅∙ ≅sym ≅coe) (≅coe ≅∙ Yb)

EL : dL ∘ κ1 ≈s ΨL ∘ rst
EL = layT (layT (layT (layT (layT (layT (layT E0
       (≅[] ≅coe ≅∙ Ka ≅∙ ≅sym (≅[] ≅coe ≅∙ Ya)))
       (≅[] ≅coe ≅∙ Kb ≅∙ ≅sym (≅[] ≅coe ≅∙ Yb)))
       (≅[] ≅coe ≅∙ Kc ≅∙ ≅sym (≅[] ≅coe ≅∙ Yc)))
       (≅[] ≅coe ≅∙ Kx ≅∙ ≅sym (≅[] ≅coe ≅∙ Yk)))
       (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] Kp ≅∙ ≅sym (≅[] ≅coe ≅∙ Yl _)))
       (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] Kp ≅∙ ≅sym (≅[] ≅coe ≅∙ Yl _)))
       (≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅[∘] ≅∙ ≅[≈s] Kp ≅∙ ≅sym (≅[] ≅coe ≅∙ Yl _))

------------------------------------------------------------------------
-- The lifts.

-- κ₀'s composites along τ 0.
Fh : (B0.f · B0.h) [ SC.τ zero ]t ≅ fN · (hvar {Ξ} zero · kvar zero)
Fh = ≅·[] ≅∙ ≅· (≅coe ≅∙ Bf ≅∙ ≅sym ≅coe) (≅coe ≅∙ ≅vh ≅∙ ≅coe)

Gfh : (B0.g · (B0.f · B0.h)) [ SC.τ zero ]t ≅ gN · (fN · (hvar {Ξ} zero · kvar zero))
Gfh = ≅·[] ≅∙ ≅· (≅coe ≅∙ Bg ≅∙ ≅sym ≅coe) (≅coe ≅∙ Fh)

Kĝ : 𝒞t g₇ [ κ1 ]t ≅ rfl (gN · (fN · (hvar {Ξ} zero · kvar zero)))
Kĝ = ≅[] (≅coe ≅∙ ≅coe ≅∙ ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘]))
     ≅∙ ≅wk2 ≅∙ ≅wko2 ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅wk2 ≅∙ ≅vz ≅∙ ≅coe) ≅∙ ≅rfl[] ≅∙ ≅rfl Gfh

Kf̂ : 𝒞t f₇ [ κ1 ]t ≅ rfl (fN · (hvar {Ξ} zero · kvar zero))
Kf̂ = ≅[] (≅coe ≅∙ ≅coe ≅∙ ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅sym ≅[∘])
     ≅∙ ≅wk2 ≅∙ ≅wko2 ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅vz ≅∙ ≅coe) ≅∙ ≅rfl[] ≅∙ ≅rfl Fh

Kĥ : 𝒞t h₇ [ κ1 ]t ≅ rfl (hvar {Ξ} zero · kvar zero)
Kĥ = ≅[] (≅coe ≅∙ ≅coe) ≅∙ ≅vz ≅∙ ≅coe

------------------------------------------------------------------------
-- The values.

-- 𝒞b along a word, against Translation.CanonicalPoint's baseE.
r2 : {A B C D E : Con} {Q : Sub B A} {a : Sub C B} {b : Sub D C} {t : Sub E D}
   → ((Q ∘ a) ∘ b) ∘ t ≈s Q ∘ ((a ∘ b) ∘ t)
r2 = ∘∘ ∙s ∘∘ ∙s ∘C refl≈s (sym≈s ∘∘)

CB : {Γ Z : Con} (m : ℕᵉ) (tw : Sub Z (𝒞C (Γ ▷W m))) → 𝒞b (Γ ▷W m) ∘ tw ≈s 𝒞b Γ ∘ baseE m tw
CB zero    tw = r2 ∙s r2 ∙s r2 ∙s r2 ∙s r2
CB (suc m) tw = r2 ∙s r2 ∙s CB m (prefS m tw)

pw : {A B C : Con} {T : Ty C} {Q : Sub C A} {σ : Sub B C} {u : Tm B (T [ σ ]T)} → (Q ∘ wk) ∘ (σ , u) ≈s Q ∘ σ
pw = ∘∘ ∙s ∘C refl≈s wk∘,
po : {A B C : Con} {Q : Sub C A} {σ : Sub B C} {o : Obj B} → (Q ∘ wko) ∘ (σ ,o o) ≈s Q ∘ σ
po = ∘∘ ∙s ∘C refl≈s wko∘,o

Bκ : 𝒞b (ε ▷W suc zero) ∘ κ1 ≈s wkW (suc (suc zero)) ,o fstW (suc (suc zero))
Bκ = CB (suc zero) κ1 ∙s id∘ ∙s AtL.κ-base (tower zero) ∙s id∘

-- The objects of the normal forms.
aN bN cN xN zN : Obj X2
aN = a₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o
bN = b₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o
cN = c₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o
xN = x₇ [ liftW (suc zero) wk ∘ (wko ∘ wk) ]o
zN = fstW (suc (suc zero))

-- α7 through a template instance and κ: the cell (Translation.Composition.Inst's
-- layers, then 𝒞b through κ, Bκ).
αgf : α7 [ Sgf.ι ∘ κ1 ]t ≅ cellΞ
αgf = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C Pι refl≈s ∙s ∘∘ ∙s ∘C refl≈s Bκ ∙s wko∘,o) ≅∙ ≅sym ≅coe
  where Pι = pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s po ∙s po ∙s po ∙s wko∘,o

αfh : α7 [ Sfh.ι ∘ κ1 ]t ≅ cellΞ
αfh = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C Pι refl≈s ∙s ∘∘ ∙s ∘C refl≈s Bκ ∙s wko∘,o) ≅∙ ≅sym ≅coe
  where Pι = pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s po ∙s po ∙s po ∙s wko∘,o

αgfh : α7 [ Sgfh.ι ∘ κ1 ]t ≅ cellΞ
αgfh = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C Pι refl≈s ∙s ∘∘ ∙s ∘C refl≈s Bκ ∙s wko∘,o) ≅∙ ≅sym ≅coe
  where Pι = pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s po ∙s po ∙s po ∙s wko∘,o

αgfh' : α7 [ Sgfh'.ι ∘ κ1 ]t ≅ cellΞ
αgfh' = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (sym≈s ∘∘ ∙s ∘C Pι refl≈s ∙s ∘∘ ∙s ∘C refl≈s Bκ ∙s wko∘,o) ≅∙ ≅sym ≅coe
  where Pι = pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s pw ∙s po ∙s po ∙s po ∙s wko∘,o

-- The letters of the four instances through κ.
Lκ : {a b : Obj (ε ▷W suc zero)} (u : Tm (ε ▷W suc zero) (hom a b))
   → coe hom[] (u [ 𝒞p (ε ▷W suc zero) ]t) [ κ1 ]t ≅ u [ liftW (suc zero) wk ∘ (wko ∘ wk) ]t
Lκ u = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] Kp

-- The values through κ, as assocApp at the cell and the normal forms.
KPgf : Sgf.P [ κ1 ]t ≅ assocApp cellΞ aN bN cN zN gN fN (hvar {Ξ} zero · kvar zero)
KPgf = ≅[] ≅coe ≅∙ ≅[∘]
       ≅∙ assocApp-nat (Sgf.ι ∘ κ1) α7 cellΞ _ _ _ _ s7 t7 wa7 gN fN (hvar zero · kvar zero) αgf
            (≅sym ≅[∘] ≅∙ ≅[] Sgf.Ls ≅∙ Lκ g₇ ≅∙ ≅sym ≅coe)
            (≅sym ≅[∘] ≅∙ ≅[] Sgf.Lt ≅∙ Lκ f₇ ≅∙ ≅sym ≅coe)
            (≅sym ≅[∘] ≅∙ ≅[] Sgf.Lwa ≅∙ Ka)

KPfh : Sfh.P [ κ1 ]t ≅ assocApp cellΞ xN aN bN zN fN (hvar {Ξ} zero) (kvar zero)
KPfh = ≅[] ≅coe ≅∙ ≅[∘]
       ≅∙ assocApp-nat (Sfh.ι ∘ κ1) α7 cellΞ _ _ _ _ s7 t7 wa7 fN (hvar zero) (kvar zero) αfh
            (≅sym ≅[∘] ≅∙ ≅[] Sfh.Ls ≅∙ Lκ f₇ ≅∙ ≅sym ≅coe)
            (≅sym ≅[∘] ≅∙ ≅[] Sfh.Lt ≅∙ Lκ h₇ ≅∙ Hn)
            (≅sym ≅[∘] ≅∙ ≅[] Sfh.Lwa ≅∙ Kx)

KPgfh : Sgfh.P [ κ1 ]t ≅ assocApp cellΞ xN aN cN zN (gN · fN) (hvar {Ξ} zero) (kvar zero)
KPgfh = ≅[] ≅coe ≅∙ ≅[∘]
        ≅∙ assocApp-nat (Sgfh.ι ∘ κ1) α7 cellΞ _ _ _ _ s7 t7 wa7 (gN · fN) (hvar zero) (kvar zero) αgfh
             (≅sym ≅[∘] ≅∙ ≅[] Sgfh.Ls ≅∙ Lκ (g₇ · f₇) ≅∙ ≅·[])
             (≅sym ≅[∘] ≅∙ ≅[] Sgfh.Lt ≅∙ Lκ h₇ ≅∙ Hn)
             (≅sym ≅[∘] ≅∙ ≅[] Sgfh.Lwa ≅∙ Kx)

KPgfh' : Sgfh'.P [ κ1 ]t ≅ assocApp cellΞ xN bN cN zN gN (fN · hvar {Ξ} zero) (kvar zero)
KPgfh' = ≅[] ≅coe ≅∙ ≅[∘]
         ≅∙ assocApp-nat (Sgfh'.ι ∘ κ1) α7 cellΞ _ _ _ _ s7 t7 wa7 gN (fN · hvar zero) (kvar zero) αgfh'
              (≅sym ≅[∘] ≅∙ ≅[] Sgfh'.Ls ≅∙ Lκ g₇ ≅∙ ≅sym ≅coe)
              (≅sym ≅[∘] ≅∙ ≅[] Sgfh'.Lt ≅∙ Lκ (f₇ · h₇) ≅∙ ≅·[] ≅∙ ≅· ≅refl (≅coe ≅∙ Hn))
              (≅sym ≅[∘] ≅∙ ≅[] Sgfh'.Lwa ≅∙ Kx)

-- The values through rst: RT's naturality (AppRN.nat), then the core
-- lemma (LevelZero.Step03.Core.core) back to assocApp, generically in the
-- root z: there z [ σ ]o is stuck, so the two appR's are syntactically
-- equal.  (At rst they are not: appR is transparent, and the junction
-- unfolds it on both sides, past 2 minutes.)
AppCore : {Δ Δ' : Con} (σ : Sub Δ' Δ) {z : Obj Δ} (t : Tm Δ (RT Δ z)) (cl : Tm Δ' (Asc [ ε ]T))
          (pt : t [ σ ]t ≅ restC cl (z [ σ ]o))
          (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a))
          (g' : Tm Δ' (hom (b [ σ ]o) (c [ σ ]o))) (f' : Tm Δ' (hom (a [ σ ]o) (b [ σ ]o)))
          (w' : Tm Δ' (hom (z [ σ ]o) (a [ σ ]o)))
        → g [ σ ]t ≅ g' → f [ σ ]t ≅ f' → w [ σ ]t ≅ w'
        → appR t a b c g f w [ σ ]t ≅ assocApp cl (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) (z [ σ ]o) g' f' w'
AppCore σ {z} t cl pt a b c g f w g' f' w' pg pf pw =
  AppRN.nat σ t (restC cl (z [ σ ]o)) pt a b c g f w g' f' w' pg pf pw
  ≅∙ ≅sym (≈t→≅ (Core.core cl (z [ σ ]o) (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' w'))

pt : vR [ rst ]t ≅ r̂₀
pt = ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe

YPgf : Ψgf [ rst ]t ≅ assocApp cellΞ aN bN cN zN gN fN (hvar {Ξ} zero · kvar zero)
YPgf = AppCore rst vR cellΞ pt aY bY cY gY fY waY gN fN (hvar zero · kvar zero)
         (Yl _ ≅∙ ≅sym ≅coe) (Yl _ ≅∙ ≅sym ≅coe) Ya

YPfh : Ψfh [ rst ]t ≅ assocApp cellΞ xN aN bN zN fN (hvar {Ξ} zero) (kvar zero)
YPfh = AppCore rst vR cellΞ pt xY aY bY fY hY kY fN (hvar zero) (kvar zero)
         (Yl _ ≅∙ ≅sym ≅coe) (Yl _ ≅∙ Hn) Yk

YPgfh : Ψgfh [ rst ]t ≅ assocApp cellΞ xN aN cN zN (gN · fN) (hvar {Ξ} zero) (kvar zero)
YPgfh = AppCore rst vR cellΞ pt xY aY cY (gY · fY) hY kY (gN · fN) (hvar zero) (kvar zero)
          (≅·[] ≅∙ ≅· (≅coe ≅∙ Yl _ ≅∙ ≅sym ≅coe) (≅coe ≅∙ Yl _ ≅∙ ≅sym ≅coe)) (Yl _ ≅∙ Hn) Yk

YPgfh' : Ψgfh' [ rst ]t ≅ assocApp cellΞ xN bN cN zN gN (fN · hvar {Ξ} zero) (kvar zero)
YPgfh' = AppCore rst vR cellΞ pt xY bY cY gY (fY · hY) kY gN (fN · hvar zero) (kvar zero)
           (Yl _ ≅∙ ≅sym ≅coe) (≅·[] ≅∙ ≅· (≅coe ≅∙ Yl _ ≅∙ ≅sym ≅coe) (≅coe ≅∙ Yl _ ≅∙ Hn)) Yk

------------------------------------------------------------------------
-- The factorisation.

e : dX ∘ Next.κ (tower zero) ≈s Ψ ∘ rst
e = layT (layT (layT (layT (layT (layT (layT EL
      (≅[] ≅coe ≅∙ KPgf ≅∙ ≅sym (≅[] ≅coe ≅∙ YPgf)))
      (≅[] ≅coe ≅∙ KPfh ≅∙ ≅sym (≅[] ≅coe ≅∙ YPfh)))
      (≅[] ≅coe ≅∙ KPgfh ≅∙ ≅sym (≅[] ≅coe ≅∙ YPgfh)))
      (≅[] ≅coe ≅∙ KPgfh' ≅∙ ≅sym (≅[] ≅coe ≅∙ YPgfh')))
      (≅[] (≅coe ≅∙ ≅coe) ≅∙ Kĝ ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅rfl[] ≅∙ ≅rfl Yc)))
      (≅[] (≅coe ≅∙ ≅coe) ≅∙ Kf̂ ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅rfl[] ≅∙ ≅rfl Yb)))
      (≅[] (≅coe ≅∙ ≅coe) ≅∙ Kĥ ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅rfl[] ≅∙ ≅rfl Ya))
