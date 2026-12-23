{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The two ends of the associator's translated body read the associator only
-- at four words, each of which starts at the base object.
--
-- X = ε ▷W 1 is the associator's word a b c g f x h; bodyα's ends are (g ·
-- f) · h and g · (f · h).  Their translations use four templates
-- (Translation.Composition.compT): at g · f, f · h, (g · f) · h and g · (f ·
-- h), all at the base object y = 𝒞y X.  V is the context of their data, with
-- no associator:
--
--   L        the objects y a b c x, the worlds wa wb wc wx (from y), and
--            the letters g f h;
--   V        L, then the associator's values at the four words,
--              P_gf   : (g · f) · wa ≡ g · (f · wa),
--              P_fh   : (f · h) · wx ≡ f · (h · wx),
--              P_gfh  : ((g · f) · h) · wx ≡ (g · f) · (h · wx),
--              P_gfh' : (g · (f · h)) · wx ≡ g · ((f · h) · wx),
--            then the lifts ĝ, f̂, ĥ.
--
-- dX : 𝒞C X → V sends the objects, worlds, letters and lifts to those of 𝒞C
-- X, and the P's to the associator of 𝒞C X's base at the four words, each
-- rooted at 𝒞y X (LevelZero.Template.IL.P); it reads the associator nowhere
-- else.  Over V, the four templates are LevelZero.Template.UZ.T̃mpl at V's
-- data (Êgf, Êfh, ÊL, ÊR), and
--
--   endL   𝒞t ((g · f) · h) ≅ ÊL [ dX ]t
--   endR   𝒞t (g · (f · h)) ≅ ÊR [ dX ]t
--
-- by LevelZero.Template.Sup.compT-sup at each template, and the naturality
-- of the instances (UZ.ĨN).  Syntactic: every reading at once.
--
-- X and the components of 𝒞C X are spelled out in full, as Sup spells
-- them (ε ▷W suc zero, 𝒞y (ε ▷W suc zero), coe hom[] (g₇ [ 𝒞p … ]t),
-- …), never through named abbreviations: with abbreviations, comparing
-- an instance of the template with Sup's (Kgf) ran past 5 minutes,
-- through the conversion proofs inside the instances.  dL is built one named
-- layer at a time: as one nested pairing it ran past 20 GB.
------------------------------------------------------------------------

module Cayley.Comparison.Support.LevelZero.Body where

open import Agda.Primitive
open import Agda.Builtin.Equality
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Generic using (homAtG)
open import Cayley.Correctness.Translation.Translation
open import Cayley.Correctness.Translation.Words
open AssocWord
open import Cayley.Correctness.Translation.Composition using (W1)
open import Cayley.Comparison.Support.LevelZero.Template using (module UZ ; module Sup)

open UZ ε using (Ũ₈ ; T̃mpl ; module Ĩnst ; module ĨN)

-- An identity type, substituted, componentwise.
IdS : {Γ Δ : Con} {A : Ty Γ} {s t : Tm Γ A} (σ : Sub Δ Γ) {A' : Ty Δ} {s' t' : Tm Δ A'}
    → A [ σ ]T ≈ A' → s [ σ ]t ≅ s' → t [ σ ]t ≅ t' → Id A s t [ σ ]T ≈ Id A' s' t'
IdS σ eA ps pt = tr≈ Id[] (IdC eA (≅→≈t (≅coe ≅∙ ps)) (≅→≈t (≅coe ≅∙ pt)))

-- A composite, substituted.
·S : {Γ Δ : Con} {a b c : Obj Γ} {s : Tm Γ (hom b c)} {t : Tm Γ (hom a b)} (σ : Sub Δ Γ)
     {a' b' c' : Obj Δ} {s' : Tm Δ (hom b' c')} {t' : Tm Δ (hom a' b')}
   → a [ σ ]o ≡ˢ a' → b [ σ ]o ≡ˢ b' → c [ σ ]o ≡ˢ c'
   → s [ σ ]t ≅ s' → t [ σ ]t ≅ t' → (s · t) [ σ ]t ≅ s' · t'
·S σ reflˢ reflˢ reflˢ ps pt = ≅·[] ≅∙ ≅· (≅coe ≅∙ ps) (≅coe ≅∙ pt)

-- Peeling a pair.
pk : {Γ Δ Θ : Con} {A : Ty Δ} {σ : Sub Δ Γ} {τ : Sub Θ Δ} {u : Tm Θ (A [ τ ]T)} → (σ ∘ wk) ∘ (τ , u) ≈s σ ∘ τ
pk = ∘∘ ∙s ∘C refl≈s wk∘,

------------------------------------------------------------------------
-- The letters' context L.

L₀ : Con
L₀ = ε ▷o ▷o ▷o ▷o ▷o

y₀ a₀ b₀ c₀ x₀ : Obj L₀
y₀ = oso (oso (oso (oso oz)))
a₀ = oso (oso (oso oz))
b₀ = oso (oso oz)
c₀ = oso oz
x₀ = oz

L : Con
L = L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀)) ▷ hom (os (os (os y₀))) (os (os (os x₀)))
       ▷ hom (os (os (os (os b₀)))) (os (os (os (os c₀)))) ▷ hom (os (os (os (os (os a₀))))) (os (os (os (os (os b₀)))))
       ▷ hom (os (os (os (os (os (os x₀)))))) (os (os (os (os (os (os a₀))))))

oL : Obj L₀ → Obj L
oL o = os (os (os (os (os (os (os o))))))

hL : Tm L (hom (oL x₀) (oL a₀))
hL = vh
fL : Tm L (hom (oL a₀) (oL b₀))
fL = wkh vh wk
gL : Tm L (hom (oL b₀) (oL c₀))
gL = wkh (wkh vh wk) wk
wxL : Tm L (hom (oL y₀) (oL x₀))
wxL = wkh (wkh (wkh vh wk) wk) wk
wcL : Tm L (hom (oL y₀) (oL c₀))
wcL = wkh (wkh (wkh (wkh vh wk) wk) wk) wk
wbL : Tm L (hom (oL y₀) (oL b₀))
wbL = wkh (wkh (wkh (wkh (wkh vh wk) wk) wk) wk) wk
waL : Tm L (hom (oL y₀) (oL a₀))
waL = wkh (wkh (wkh (wkh (wkh (wkh vh wk) wk) wk) wk) wk) wk

-- The values' and the lifts' types.
Tgf Tfh Tgfh Tgfh' Gt Ft Ht : Ty L
Tgf   = Id (hom (oL y₀) (oL c₀)) ((gL · fL) · waL) (gL · (fL · waL))
Tfh   = Id (hom (oL y₀) (oL b₀)) ((fL · hL) · wxL) (fL · (hL · wxL))
Tgfh  = Id (hom (oL y₀) (oL c₀)) (((gL · fL) · hL) · wxL) ((gL · fL) · (hL · wxL))
Tgfh' = Id (hom (oL y₀) (oL c₀)) ((gL · (fL · hL)) · wxL) (gL · ((fL · hL) · wxL))
Gt    = Id (hom (oL y₀) (oL c₀)) (gL · wbL) wcL
Ft    = Id (hom (oL y₀) (oL b₀)) (fL · waL) wbL
Ht    = Id (hom (oL y₀) (oL a₀)) (hL · wxL) waL

------------------------------------------------------------------------
-- V: L, the four values, the three lifts.

V₁ V₂ V₃ V₄ V₅ V₆ V : Con
w₁ : Sub V₁ L
w₂ : Sub V₂ L
w₃ : Sub V₃ L
w₄ : Sub V₄ L
w₅ : Sub V₅ L
w₆ : Sub V₆ L

V₁ = L ▷ Tgf
w₁ = wk
V₂ = V₁ ▷ Tfh [ w₁ ]T
w₂ = w₁ ∘ wk
V₃ = V₂ ▷ Tgfh [ w₂ ]T
w₃ = w₂ ∘ wk
V₄ = V₃ ▷ Tgfh' [ w₃ ]T
w₄ = w₃ ∘ wk
V₅ = V₄ ▷ Gt [ w₄ ]T
w₅ = w₄ ∘ wk
V₆ = V₅ ▷ Ft [ w₅ ]T
w₆ = w₅ ∘ wk
V  = V₆ ▷ Ht [ w₆ ]T

πL : Sub V L
πL = w₆ ∘ wk

-- From V down to each layer.
ρ₆ : Sub V V₆
ρ₆ = wk
ρ₅ : Sub V V₅
ρ₅ = wk ∘ ρ₆
ρ₄ : Sub V V₄
ρ₄ = wk ∘ ρ₅
ρ₃ : Sub V V₃
ρ₃ = wk ∘ ρ₄
ρ₂ : Sub V V₂
ρ₂ = wk ∘ ρ₃
ρ₁ : Sub V V₁
ρ₁ = wk ∘ ρ₂

wρ₆ : w₆ ∘ ρ₆ ≈s πL
wρ₆ = refl≈s
wρ₅ : w₅ ∘ ρ₅ ≈s πL
wρ₅ = sym≈s ∘∘ ∙s wρ₆
wρ₄ : w₄ ∘ ρ₄ ≈s πL
wρ₄ = sym≈s ∘∘ ∙s wρ₅
wρ₃ : w₃ ∘ ρ₃ ≈s πL
wρ₃ = sym≈s ∘∘ ∙s wρ₄
wρ₂ : w₂ ∘ ρ₂ ≈s πL
wρ₂ = sym≈s ∘∘ ∙s wρ₃
wρ₁ : w₁ ∘ ρ₁ ≈s πL
wρ₁ = sym≈s ∘∘ ∙s wρ₂

-- A variable of a layer, at V.
varT : {W : Con} (T : Ty L) (w : Sub W L) (ρ : Sub V (W ▷ T [ w ]T)) → w ∘ (wk ∘ ρ) ≈s πL
     → T [ w ]T [ wk ]T [ ρ ]T ≈ T [ πL ]T
varT T w ρ e = tr≈ [∘] (tr≈ [∘] ([≈s] e))

-- V's data, named.
yV aV bV cV xV : Obj V
yV = oL y₀ [ πL ]o
aV = oL a₀ [ πL ]o
bV = oL b₀ [ πL ]o
cV = oL c₀ [ πL ]o
xV = oL x₀ [ πL ]o

waV : Tm V (hom yV aV)
waV = wkh waL πL
wbV : Tm V (hom yV bV)
wbV = wkh wbL πL
wcV : Tm V (hom yV cV)
wcV = wkh wcL πL
wxV : Tm V (hom yV xV)
wxV = wkh wxL πL
gV : Tm V (hom bV cV)
gV = wkh gL πL
fV : Tm V (hom aV bV)
fV = wkh fL πL
hV : Tm V (hom xV aV)
hV = wkh hL πL

-- Composites at V.
gfV : (gL · fL) [ πL ]t ≅ gV · fV
gfV = ≅·[]
fhV : (fL · hL) [ πL ]t ≅ fV · hV
fhV = ≅·[]

PgfV : Tm V (Id (hom yV cV) ((gV · fV) · waV) (gV · (fV · waV)))
PgfV = coe (tr≈ (tr≈ [∘] ([≈s] wρ₁)) (IdS πL hom[] (≅·[] ≅∙ ≅· (≅coe ≅∙ gfV) ≅refl) (≅·[] ≅∙ ≅· ≅refl (≅coe ≅∙ ≅·[]))))
           (vz [ ρ₁ ]t)

PfhV : Tm V (Id (hom yV bV) ((fV · hV) · wxV) (fV · (hV · wxV)))
PfhV = coe (tr≈ (varT Tfh w₁ ρ₂ wρ₁) (IdS πL hom[] (≅·[] ≅∙ ≅· (≅coe ≅∙ fhV) ≅refl) (≅·[] ≅∙ ≅· ≅refl (≅coe ≅∙ ≅·[]))))
           (vz [ ρ₂ ]t)

PgfhV : Tm V (Id (hom yV cV) (((gV · fV) · hV) · wxV) ((gV · fV) · (hV · wxV)))
PgfhV = coe (tr≈ (varT Tgfh w₂ ρ₃ wρ₂)
                 (IdS πL hom[] (≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ gfV) ≅refl) ≅refl)
                               (≅·[] ≅∙ ≅· (≅coe ≅∙ gfV) (≅coe ≅∙ ≅·[]))))
            (vz [ ρ₃ ]t)

Pgfh'V : Tm V (Id (hom yV cV) ((gV · (fV · hV)) · wxV) (gV · ((fV · hV) · wxV)))
Pgfh'V = coe (tr≈ (varT Tgfh' w₃ ρ₄ wρ₃)
                  (IdS πL hom[] (≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· ≅refl (≅coe ≅∙ fhV)) ≅refl)
                                (≅·[] ≅∙ ≅· ≅refl (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ fhV) ≅refl))))
             (vz [ ρ₄ ]t)

ĝV : Tm V (Id (hom yV cV) (gV · wbV) wcV)
ĝV = coe (tr≈ (varT Gt w₄ ρ₅ wρ₄) (IdS πL hom[] ≅·[] (≅sym ≅coe))) (vz [ ρ₅ ]t)

f̂V : Tm V (Id (hom yV bV) (fV · waV) wbV)
f̂V = coe (tr≈ (varT Ft w₅ ρ₆ wρ₅) (IdS πL hom[] ≅·[] (≅sym ≅coe))) (vz [ ρ₆ ]t)

ĥV : Tm V (Id (hom yV aV) (hV · wxV) waV)
ĥV = coe (tr≈ [∘] (IdS πL hom[] ≅·[] (≅sym ≅coe))) vz

------------------------------------------------------------------------
-- The four templates over V.

module Igf = Ĩnst ε yV aV bV cV waV wbV wcV gV fV
module Ifh = Ĩnst ε yV xV aV bV wxV waV wbV fV hV
module Igfh = Ĩnst ε yV xV aV cV wxV waV wcV (gV · fV) hV
module Igfh' = Ĩnst ε yV xV bV cV wxV wbV wcV gV (fV · hV)

ιgf : Sub V Ũ₈
ιgf = Igf.ιA ĝV f̂V PgfV

Êgf : Tm V (Id (hom yV cV) ((gV · fV) · waV) wcV)
Êgf = coe (Igf.VĨ ĝV f̂V PgfV) (T̃mpl [ ιgf ]t)

ιfh : Sub V Ũ₈
ιfh = Ifh.ιA f̂V ĥV PfhV

Êfh : Tm V (Id (hom yV bV) ((fV · hV) · wxV) wbV)
Êfh = coe (Ifh.VĨ f̂V ĥV PfhV) (T̃mpl [ ιfh ]t)

ιgfh : Sub V Ũ₈
ιgfh = Igfh.ιA Êgf ĥV PgfhV

ÊL : Tm V (Id (hom yV cV) (((gV · fV) · hV) · wxV) wcV)
ÊL = coe (Igfh.VĨ Êgf ĥV PgfhV) (T̃mpl [ ιgfh ]t)

ιgfh' : Sub V Ũ₈
ιgfh' = Igfh'.ιA ĝV Êfh Pgfh'V

ÊR : Tm V (Id (hom yV cV) ((gV · (fV · hV)) · wxV) wcV)
ÊR = coe (Igfh'.VĨ ĝV Êfh Pgfh'V) (T̃mpl [ ιgfh' ]t)

------------------------------------------------------------------------
-- The translated body's data: dX : 𝒞C (ε ▷W suc zero) → V.

-- The four templates of 𝒞t, without the base (LevelZero.Template.Sup).
module Sgf = Sup g₇ f₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t f₇)
module Sfh = Sup f₇ h₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (𝒞w b₇) (𝒞t f₇) (𝒞t h₇)
module Sgfh = Sup (g₇ · f₇) h₇ (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (𝒞w c₇) (𝒞t (g₇ · f₇)) (𝒞t h₇)
module Sgfh' = Sup g₇ (f₇ · h₇) (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞b (ε ▷W suc zero)) (𝒞w x₇) (𝒞w b₇) (𝒞w c₇) (𝒞t g₇) (𝒞t (f₇ · h₇))

-- The letters, one named layer at a time.
dL₀ : Sub (𝒞C (ε ▷W suc zero)) L₀
dL₀ = ((((ε ,o (𝒞y (ε ▷W suc zero))) ,o (a₇ [ 𝒞p (ε ▷W suc zero) ]o)) ,o (b₇ [ 𝒞p (ε ▷W suc zero) ]o)) ,o (c₇ [ 𝒞p (ε ▷W suc zero) ]o)) ,o (x₇ [ 𝒞p (ε ▷W suc zero) ]o)

dL₁ : Sub (𝒞C (ε ▷W suc zero)) (L₀ ▷ hom y₀ a₀)
dL₁ = dL₀ , coe (sym≈ hom[]) (𝒞w a₇)
dL₂ : Sub (𝒞C (ε ▷W suc zero)) (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀))
dL₂ = dL₁ , coe (sym≈ hom[]) (𝒞w b₇)
dL₃ : Sub (𝒞C (ε ▷W suc zero)) (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀)))
dL₃ = dL₂ , coe (sym≈ hom[]) (𝒞w c₇)
dL₄ : Sub (𝒞C (ε ▷W suc zero)) (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀))
                 ▷ hom (os (os (os y₀))) (os (os (os x₀))))
dL₄ = dL₃ , coe (sym≈ hom[]) (𝒞w x₇)
dL₅ : Sub (𝒞C (ε ▷W suc zero)) (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀))
                 ▷ hom (os (os (os y₀))) (os (os (os x₀))) ▷ hom (os (os (os (os b₀)))) (os (os (os (os c₀)))))
dL₅ = dL₄ , coe (sym≈ hom[]) (coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t))
dL₆ : Sub (𝒞C (ε ▷W suc zero)) (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀))
                 ▷ hom (os (os (os y₀))) (os (os (os x₀))) ▷ hom (os (os (os (os b₀)))) (os (os (os (os c₀))))
                 ▷ hom (os (os (os (os (os a₀))))) (os (os (os (os (os b₀))))))
dL₆ = dL₅ , coe (sym≈ hom[]) (coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t))
dL : Sub (𝒞C (ε ▷W suc zero)) L
dL = dL₆ , coe (sym≈ hom[]) (coe hom[] (h₇ [ 𝒞p (ε ▷W suc zero) ]t))

LhL : hL [ dL ]t ≅ (coe hom[] (h₇ [ 𝒞p (ε ▷W suc zero) ]t))
LhL = ≅vh ≅∙ ≅coe
LfL : fL [ dL ]t ≅ (coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t))
LfL = W1 ≅∙ ≅vh ≅∙ ≅coe
LgL : gL [ dL ]t ≅ (coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t))
LgL = W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwxL : wxL [ dL ]t ≅ 𝒞w x₇
LwxL = W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwcL : wcL [ dL ]t ≅ 𝒞w c₇
LwcL = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwbL : wbL [ dL ]t ≅ 𝒞w b₇
LwbL = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwaL : waL [ dL ]t ≅ 𝒞w a₇
LwaL = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe

Lgf : (gL · fL) [ dL ]t ≅ (coe hom[] ((g₇ · f₇) [ 𝒞p (ε ▷W suc zero) ]t))
Lgf = ·S dL reflˢ reflˢ reflˢ LgL LfL ≅∙ ≅sym (≅coe ≅∙ ≅·[])
Lfh : (fL · hL) [ dL ]t ≅ (coe hom[] ((f₇ · h₇) [ 𝒞p (ε ▷W suc zero) ]t))
Lfh = ·S dL reflˢ reflˢ reflˢ LfL LhL ≅∙ ≅sym (≅coe ≅∙ ≅·[])

-- The values and the lifts.
d₁ : Sub (𝒞C (ε ▷W suc zero)) V₁
d₁ = dL , coe (sym≈ (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ (·S dL reflˢ reflˢ reflˢ LgL LfL) LwaL)
                                  (·S dL reflˢ reflˢ reflˢ LgL (·S dL reflˢ reflˢ reflˢ LfL LwaL)))) Sgf.P

wd₁ : w₁ ∘ d₁ ≈s dL
wd₁ = wk∘,

d₂ : Sub (𝒞C (ε ▷W suc zero)) V₂
d₂ = d₁ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wd₁)
                       (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ (·S dL reflˢ reflˢ reflˢ LfL LhL) LwxL)
                                     (·S dL reflˢ reflˢ reflˢ LfL (·S dL reflˢ reflˢ reflˢ LhL LwxL)))))) Sfh.P

wd₂ : w₂ ∘ d₂ ≈s dL
wd₂ = pk ∙s wd₁

d₃ : Sub (𝒞C (ε ▷W suc zero)) V₃
d₃ = d₂ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wd₂)
                       (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ (·S dL reflˢ reflˢ reflˢ Lgf LhL) LwxL)
                                     (·S dL reflˢ reflˢ reflˢ Lgf (·S dL reflˢ reflˢ reflˢ LhL LwxL)))))) Sgfh.P

wd₃ : w₃ ∘ d₃ ≈s dL
wd₃ = pk ∙s wd₂

d₄ : Sub (𝒞C (ε ▷W suc zero)) V₄
d₄ = d₃ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wd₃)
                       (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ (·S dL reflˢ reflˢ reflˢ LgL Lfh) LwxL)
                                     (·S dL reflˢ reflˢ reflˢ LgL (·S dL reflˢ reflˢ reflˢ Lfh LwxL)))))) Sgfh'.P

wd₄ : w₄ ∘ d₄ ≈s dL
wd₄ = pk ∙s wd₃

d₅ : Sub (𝒞C (ε ▷W suc zero)) V₅
d₅ = d₄ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wd₄) (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ LgL LwbL) LwcL)))) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w b₇) (𝒞w c₇) (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t g₇))

wd₅ : w₅ ∘ d₅ ≈s dL
wd₅ = pk ∙s wd₄

d₆ : Sub (𝒞C (ε ▷W suc zero)) V₆
d₆ = d₅ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wd₅) (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ LfL LwaL) LwbL)))) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t f₇))

wd₆ : w₆ ∘ d₆ ≈s dL
wd₆ = pk ∙s wd₅

dX : Sub (𝒞C (ε ▷W suc zero)) V
dX = d₆ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wd₆) (IdS dL hom[] (·S dL reflˢ reflˢ reflˢ LhL LwxL) LwaL)))) (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (h₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t h₇))

πd : πL ∘ dX ≈s dL
πd = pk ∙s wd₆

ρd₆ : ρ₆ ∘ dX ≈s d₆
ρd₆ = wk∘,
ρd₅ : ρ₅ ∘ dX ≈s d₅
ρd₅ = ∘∘ ∙s ∘C refl≈s ρd₆ ∙s wk∘,
ρd₄ : ρ₄ ∘ dX ≈s d₄
ρd₄ = ∘∘ ∙s ∘C refl≈s ρd₅ ∙s wk∘,
ρd₃ : ρ₃ ∘ dX ≈s d₃
ρd₃ = ∘∘ ∙s ∘C refl≈s ρd₄ ∙s wk∘,
ρd₂ : ρ₂ ∘ dX ≈s d₂
ρd₂ = ∘∘ ∙s ∘C refl≈s ρd₃ ∙s wk∘,
ρd₁ : ρ₁ ∘ dX ≈s d₁
ρd₁ = ∘∘ ∙s ∘C refl≈s ρd₂ ∙s wk∘,

------------------------------------------------------------------------
-- Lookups through dX.

LV : {a b : Obj L} (u : Tm L (hom a b)) → wkh u πL [ dX ]t ≅ u [ dL ]t
LV u = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] πd

Lwa : waV [ dX ]t ≅ 𝒞w a₇
Lwa = LV waL ≅∙ LwaL
Lwb : wbV [ dX ]t ≅ 𝒞w b₇
Lwb = LV wbL ≅∙ LwbL
Lwc : wcV [ dX ]t ≅ 𝒞w c₇
Lwc = LV wcL ≅∙ LwcL
Lwx : wxV [ dX ]t ≅ 𝒞w x₇
Lwx = LV wxL ≅∙ LwxL
Lg : gV [ dX ]t ≅ (coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t))
Lg = LV gL ≅∙ LgL
Lf : fV [ dX ]t ≅ (coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t))
Lf = LV fL ≅∙ LfL
Lh : hV [ dX ]t ≅ (coe hom[] (h₇ [ 𝒞p (ε ▷W suc zero) ]t))
Lh = LV hL ≅∙ LhL
Lgf' : (gV · fV) [ dX ]t ≅ (coe hom[] ((g₇ · f₇) [ 𝒞p (ε ▷W suc zero) ]t))
Lgf' = ·S dX reflˢ reflˢ reflˢ Lg Lf ≅∙ ≅sym (≅coe ≅∙ ≅·[])
Lfh' : (fV · hV) [ dX ]t ≅ (coe hom[] ((f₇ · h₇) [ 𝒞p (ε ▷W suc zero) ]t))
Lfh' = ·S dX reflˢ reflˢ reflˢ Lf Lh ≅∙ ≅sym (≅coe ≅∙ ≅·[])

LPgf : PgfV [ dX ]t ≅ Sgf.P
LPgf = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ρd₁ ≅∙ ≅vz ≅∙ ≅coe
LPfh : PfhV [ dX ]t ≅ Sfh.P
LPfh = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ρd₂ ≅∙ ≅vz ≅∙ ≅coe
LPgfh : PgfhV [ dX ]t ≅ Sgfh.P
LPgfh = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ρd₃ ≅∙ ≅vz ≅∙ ≅coe
LPgfh' : Pgfh'V [ dX ]t ≅ Sgfh'.P
LPgfh' = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ρd₄ ≅∙ ≅vz ≅∙ ≅coe
Lĝ : ĝV [ dX ]t ≅ (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w b₇) (𝒞w c₇) (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t g₇))
Lĝ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ρd₅ ≅∙ ≅vz ≅∙ ≅coe
Lf̂ : f̂V [ dX ]t ≅ (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t f₇))
Lf̂ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] ρd₆ ≅∙ ≅vz ≅∙ ≅coe
Lĥ : ĥV [ dX ]t ≅ (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (h₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t h₇))
Lĥ = ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe

------------------------------------------------------------------------
-- The four templates after dX are 𝒞t's.

module Ngf = ĨN dX ε ε εη {yV} {aV} {bV} {cV} {𝒞y (ε ▷W suc zero)} {a₇ [ 𝒞p (ε ▷W suc zero) ]o} {b₇ [ 𝒞p (ε ▷W suc zero) ]o} {c₇ [ 𝒞p (ε ▷W suc zero) ]o} reflˢ reflˢ reflˢ reflˢ
                {waV} {wbV} {wcV} {gV} {fV} {𝒞w a₇} {𝒞w b₇} {𝒞w c₇} {coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t)} {coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t)} Lwa Lwb Lwc Lg Lf
                {ĝV} {f̂V} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w b₇) (𝒞w c₇) (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t g₇)} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t f₇)} Lĝ Lf̂

Kgf : ιgf ∘ dX ≈s Sgf.ιS
Kgf = Ngf.ιAN {PgfV} {Sgf.P} LPgf

module Nfh = ĨN dX ε ε εη {yV} {xV} {aV} {bV} {𝒞y (ε ▷W suc zero)} {x₇ [ 𝒞p (ε ▷W suc zero) ]o} {a₇ [ 𝒞p (ε ▷W suc zero) ]o} {b₇ [ 𝒞p (ε ▷W suc zero) ]o} reflˢ reflˢ reflˢ reflˢ
                {wxV} {waV} {wbV} {fV} {hV} {𝒞w x₇} {𝒞w a₇} {𝒞w b₇} {coe hom[] (f₇ [ 𝒞p (ε ▷W suc zero) ]t)} {coe hom[] (h₇ [ 𝒞p (ε ▷W suc zero) ]t)} Lwx Lwa Lwb Lf Lh
                {f̂V} {ĥV} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w b₇) (f₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t f₇)} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (h₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t h₇)} Lf̂ Lĥ

Kfh : ιfh ∘ dX ≈s Sfh.ιS
Kfh = Nfh.ιAN {PfhV} {Sfh.P} LPfh

-- The translated composites at g · f and f · h.
Lgf̂ : Êgf [ dX ]t ≅ (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w c₇) ((g₇ · f₇) [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t (g₇ · f₇)))
Lgf̂ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] Kgf ≅∙ ≅sym Sgf.compT-sup ≅∙ ≅sym ≅coe
Lfĥ : Êfh [ dX ]t ≅ (coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w x₇) (𝒞w b₇) ((f₇ · h₇) [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t (f₇ · h₇)))
Lfĥ = ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] Kfh ≅∙ ≅sym Sfh.compT-sup ≅∙ ≅sym ≅coe

module Ngfh = ĨN dX ε ε εη {yV} {xV} {aV} {cV} {𝒞y (ε ▷W suc zero)} {x₇ [ 𝒞p (ε ▷W suc zero) ]o} {a₇ [ 𝒞p (ε ▷W suc zero) ]o} {c₇ [ 𝒞p (ε ▷W suc zero) ]o} reflˢ reflˢ reflˢ reflˢ
                 {wxV} {waV} {wcV} {gV · fV} {hV} {𝒞w x₇} {𝒞w a₇} {𝒞w c₇} {coe hom[] ((g₇ · f₇) [ 𝒞p (ε ▷W suc zero) ]t)} {coe hom[] (h₇ [ 𝒞p (ε ▷W suc zero) ]t)} Lwx Lwa Lwc Lgf' Lh
                 {Êgf} {ĥV} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w a₇) (𝒞w c₇) ((g₇ · f₇) [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t (g₇ · f₇))} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w x₇) (𝒞w a₇) (h₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t h₇)} Lgf̂ Lĥ

Kgfh : ιgfh ∘ dX ≈s Sgfh.ιS
Kgfh = Ngfh.ιAN {PgfhV} {Sgfh.P} LPgfh

module Ngfh' = ĨN dX ε ε εη {yV} {xV} {bV} {cV} {𝒞y (ε ▷W suc zero)} {x₇ [ 𝒞p (ε ▷W suc zero) ]o} {b₇ [ 𝒞p (ε ▷W suc zero) ]o} {c₇ [ 𝒞p (ε ▷W suc zero) ]o} reflˢ reflˢ reflˢ reflˢ
                  {wxV} {wbV} {wcV} {gV} {fV · hV} {𝒞w x₇} {𝒞w b₇} {𝒞w c₇} {coe hom[] (g₇ [ 𝒞p (ε ▷W suc zero) ]t)} {coe hom[] ((f₇ · h₇) [ 𝒞p (ε ▷W suc zero) ]t)} Lwx Lwb Lwc Lg Lfh'
                  {ĝV} {Êfh} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w b₇) (𝒞w c₇) (g₇ [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t g₇)} {coe (homAtG (𝒞p (ε ▷W suc zero)) (𝒞y (ε ▷W suc zero)) (𝒞w x₇) (𝒞w b₇) ((f₇ · h₇) [ 𝒞p (ε ▷W suc zero) ]t)) (𝒞t (f₇ · h₇))} Lĝ Lfĥ

Kgfh' : ιgfh' ∘ dX ≈s Sgfh'.ιS
Kgfh' = Ngfh'.ιAN {Pgfh'V} {Sgfh'.P} LPgfh'

------------------------------------------------------------------------
-- The ends.

endL : 𝒞t ((g₇ · f₇) · h₇) ≅ ÊL [ dX ]t
endL = Sgfh.compT-sup ≅∙ ≅[≈s] (sym≈s Kgfh) ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅coe)

endR : 𝒞t (g₇ · (f₇ · h₇)) ≅ ÊR [ dX ]t
endR = Sgfh'.compT-sup ≅∙ ≅[≈s] (sym≈s Kgfh') ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅coe)
