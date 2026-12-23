{-# OPTIONS --two-level --without-K --termination-depth=2 #-}

------------------------------------------------------------------------
-- The restricted associator, applied at a word, is the associator there, and
-- a map Ψ sends it to the context V that holds only four of its values.
--
-- V is the context of LevelZero.Body, from which the level-0 data are read.
--
-- LevelZero.Step02's RT Δ z holds the associator's values at the length-1
-- words rooted at z.  Generically in a context Δ, a root z and the
-- word's objects and letters (all variables, so that every comparison is
-- cheap):
--
--   ω₀, ωR, τW  the length-0 word (a b c g f) as a substitution, and the
--               length-1 word rooted at z (with w : hom z a), into
--               Δ ▷W 0 ▷ Hz z and into Δ ▷W 1;
--   eBody, appR an RT-term applied at the word (appW 0, the root binder,
--               ωR), and its type Id (hom z c) ((g · f) · w) (g · (f · w))
--               (the letters by Syntax.Conversions's lookups through liftW 0
--               ε);
--   ERw, vR     R₀'s variable over Ŷ₀ as an RT-term;
--   Ψ           Ŷ₀ → LevelZero.Body's V, in named layers: y ↦ z,
--               wa, wb, wc, wx ↦ h · k, f · (h · k), g · (f · (h · k)), k,
--               the four values to appR vR at the four words rooted at z,
--               the lifts to rfl;
--   Core.core   assocApp cl a b c z g f w ≈t
--               appR (restC cl z) a b c g f w, at any cell cl and root z:
--               both sides are appL 1 ε cl at τW (K7 through one layer
--               lemma per binder, layO and layL; KR through
--               Support.WordLambda.appLβ and η); no relational reading;
--   assocApp-nat, AppRN.nat
--               naturality of assocApp and of appR along any substitution,
--               with the arguments up to ≅
--               (Translation.ApplicationNaturality.appLN, and the words'
--               naturality W0N, W1N along liftW).
------------------------------------------------------------------------

module Cayley.Comparison.FreeFace.LevelZero.Step03 where

open import Cayley.Foundations.Prelude hiding (⟨_⟩ ; id ; _∘_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (wkh)
open import Cayley.Correctness.Syntax.Conversions
open import Cayley.Correctness.Translation.Words
open import Cayley.Correctness.Translation.CanonicalSubstitution using (wkW ; hvar ; kvar)
open import Cayley.Correctness.Translation.ApplicationNaturality using (liftWF ; appLN)
open import Cayley.Correctness.Translation.Composition using (W1 ; ∘,≅ ; ∘,o)
open import Cayley.Correctness.Translation.ConversionLemmas using (≈sV)
open import Cayley.Correctness.Translation.Application using (lo ; ll ; appL ; ↑o∘↑o ; ↑oC ; wk↑↑ ; unlamo≅ ; unlam≅)
open import Cayley.Comparison.Support.WordLambda using (lamW ; appLβ)
open import Cayley.Comparison.FreeFace.LevelZero.Step02 using (Asc ; Bx ; RT ; restC ; E2 ; R₀ ; Ŷ₀)
open import Cayley.Comparison.Support.LevelZero.Body
  using (IdS ; ·S ; pk ; L₀ ; L ; V₁ ; V₂ ; V₃ ; V₄ ; V₅ ; V₆ ; V ; w₁ ; w₂ ; w₃ ; w₄ ; w₅ ; w₆
       ; y₀ ; a₀ ; b₀ ; c₀ ; x₀ ; hL ; fL ; gL ; wxL ; wcL ; wbL ; waL)

------------------------------------------------------------------------
-- Words as substitutions.

-- The length-0 word at given objects and letters, in named layers (over
-- Δ ▷W 0 the base is Δ itself, as in LevelZero.Step02's RT).
ω₂ : {Δ : Con} (a b c : Obj Δ) → Sub Δ (Δ ▷o ▷o ▷o)
ω₂ a b c = ((id ,o a) ,o b) ,o c

ω₁ : {Δ : Con} (a b c : Obj Δ) (g : Tm Δ (hom b c)) → Sub Δ (Δ ▷o ▷o ▷o ▷ hom (oso oz) oz)
ω₁ a b c g = ω₂ a b c , coe (sym≈ hom[]) g

ω₀ : {Δ : Con} (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) → Sub Δ (Δ ▷W zero)
ω₀ a b c g f = ω₁ a b c g , coe (sym≈ hom[]) f

Hz : {Δ : Con} (z : Obj Δ) → Ty (Δ ▷W zero)
Hz z = hom oz (oso (fstW zero)) [ liftW zero ε ↑o ]T [ id ,o (z [ wkW zero ]o) ]T

eH : {Δ : Con} (z a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) → Hz z [ ω₀ a b c g f ]T ≈ hom z a
eH z a b c g f = tr≈ ([]≈ (tr≈ ([]≈ hom[]) hom[])) hom[]

-- The word rooted at z, as a substitution.
ωR : {Δ : Con} (z a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a)) → Sub Δ (Δ ▷W zero ▷ Hz z)
ωR z a b c g f w = ω₀ a b c g f , coe (sym≈ (eH z a b c g f)) w

BodyR : {Δ : Con} (z a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a)) → Ty Δ
BodyR z a b c g f w = bodyα [ liftW zero ε ↑o ↑ ]T [ (id ,o (z [ wkW zero ]o)) ↑ ]T [ ωR z a b c g f w ]T

-- An RT-term applied at a word rooted at z, before the body's conversion.
appR₀ : {Δ : Con} {z : Obj Δ} (t : Tm Δ (RT Δ z)) (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a))
      → Tm Δ (BodyR z a b c g f w)
appR₀ {z = z} t a b c g f w = unlam (coe (tr≈ ([]≈ Π[]) Π[]) (appW zero t)) [ ωR z a b c g f w ]t

------------------------------------------------------------------------
-- The body at the word: Id (hom z c) ((g · f) · w) (g · (f · w)).

-- The length-0 word through liftW 0 ε (its two context conversions), and
-- against the associator's own argument substitution (Syntax.Conversions.assocσ's
-- prefix).
module Wd {Δ : Con} (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) where

  -- liftW 0 ε's inner layer.
  Y : Sub (Δ ▷o ▷o ▷o ▷ hom (oso oz) oz) (ε ▷o ▷o ▷o ▷ hom (oso oz) oz)
  Y = (ε ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])

  ELω : liftW zero ε ∘ ω₀ a b c g f
        ≈s (Y ∘ ω₁ a b c g , coe [∘] (coe ([]≈ (sym≈ hom[])) (coe (sym≈ hom[]) f)))
  ELω = ∘∘ ∙s ∘C refl≈s (cc∘, (≅sym ≅coe)) ∙s ↑∘, (≅sym ≅coe)

  EYω : Y ∘ ω₁ a b c g ≈s ((ε ↑o ↑o ↑o) ∘ ω₂ a b c , coe [∘] (coe ([]≈ (sym≈ hom[])) (coe (sym≈ hom[]) g)))
  EYω = ∘∘ ∙s ∘C refl≈s (cc∘, (≅sym ≅coe)) ∙s ↑∘, (≅sym ≅coe)

  N3 : (ε ↑o ↑o ↑o) ∘ ω₂ a b c ≈s ((ε ,o a) ,o b) ,o c
  N3 = ↑o∘,o ∙s ,oC (↑o∘,o ∙s ,oC (↑o∘,o ∙s ,oC εη))

  N4 : Y ∘ ω₁ a b c g ≈s ((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g)
  N4 = EYω ∙s ,C≅ N3 (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe)

  N5 : liftW zero ε ∘ ω₀ a b c g f ≈s (((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) , coe (sym≈ hom[]) f)
  N5 = ELω ∙s ,C≅ N4 (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe)

module Lk {Δ : Con} (z a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a)) where

  open Wd a b c g f using (Y ; ELω ; EYω)

  wR : Tm Δ (Hz z [ ω₀ a b c g f ]T)
  wR = coe (sym≈ (eH z a b c g f)) w

  Q : Sub Δ ((Δ ▷W zero) ▷o)
  Q = (id ,o (z [ wkW zero ]o)) ∘ ω₀ a b c g f

  Σ₀ : Sub Δ (ε ▷W suc zero)
  Σ₀ = ((liftW zero ε ↑o ↑) ∘ ((id ,o (z [ wkW zero ]o)) ↑)) ∘ ωR z a b c g f w

  -- The composite, normalised once.
  EΣ : Σ₀ ≈s ((liftW zero ε ↑o) ∘ Q , coe [∘] (coe [∘] wR))
  EΣ = ∘∘ ∙s ∘C refl≈s (↑∘, {u' = coe [∘] wR} (≅sym ≅coe)) ∙s ↑∘, (≅sym ≅coe)

  EL : wko ∘ (wk ∘ Σ₀) ≈s liftW zero ε ∘ ω₀ a b c g f
  EL = ∘C refl≈s (∘C refl≈s EΣ ∙s wk∘,) ∙s sym≈s ∘∘ ∙s ∘C wko∘↑o refl≈s ∙s ∘∘
       ∙s ∘C refl≈s (sym≈s ∘∘ ∙s ∘C wko∘,o refl≈s ∙s id∘)

  -- The letters' lookups (as Syntax.Conversions.assocE's Pg, Pf, Ph).
  Pg : AssocWord.g₇ [ Σ₀ ]t ≅ g
  Pg = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘∘ ∙s ∘C refl≈s (EL ∙s ELω) ∙s wk∘, ∙s EYω)
       ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅coe

  Pf : AssocWord.f₇ [ Σ₀ ]t ≅ f
  Pf = ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s EL ∙s ELω) ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅coe

  Ph : AssocWord.h₇ [ Σ₀ ]t ≅ w
  Ph = ≅[≈s] EΣ ≅∙ ≅vh ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅coe

  eBody : BodyR z a b c g f w ≈ Id (hom z c) ((g · f) · w) (g · (f · w))
  eBody = tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ Id[] (IdC hom[]
            (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Pg) (≅coe ≅∙ Pf)) (≅coe ≅∙ Ph)))
            (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Pg) (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ Pf) (≅coe ≅∙ Ph)))))))

open Lk using (eBody)

-- An RT-term applied at a word rooted at z.
appR : {Δ : Con} {z : Obj Δ} (t : Tm Δ (RT Δ z)) (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a))
     → Tm Δ (Id (hom z c) ((g · f) · w) (g · (f · w)))
appR {z = z} t a b c g f w = coe (eBody z a b c g f w) (appR₀ t a b c g f w)

------------------------------------------------------------------------
-- R₀'s variable over Ŷ₀, as an RT-term (RT's naturality along wk).

eRw : (liftW zero ε ↑o ∘ (id ,o (fstW (suc (suc zero)) [ wkW zero ]o))) ∘ liftW zero (wk {A = R₀})
      ≈s liftW zero ε ↑o ∘ (id ,o ((fstW (suc (suc zero)) [ wk {A = R₀} ]o) [ wkW zero ]o))
eRw = ∘∘ ∙s ∘C refl≈s (,o∘ ∙s ,oC id∘) ∙s ↑o∘,o ∙s ,oC (liftWF zero ε wk ε εη) ∙s sym≈s (↑o∘,o ∙s ,oC ∘id)

ERw : RT Ŷ₀ (fstW (suc (suc zero)) [ wk ]o) ≈ R₀ [ wk ]T
ERw = sym≈ (tr≈ (ΠW[] zero) (ΠWC zero (tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] eRw) (sym≈ [∘]))))))

vR : Tm Ŷ₀ (RT Ŷ₀ (fstW (suc (suc zero)) [ wk ]o))
vR = coe (sym≈ ERw) vz

------------------------------------------------------------------------
-- Ψ : Ŷ₀ → V, one named layer at a time.
--
-- Over E2 = ε ▷W 2 (objects a b c x z, letters g f h k, root z): y ↦ z,
-- the worlds wa, wb, wc, wx ↦ h · k, f · (h · k), g · (f · (h · k)), k,
-- the letters to themselves, the four values to R₀'s variable applied at
-- the four words rooted at z (appR vR), and the lifts to rfl.

-- E2's letters (h, k as Translation.CanonicalSubstitution's hvar, kvar).
gE : Tm E2 (hom (os (oso AssocWord.b₇)) (os (oso AssocWord.c₇)))
gE = wkh AssocWord.g₇ (wko ∘ wk)
fE : Tm E2 (hom (os (oso AssocWord.a₇)) (os (oso AssocWord.b₇)))
fE = wkh AssocWord.f₇ (wko ∘ wk)

-- Over Ŷ₀.
zY xY aY bY cY : Obj Ŷ₀
zY = fstW (suc (suc zero)) [ wk ]o
xY = os (os (oso (os oz)))
aY = os (os (oso AssocWord.a₇))
bY = os (os (oso AssocWord.b₇))
cY = os (os (oso AssocWord.c₇))

gY : Tm Ŷ₀ (hom bY cY)
gY = wkh gE wk
fY : Tm Ŷ₀ (hom aY bY)
fY = wkh fE wk
hY : Tm Ŷ₀ (hom xY aY)
hY = wkh (hvar zero) wk
kY : Tm Ŷ₀ (hom zY xY)
kY = wkh (kvar zero) wk

waY : Tm Ŷ₀ (hom zY aY)
waY = hY · kY
wbY : Tm Ŷ₀ (hom zY bY)
wbY = fY · waY
wcY : Tm Ŷ₀ (hom zY cY)
wcY = gY · wbY

-- The letters' layers.
ΨL₀ : Sub Ŷ₀ L₀
ΨL₀ = ((((ε ,o zY) ,o aY) ,o bY) ,o cY) ,o xY

ΨL₁ : Sub Ŷ₀ (L₀ ▷ hom y₀ a₀)
ΨL₁ = ΨL₀ , coe (sym≈ hom[]) waY
ΨL₂ : Sub Ŷ₀ (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀))
ΨL₂ = ΨL₁ , coe (sym≈ hom[]) wbY
ΨL₃ : Sub Ŷ₀ (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀)))
ΨL₃ = ΨL₂ , coe (sym≈ hom[]) wcY
ΨL₄ : Sub Ŷ₀ (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀))
               ▷ hom (os (os (os y₀))) (os (os (os x₀))))
ΨL₄ = ΨL₃ , coe (sym≈ hom[]) kY
ΨL₅ : Sub Ŷ₀ (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀))
               ▷ hom (os (os (os y₀))) (os (os (os x₀))) ▷ hom (os (os (os (os b₀)))) (os (os (os (os c₀)))))
ΨL₅ = ΨL₄ , coe (sym≈ hom[]) gY
ΨL₆ : Sub Ŷ₀ (L₀ ▷ hom y₀ a₀ ▷ hom (os y₀) (os b₀) ▷ hom (os (os y₀)) (os (os c₀))
               ▷ hom (os (os (os y₀))) (os (os (os x₀))) ▷ hom (os (os (os (os b₀)))) (os (os (os (os c₀))))
               ▷ hom (os (os (os (os (os a₀))))) (os (os (os (os (os b₀))))))
ΨL₆ = ΨL₅ , coe (sym≈ hom[]) fY
ΨL : Sub Ŷ₀ L
ΨL = ΨL₆ , coe (sym≈ hom[]) hY

-- Lookups through ΨL.
LhΨ : hL [ ΨL ]t ≅ hY
LhΨ = ≅vh ≅∙ ≅coe
LfΨ : fL [ ΨL ]t ≅ fY
LfΨ = W1 ≅∙ ≅vh ≅∙ ≅coe
LgΨ : gL [ ΨL ]t ≅ gY
LgΨ = W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LkΨ : wxL [ ΨL ]t ≅ kY
LkΨ = W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwcΨ : wcL [ ΨL ]t ≅ wcY
LwcΨ = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwbΨ : wbL [ ΨL ]t ≅ wbY
LwbΨ = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe
LwaΨ : waL [ ΨL ]t ≅ waY
LwaΨ = W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ W1 ≅∙ ≅vh ≅∙ ≅coe

LgfΨ : (gL · fL) [ ΨL ]t ≅ gY · fY
LgfΨ = ·S ΨL reflˢ reflˢ reflˢ LgΨ LfΨ
LfhΨ : (fL · hL) [ ΨL ]t ≅ fY · hY
LfhΨ = ·S ΨL reflˢ reflˢ reflˢ LfΨ LhΨ

-- The values: R₀'s variable at the four words rooted at z.
Ψgf : Tm Ŷ₀ (Id (hom zY cY) ((gY · fY) · waY) (gY · (fY · waY)))
Ψgf = appR vR aY bY cY gY fY waY
Ψfh : Tm Ŷ₀ (Id (hom zY bY) ((fY · hY) · kY) (fY · (hY · kY)))
Ψfh = appR vR xY aY bY fY hY kY
Ψgfh : Tm Ŷ₀ (Id (hom zY cY) (((gY · fY) · hY) · kY) ((gY · fY) · (hY · kY)))
Ψgfh = appR vR xY aY cY (gY · fY) hY kY
Ψgfh' : Tm Ŷ₀ (Id (hom zY cY) ((gY · (fY · hY)) · kY) (gY · ((fY · hY) · kY)))
Ψgfh' = appR vR xY bY cY gY (fY · hY) kY

Ψ₁ : Sub Ŷ₀ V₁
Ψ₁ = ΨL , coe (sym≈ (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ LgfΨ LwaΨ)
                                  (·S ΨL reflˢ reflˢ reflˢ LgΨ (·S ΨL reflˢ reflˢ reflˢ LfΨ LwaΨ)))) Ψgf

wΨ₁ : w₁ ∘ Ψ₁ ≈s ΨL
wΨ₁ = wk∘,

Ψ₂ : Sub Ŷ₀ V₂
Ψ₂ = Ψ₁ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wΨ₁)
                       (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ LfhΨ LkΨ)
                                     (·S ΨL reflˢ reflˢ reflˢ LfΨ (·S ΨL reflˢ reflˢ reflˢ LhΨ LkΨ)))))) Ψfh

wΨ₂ : w₂ ∘ Ψ₂ ≈s ΨL
wΨ₂ = pk ∙s wΨ₁

Ψ₃ : Sub Ŷ₀ V₃
Ψ₃ = Ψ₂ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wΨ₂)
                       (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ (·S ΨL reflˢ reflˢ reflˢ LgfΨ LhΨ) LkΨ)
                                     (·S ΨL reflˢ reflˢ reflˢ LgfΨ (·S ΨL reflˢ reflˢ reflˢ LhΨ LkΨ)))))) Ψgfh

wΨ₃ : w₃ ∘ Ψ₃ ≈s ΨL
wΨ₃ = pk ∙s wΨ₂

Ψ₄ : Sub Ŷ₀ V₄
Ψ₄ = Ψ₃ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wΨ₃)
                       (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ (·S ΨL reflˢ reflˢ reflˢ LgΨ LfhΨ) LkΨ)
                                     (·S ΨL reflˢ reflˢ reflˢ LgΨ (·S ΨL reflˢ reflˢ reflˢ LfhΨ LkΨ)))))) Ψgfh'

wΨ₄ : w₄ ∘ Ψ₄ ≈s ΨL
wΨ₄ = pk ∙s wΨ₃

-- The lifts: refl.
Ψ₅ : Sub Ŷ₀ V₅
Ψ₅ = Ψ₄ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wΨ₄) (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ LgΨ LwbΨ) LwcΨ)))) (rfl wcY)

wΨ₅ : w₅ ∘ Ψ₅ ≈s ΨL
wΨ₅ = pk ∙s wΨ₄

Ψ₆ : Sub Ŷ₀ V₆
Ψ₆ = Ψ₅ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wΨ₅) (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ LfΨ LwaΨ) LwbΨ)))) (rfl wbY)

wΨ₆ : w₆ ∘ Ψ₆ ≈s ΨL
wΨ₆ = pk ∙s wΨ₅

Ψ : Sub Ŷ₀ V
Ψ = Ψ₆ , coe (sym≈ (tr≈ [∘] (tr≈ ([≈s] wΨ₆) (IdS ΨL hom[] (·S ΨL reflˢ reflˢ reflˢ LhΨ LkΨ) LwaΨ)))) (rfl waY)

------------------------------------------------------------------------
-- The core lemma: the associator applied through Syntax.Conversions's assocApp is
-- the restricted cell applied through appR, at any cell, root and word.

-- One application layer against one layer of Translation.Application.appL:
-- through an object binder, and through a letter binder (as
-- Translation.Application.OLay, LLay).
layO : {X Z Θ : Con} {C : Ty (X ▷o)} (L : Sub Z X) (t : Tm Z (Πo C [ L ]T)) {σ : Sub Θ Z} {ρ : Sub Θ X}
       (nL : L ∘ σ ≈s ρ) {s : Tm Θ (Πo C [ ρ ]T)} → s ≅ t [ σ ]t → (o : Obj Θ)
     → appoS s o ≅ lo L t [ σ ,o o ]t
layO L t nL p o =
  ≅coe ≅∙ ≅[] (unlamo≅ (tr≈ ([≈s] (↑oC (sym≈s nL) ∙s sym≈s ↑o∘↑o)) (sym≈ [∘])) (≅coe ≅∙ p ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe))
               ≅∙ ≈t→≅ (sym≈t unlamo[]))
  ≅∙ ≅[∘] ≅∙ ≅[≈s] (↑o∘,o ∙s ,oC ∘id)

layL : {X Z Θ : Con} {A : Ty X} {C : Ty (X ▷ A)} (L : Sub Z X) {A₀ : Ty Z} (e : A₀ ≈ A [ L ]T)
       (t : Tm Z (Π A C [ L ]T)) {σ : Sub Θ Z} {ρ : Sub Θ X} (nL : L ∘ σ ≈s ρ)
       {s : Tm Θ (Π A C [ ρ ]T)} → s ≅ t [ σ ]t
     → {u : Tm Θ (A [ ρ ]T)} {u₀ : Tm Θ (A₀ [ σ ]T)} → u ≅ u₀
     → appS s u ≅ ll L e t [ σ , u₀ ]t
layL {A = A} {C} L e t {σ} {ρ} nL {s} p {u} {u₀} q =
  ≅coe ≅∙ ≅[] (≅sym (unlam≅ d₁ E (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅sym p ≅∙ ≅sym ≅coe))) ≅∙ ≅[∘]
  ≅∙ ≅[≈s] (cc∘⟨⟩ ∙s ,C≅ {t' = coe (sym≈ [id]) u₁} refl≈s (≅coe ≅∙ ≅coe ≅∙ q ≅∙ ≅sym (≅coe ≅∙ ≅coe)))
  ≅∙ ≅[] (≈t→≅ (sym≈t unlam[])) ≅∙ ≅[∘]
  ≅∙ ≅[≈s] (↑∘, {u' = coe ([≈s] (sym≈s ∘id)) u₁} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ ∘id ≅coe)
  ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] (cc∘, {u' = u₁} (≅sym ≅coe)))
  where
    u₁ = coe ([]≈ e) u₀
    d₁ : A [ L ]T [ σ ]T ≈ A [ ρ ]T
    d₁ = tr≈ [∘] ([≈s] nL)
    Q' : (_↑ {A = A} L) ∘ (_↑ {A = A [ L ]T} σ) ≈s (_↑ {A = A} ρ) ∘ cc d₁
    Q' = ≈sV (wk↑↑ ∙s ∘C nL refl≈s ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk∘↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
             (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑ ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vzcc))
    E : C [ L ↑ ]T [ σ ↑ ]T ≈ C [ ρ ↑ ]T [ wk , coe ([]≈ d₁) vz ]T
    E = tr≈ [∘] (tr≈ ([≈s] Q') (sym≈ [∘]))

-- β and η for the length-0 word's binders.
βW0 : {Γ : Con} {B : Ty (Γ ▷W zero)} {u : Tm (Γ ▷W zero) B} → appW zero (lamW zero u) ≈t u
βW0 = tr≈t (unlamC (unlamC (unlamoC (unlamoC unlamo-lamo))))
      (tr≈t (unlamC (unlamC (unlamoC unlamo-lamo)))
      (tr≈t (unlamC (unlamC unlamo-lamo)) (tr≈t (unlamC unlam-lam) unlam-lam)))

ηW0 : {Γ : Con} {B : Ty (Γ ▷W zero)} {t : Tm Γ (ΠW zero B)} → lamW zero (appW zero t) ≈t t
ηW0 = tr≈t (lamoC (lamoC (lamoC (lamC lam-unlam))))
      (tr≈t (lamoC (lamoC (lamoC lam-unlam)))
      (tr≈t (lamoC (lamoC lamo-unlamo)) (tr≈t (lamoC lamo-unlamo) lamo-unlamo)))

≡ˢ→≅ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} → s ≡ˢ t → s ≅ t
≡ˢ→≅ reflˢ = ≅refl

-- The word rooted at z, as a substitution into Δ ▷W 1.
τW : {Δ : Con} (z a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a)) → Sub Δ (Δ ▷W suc zero)
τW z a b c g f w = (ω₀ a b c g f ,o z) , coe (sym≈ hom[]) w

module Core {Δ : Con} (cl : Tm Δ (Asc [ ε ]T)) (z a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b))
            (w : Tm Δ (hom z a)) where

  open Wd a b c g f using (N3 ; N4 ; N5)

  τ : Sub Δ (Δ ▷W suc zero)
  τ = τW z a b c g f w

  -- assocRaw is appL 1 ε at τ, one layer at a time.  The last layer's
  -- Π-type is given as Syntax.Conversions spells it (Check's AssocH and AssocBody),
  -- so that layL's appS matches assocRaw's syntactically; the two
  -- spellings then meet only as types (t and K6's), and in ll on the
  -- right.  With layL's A and C inferred from t (Translation.Words's hom oz (oso
  -- (fstW 0)) and bodyα), the appS's are compared unfolded, which on
  -- released Agda 2.9.0 took 105 s and 22 GB here (0.5 s this way).
  K1 : appoS cl a ≅ lo ε cl [ id ,o a ]t
  K1 = layO ε cl εη (≅sym ≅[id]) a
  K2 : appoS (appoS cl a) b ≅ lo (ε ↑o) (lo ε cl) [ (id ,o a) ,o b ]t
  K2 = layO (ε ↑o) (lo ε cl) (↑o∘,o ∙s ,oC εη) K1 b
  K3 : appoS (appoS (appoS cl a) b) c ≅ lo (ε ↑o ↑o) (lo (ε ↑o) (lo ε cl)) [ ω₂ a b c ]t
  K3 = layO (ε ↑o ↑o) (lo (ε ↑o) (lo ε cl)) (↑o∘,o ∙s ,oC (↑o∘,o ∙s ,oC εη)) K2 c
  K4 = layL (ε ↑o ↑o ↑o) (sym≈ hom[]) (lo (ε ↑o ↑o) (lo (ε ↑o) (lo ε cl))) N3 K3 {coe (sym≈ hom[]) g} {coe (sym≈ hom[]) g}
            (≅coe ≅∙ ≅sym ≅coe)
  K5 = layL ((ε ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])) (sym≈ hom[]) _ N4 K4 {coe (sym≈ hom[]) f} {coe (sym≈ hom[]) f}
            (≅coe ≅∙ ≅sym ≅coe)
  K6 : appoS (appS (appS (appoS (appoS (appoS cl a) b) c) (coe (sym≈ hom[]) g)) (coe (sym≈ hom[]) f)) z
       ≅ lo (liftW zero ε) (appL zero ε cl) [ ω₀ a b c g f ,o z ]t
  K6 = layO (liftW zero ε) (appL zero ε cl) N5 K5 z
  K7 : assocRaw cl a b c z g f w ≅ appL (suc zero) ε cl [ τ ]t
  K7 = layL {A = Check.AssocH} {C = Check.AssocBody}
            (liftW zero ε ↑o) (eW zero ε) (lo (liftW zero ε) (appL zero ε cl)) (↑o∘,o ∙s ,oC N5) K6
            {coe (sym≈ hom[]) w} {coe (sym≈ hom[]) w} (≅coe ≅∙ ≅sym ≅coe)

  -- restC's application, the other way: appL 0 ε cl is appW 0 after
  -- ΠW[] (Support.WordLambda.appLβ, with η).
  A0 : Tm (Δ ▷W zero) (Πo Bx [ liftW zero ε ]T)
  A0 = appW zero (coe (ΠW[] zero) cl)

  eA : appL zero ε cl ≈t A0
  eA = ≅→≈t (appLβ zero ε cl A0 refl≈ (≅sym ≅coe ≅∙ ≈t→≅ (sym≈t ηW0)))

  Eτ : ((id ,o (z [ wkW zero ]o)) ↑) ∘ ωR z a b c g f w ≈s cc (eW zero ε) ∘ τ
  Eτ = ↑∘, {u' = coe [∘] (coe (sym≈ (eH z a b c g f)) w)} (≅sym ≅coe)
       ∙s ,C≅ (,o∘ ∙s ,oC id∘) (≅coe ≅∙ ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe))
       ∙s sym≈s (cc∘, {u' = coe ([]≈ (eW zero ε)) (coe (sym≈ hom[]) w)} (≅sym ≅coe))

  KR : appR₀ (restC cl z) a b c g f w ≅ appL (suc zero) ε cl [ τ ]t
  KR = ≈t→≅ ([]tC (unlamC (coeC βW0)))
       ≅∙ ≅[] (≈t→≅ (tr≈t (unlamC (≅→≈t (≅coe ≅∙ ≅sym (≅coe ≅∙ ≅[] ≅coe)))) (sym≈t unlam[])))
       ≅∙ ≅[∘] ≅∙ ≅[≈s] Eτ
       ≅∙ ≈t→≅ ([]tC (unlamC (coeC (unlamoC (coeC (sym≈t eA))))))
       ≅∙ ≅sym (≅[] ≅coe ≅∙ ≅[∘])

  core : assocApp cl a b c z g f w ≈t appR (restC cl z) a b c g f w
  core = ≅→≈t (≡ˢ→≅ (assocApp-def cl a b c z g f w) ≅∙ ≅coe ≅∙ K7 ≅∙ ≅sym KR ≅∙ ≅sym ≅coe)

------------------------------------------------------------------------
-- Naturality of assocApp, through appL
-- (Translation.ApplicationNaturality.appLN) and the words' naturality along
-- liftW.

module WN {Δ Δ' : Con} (σ : Sub Δ' Δ) (a b c : Obj Δ') (g : Tm Δ' (hom b c)) (f : Tm Δ' (hom a b)) where

  Yσ : Sub (Δ' ▷o ▷o ▷o ▷ hom (oso oz) oz) (Δ ▷o ▷o ▷o ▷ hom (oso oz) oz)
  Yσ = (σ ↑o ↑o ↑o) ↑ ∘ cc (sym≈ hom[])

  ELωσ : liftW zero σ ∘ ω₀ a b c g f
         ≈s (Yσ ∘ ω₁ a b c g , coe [∘] (coe ([]≈ (sym≈ hom[])) (coe (sym≈ hom[]) f)))
  ELωσ = ∘∘ ∙s ∘C refl≈s (cc∘, (≅sym ≅coe)) ∙s ↑∘, (≅sym ≅coe)

  EYωσ : Yσ ∘ ω₁ a b c g ≈s ((σ ↑o ↑o ↑o) ∘ ω₂ a b c , coe [∘] (coe ([]≈ (sym≈ hom[])) (coe (sym≈ hom[]) g)))
  EYωσ = ∘∘ ∙s ∘C refl≈s (cc∘, (≅sym ≅coe)) ∙s ↑∘, (≅sym ≅coe)

  M3 : (σ ↑o ↑o ↑o) ∘ ω₂ a b c ≈s ((σ ,o a) ,o b) ,o c
  M3 = ↑o∘,o ∙s ,oC (↑o∘,o ∙s ,oC (↑o∘,o ∙s ,oC ∘id))

  M5 : liftW zero σ ∘ ω₀ a b c g f ≈s (((((σ ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) , coe (sym≈ hom[]) f)
  M5 = ELωσ ∙s ,C≅ (EYωσ ∙s ,C≅ M3 (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe)) (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe)

-- The words of lengths 0 and 1, along σ.
W0N : {Δ Δ' : Con} (σ : Sub Δ' Δ) (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b))
      (g' : Tm Δ' (hom (b [ σ ]o) (c [ σ ]o))) (f' : Tm Δ' (hom (a [ σ ]o) (b [ σ ]o)))
    → g [ σ ]t ≅ g' → f [ σ ]t ≅ f'
    → ω₀ a b c g f ∘ σ ≈s liftW zero σ ∘ ω₀ (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f'
W0N σ a b c g f g' f' pg pf =
  ∘,≅ (∘,≅ (∘,o (∘,o (∘,o id∘ reflˢ) reflˢ) reflˢ) (≅[] ≅coe ≅∙ pg ≅∙ ≅sym ≅coe)) (≅[] ≅coe ≅∙ pf ≅∙ ≅sym ≅coe)
  ∙s sym≈s (WN.M5 σ (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f')

W1N : {Δ Δ' : Con} (σ : Sub Δ' Δ) (a b c x : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
      (g' : Tm Δ' (hom (b [ σ ]o) (c [ σ ]o))) (f' : Tm Δ' (hom (a [ σ ]o) (b [ σ ]o))) (h' : Tm Δ' (hom (x [ σ ]o) (a [ σ ]o)))
    → g [ σ ]t ≅ g' → f [ σ ]t ≅ f' → h [ σ ]t ≅ h'
    → τW x a b c g f h ∘ σ ≈s liftW (suc zero) σ ∘ τW (x [ σ ]o) (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' h'
W1N σ a b c x g f h g' f' h' pg pf ph =
  ∘,≅ {u' = coe (sym≈ hom[]) h'} (∘,o refl≈s reflˢ) (≅[] ≅coe ≅∙ ph ≅∙ ≅sym ≅coe)
  ∙s ,C≅ {t' = coe (sym≈ hom[]) h'} (,oC (W0N σ a b c g f g' f' pg pf)) (≅coe ≅∙ ≅sym ≅coe)
  ∙s sym≈s (∘∘ ∙s ∘C refl≈s (cc∘, {u' = coe ([]≈ (eW zero σ)) h₀} (≅sym ≅coe))
            ∙s ↑∘, {u' = coe [∘] (coe ([]≈ (eW zero σ)) h₀)} (≅sym ≅coe)
            ∙s ,C≅ ↑o∘,o (≅coe ≅∙ ≅coe ≅∙ ≅coe ≅∙ ≅sym ≅coe))
  where h₀ = coe (sym≈ hom[]) h'

-- assocApp along any substitution.
assocApp-nat : {Δ Δ' : Con} (σ : Sub Δ' Δ) (α : Tm Δ (Asc [ ε ]T)) (α' : Tm Δ' (Asc [ ε ]T))
               (a b c x : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
               (g' : Tm Δ' (hom (b [ σ ]o) (c [ σ ]o))) (f' : Tm Δ' (hom (a [ σ ]o) (b [ σ ]o))) (h' : Tm Δ' (hom (x [ σ ]o) (a [ σ ]o)))
             → α [ σ ]t ≅ α' → g [ σ ]t ≅ g' → f [ σ ]t ≅ f' → h [ σ ]t ≅ h'
             → assocApp α a b c x g f h [ σ ]t ≅ assocApp α' (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) (x [ σ ]o) g' f' h'
assocApp-nat σ α α' a b c x g f h g' f' h' pα pg pf ph =
  ≅[] (≡ˢ→≅ (assocApp-def α a b c x g f h) ≅∙ ≅coe ≅∙ Core.K7 α x a b c g f h)
  ≅∙ ≅[∘] ≅∙ ≅[≈s] (W1N σ a b c x g f h g' f' h' pg pf ph) ≅∙ ≅sym ≅[∘]
  ≅∙ ≅[] (appLN (suc zero) ε α σ ε α' εη pα)
  ≅∙ ≅sym (≡ˢ→≅ (assocApp-def α' (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) (x [ σ ]o) g' f' h') ≅∙ ≅coe
           ≅∙ Core.K7 α' (x [ σ ]o) (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' h')

------------------------------------------------------------------------
-- Naturality of appR: RT's naturality (as ERw, along any P), appW 0
-- through appL (Support.WordLambda.appLβ and
-- Translation.ApplicationNaturality.appLN), then the root binder.

eRP : {Γ Δ : Con} (P : Sub Δ Γ) (x : Obj Γ)
    → (liftW zero ε ↑o ∘ (id ,o (x [ wkW zero ]o))) ∘ liftW zero P ≈s liftW zero ε ↑o ∘ (id ,o ((x [ P ]o) [ wkW zero ]o))
eRP P x = ∘∘ ∙s ∘C refl≈s (,o∘ ∙s ,oC id∘) ∙s ↑o∘,o ∙s ,oC (liftWF zero ε P ε εη) ∙s sym≈s (↑o∘,o ∙s ,oC ∘id)

-- RT's body along liftW 0 P.
EBP : {Γ Δ : Con} (P : Sub Δ Γ) (x : Obj Γ)
    → Bx [ liftW zero ε ↑o ]T [ id ,o (x [ wkW zero ]o) ]T [ liftW zero P ]T
      ≈ Bx [ liftW zero ε ↑o ]T [ id ,o ((x [ P ]o) [ wkW zero ]o) ]T
EBP P x = tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] (eRP P x)) (sym≈ [∘])))

ERP : {Γ Δ : Con} (P : Sub Δ Γ) (x : Obj Γ) → RT Γ x [ P ]T ≈ RT Δ (x [ P ]o)
ERP P x = tr≈ (ΠW[] zero) (ΠWC zero (EBP P x))

-- appW 0 at an RT-term, as appL at the root's substitution ε ,o z.
appW-L : {Δ : Con} {z : Obj Δ} (t : Tm Δ (RT Δ z))
       → appL zero (ε ,o z) (coe (sym≈ (ERP (ε ,o z) oz)) t) ≅ appW zero t
appW-L {z = z} t = appLβ zero (ε ,o z) _ (appW zero t) (EBP (ε ,o z) oz) (≅coe ≅∙ ≈t→≅ (sym≈t ηW0))

appW-nat : {Δ Δ' : Con} (σ : Sub Δ' Δ) {z : Obj Δ} (t : Tm Δ (RT Δ z)) (t' : Tm Δ' (RT Δ' (z [ σ ]o)))
         → t [ σ ]t ≅ t' → appW zero t [ liftW zero σ ]t ≅ appW zero t'
appW-nat σ {z} t t' p =
  ≅[] (≅sym (appW-L t))
  ≅∙ appLN zero (ε ,o z) _ σ (ε ,o (z [ σ ]o)) _ (,o∘ ∙s ,oC εη) (≅[] ≅coe ≅∙ p ≅∙ ≅sym ≅coe)
  ≅∙ appW-L t'

module AppRN {Δ Δ' : Con} (σ : Sub Δ' Δ) {z : Obj Δ} (t : Tm Δ (RT Δ z)) (t' : Tm Δ' (RT Δ' (z [ σ ]o)))
             (pt : t [ σ ]t ≅ t')
             (a b c : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (w : Tm Δ (hom z a))
             (g' : Tm Δ' (hom (b [ σ ]o) (c [ σ ]o))) (f' : Tm Δ' (hom (a [ σ ]o) (b [ σ ]o)))
             (w' : Tm Δ' (hom (z [ σ ]o) (a [ σ ]o)))
             (pg : g [ σ ]t ≅ g') (pf : f [ σ ]t ≅ f') (pw : w [ σ ]t ≅ w') where

  d : Hz z [ liftW zero σ ]T ≈ Hz (z [ σ ]o)
  d = tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] (eRP σ z)) (sym≈ [∘])))

  w♭ : Tm Δ' (Hz z [ liftW zero σ ]T [ ω₀ (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' ]T)
  w♭ = coe (sym≈ (tr≈ ([]≈ d) (eH (z [ σ ]o) (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f'))) w'

  Eω : ωR z a b c g f w ∘ σ ≈s (liftW zero σ ↑) ∘ (ω₀ (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' , w♭)
  Eω = ,∘ ∙s ,C≅ {t' = coe [∘] w♭} (W0N σ a b c g f g' f' pg pf) (≅coe ≅∙ ≅[] ≅coe ≅∙ pw ≅∙ ≅sym (≅coe ≅∙ ≅coe))
       ∙s sym≈s (↑∘, (≅sym ≅coe))

  -- The body's substitutions.
  QE : ((liftW zero ε ↑o ↑) ∘ ((id ,o (z [ wkW zero ]o)) ↑)) ∘ (liftW zero σ ↑)
       ≈s ((liftW zero ε ↑o ↑) ∘ ((id ,o ((z [ σ ]o) [ wkW zero ]o)) ↑)) ∘ cc d
  QE = ≈sV (sym≈s ∘∘ ∙s ∘C wk↑↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘↑ ∙s sym≈s ∘∘ ∙s ∘C (eRP σ z) refl≈s
            ∙s sym≈s (sym≈s ∘∘ ∙s ∘C wk↑↑ refl≈s ∙s ∘∘ ∙s ∘C refl≈s wk∘,))
           (≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑) ≅∙ ≅vz↑
            ≅∙ ≅sym (≅sym ≅[∘] ≅∙ ≅[] (≅sym ≅[∘] ≅∙ ≅[] ≅vz↑ ≅∙ ≅vz↑) ≅∙ ≅vzcc))

  E : bodyα [ liftW zero ε ↑o ↑ ]T [ (id ,o (z [ wkW zero ]o)) ↑ ]T [ liftW zero σ ↑ ]T
      ≈ bodyα [ liftW zero ε ↑o ↑ ]T [ (id ,o ((z [ σ ]o) [ wkW zero ]o)) ↑ ]T [ wk , coe ([]≈ d) vz ]T
  E = tr≈ ([]≈ [∘]) (tr≈ [∘] (tr≈ ([≈s] QE) (sym≈ (tr≈ ([]≈ [∘]) [∘]))))

  nat₀ : appR₀ t a b c g f w [ σ ]t ≅ appR₀ t' (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' w'
  nat₀ = ≅[∘] ≅∙ ≅[≈s] Eω ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≈t→≅ unlam[])
         ≅∙ ≅[≈s] (sym≈s (cc∘, {u' = w♭} (≅coe ≅∙ ≅sym ≅coe))) ≅∙ ≅sym ≅[∘]
         ≅∙ ≅[] (unlam≅ d E (≅coe ≅∙ ≅[] ≅coe ≅∙ appW-nat σ t t' pt ≅∙ ≅sym ≅coe))

  nat : appR t a b c g f w [ σ ]t ≅ appR t' (a [ σ ]o) (b [ σ ]o) (c [ σ ]o) g' f' w'
  nat = ≅[] ≅coe ≅∙ nat₀ ≅∙ ≅sym ≅coe
