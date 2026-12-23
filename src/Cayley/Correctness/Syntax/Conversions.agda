{-# OPTIONS --two-level --without-K #-}

------------------------------------------------------------------------
-- The conversions of the outer language that later constructions need,
-- stated so that coercions between convertible types can be ignored.
--
-- * Outer equality of outer things (_≡ˢ_), and transport of terms of
--   hom type along equalities of objects (substh).
-- * Derived conversions: wk ∘ σ↑ ≈ σ ∘ wk, squares of substitutions
--   ([]sq), single substitution ⟨_⟩.
-- * Convertibility up to coercion, s ≅ t: coe e s ≈t t for some e.
--   Which e does not matter (coe-irr), so derivations are chains in
--   ≅ with no bookkeeping of coercions: _≅∙_, ≅sym, ≅coe, ≅[], ≅[∘],
--   ≅[≈s], ≅vz, ≅·[], ≅·, and lookups through weakenings (≅vh, ≅wk2,
--   ≅wko2).
------------------------------------------------------------------------

module Cayley.Correctness.Syntax.Conversions where

open import Agda.Primitive
open import Agda.Builtin.Sigma using (_,_)
open import Cayley.Correctness.Syntax.Base
open Syntax
open Check using (vh ; wkh)

infix 4 _≡ˢ_
data _≡ˢ_ {ℓ : Level} {A : SSet ℓ} (x : A) : A → SSet ℓ where
  reflˢ : x ≡ˢ x

apˢ : {A B : SSet} (f : A → B) {x y : A} → x ≡ˢ y → f x ≡ˢ f y
apˢ f reflˢ = reflˢ

_∙ˢ_ : {A : SSet} {x y z : A} → x ≡ˢ y → y ≡ˢ z → x ≡ˢ z
reflˢ ∙ˢ q = q

symˢ : {A : SSet} {x y : A} → x ≡ˢ y → y ≡ˢ x
symˢ reflˢ = reflˢ

-- Transport of a term of hom type along equalities of objects.
substh : {Γ : Con} {a a' b b' : Obj Γ} → a ≡ˢ a' → b ≡ˢ b' → Tm Γ (hom a b) → Tm Γ (hom a' b')
substh reflˢ reflˢ t = t

------------------------------------------------------------------------
-- Derived conversions.

wk∘↑ : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} → wk ∘ (_↑ {A = A} σ) ≈s σ ∘ wk
wk∘↑ = tr≈s (∘C refl≈s ↑-def) wk∘,

wko∘↑o : {Γ Δ : Con} {σ : Sub Δ Γ} → wko ∘ (σ ↑o) ≈s σ ∘ wko
wko∘↑o = tr≈s (∘C refl≈s ↑o-def) wko∘,o

-- A square of substitutions gives a conversion of substituted types.
[]sq : {Γ Δ Θ Ξ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {τ : Sub Θ Δ} {ρ : Sub Ξ Γ} {κ : Sub Θ Ξ}
     → σ ∘ τ ≈s ρ ∘ κ → A [ σ ]T [ τ ]T ≈ A [ ρ ]T [ κ ]T
[]sq e = tr≈ [∘] (tr≈ ([≈s] e) (sym≈ [∘]))

-- Single substitution.
⟨_⟩ : {Γ : Con} {A : Ty Γ} → Tm Γ A → Sub Γ (Γ ▷ A)
⟨ u ⟩ = id , coe (sym≈ [id]) u

------------------------------------------------------------------------
-- Convertibility up to coercion: s ≅ t when coe e s ≈t t for some
-- type conversion e (which one does not matter, by coe-irr).

infix 4 _≅_
record _≅_ {Γ : Con} {A B : Ty Γ} (s : Tm Γ A) (t : Tm Γ B) : SSet where
  constructor _,≅_
  field
    tyeq : A ≈ B
    tmeq : coe tyeq s ≈t t
open _≅_ public

coe-cancel : {Γ : Con} {A B : Ty Γ} {e : A ≈ B} {e' : B ≈ A} {t : Tm Γ A} → coe e' (coe e t) ≈t t
coe-cancel = tr≈t coe-coe (tr≈t (coe-irr _ refl≈) coe-refl)

≅refl : {Γ : Con} {A : Ty Γ} {t : Tm Γ A} → t ≅ t
≅refl = refl≈ ,≅ coe-refl

≅sym : {Γ : Con} {A B : Ty Γ} {s : Tm Γ A} {t : Tm Γ B} → s ≅ t → t ≅ s
≅sym (e ,≅ p) = sym≈ e ,≅ tr≈t (coeC (sym≈t p)) coe-cancel

infixr 5 _≅∙_
_≅∙_ : {Γ : Con} {A B C : Ty Γ} {s : Tm Γ A} {t : Tm Γ B} {u : Tm Γ C} → s ≅ t → t ≅ u → s ≅ u
(e ,≅ p) ≅∙ (e' ,≅ q) = tr≈ e e' ,≅ tr≈t (sym≈t coe-coe) (tr≈t (coeC p) q)

≅coe : {Γ : Con} {A B : Ty Γ} {e : A ≈ B} {t : Tm Γ A} → coe e t ≅ t
≅coe {e = e} = sym≈ e ,≅ coe-cancel

≅→≈t : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} → s ≅ t → s ≈t t
≅→≈t (e ,≅ p) = tr≈t (sym≈t coe-refl) (tr≈t (coe-irr refl≈ e) p)

≅[] : {Γ Δ : Con} {A B : Ty Γ} {s : Tm Γ A} {t : Tm Γ B} {σ : Sub Δ Γ} → s ≅ t → s [ σ ]t ≅ t [ σ ]t
≅[] (e ,≅ p) = []≈ e ,≅ tr≈t (sym≈t coe[]) ([]tC p)

≅[∘] : {Γ Δ Θ : Con} {A : Ty Γ} {t : Tm Γ A} {σ : Sub Δ Γ} {τ : Sub Θ Δ} → t [ σ ]t [ τ ]t ≅ t [ σ ∘ τ ]t
≅[∘] = [∘] ,≅ tr≈t (coeC [∘]t) coe-cancel

≅[≈s] : {Γ Δ : Con} {A : Ty Γ} {t : Tm Γ A} {σ τ : Sub Δ Γ} → σ ≈s τ → t [ σ ]t ≅ t [ τ ]t
≅[≈s] e = [≈s] e ,≅ tr≈t (coeC ([≈s]t e)) coe-cancel

≅vz : {Γ Δ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} → vz [ σ , t ]t ≅ t
≅vz = tr≈ [∘] ([≈s] wk∘,) ,≅ tr≈t (coeC vz[,]) coe-cancel

≅·[] : {Γ Δ : Con} {a b c : Obj Γ} {s : Tm Γ (hom b c)} {t : Tm Γ (hom a b)} {σ : Sub Δ Γ}
     → (s · t) [ σ ]t ≅ coe hom[] (s [ σ ]t) · coe hom[] (t [ σ ]t)
≅·[] = hom[] ,≅ tr≈t (coeC ·[]) coe-cancel

≅· : {Γ : Con} {a b c : Obj Γ} {s s' : Tm Γ (hom b c)} {t t' : Tm Γ (hom a b)}
   → s ≅ s' → t ≅ t' → s · t ≅ s' · t'
≅· p q = refl≈ ,≅ tr≈t coe-refl (·C (≅→≈t p) (≅→≈t q))

-- Lookups through weakenings of hom-typed terms.
≅wkh : {Γ Δ : Con} {a b : Obj Γ} {t : Tm Γ (hom a b)} {σ : Sub Δ Γ} → wkh t σ ≅ t [ σ ]t
≅wkh = ≅coe

≅vh : {Γ Δ : Con} {a b : Obj Γ} {σ : Sub Δ Γ} {w : Tm Δ (hom a b [ σ ]T)} → vh [ σ , w ]t ≅ w
≅vh = ≅[] ≅coe ≅∙ ≅vz

≅wk2 : {Γ Δ : Con} {A : Ty Γ} {B : Ty (Γ ▷ A)} {C : Ty Γ} {t : Tm Γ C} {σ : Sub Δ Γ}
       {u : Tm Δ (A [ σ ]T)} {û : Tm Δ (B [ σ , u ]T)}
     → t [ wk ∘ wk ]t [ (σ , u) , û ]t ≅ t [ σ ]t
≅wk2 = ≅[∘] ≅∙ ≅[≈s] (tr≈s ∘∘ (tr≈s (∘C refl≈s wk∘,) wk∘,))

≅wko2 : {Γ Δ : Con} {B : Ty (Γ ▷o)} {C : Ty Γ} {t : Tm Γ C} {σ : Sub Δ Γ}
        {o : Obj Δ} {w : Tm Δ (B [ σ ,o o ]T)}
      → t [ wko ∘ wk ]t [ (σ ,o o) , w ]t ≅ t [ σ ]t
≅wko2 = ≅[∘] ≅∙ ≅[≈s] (tr≈s ∘∘ (tr≈s (∘C refl≈s wk∘,) wko∘,o))

------------------------------------------------------------------------
-- Substitutions.

infixr 4 _∙s_
_∙s_ : {Δ Γ : Con} {σ τ ρ : Sub Δ Γ} → σ ≈s τ → τ ≈s ρ → σ ≈s ρ
_∙s_ = tr≈s

-- Pairs, with the second component up to coercion.
,C≅ : {Γ Δ : Con} {A : Ty Γ} {σ σ' : Sub Δ Γ} {t : Tm Δ (A [ σ ]T)} {t' : Tm Δ (A [ σ' ]T)}
    → (e : σ ≈s σ') → t ≅ t' → (σ , t) ≈s (σ' , t')
,C≅ e p = ,C e (≅→≈t (≅coe ≅∙ p))

≅vz↑ : {Γ Δ : Con} {A : Ty Γ} {ρ : Sub Δ Γ} → vz [ _↑ {A = A} ρ ]t ≅ vz {A = A [ ρ ]T}
≅vz↑ = ≅[≈s] ↑-def ≅∙ ≅vz ≅∙ ≅coe

-- A lifting composed with a pair.
↑∘, : {Γ Δ Θ : Con} {A : Ty Γ} {ρ : Sub Δ Γ} {τ : Sub Θ Δ}
      {u : Tm Θ (A [ ρ ]T [ τ ]T)} {u' : Tm Θ (A [ ρ ∘ τ ]T)}
    → u ≅ u' → (ρ ↑) ∘ (τ , u) ≈s (ρ ∘ τ , u')
↑∘, p = ∘C ↑-def refl≈s ∙s ,∘ ∙s ,C≅ (∘∘ ∙s ∘C refl≈s wk∘,) (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ p)

↑o∘,o : {Γ Δ Θ : Con} {ρ : Sub Δ Γ} {τ : Sub Θ Δ} {o : Obj Θ} → (ρ ↑o) ∘ (τ ,o o) ≈s (ρ ∘ τ) ,o o
↑o∘,o = ∘C ↑o-def refl≈s ∙s ,o∘ ∙s ,oC (∘∘ ∙s ∘C refl≈s wko∘,o)

-- Surjective pairing.
spair : {Γ Δ : Con} {A : Ty Γ} {τ : Sub Δ (Γ ▷ A)} → τ ≈s (wk ∘ τ , coe [∘] (vz [ τ ]t))
spair = sym≈s id∘ ∙s ∘C η refl≈s ∙s ,∘

-- A lifting along a type conversion, after a single substitution.
lift⟨⟩ : {Γ' Δ' : Con} {B : Ty Γ'} {ρ : Sub Δ' Γ'} {X : Ty Δ'} (e : X ≈ B [ ρ ]T)
         {u : Tm Δ' X} {u' : Tm Δ' (B [ ρ ]T)}
       → u ≅ u' → ((ρ ↑) ∘ (wk , coe ([]≈ e) vz)) ∘ ⟨ u ⟩ ≈s (ρ , u')
lift⟨⟩ {B = B} {ρ} e {u} {u'} p =
  ∘∘ ∙s ∘C refl≈s (,∘ ∙s ,C≅ {t' = v} wk∘, (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ p ≅∙ ≅sym ≅coe))
     ∙s ↑∘, {u' = w} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ ∘id ≅coe
  where
    v = coe (sym≈ [id]) u'
    w = coe ([≈s] (sym≈s ∘id)) u'

------------------------------------------------------------------------
-- Context conversions, and Π.

≈t→≅ : {Γ : Con} {A : Ty Γ} {s t : Tm Γ A} → s ≈t t → s ≅ t
≈t→≅ p = refl≈ ,≅ tr≈t coe-refl p

-- From Γ ▷ A to Γ ▷ B along A ≈ B.
cc : {Γ : Con} {A B : Ty Γ} → A ≈ B → Sub (Γ ▷ A) (Γ ▷ B)
cc d = wk , coe ([]≈ d) vz

≅vzcc : {Γ : Con} {A B : Ty Γ} {d : A ≈ B} → vz [ cc d ]t ≅ vz {A = A}
≅vzcc = ≅vz ≅∙ ≅coe

cc-id : {Γ : Con} {A : Ty Γ} → cc (refl≈ {A = A}) ≈s id
cc-id = ,C≅ refl≈s ≅coe ∙s sym≈s η

cc-inv : {Γ : Con} {A B : Ty Γ} {d : A ≈ B} {d' : B ≈ A} → cc d ∘ cc d' ≈s id
cc-inv = ,∘ ∙s ,C≅ wk∘, (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vzcc) ∙s sym≈s η

cc≈ : {Γ : Con} {A B : Ty Γ} {d d' : A ≈ B} → cc d ≈s cc d'
cc≈ = ,C≅ refl≈s (≅coe ≅∙ ≅sym ≅coe)

ΠC₂ : {Γ : Con} {A : Ty Γ} {B B' : Ty (Γ ▷ A)} → B ≈ B' → Π A B ≈ Π A B'
ΠC₂ e = ΠC refl≈ (tr≈ e (tr≈ (sym≈ [id]) ([≈s] (sym≈s cc-id))))

-- ↑o is functorial enough.
wk↑o∘ : {Γ Δ : Con} {σ : Sub Δ Γ} {τ : Sub Γ Δ} → σ ∘ τ ≈s id → (σ ↑o) ∘ (τ ↑o) ≈s id
wk↑o∘ e = ∘C ↑o-def refl≈s ∙s ,o∘ ∙s ,oC (∘∘ ∙s ∘C refl≈s wko∘↑o ∙s sym≈s ∘∘ ∙s ∘C e refl≈s ∙s id∘) ∙s sym≈s ηo

[∘]₃ : {Γ Δ Θ Ξ : Con} {A : Ty Γ} {σ : Sub Δ Γ} {τ : Sub Θ Δ} {ρ : Sub Ξ Θ}
     → A [ σ ]T [ τ ]T [ ρ ]T ≈ A [ σ ∘ (τ ∘ ρ) ]T
[∘]₃ = tr≈ ([]≈ [∘]) (tr≈ [∘] ([≈s] ∘∘))

-- A context conversion after a single substitution.
cc∘⟨⟩ : {Γ : Con} {A B : Ty Γ} {e : A ≈ B} {u : Tm Γ A} → cc e ∘ ⟨ u ⟩ ≈s ⟨ coe e u ⟩
cc∘⟨⟩ = ,∘ ∙s ,C≅ wk∘, (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe ≅∙ ≅sym (≅coe ≅∙ ≅coe))

------------------------------------------------------------------------
-- Path induction at a term, and the derived path operations, each
-- with its computation rule up to ≅.

≅[id] : {Γ : Con} {A : Ty Γ} {t : Tm Γ A} → t [ id ]t ≅ t
≅[id] = [id] ,≅ tr≈t (coeC [id]t) coe-cancel

-- Identity types, substituted.
Id∘ : {Γ Δ Θ : Con} {C : Ty Γ} {u w : Tm Γ C} {σ : Sub Δ Γ} {τ : Sub Θ Δ}
    → Id (C [ σ ]T [ τ ]T) (u [ σ ]t [ τ ]t) (w [ σ ]t [ τ ]t) ≈ Id (C [ σ ∘ τ ]T) (u [ σ ∘ τ ]t) (w [ σ ∘ τ ]t)
Id∘ = IdC [∘] (≅→≈t (≅coe ≅∙ ≅[∘])) (≅→≈t (≅coe ≅∙ ≅[∘]))

Id≈s : {Γ Δ : Con} {C : Ty Γ} {u w : Tm Γ C} {σ τ : Sub Δ Γ} → σ ≈s τ
     → Id (C [ σ ]T) (u [ σ ]t) (w [ σ ]t) ≈ Id (C [ τ ]T) (u [ τ ]t) (w [ τ ]t)
Id≈s e = IdC ([≈s] e) (≅→≈t (≅coe ≅∙ ≅[≈s] e)) (≅→≈t (≅coe ≅∙ ≅[≈s] e))

Id[id] : {Γ : Con} {C : Ty Γ} {u w : Tm Γ C} → Id (C [ id ]T) (u [ id ]t) (w [ id ]t) ≈ Id C u w
Id[id] = IdC [id] (≅→≈t (≅coe ≅∙ ≅[id])) (≅→≈t (≅coe ≅∙ ≅[id]))

-- The type IdV A a, at b.
IdV-at : {Γ : Con} {A : Ty Γ} {a b : Tm Γ A} → Id A a b ≈ IdV A a [ id , coe (sym≈ [id]) b ]T
IdV-at = sym≈ (tr≈ IdV[] (IdC (tr≈ ([≈s] wk∘,) [id])
                (≅→≈t (≅coe ≅∙ ≅[≈s] wk∘, ≅∙ ≅[id]))
                (≅→≈t (≅coe ≅∙ ≅coe ≅∙ ≅vz ≅∙ ≅coe))))

pairV : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (b : Tm Γ A) → Tm Γ (Id A a b) → Sub Γ (Γ ▷ A ▷ IdV A a)
pairV b p = (id , coe (sym≈ [id]) b) , coe IdV-at p

-- Path induction on p : a ≡ b.
Jat : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} (C : Ty (Γ ▷ A ▷ IdV A a)) → Tm Γ (C [ reflV a ]T)
    → (b : Tm Γ A) (p : Tm Γ (Id A a b)) → Tm Γ (C [ pairV b p ]T)
Jat C d b p = J C d [ pairV b p ]t

Jat-β : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {d : Tm Γ (C [ reflV a ]T)}
      → Jat C d a (rfl a) ≅ d
Jat-β = ≅[≈s] (sym≈s (reflV≈ IdV-at)) ≅∙ ≈t→≅ Jβ

wk∘reflV : {Γ : Con} {A : Ty Γ} {a : Tm Γ A} → wk ∘ reflV a ≈s (id , coe (sym≈ [id]) a)
wk∘reflV = ∘C refl≈s (reflV≈ IdV-at) ∙s wk∘,

-- Composition, right-unital: by induction on the second path.
PathFrom : {Γ : Con} {C : Ty Γ} (u v : Tm Γ C) → Ty (Γ ▷ C ▷ IdV C v)
PathFrom {C = C} u v = Id (C [ wk ∘ wk ]T) (u [ wk ∘ wk ]t) (coe [∘] (vz [ wk ]t))

PathFrom-at : {Γ : Con} {C : Ty Γ} {u v z : Tm Γ C} {τ : Sub Γ (Γ ▷ C ▷ IdV C v)}
            → wk ∘ τ ≈s (id , coe (sym≈ [id]) z) → PathFrom u v [ τ ]T ≈ Id C u z
PathFrom-at e = tr≈ Id[] (IdC e₀ (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W ≅∙ ≅[id]))
                                 (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] e ≅∙ ≅vz ≅∙ ≅coe)))
  where
    W = ∘∘ ∙s ∘C refl≈s e ∙s wk∘,
    e₀ = tr≈ [∘] (tr≈ ([≈s] W) [id])

infixl 6 _∙ᴿ_ _∙ᴸ_
_∙ᴿ_ : {Γ : Con} {C : Ty Γ} {u v w : Tm Γ C} → Tm Γ (Id C u v) → Tm Γ (Id C v w) → Tm Γ (Id C u w)
_∙ᴿ_ {u = u} {v} {w} p r =
  coe (PathFrom-at wk∘,) (Jat (PathFrom u v) (coe (sym≈ (PathFrom-at wk∘reflV)) p) w r)

∙ᴿ-β : {Γ : Con} {C : Ty Γ} {u v : Tm Γ C} {p : Tm Γ (Id C u v)} → p ∙ᴿ rfl v ≅ p
∙ᴿ-β = ≅coe ≅∙ Jat-β ≅∙ ≅coe

-- Composition, left-unital: by induction on the first path, with the
-- second path in the motive.
CompL : {Γ : Con} {C : Ty Γ} (u w : Tm Γ C) → Ty (Γ ▷ C ▷ IdV C u)
CompL {C = C} u w = Π (Id (C [ wk ∘ wk ]T) (coe [∘] (vz [ wk ]t)) (w [ wk ∘ wk ]t))
                      (Id (C [ wk ∘ wk ]T [ wk ]T) (u [ wk ∘ wk ]t [ wk ]t) (w [ wk ∘ wk ]t [ wk ]t))

CompL-at : {Γ : Con} {C : Ty Γ} {u w z : Tm Γ C} {τ : Sub Γ (Γ ▷ C ▷ IdV C u)}
         → wk ∘ τ ≈s (id , coe (sym≈ [id]) z)
         → CompL u w [ τ ]T ≈ Π (Id C z w) (Id (C [ wk ]T) (u [ wk ]t) (w [ wk ]t))
CompL-at {τ = τ} e = tr≈ Π[] (ΠC d (tr≈ Id[] (tr≈ Id∘ (tr≈ (Id≈s wk∘↑) (tr≈ Id∘ (tr≈ (Id≈s V)
                        (sym≈ (tr≈ Id[] (tr≈ Id∘ (Id≈s wk∘,))))))))))
  where
    W = ∘∘ ∙s ∘C refl≈s e ∙s wk∘,
    e₀ = tr≈ [∘] (tr≈ ([≈s] W) [id])
    d = tr≈ Id[] (IdC e₀ (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] e ≅∙ ≅vz ≅∙ ≅coe))
                         (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W ≅∙ ≅[id])))
    V = sym≈s ∘∘ ∙s ∘C W refl≈s ∙s id∘

_∙ᴸ_ : {Γ : Con} {C : Ty Γ} {u v w : Tm Γ C} → Tm Γ (Id C u v) → Tm Γ (Id C v w) → Tm Γ (Id C u w)
_∙ᴸ_ {u = u} {v} {w} p r =
  coe (tr≈ Id[] (tr≈ Id∘ (tr≈ (Id≈s wk∘,) Id[id])))
      (unlam (coe (CompL-at wk∘,) (Jat (CompL u w) (coe (sym≈ (CompL-at wk∘reflV)) (lam (coe Id[] vz))) v p))
        [ ⟨ r ⟩ ]t)

∙ᴸ-β : {Γ : Con} {C : Ty Γ} {u w : Tm Γ C} {r : Tm Γ (Id C u w)} → rfl u ∙ᴸ r ≅ r
∙ᴸ-β = ≅coe ≅∙ ≅[] (≈t→≅ (tr≈t (unlamC (≅→≈t (≅coe ≅∙ Jat-β ≅∙ ≅coe))) unlam-lam)) ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ ≅coe

-- ap, along a term with a free variable.
_⟨_⟩C : {Γ : Con} {X C : Ty Γ} (F : Tm (Γ ▷ X) (C [ wk ]T)) (x : Tm Γ X) → Tm Γ C
F ⟨ x ⟩C = coe (tr≈ [∘] (tr≈ ([≈s] wk∘,) [id])) (F [ ⟨ x ⟩ ]t)

ApM : {Γ : Con} {X C : Ty Γ} (F : Tm (Γ ▷ X) (C [ wk ]T)) (x : Tm Γ X) → Ty (Γ ▷ X ▷ IdV X x)
ApM {C = C} F x = Id (C [ wk ]T [ wk ]T) (coe (sym≈ [∘]) (F ⟨ x ⟩C [ wk ∘ wk ]t)) (F [ wk ]t)

ApM-at : {Γ : Con} {X C : Ty Γ} {F : Tm (Γ ▷ X) (C [ wk ]T)} {x z : Tm Γ X} {τ : Sub Γ (Γ ▷ X ▷ IdV X x)}
       → wk ∘ τ ≈s (id , coe (sym≈ [id]) z) → ApM F x [ τ ]T ≈ Id C (F ⟨ x ⟩C) (F ⟨ z ⟩C)
ApM-at e = tr≈ Id[] (IdC e₀ (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W ≅∙ ≅[id]))
                            (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] e ≅∙ ≅sym ≅coe)))
  where
    W = ∘∘ ∙s ∘C refl≈s e ∙s wk∘,
    e₀ = tr≈ [∘]₃ (tr≈ ([≈s] (∘C refl≈s e ∙s wk∘,)) [id])

apᴸ : {Γ : Con} {X C : Ty Γ} (F : Tm (Γ ▷ X) (C [ wk ]T)) {x y : Tm Γ X}
    → Tm Γ (Id X x y) → Tm Γ (Id C (F ⟨ x ⟩C) (F ⟨ y ⟩C))
apᴸ F {x} {y} q = coe (ApM-at wk∘,) (Jat (ApM F x) (coe (sym≈ (ApM-at wk∘reflV)) (rfl (F ⟨ x ⟩C))) y q)

apᴸ-β : {Γ : Con} {X C : Ty Γ} {F : Tm (Γ ▷ X) (C [ wk ]T)} {x : Tm Γ X} → apᴸ F (rfl x) ≅ rfl (F ⟨ x ⟩C)
apᴸ-β = ≅coe ≅∙ Jat-β ≅∙ ≅coe

-- J after a substitution that factors through reflV.
J[]-β : {Γ Y : Con} {A : Ty Γ} {a : Tm Γ A} {C : Ty (Γ ▷ A ▷ IdV A a)} {d : Tm Γ (C [ reflV a ]T)}
        {τ : Sub Y (Γ ▷ A ▷ IdV A a)} {ρ : Sub Y Γ}
      → τ ≈s reflV a ∘ ρ → J C d [ τ ]t ≅ d [ ρ ]t
J[]-β e = ≅[≈s] e ≅∙ ≅sym ≅[∘] ≅∙ ≅[] (≈t→≅ Jβ)

-- The motive of ap, at a substitution into another context.
ApM-at' : {Γ Y : Con} {X C : Ty Γ} {F : Tm (Γ ▷ X) (C [ wk ]T)} {x : Tm Γ X}
          {τ : Sub Y (Γ ▷ X ▷ IdV X x)} {ρ : Sub Y Γ} {z : Tm Y (X [ ρ ]T)}
        → wk ∘ τ ≈s (ρ , z)
        → ApM F x [ τ ]T ≈ Id (C [ ρ ]T) ((F ⟨ x ⟩C) [ ρ ]t) (coe (tr≈ [∘] ([≈s] wk∘,)) (F [ ρ , z ]t))
ApM-at' e = tr≈ Id[] (IdC e₀ (≅→≈t (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] W))
                             (≅→≈t (≅coe ≅∙ ≅[∘] ≅∙ ≅[≈s] e ≅∙ ≅sym ≅coe)))
  where
    W = ∘∘ ∙s ∘C refl≈s e ∙s wk∘,
    e₀ = tr≈ [∘]₃ ([≈s] (∘C refl≈s e ∙s wk∘,))

-- refl respects convertibility of its endpoint.
≅rfl : {Γ : Con} {A B : Ty Γ} {u : Tm Γ A} {u' : Tm Γ B} → u ≅ u' → rfl u ≅ rfl u'
≅rfl (e ,≅ p) = IdC e p p ,≅ rflC e p

-- A context conversion after a pair.
cc∘, : {Γ Δ : Con} {A B : Ty Γ} {e : A ≈ B} {τ : Sub Δ Γ} {u : Tm Δ (A [ τ ]T)} {u' : Tm Δ (B [ τ ]T)}
     → u ≅ u' → cc e ∘ (τ , u) ≈s (τ , u')
cc∘, p = ,∘ ∙s ,C≅ wk∘, (≅coe ≅∙ ≅[] ≅coe ≅∙ ≅vz ≅∙ p)

-- Application of a substituted Π-term.
appoS : {Γ' Δ : Con} {B : Ty (Γ' ▷o)} {σ : Sub Δ Γ'} → Tm Δ (Πo B [ σ ]T) → (o : Obj Δ) → Tm Δ (B [ σ ,o o ]T)
appoS f o = coe (tr≈ [∘] ([≈s] (↑o∘,o ∙s ,oC ∘id))) (unlamo (coe Πo[] f) [ id ,o o ]t)

appS : {Γ' Δ : Con} {A' : Ty Γ'} {B : Ty (Γ' ▷ A')} {σ : Sub Δ Γ'}
     → Tm Δ (Π A' B [ σ ]T) → (u : Tm Δ (A' [ σ ]T)) → Tm Δ (B [ σ , u ]T)
appS f u = coe (tr≈ [∘] ([≈s] (↑∘, {u' = coe ([≈s] (sym≈s ∘id)) u} (≅coe ≅∙ ≅sym ≅coe) ∙s ,C≅ ∘id ≅coe)))
               (unlam (coe Π[] f) [ ⟨ u ⟩ ]t)

-- The associator of the signature, applied: from α : Assocᴸ (closed),
-- the path (g · f) · h ≡ g · (f · h) at any arguments.  It is the
-- application assocRaw, at the substitution assocσ into the body's
-- context, coerced along assocE.  The three are named and typed, so that
-- matching against assocApp (K5.Step02) does not copy the elaborated
-- conversion, which is large.
assocσ : {Δ : Con} (a b c x : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
       → Sub Δ Check.Γ₇
assocσ a b c x g f h =
  ((((((ε ,o a) ,o b) ,o c) , coe (sym≈ hom[]) g) , coe (sym≈ hom[]) f) ,o x) , coe (sym≈ hom[]) h

assocRaw : {Δ : Con} (α : Tm Δ (Check.Assocᴸ [ ε ]T)) (a b c x : Obj Δ)
           (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
         → Tm Δ (Check.AssocBody [ assocσ a b c x g f h ]T)
assocRaw α a b c x g f h =
  appS (appoS (appS (appS (appoS (appoS (appoS α a) b) c) (coe (sym≈ hom[]) g)) (coe (sym≈ hom[]) f)) x)
       (coe (sym≈ hom[]) h)

assocE : {Δ : Con} (a b c x : Obj Δ) (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
       → Check.AssocBody [ assocσ a b c x g f h ]T ≈ Id (hom x c) ((g · f) · h) (g · (f · h))
assocE a b c x g f h =
  tr≈ Id[] (IdC hom[] (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· (≅coe ≅∙ ≅·[] ≅∙ ≅· Pg Pf) Ph))
                      (≅→≈t (≅coe ≅∙ ≅·[] ≅∙ ≅· Pg (≅coe ≅∙ ≅·[] ≅∙ ≅· Pf Ph))))
  where
    Pg = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s ∘∘ ∙s ∘C refl≈s wko∘,o ∙s wk∘,) ≅∙ ≅vh ≅∙ ≅coe
    Pf = ≅coe ≅∙ ≅[] ≅wkh ≅∙ ≅[∘] ≅∙ ≅[≈s] (∘∘ ∙s ∘C refl≈s wk∘, ∙s wko∘,o) ≅∙ ≅vh ≅∙ ≅coe
    Ph = ≅coe ≅∙ ≅vh ≅∙ ≅coe

-- Opaque, so that its translation is stuck wherever it is compared: two
-- modules' interpretations of it would otherwise be evaluated to be
-- compared; the keyed lemmas use assocApp-def.
opaque
  assocApp : {Δ : Con} (α : Tm Δ (Check.Assocᴸ [ ε ]T)) (a b c x : Obj Δ)
             (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
           → Tm Δ (Id (hom x c) ((g · f) · h) (g · (f · h)))
  assocApp α a b c x g f h = coe (assocE a b c x g f h) (assocRaw α a b c x g f h)

opaque
  unfolding assocApp
  assocApp-def : {Δ : Con} (α : Tm Δ (Check.Assocᴸ [ ε ]T)) (a b c x : Obj Δ)
                 (g : Tm Δ (hom b c)) (f : Tm Δ (hom a b)) (h : Tm Δ (hom x a))
               → assocApp α a b c x g f h ≡ˢ coe (assocE a b c x g f h) (assocRaw α a b c x g f h)
  assocApp-def α a b c x g f h = reflˢ
