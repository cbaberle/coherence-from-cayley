{-# OPTIONS --without-K #-}

------------------------------------------------------------------------
-- Under weak excluded middle, the first instance of Ax∞ implies a classical
-- principle, and under excluded middle, Ax∞ holds.
--
-- Weak excluded middle says that for every proposition p, either ¬p or ¬¬p
-- holds.  Nothing in this file uses the parametricity axiom.
--
-- Given w : WLEM, there are two oracles at level 1, that is, two elements of
-- Partial' 1:
--
--   oracleB  the forward construction: compose the codomain components
--            in the target, and the partial preimages in the source;
--   oracleW  the same where ¬p, and where ¬¬p compose the codomain
--            components as r(Θ) ∘ Θ', where r(Θ) := L(Θ(id)).
--
-- Both have the right ends: at ⊥ only the first case is possible, and
-- where p holds r(L f) is L f judgmentally.  If Partial' 1 is
-- contractible, the two agree, and comparing them at the family graph
-- of a set P with points t, f gives
--
--   isContr (Partial' 1) → (q → isContr P) → ¬¬q → t ≡ f.
--
-- With P the suspension of q, t ≡ f gives q, so weak excluded middle and Ax∞
-- together give excluded middle.
--
-- Conversely, excluded middle proves Ax∞, since under it every hom type is
-- contractible (LEM→Ax∞).
------------------------------------------------------------------------

module Cayley.Recursion.TowerUniquenessClassical where

open import Cayley.Foundations.Prelude
open import Cayley.Foundations.Propositions
open import Cayley.Foundations.Equivalences
open import Cayley.Collage.Base
import Cayley.Recursion.Step as C
open import Cayley.Recursion.Oracles

------------------------------------------------------------------------
-- Weak excluded middle.

data _⊎_ (A B : Set) : Set where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

¬_ : Set → Set
¬ A = A → ⊥

WLEM : Set₁
WLEM = (p : hProp) → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩)

private
  ap₂ : {A B D : Set} (h : A → B → D) {x x' : A} {y y' : B} → x ≡ x' → y ≡ y' → h x y ≡ h x' y'
  ap₂ h refl refl = refl

------------------------------------------------------------------------
-- Level-0 oracles from sections over the collage (Level1's T1, without
-- the parametricity axiom).

module Oracles (Ob : Set) where

  private module RC = C Ob
  open RC

  S₀ : Graph → Set₁
  S₀ G = Lift₁ (Comp G)

  conj : {G H : Graph} → ((a b : Ob) → G a b ≃ H a b) → Comp G → Comp H
  conj e c a b d g f = fst (e a d) (c a b d (inv (e b d) g) (inv (e a b) f))

  private
    tr-Comp-path : {G H : Graph} (P : G ≡ H) (c : Comp G)
                 → tr S₀ P (lift c) ≡ lift (conj (λ a b → idtoeqv (happly (happly P a) b)) c)
    tr-Comp-path refl c = refl

    graph-ua-idtoeqv : {G H : Graph} (e : (a b : Ob) → G a b ≃ H a b)
                     → (λ a b → idtoeqv (happly (happly (graph-ua e) a) b)) ≡ e
    graph-ua-idtoeqv e = funext (λ a → funext (λ b →
        ap idtoeqv ( ap (λ q → happly q b)
                        (happly (happly-funext (λ a' → funext (λ b' → ua (e a' b')))) a)
                   ∙ happly (happly-funext (λ b' → ua (e a b'))) b )
      ∙ ua-β (e a b)))

  tr-Comp-ua : {G H : Graph} (e : (a b : Ob) → G a b ≃ H a b) (c : Comp G)
             → tr S₀ (graph-ua e) (lift c) ≡ lift (conj e c)
  tr-Comp-ua e c = tr-Comp-path (graph-ua e) c ∙ ap (λ E → lift (conj E c)) (graph-ua-idtoeqv e)

  Hom⊤-contr : {H K : Graph} (F : GMap H K) {s t : ⊤₁} → isContr (Hom (λ _ → ⊤₁) F s t)
  Hom⊤-contr F = ((λ _ → tt₁) , refl , refl)
               , λ { (σ , e₁ , e₂) → Σ-path refl (×-path (sym (⊤₁-path e₁)) (sym (⊤₁-path e₂))) }

  -- The data at one family graph.
  module At {Ob' : Set} (P : Ob → Ob' → Set) where

    H : Graph
    H = Fam P

    m : Comp H
    m = famcomp P

    n : Comp (Yon H)
    n = famcomp (YonP H)

    F : GMap H (Yon H)
    F = L m

    Gl : hProp → Graph
    Gl p = GIG F p

    e⊤ : (a b : Ob) → Gl ⊤ₚ a b ≃ H a b
    e⊤ a b = GI-⊤ (F a b)

    e⊥ : (a b : Ob) → Gl ⊥ₚ a b ≃ Yon H a b
    e⊥ a b = GI-⊥ (F a b)

    -- A section of composition laws over the collage, with its ends,
    -- is a top cell over the canonical structure.
    mk : (σ : (p : hProp) → Comp (Gl p)) → conj e⊤ (σ ⊤ₚ) ≡ m → conj e⊥ (σ ⊥ₚ) ≡ n
       → Top stage₀ (lift m)
    mk σ end⊤ end⊥ =
        ( (λ p → lift (σ p))
        , tr-Comp-ua e⊤ (σ ⊤ₚ) ∙ ap lift end⊤
        , tr-Comp-ua e⊥ (σ ⊥ₚ) ∙ ap lift end⊥ )
      , fst (isContr-path (Hom⊤-contr F) _ _)

    -- The forward construction.
    σB : (p : hProp) → Comp (Gl p)
    σB p a b c (Θ , u) (Θ' , u') =
        n a b c Θ Θ'
      , λ x → m a b c (fst (u x)) (fst (u' x)) , ap₂ (n a b c) (snd (u x)) (snd (u' x))

    -- Identities, evaluation at them, and the retraction r = L ∘ ev.
    idH : (a : Ob) → H a a
    idH a y u = u

    r : (a b : Ob) → Yon H a b → Yon H a b
    r a b Θ = F a b (Θ a (idH a))

    -- The second section, by cases on ¬p + ¬¬p.
    Yc : {p : hProp} → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩) → (a b c : Ob) → Yon H b c → Yon H a b → Yon H a c
    Yc (inl _) a b c Θ Θ' = n a b c Θ Θ'
    Yc (inr _) a b c Θ Θ' = n a b c (r b c Θ) Θ'

    Pc : {p : hProp} (d : (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩)) (a b c : Ob)
         {g : H b c} {f : H a b} {Θ : Yon H b c} {Θ' : Yon H a b}
       → ⟨ p ⟩ → F b c g ≡ Θ → F a b f ≡ Θ' → F a c (m a b c g f) ≡ Yc {p} d a b c Θ Θ'
    Pc (inl np) a b c x e e' = ⊥-elim (np x)
    Pc (inr _)  a b c x e e' = ap₂ (λ A B → n a b c (r b c A) B) e e'

    σW : (p : hProp) → (¬ ⟨ p ⟩) ⊎ (¬ ¬ ⟨ p ⟩) → Comp (Gl p)
    σW p d a b c (Θ , u) (Θ' , u') =
        Yc {p} d a b c Θ Θ'
      , λ x → m a b c (fst (u x)) (fst (u' x))
            , Pc {p} d a b c {fst (u x)} {fst (u' x)} x (snd (u x)) (snd (u' x))

    σW-⊥ : (d : (¬ ⟨ ⊥ₚ ⟩) ⊎ (¬ ¬ ⟨ ⊥ₚ ⟩)) → conj e⊥ (σW ⊥ₚ d) ≡ n
    σW-⊥ (inl _)   = refl
    σW-⊥ (inr nnp) = ⊥-elim (nnp (λ x → x))

    topB : Top stage₀ (lift m)
    topB = mk σB refl refl

    topW : WLEM → Top stage₀ (lift m)
    topW w = mk (λ p → σW p (w p)) refl (σW-⊥ (w ⊥ₚ))

oracleB : Oracle' stage₀'
oracleB Ob Ob' P = Oracles.At.topB Ob P

oracleW : WLEM → Oracle' stage₀'
oracleW w Ob Ob' P = Oracles.At.topW Ob P w

------------------------------------------------------------------------
-- If Partial' 1 is contractible, the two oracles agree, and at the
-- family graph of a set P with points t and f this forces t ≡ f
-- wherever ¬¬q and q makes P contractible.

module _ (w : WLEM) where

  private
    agree : isContr (Partial' 1) → oracleB ≡ oracleW w
    agree c = ap snd (isContr→isProp c (tt₂ , oracleB) (tt₂ , oracleW w))

  first-instance-classical : isContr (Partial' 1)
    → (q : hProp) (P₀ : Set) (t f : P₀) → (⟨ q ⟩ → isContr P₀) → ¬ ¬ ⟨ q ⟩ → t ≡ f
  first-instance-classical c q P₀ t f cq nnq = extract (w q) comp
    where
      open Oracles ⊤
      open C ⊤ using (Yon)
      open At {Ob' = ⊤} (λ _ _ → P₀)

      Θ : Yon H tt tt
      Θ x g y u = g y t

      idY : Yon H tt tt
      idY x g = g

      Y-prop : ⟨ q ⟩ → isProp (Yon H tt tt)
      Y-prop x = isProp-Π (λ _ → isProp-Π (λ _ → isProp-Π (λ _ → isProp-Π (λ _ →
                   isContr→isProp (cq x)))))

      uΘ : ⟨ q ⟩ → fib (F tt tt) Θ
      uΘ x = idH tt , Y-prop x (F tt tt (idH tt)) Θ

      uid : ⟨ q ⟩ → fib (F tt tt) idY
      uid _ = idH tt , refl

      -- The two oracles, at this family graph, at q, on (Θ, uΘ) and (id, uid).
      comp : fst (σB q tt tt tt (Θ , uΘ) (idY , uid)) ≡ fst (σW q (w q) tt tt tt (Θ , uΘ) (idY , uid))
      comp = ap (λ o → fst (lower (fst (fst (o ⊤ ⊤ (λ _ _ → P₀))) q) tt tt tt (Θ , uΘ) (idY , uid)))
                (agree c)

      extract : (d : (¬ ⟨ q ⟩) ⊎ (¬ ¬ ⟨ q ⟩))
              → fst (σB q tt tt tt (Θ , uΘ) (idY , uid)) ≡ fst (σW q d tt tt tt (Θ , uΘ) (idY , uid))
              → t ≡ f
      extract (inl nq) _ = ⊥-elim (nnq nq)
      extract (inr _)  E = sym (happly (happly (happly (happly E tt) (λ y u → f)) tt) t)

-- In particular, with Ax∞.
Ax∞-classical : WLEM → ((k : ℕ) → isContr (Partial' k))
  → (q : hProp) (P₀ : Set) (t f : P₀) → (⟨ q ⟩ → isContr P₀) → ¬ ¬ ⟨ q ⟩ → t ≡ f
Ax∞-classical w ax = first-instance-classical w (ax 1)

------------------------------------------------------------------------
-- The other end: excluded middle proves Ax∞, because under it every
-- hom type is contractible (paper, Remark "What goes wrong without
-- parametricity").  So Ax∞ holds under PA and under excluded middle,
-- and fails in between, where weak excluded middle holds but
-- excluded middle does not.

LEM : Set₁
LEM = (p : hProp) → ⟨ p ⟩ ⊎ (¬ ⟨ p ⟩)

private
  data Two : Set where
    yes no : Two

  contr-≃ : {A : Set ℓ} {B : Set ℓ'} → A ≃ B → isContr A → isContr B
  contr-≃ e (c , h) = fst e c , λ y → ap (fst e) (h (inv e y)) ∙ inv-ε e y

  Σc : {A : Set ℓ} {B : A → Set ℓ'} → isContr A → ((x : A) → isContr (B x)) → isContr (Σ A B)
  Σc {B = B} (c , h) k = (c , fst (k c)) , λ { (x , y) → Σ-path (h x) (isContr→isProp (k x) _ y) }

  Πc : {A : Set ℓ} {B : A → Set ℓ'} → ((x : A) → isContr (B x)) → isContr ((x : A) → B x)
  Πc k = (λ x → fst (k x)) , λ φ → funext (λ x → snd (k x) (φ x))

  singl-contr' : {A : Set ℓ} (s : A) → isContr (Σ A (λ u → u ≡ s))
  singl-contr' s = (s , refl) , λ { (u , refl) → refl }

  fib-tr-contr : {A : Set ℓ} (P : A → Set ℓ') {x y : A} (e : x ≡ y) (s : P y)
               → isContr (Σ (P x) (λ u → tr P e u ≡ s))
  fib-tr-contr P refl s = singl-contr' s

  ×Σc : {A : Set ℓ} {B : Set ℓ'} {X : A → Set ℓ''} {Y : B → Set ℓ'''}
      → isContr (Σ A X) → isContr (Σ B Y)
      → isContr (Σ (A × B) (λ w → X (fst w) × Y (snd w)))
  ×Σc {A = A} {B} {X} {Y} ((a , x) , h) ((b , y) , k) =
    ((a , b) , (x , y)) , λ { ((a' , b') , (x' , y')) → pair (h (a' , x')) (k (b' , y')) }
    where
      pair : {a' : A} {x' : X a'} {b' : B} {y' : Y b'}
           → _≡_ {A = Σ A X} (a , x) (a' , x') → _≡_ {A = Σ B Y} (b , y) (b' , y')
           → _≡_ {A = Σ (A × B) (λ w → X (fst w) × Y (snd w))} ((a , b) , (x , y)) ((a' , b') , (x' , y'))
      pair refl refl = refl

module _ (lem : LEM) where

  private
    b : Two → hProp
    b yes = ⊤ₚ
    b no  = ⊥ₚ

    d→Two : {p : hProp} → ⟨ p ⟩ ⊎ (¬ ⟨ p ⟩) → Two
    d→Two (inl _) = yes
    d→Two (inr _) = no

    back-b : (t : Two) → d→Two {b t} (lem (b t)) ≡ t
    back-b yes = go (lem ⊤ₚ)
      where go : (d : ⟨ ⊤ₚ ⟩ ⊎ (¬ ⟨ ⊤ₚ ⟩)) → d→Two {⊤ₚ} d ≡ yes
            go (inl _) = refl
            go (inr n) = ⊥-elim (n tt)
    back-b no = go (lem ⊥ₚ)
      where go : (d : ⟨ ⊥ₚ ⟩ ⊎ (¬ ⟨ ⊥ₚ ⟩)) → d→Two {⊥ₚ} d ≡ no
            go (inl x) = ⊥-elim x
            go (inr _) = refl

    b-back : (p : hProp) → b (d→Two {p} (lem p)) ≡ p
    b-back p = go (lem p)
      where go : (d : ⟨ p ⟩ ⊎ (¬ ⟨ p ⟩)) → b (d→Two {p} d) ≡ p
            go (inl x) = propext (λ _ → x) (λ _ → tt)
            go (inr n) = propext ⊥-elim n

    bE : Two ≃ hProp
    bE = b , qinv→isEquiv (λ p → d→Two {p} (lem p)) back-b b-back

    ΠTwo : (Q : Two → Set ℓ) → ((t : Two) → Q t) ≃ (Q yes × Q no)
    ΠTwo Q = (λ σ → σ yes , σ no)
           , qinv→isEquiv (λ w → λ { yes → fst w ; no → snd w })
                          (λ σ → funext (λ { yes → refl ; no → refl }))
                          (λ _ → refl)

    -- Under excluded middle, a section over hProp is its two ends.
    evE : (Q : hProp → Set ℓ) → ((p : hProp) → Q p) ≃ (Q ⊤ₚ × Q ⊥ₚ)
    evE Q = Π-base bE Q ● ΠTwo (λ t → Q (b t))

  module _ (Ob : Set) where
    open C Ob

    private
      Ends : (S : Graph → Set₁) {H K : Graph} (F : GMap H K) → S H → S K
           → S (GIG F ⊤ₚ) × S (GIG F ⊥ₚ) → Set₁
      Ends S F s t w = (tr S (GIG-⊤ F) (fst w) ≡ s) × (tr S (GIG-⊥ F) (snd w) ≡ t)

    -- Every hom type is contractible.
    Hom-contr : (S : Graph → Set₁) {H K : Graph} (F : GMap H K) (s : S H) (t : S K)
              → isContr (Hom S F s t)
    Hom-contr S F s t =
      contr-≃ (≃-sym (Σ-base (evE (λ p → S (GIG F p))) (Ends S F s t)))
              (×Σc (fib-tr-contr S (GIG-⊤ F) s) (fib-tr-contr S (GIG-⊥ F) t))

    Top-contr : (st : Stage) {H : Graph} (s : Str st H) → isContr (Top st s)
    Top-contr st {H} s =
      Σc (Hom-contr (Str st) (L (mul st s)) s (can st Ob (YonP H)))
         (λ h → isContr-path (Hom-contr (Prev st) (L (mul st s)) (down st s) (down st (can st Ob (YonP H)))) _ _)

    Oracle-contr : (st : Stage) → isContr (Oracle st)
    Oracle-contr st = Πc (λ Ob' → Πc (λ P → Top-contr st (can st Ob' P)))

  LEM→Ax∞ : (n : ℕ) → isContr (Partial' n)
  LEM→Ax∞ zero    = tt₂ , λ { tt₂ → refl }
  LEM→Ax∞ (suc n) = Σc (LEM→Ax∞ n) (λ p → Πc (λ Ob → Oracle-contr Ob (stageAt' n p Ob)))
