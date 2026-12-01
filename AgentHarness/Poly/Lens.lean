/-
# Lenses and the category `Poly`

Paper: Section 2.4 (connecting interfaces using lenses) and Section 2.6
(sum, product, parallel product and product pairing of lenses).
-/
import Mathlib.CategoryTheory.Category.Basic
import AgentHarness.Poly.Basic

universe u

namespace AgentHarness

open Poly CategoryTheory

/-- A lens `f : p → q` (Definition "Lens").  The forward function `fwd`
translates positions of `p` to positions of `q`; the backward function `bwd o`
translates directions of `q` at `fwd o` back to directions of `p` at `o`. -/
structure Lens (p q : Poly.{u}) : Type u where
  /-- The forward component `f₁ : p(1) → q(1)`. -/
  fwd : p.pos ⟶ q.pos
  /-- The backward component `f♯_o : q[f₁ o] → p[o]`. -/
  bwd : ∀ o : p.pos, q.dir (fwd o) ⟶ p.dir o

/-- Composition of lenses in first-then-second order (the paper's `f ⨟ g`):
positions move forward `p → q → r`, directions move backward `r → q → p`. -/
def Lens.comp {p q r : Poly.{u}} (f : Lens p q) (g : Lens q r) : Lens p r :=
  ⟨f.fwd ≫ g.fwd, fun o => g.bwd (f.fwd o) ≫ f.bwd o⟩

/-- Polynomial interfaces and lenses form a category, `Poly`.  A lens from `p`
to `q` is a morphism `f : p ⟶ q`, the identity lens `id_p` is `𝟙 p`, and the
paper's composite `f ⨟ g` is `f ≫ g`. -/
instance Poly.category : Category.{u} Poly.{u} where
  Hom := Lens
  id p := ⟨𝟙 p.pos, fun o => 𝟙 (p.dir o)⟩
  comp := Lens.comp
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

namespace Lens

variable {p q r s p' q' r' a : Poly.{u}}

/-- Two lenses are equal when their forward functions agree and their backward
functions agree after transporting along that agreement. -/
theorem ext' {f g : p ⟶ q} (h₁ : f.fwd = g.fwd)
    (h₂ : ∀ o (d : q.dir (f.fwd o)), f.bwd o d = g.bwd o (cast (by rw [h₁]) d)) : f = g := by
  cases f with
  | mk ffwd fbwd =>
    cases g with
    | mk gfwd gbwd =>
      cases h₁
      congr
      funext o d
      exact h₂ o d

@[simp] theorem id_fwd (p : Poly.{u}) (o : p.pos) : Lens.fwd (𝟙 p) o = o := rfl
@[simp] theorem id_bwd (p : Poly.{u}) (o : p.pos) (d : p.dir o) : Lens.bwd (𝟙 p) o d = d := rfl
@[simp] theorem comp_fwd (f : p ⟶ q) (g : q ⟶ r) (o : p.pos) :
    (f ≫ g).fwd o = g.fwd (f.fwd o) := rfl
@[simp] theorem comp_bwd (f : p ⟶ q) (g : q ⟶ r) (o : p.pos) (d : r.dir ((f ≫ g).fwd o)) :
    (f ≫ g).bwd o d = f.bwd o (g.bwd (f.fwd o) d) := rfl

/-! ## Operations on lenses (Section 2.6) -/

/-- The sum `f + g : p + q → p' + q'`. -/
def sum (f : p ⟶ p') (g : q ⟶ q') : (p +ₚ q) ⟶ (p' +ₚ q') where
  fwd := Sum.map f.fwd g.fwd
  bwd o :=
    match o with
    | .inl o => f.bwd o
    | .inr o => g.bwd o

/-- The product `f × g : p × q → p' × q'`; a `p'`-tagged direction is sent back
through `f` and a `q'`-tagged direction through `g`. -/
def prod (f : p ⟶ p') (g : q ⟶ q') : (p ×ₚ q) ⟶ (p' ×ₚ q') where
  fwd o := (f.fwd o.1, g.fwd o.2)
  bwd o := Sum.map (f.bwd o.1) (g.bwd o.2)

/-- The parallel product `f ⊗ g : p ⊗ q → p' ⊗ q'`. -/
def tensor (f : p ⟶ p') (g : q ⟶ q') : (p ⊗ q) ⟶ (p' ⊗ q') where
  fwd o := (f.fwd o.1, g.fwd o.2)
  bwd o d := (f.bwd o.1 d.1, g.bwd o.2 d.2)

/-- The product pairing `⟨u, v⟩ : a → p × q` of two lenses with a common domain. -/
def pair (u : a ⟶ p) (v : a ⟶ q) : a ⟶ (p ×ₚ q) where
  fwd x := (u.fwd x, v.fwd x)
  bwd x := Sum.elim (u.bwd x) (v.bwd x)

@[inherit_doc] scoped infixl:70 " ⊗ₗ " => Lens.tensor

@[simp] theorem tensor_fwd (f : p ⟶ p') (g : q ⟶ q') (o : (p ⊗ q).pos) :
    (f ⊗ₗ g).fwd o = (f.fwd o.1, g.fwd o.2) := rfl
@[simp] theorem tensor_bwd (f : p ⟶ p') (g : q ⟶ q') (o : (p ⊗ q).pos)
    (d : (p' ⊗ q').dir ((f ⊗ₗ g).fwd o)) :
    (f ⊗ₗ g).bwd o d = (f.bwd o.1 d.1, g.bwd o.2 d.2) := rfl

/-- The parallel product preserves identities. -/
@[simp] theorem tensor_id (p q : Poly.{u}) : 𝟙 p ⊗ₗ 𝟙 q = 𝟙 (p ⊗ q) := rfl

/-- The parallel product preserves composition (bifunctoriality of `⊗`). -/
theorem tensor_comp (f : p ⟶ q) (g : q ⟶ r) (f' : p' ⟶ q') (g' : q' ⟶ r') :
    (f ≫ g) ⊗ₗ (f' ≫ g') = (f ⊗ₗ f') ≫ (g ⊗ₗ g') := rfl

/-- The sum of lenses preserves identities. -/
@[simp] theorem sum_id (p q : Poly.{u}) : Lens.sum (𝟙 p) (𝟙 q) = 𝟙 (p +ₚ q) := by
  refine ext' ?_ ?_
  · funext o; cases o <;> rfl
  · intro o d; cases o <;> rfl

/-- The product of lenses preserves identities. -/
@[simp] theorem prod_id (p q : Poly.{u}) : Lens.prod (𝟙 p) (𝟙 q) = 𝟙 (p ×ₚ q) := by
  refine ext' rfl ?_
  intro o d; cases d <;> rfl

/-- The product of lenses preserves composition. -/
theorem prod_comp (f : p ⟶ q) (g : q ⟶ r) (f' : p' ⟶ q') (g' : q' ⟶ r') :
    Lens.prod (f ≫ g) (f' ≫ g') = Lens.prod f f' ≫ Lens.prod g g' := by
  refine ext' rfl ?_
  intro o d; cases d <;> rfl

/-- First projection `π₁ : p × q → p` out of the product. -/
def fst (p q : Poly.{u}) : (p ×ₚ q) ⟶ p :=
  ⟨fun o => o.1, fun _ d => .inl d⟩

/-- Second projection `π₂ : p × q → q` out of the product. -/
def snd (p q : Poly.{u}) : (p ×ₚ q) ⟶ q :=
  ⟨fun o => o.2, fun _ d => .inr d⟩

/-- The pairing followed by the first projection recovers the first lens. -/
@[simp] theorem pair_fst (u : a ⟶ p) (v : a ⟶ q) : pair u v ≫ fst p q = u := rfl

/-- The pairing followed by the second projection recovers the second lens. -/
@[simp] theorem pair_snd (u : a ⟶ p) (v : a ⟶ q) : pair u v ≫ snd p q = v := rfl

/-- Uniqueness of the pairing: `p × q` is the categorical product in `Poly`. -/
theorem pair_unique (w : a ⟶ (p ×ₚ q)) : pair (w ≫ fst p q) (w ≫ snd p q) = w := by
  refine ext' rfl ?_
  intro o d; cases d <;> rfl

/-- The universal property of the product in `Poly`: a lens into `p × q` is
the same as a pair of lenses into `p` and `q`. -/
def pairEquiv (a p q : Poly.{u}) : (a ⟶ (p ×ₚ q)) ≃ (a ⟶ p) × (a ⟶ q) where
  toFun w := (w ≫ fst p q, w ≫ snd p q)
  invFun x := pair x.1 x.2
  left_inv w := pair_unique w
  right_inv _ := rfl

/-- Copairing `[u, v] : p + q → r` of two lenses with a common codomain. -/
def copair (u : p ⟶ r) (v : q ⟶ r) : (p +ₚ q) ⟶ r where
  fwd := Sum.elim u.fwd v.fwd
  bwd o :=
    match o with
    | .inl o => u.bwd o
    | .inr o => v.bwd o

/-- First injection `ι₁ : p → p + q` into the sum. -/
def inl (p q : Poly.{u}) : p ⟶ (p +ₚ q) :=
  ⟨Sum.inl, fun _ d => d⟩

/-- Second injection `ι₂ : q → p + q` into the sum. -/
def inr (p q : Poly.{u}) : q ⟶ (p +ₚ q) :=
  ⟨Sum.inr, fun _ d => d⟩

@[simp] theorem inl_copair (u : p ⟶ r) (v : q ⟶ r) : inl p q ≫ copair u v = u := rfl

@[simp] theorem inr_copair (u : p ⟶ r) (v : q ⟶ r) : inr p q ≫ copair u v = v := rfl

/-- Uniqueness of the copairing: `p + q` is the categorical coproduct in `Poly`. -/
theorem copair_unique (w : (p +ₚ q) ⟶ r) : copair (inl p q ≫ w) (inr p q ≫ w) = w := by
  refine ext' ?_ ?_
  · funext o; cases o <;> rfl
  · intro o d; cases o <;> rfl

/-- The universal property of the sum in `Poly`: a lens out of `p + q` is the
same as a pair of lenses out of `p` and `q`. -/
def copairEquiv (p q r : Poly.{u}) : ((p +ₚ q) ⟶ r) ≃ (p ⟶ r) × (q ⟶ r) where
  toFun w := (inl p q ≫ w, inr p q ≫ w)
  invFun x := copair x.1 x.2
  left_inv w := copair_unique w
  right_inv _ := rfl

/-! ## Sections -/

/-- A section of `p` is a lens `p → y`: a choice of one direction at every position. -/
abbrev Section (p : Poly.{u}) : Type u :=
  (p ⟶ Poly.y)

/-- A section is the same thing as a dependent function `(o : p(1)) → p[o]`. -/
def sectionEquiv (p : Poly.{u}) : Section p ≃ (∀ o : p.pos, p.dir o) where
  toFun σ o := σ.bwd o PUnit.unit
  invFun σ := ⟨fun _ => PUnit.unit, fun o _ => σ o⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The section of a polynomial determined by a dependent function. -/
abbrev Section.mk' {p : Poly.{u}} (σ : ∀ o : p.pos, p.dir o) : Section p :=
  (sectionEquiv p).symm σ

end Lens

end AgentHarness
