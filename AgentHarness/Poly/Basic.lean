/-
# Polynomial interfaces

Paper: Section 2.2 (polynomial encoding of mode-dependent interfaces) and
Section 2.3 (sums and products of polynomial interfaces).

A polynomial interface is a set of positions (outputs) together with, for each
position, a set of directions (the inputs accepted after that output).
-/
import Mathlib.CategoryTheory.Types
import Mathlib.Data.PFunctor.Univariate.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Logic.Equiv.Sum

universe u

namespace AgentHarness

/-- A polynomial interface `p = Σ_{o ∈ p(1)} y^{p[o]}`.
`pos` is the position set `p(1)` and `dir o` is the direction set `p[o]`. -/
structure Poly : Type (u + 1) where
  /-- The position (output) set `p(1)`. -/
  pos : Type u
  /-- The direction (input) set `p[o]` at each position `o`. -/
  dir : pos → Type u

namespace Poly

/-! ## The polynomial functor on sets -/

/-- The value of the polynomial functor at a set: `p(X) = Σ_{o} X^{p[o]}`. -/
def Obj (p : Poly.{u}) (X : Type u) : Type u :=
  Σ o : p.pos, (p.dir o → X)

/-- An interface can be applied to a set: `p X` stands for `p.Obj X`, the
paper's `p(X)`. -/
instance : CoeFun Poly.{u} (fun _ => Type u → Type u) :=
  ⟨Poly.Obj⟩

section Functor

open CategoryTheory

/-- The action of the polynomial functor on a function: `p(h)(o, k) = (o, k ≫ h)`.
Here `X ⟶ Y` is a morphism of the category of sets, which is a function
`X → Y`, and `≫` is composition in the order of the paper's `⨟`. -/
def map (p : Poly.{u}) {X Y : Type u} (h : X ⟶ Y) : p X ⟶ p Y :=
  fun x => ⟨x.1, x.2 ≫ h⟩

/-- `p` preserves identities. -/
@[simp] theorem map_id (p : Poly.{u}) (X : Type u) : p.map (𝟙 X) = 𝟙 (p X) :=
  rfl

/-- `p` preserves composition. -/
@[simp] theorem map_comp (p : Poly.{u}) {X Y Z : Type u} (h : X ⟶ Y) (h' : Y ⟶ Z) :
    p.map (h ≫ h') = p.map h ≫ p.map h' :=
  rfl

/-- The polynomial functor `p : Set → Set` of a polynomial interface
(Section 2.2): `X ↦ p(X)` on sets and `h ↦ p(h)` on functions.  In Mathlib
the category of sets is `Type u`, with functions as morphisms. -/
def functor (p : Poly.{u}) : Type u ⥤ Type u where
  obj := p.Obj
  map := p.map
  map_id := p.map_id
  map_comp := p.map_comp

/-- An interface can be used wherever a functor `Set → Set` is expected: Lean
inserts `Poly.functor`. -/
instance : Coe Poly.{u} (Type u ⥤ Type u) :=
  ⟨Poly.functor⟩

end Functor

/-! ## Mathlib's `PFunctor`

Mathlib has the same pair under the name `PFunctor`: its field `A` is the
position set and its field `B` gives the direction sets.  Mathlib uses it to
build inductive data types and stops at the functor.  Sums, products and lenses
are absent there, so the paper's constructions are defined here on `Poly`. -/

section Mathlib

open CategoryTheory

/-- The interface as a Mathlib `PFunctor`. -/
def toPFunctor (p : Poly.{u}) : PFunctor.{u} :=
  ⟨p.pos, p.dir⟩

/-- `Poly` is Mathlib's `PFunctor` with the fields named as in the paper. -/
def equivPFunctor : Poly.{u} ≃ PFunctor.{u} where
  toFun := toPFunctor
  invFun P := ⟨P.A, P.B⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The two agree on sets: `p(X)` is the same set in both. -/
theorem toPFunctor_obj (p : Poly.{u}) (X : Type u) : p.toPFunctor X = p X :=
  rfl

/-- The two agree on functions: `p(h)` is the same function in both. -/
theorem toPFunctor_map (p : Poly.{u}) {X Y : Type u} (h : X ⟶ Y) :
    p.toPFunctor.map h = p.map h :=
  rfl

end Mathlib

/-! ## Monomials and the unit interface -/

/-- The monomial `A y^B`: every position in `A` has direction set `B`. -/
def monomial (A B : Type u) : Poly.{u} :=
  ⟨A, fun _ => B⟩

/-- The unit interface `y = 1 y^1`, with one position and one direction. -/
def y : Poly.{u} :=
  monomial PUnit PUnit

/-- The state system `S y^S` on a state set `S`. -/
def stateSys (S : Type u) : Poly.{u} :=
  monomial S S

/-- The zero interface `0`, with no positions. -/
def zero : Poly.{u} :=
  ⟨PEmpty, PEmpty.elim⟩

/-- The constant interface `1`, with one position and no directions. -/
def one : Poly.{u} :=
  monomial PUnit PEmpty

/-- Evaluating a polynomial at the singleton recovers its position set:
`p PUnit`, the value of `p` at the one-element set, is in bijection with
`p.pos`. -/
def objPUnitEquiv (p : Poly.{u}) : p PUnit ≃ p.pos where
  toFun x := x.1
  invFun o := ⟨o, fun _ => PUnit.unit⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## Sum, product and parallel product -/

/-- The sum `p + q`: positions `p(1) + q(1)`, each keeping its own directions. -/
def sum (p q : Poly.{u}) : Poly.{u} :=
  ⟨p.pos ⊕ q.pos, Sum.elim p.dir q.dir⟩

/-- The product `p × q`: positions `p(1) q(1)`, directions `p[o] + q[o']`. -/
def prod (p q : Poly.{u}) : Poly.{u} :=
  ⟨p.pos × q.pos, fun o => p.dir o.1 ⊕ q.dir o.2⟩

/-- The parallel product `p ⊗ q`: positions `p(1) q(1)`, directions `p[o] q[o']`. -/
def tensor (p q : Poly.{u}) : Poly.{u} :=
  ⟨p.pos × q.pos, fun o => p.dir o.1 × q.dir o.2⟩

/-- The sum `Σ_k p_k` of an indexed family of polynomial interfaces. -/
def sigma {ι : Type u} (p : ι → Poly.{u}) : Poly.{u} :=
  ⟨Σ k, (p k).pos, fun o => (p o.1).dir o.2⟩

/-- The parallel product `⊗_k p_k` of an indexed family of polynomial
interfaces: a position chooses a position of every `p_k`, and a direction
chooses a direction at each of them. -/
def pi {ι : Type u} (p : ι → Poly.{u}) : Poly.{u} :=
  ⟨∀ k, (p k).pos, fun o => ∀ k, (p k).dir (o k)⟩

@[inherit_doc] scoped infixl:65 " +ₚ " => Poly.sum
@[inherit_doc] scoped infixl:70 " ×ₚ " => Poly.prod
@[inherit_doc] scoped infixl:70 " ⊗ " => Poly.tensor

/-- `(p + q)(X) ≅ p(X) + q(X)`. -/
def sumObjEquiv (p q : Poly.{u}) (X : Type u) : (p +ₚ q) X ≃ p X ⊕ q X where
  toFun x :=
    match x with
    | ⟨.inl o, k⟩ => .inl ⟨o, k⟩
    | ⟨.inr o, k⟩ => .inr ⟨o, k⟩
  invFun x :=
    match x with
    | .inl ⟨o, k⟩ => ⟨.inl o, k⟩
    | .inr ⟨o, k⟩ => ⟨.inr o, k⟩
  left_inv x := by
    rcases x with ⟨o | o, k⟩ <;> rfl
  right_inv x := by
    rcases x with ⟨o, k⟩ | ⟨o, k⟩ <;> rfl

/-- `(p × q)(X) ≅ p(X) q(X)`. -/
def prodObjEquiv (p q : Poly.{u}) (X : Type u) : (p ×ₚ q) X ≃ p X × q X where
  toFun x := (⟨x.1.1, fun d => x.2 (.inl d)⟩, ⟨x.1.2, fun d => x.2 (.inr d)⟩)
  invFun x := ⟨(x.1.1, x.2.1), Sum.elim x.1.2 x.2.2⟩
  left_inv x := by
    rcases x with ⟨⟨o, o'⟩, k⟩
    simp only [Obj, prod]
    congr 1
    funext d
    cases d <;> rfl
  right_inv _ := rfl

/-- The state system of a product of state sets is the parallel product of the
state systems: `(K y^K) ⊗ (L y^L) = KL y^{KL}`.  In Lean this canonical
identification holds by definition. -/
theorem stateSys_tensor (K L : Type u) : stateSys K ⊗ stateSys L = stateSys (K × L) :=
  rfl

end Poly

end AgentHarness
