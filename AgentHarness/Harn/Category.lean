/-
# The category `Harn`

Paper: Section 3.4 (harness classes), Section 3.5 (sequential composition and
the category of harnesses) and Appendix B.1:

* Proposition B.1 — state isomorphism is an equivalence relation;
* Proposition B.2 — sequential composition is well defined on classes;
* Proposition B.3 — `Harn` is a category.

Size.  The coordination-state set `K` ranges over all types of a universe `u`,
so a hom-set of `Harn` lives one universe up, in `Type (u + 1)`.  This is the
universe-level bookkeeping the paper refers to when it sets size issues aside.
-/
import Mathlib.CategoryTheory.Functor.Basic
import AgentHarness.Harn.Basic

universe u

namespace AgentHarness

open Poly Lens CategoryTheory
open scoped Harness

/-- A representative of a harness class: a coordination-state set together
with a harness lens on it. -/
structure HarnessRep (p q : Poly.{u}) : Type (u + 1) where
  /-- The coordination-state set of the representative. -/
  K : Type u
  /-- The representative lens `p ⊗ (K y^K) → q`. -/
  lens : Harness p K q

namespace HarnessRep

variable {p q r s : Poly.{u}}

/-- State isomorphism is an equivalence relation on the harnesses with socket
`p` and external interface `q` (Proposition B.1). -/
instance setoid (p q : Poly.{u}) : Setoid (HarnessRep p q) where
  r a b := a.lens ∼ b.lens
  iseqv :=
    { refl := fun a => Harness.StateIso.refl a.lens
      symm := fun h => h.symm
      trans := fun h h' => h.trans h' }

theorem equiv_iff {a b : HarnessRep p q} : a ≈ b ↔ a.lens ∼ b.lens :=
  Iff.rfl

/-- Sequential composition of representatives. -/
def comp (a : HarnessRep p q) (b : HarnessRep q r) : HarnessRep p r :=
  ⟨a.K × b.K, a.lens.comp b.lens⟩

/-- The identity representative, with singleton coordination-state set. -/
protected def id (p : Poly.{u}) : HarnessRep p p :=
  ⟨PUnit, Harness.id p⟩

end HarnessRep

/-- A harness class `[χ] : p ⇝ q`: a harness up to bijective relabeling of its
coordination states. -/
def HarnClass (p q : Poly.{u}) : Type (u + 1) :=
  Quotient (HarnessRep.setoid p q)

/-- The paper's wavy arrow: `p ⇝ q` is the type of harness classes with socket
`p` and external interface `q`. -/
scoped notation:10 p " ⇝ " q => HarnClass p q

namespace HarnClass

variable {p q r s : Poly.{u}}

/-- The harness class `[χ]` of a harness. -/
def mk {K : Type u} (χ : Harness p K q) : HarnClass p q :=
  Quotient.mk _ ⟨K, χ⟩

/-- Two harnesses have the same class exactly when they are state-isomorphic. -/
theorem mk_eq_mk_iff {K K' : Type u} {χ : Harness p K q} {χ' : Harness p K' q} :
    mk χ = mk χ' ↔ χ ∼ χ' :=
  Quotient.eq (r := HarnessRep.setoid p q)

theorem sound {K K' : Type u} {χ : Harness p K q} {χ' : Harness p K' q} (h : χ ∼ χ') :
    mk χ = mk χ' :=
  mk_eq_mk_iff.mpr h

/-- Every harness class has a representative. -/
theorem exists_rep (c : HarnClass p q) : ∃ (K : Type u) (χ : Harness p K q), mk χ = c :=
  Quotient.inductionOn c fun a => ⟨a.K, a.lens, rfl⟩

/-- Induction principle: to prove a property of every harness class, prove it
for the class of every harness. -/
theorem ind {motive : HarnClass p q → Prop}
    (h : ∀ (K : Type u) (χ : Harness p K q), motive (mk χ)) (c : HarnClass p q) : motive c :=
  Quotient.inductionOn c fun a => h a.K a.lens

/-- Sequential composition `[χ] ▷ [ψ]` of harness classes
(Definition "Sequential composition of harnesses").  It does not depend on the
chosen representatives (Proposition B.2). -/
def comp (c : HarnClass p q) (d : HarnClass q r) : HarnClass p r :=
  Quotient.liftOn₂ c d (fun a b => Quotient.mk _ (a.comp b))
    (fun _ _ _ _ ha hb =>
      Quotient.sound (Harness.comp_congr (HarnessRep.equiv_iff.mp ha) (HarnessRep.equiv_iff.mp hb)))

@[simp] theorem mk_comp_mk {K L : Type u} (χ : Harness p K q) (ψ : Harness q L r) :
    (mk χ).comp (mk ψ) = mk (χ.comp ψ) := rfl

/-- The identity harness class on `p`. -/
protected def id (p : Poly.{u}) : HarnClass p p :=
  mk (Harness.id p)

/-- Left identity law in `Harn`. -/
theorem id_comp (c : HarnClass p q) : (HarnClass.id p).comp c = c := by
  induction c using ind with
  | h K χ => exact sound ⟨Equiv.punitProd K, Harness.id_comp χ⟩

/-- Right identity law in `Harn`. -/
theorem comp_id (c : HarnClass p q) : c.comp (HarnClass.id q) = c := by
  induction c using ind with
  | h K χ => exact sound ⟨Equiv.prodPUnit K, Harness.comp_id χ⟩

/-- Associativity of sequential composition in `Harn`. -/
theorem assoc (c : HarnClass p q) (d : HarnClass q r) (e : HarnClass r s) :
    (c.comp d).comp e = c.comp (d.comp e) := by
  induction c using ind with
  | h K χ =>
    induction d using ind with
    | h L ψ =>
      induction e using ind with
      | h M ω => exact sound ⟨Equiv.prodAssoc K L M, Harness.comp_assoc χ ψ ω⟩

/-- The singleton-state harness class of a lens. -/
def lens (f : p ⟶ q) : HarnClass p q :=
  mk (Harness.ofLens f)

theorem lens_id (p : Poly.{u}) : lens (𝟙 p) = HarnClass.id p := rfl

/-- Singleton-state harness classes compose as their lenses do. -/
theorem lens_comp (f : p ⟶ q) (g : q ⟶ r) : (lens f).comp (lens g) = lens (f ≫ g) :=
  sound ⟨_, Harness.ofLens_comp f g⟩

end HarnClass

/-- The objects of `Harn` are the polynomial interfaces. -/
def Harn : Type (u + 1) :=
  Poly.{u}

namespace Harn

/-- Regard a polynomial interface as an object of `Harn`. -/
def of (p : Poly.{u}) : Harn.{u} := p

/-- The polynomial interface underlying an object of `Harn`. -/
def poly (p : Harn.{u}) : Poly.{u} := p

/-- **`Harn` is a category** (Proposition B.3).  Objects are polynomial
interfaces, morphisms `p ⇝ q` are harness classes, composition is sequential
composition, and the identity is the singleton-state harness. -/
instance category : Category.{u + 1} Harn.{u} where
  Hom p q := HarnClass p.poly q.poly
  id p := HarnClass.id p.poly
  comp c d := HarnClass.comp c d
  id_comp c := HarnClass.id_comp c
  comp_id c := HarnClass.comp_id c
  assoc c d e := HarnClass.assoc c d e

/-- The identity-on-objects functor `Poly ⥤ Harn`, sending a lens to its
singleton-state harness class. -/
def ofLens : Poly.{u} ⥤ Harn.{u} where
  obj p := Harn.of p
  map {p q} (f : p ⟶ q) := HarnClass.mk (Harness.ofLens f)
  map_id _ := rfl
  map_comp {p q r} (f : p ⟶ q) (g : q ⟶ r) :=
    (HarnClass.sound ⟨Equiv.punitProd PUnit, Harness.ofLens_comp f g⟩).symm

/-- A `p`-system as a morphism `y ⇝ p` of `Harn`. -/
def ofSys {S : Type u} {p : Poly.{u}} (φ : Sys S p) : HarnClass Poly.y p :=
  HarnClass.mk (Harness.ofSys φ)

/-- Socket filling is composition in `Harn`: `φ ▷ χ` is the class of the
assembled system. -/
theorem ofSys_comp {S K : Type u} {p q : Poly.{u}} (φ : Sys S p) (χ : Harness p K q) :
    (ofSys φ).comp (HarnClass.mk χ) = ofSys (χ.fill φ) :=
  congrArg HarnClass.mk (Harness.ofSys_comp φ χ)

end Harn

end AgentHarness
