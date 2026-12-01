/-
# Monoidal structures on `Poly`

Paper: Appendix A.2.  The parallel product `⊗` with unit `y`, and the product
`×` with unit `1`, are symmetric monoidal structures on `Poly`.

The parallel product is registered as the `MonoidalCategory` instance on
`Poly`.  The structure for `×` is given by explicit isomorphisms, used in
`AgentHarness.Harn.Monoidal` for the state-holding product.
-/
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import AgentHarness.Poly.Lens

universe u

namespace AgentHarness

open CategoryTheory

namespace Poly

/-! ## The parallel product `⊗`, with unit `y` -/

/-- The associator `(p ⊗ q) ⊗ r ≅ p ⊗ (q ⊗ r)`. -/
def tensorAssoc (p q r : Poly.{u}) : (p ⊗ q) ⊗ r ≅ p ⊗ (q ⊗ r) where
  hom := Lens.mk (fun o => (o.1.1, (o.1.2, o.2))) (fun _ d => ((d.1, d.2.1), d.2.2))
  inv := Lens.mk (fun o => ((o.1, o.2.1), o.2.2)) (fun _ d => (d.1.1, (d.1.2, d.2)))
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The left unitor `y ⊗ p ≅ p`. -/
def tensorLeftUnitor (p : Poly.{u}) : Poly.y ⊗ p ≅ p where
  hom := Lens.mk (fun o => o.2) (fun _ d => (PUnit.unit, d))
  inv := Lens.mk (fun o => (PUnit.unit, o)) (fun _ d => d.2)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The right unitor `p ⊗ y ≅ p`. -/
def tensorRightUnitor (p : Poly.{u}) : p ⊗ Poly.y ≅ p where
  hom := Lens.mk (fun o => o.1) (fun _ d => (d, PUnit.unit))
  inv := Lens.mk (fun o => (o, PUnit.unit)) (fun _ d => d.1)
  hom_inv_id := rfl
  inv_hom_id := rfl

/-- The symmetry `p ⊗ q ≅ q ⊗ p`. -/
def tensorBraiding (p q : Poly.{u}) : p ⊗ q ≅ q ⊗ p where
  hom := Lens.mk (fun o => (o.2, o.1)) (fun _ d => (d.2, d.1))
  inv := Lens.mk (fun o => (o.2, o.1)) (fun _ d => (d.2, d.1))
  hom_inv_id := rfl
  inv_hom_id := rfl

instance monoidalCategoryStruct : MonoidalCategoryStruct Poly.{u} where
  tensorObj p q := p ⊗ q
  whiskerLeft p _ _ f := Lens.tensor (𝟙 p) f
  whiskerRight f q := Lens.tensor f (𝟙 q)
  tensorHom f g := Lens.tensor f g
  tensorUnit := Poly.y
  associator := tensorAssoc
  leftUnitor := tensorLeftUnitor
  rightUnitor := tensorRightUnitor

/-- `Poly` is a monoidal category under the parallel product `⊗`, with unit `y`. -/
instance monoidalCategory : MonoidalCategory Poly.{u} :=
  MonoidalCategory.ofTensorHom
    (tensor_id := by intros; rfl)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensor_comp := by intros; rfl)
    (associator_naturality := by intros; rfl)
    (leftUnitor_naturality := by intros; rfl)
    (rightUnitor_naturality := by intros; rfl)
    (pentagon := by intros; rfl)
    (triangle := by intros; rfl)

/-- The parallel product on `Poly` is symmetric. -/
instance symmetricCategory : SymmetricCategory Poly.{u} where
  braiding := tensorBraiding
  braiding_naturality_right _ _ _ _ := rfl
  braiding_naturality_left _ _ := rfl
  hexagon_forward _ _ _ := rfl
  hexagon_reverse _ _ _ := rfl
  symmetry _ _ := rfl

/-! ## The product `×`, with unit `1` -/

/-- The associator `(p × q) × r ≅ p × (q × r)`. -/
def prodAssoc (p q r : Poly.{u}) : (p ×ₚ q) ×ₚ r ≅ p ×ₚ (q ×ₚ r) where
  hom := Lens.mk (fun o => (o.1.1, (o.1.2, o.2))) (fun _ d => (Equiv.sumAssoc _ _ _).symm d)
  inv := Lens.mk (fun o => ((o.1, o.2.1), o.2.2)) (fun _ d => Equiv.sumAssoc _ _ _ d)
  hom_inv_id := by
    refine Lens.ext' rfl ?_
    intro o d; rcases d with (d | d) | d <;> rfl
  inv_hom_id := by
    refine Lens.ext' rfl ?_
    intro o d; rcases d with d | d | d <;> rfl

/-- The left unitor `1 × p ≅ p`. -/
def prodLeftUnitor (p : Poly.{u}) : Poly.one ×ₚ p ≅ p where
  hom := Lens.mk (fun o => o.2) (fun _ d => .inr d)
  inv := Lens.mk (fun o => (PUnit.unit, o)) (fun _ d => Sum.elim (fun e => PEmpty.elim e) (fun x => x) d)
  hom_inv_id := by
    refine Lens.ext' rfl ?_
    intro o d
    rcases d with d | d
    · exact PEmpty.elim d
    · rfl
  inv_hom_id := rfl

/-- The right unitor `p × 1 ≅ p`. -/
def prodRightUnitor (p : Poly.{u}) : p ×ₚ Poly.one ≅ p where
  hom := Lens.mk (fun o => o.1) (fun _ d => .inl d)
  inv := Lens.mk (fun o => (o, PUnit.unit)) (fun _ d => Sum.elim (fun x => x) (fun e => PEmpty.elim e) d)
  hom_inv_id := by
    refine Lens.ext' rfl ?_
    intro o d
    rcases d with d | d
    · rfl
    · exact PEmpty.elim d
  inv_hom_id := rfl

/-- The symmetry `p × q ≅ q × p`. -/
def prodBraiding (p q : Poly.{u}) : p ×ₚ q ≅ q ×ₚ p where
  hom := Lens.mk (fun o => (o.2, o.1)) (fun _ d => d.swap)
  inv := Lens.mk (fun o => (o.2, o.1)) (fun _ d => d.swap)
  hom_inv_id := by
    refine Lens.ext' rfl ?_
    intro o d; cases d <;> rfl
  inv_hom_id := by
    refine Lens.ext' rfl ?_
    intro o d; cases d <;> rfl

end Poly

end AgentHarness
