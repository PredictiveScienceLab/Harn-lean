/-
# The product and the sum as symmetric monoidal structures on `Poly`

Paper: Appendix A.2.

`Poly` carries three symmetric monoidal structures: `(Poly, 0, +)`,
`(Poly, 1, ×)` and `(Poly, y, ⊗)`.  The parallel product is the
`MonoidalCategory` instance on `Poly` (`AgentHarness.Poly.Monoidal`).  Mathlib
allows one such instance per category, so the product and the sum are given
here as definitions.  The file also gives the distributivity isomorphisms of
`×` and `⊗` over `+`.
-/
import AgentHarness.Poly.Monoidal

universe u

namespace AgentHarness

open CategoryTheory
open scoped Poly Lens

namespace Lens

variable {p q r p' q' : Poly.{u}}

/-- Two lenses out of a sum are equal when they agree on both summands. -/
theorem sum_hom_ext {f g : (p +ₚ q) ⟶ r} (h₁ : inl p q ≫ f = inl p q ≫ g)
    (h₂ : inr p q ≫ f = inr p q ≫ g) : f = g :=
  (copair_unique f).symm.trans ((congrArg₂ copair h₁ h₂).trans (copair_unique g))

/-- The lens out of the zero interface. -/
def zeroElim (p : Poly.{u}) : Poly.zero ⟶ p :=
  ⟨fun o => PEmpty.elim o, fun o => PEmpty.elim o⟩

/-- Any two lenses out of the zero interface are equal: `0` is initial in
`Poly`. -/
theorem zero_hom_ext (f g : Poly.zero ⟶ p) : f = g := by
  refine ext' (funext fun o => PEmpty.elim o) ?_
  intro o
  exact PEmpty.elim o

/-- The sum of lenses preserves composition. -/
theorem sum_comp (f : p ⟶ q) (g : q ⟶ r) (f' : p' ⟶ q') (g' : q' ⟶ r') :
    Lens.sum (f ≫ g) (f' ≫ g') = Lens.sum f f' ≫ Lens.sum g g' :=
  sum_hom_ext rfl rfl

end Lens

namespace Poly

/-! ## The sum `+`, with unit `0` -/

/-- The associator `(p + q) + r ≅ p + (q + r)`. -/
def sumAssoc (p q r : Poly.{u}) : (p +ₚ q) +ₚ r ≅ p +ₚ (q +ₚ r) where
  hom :=
    Lens.copair (Lens.copair (Lens.inl p (q +ₚ r)) (Lens.inl q r ≫ Lens.inr p (q +ₚ r)))
      (Lens.inr q r ≫ Lens.inr p (q +ₚ r))
  inv :=
    Lens.copair (Lens.inl p q ≫ Lens.inl (p +ₚ q) r)
      (Lens.copair (Lens.inr p q ≫ Lens.inl (p +ₚ q) r) (Lens.inr (p +ₚ q) r))
  hom_inv_id := Lens.sum_hom_ext (Lens.sum_hom_ext rfl rfl) rfl
  inv_hom_id := Lens.sum_hom_ext rfl (Lens.sum_hom_ext rfl rfl)

/-- The left unitor `0 + p ≅ p`. -/
def sumLeftUnitor (p : Poly.{u}) : Poly.zero +ₚ p ≅ p where
  hom := Lens.copair (Lens.zeroElim p) (𝟙 p)
  inv := Lens.inr Poly.zero p
  hom_inv_id := Lens.sum_hom_ext (Lens.zero_hom_ext _ _) rfl
  inv_hom_id := rfl

/-- The right unitor `p + 0 ≅ p`. -/
def sumRightUnitor (p : Poly.{u}) : p +ₚ Poly.zero ≅ p where
  hom := Lens.copair (𝟙 p) (Lens.zeroElim p)
  inv := Lens.inl p Poly.zero
  hom_inv_id := Lens.sum_hom_ext rfl (Lens.zero_hom_ext _ _)
  inv_hom_id := rfl

/-- The symmetry `p + q ≅ q + p`. -/
def sumBraiding (p q : Poly.{u}) : p +ₚ q ≅ q +ₚ p where
  hom := Lens.copair (Lens.inr q p) (Lens.inl q p)
  inv := Lens.copair (Lens.inr p q) (Lens.inl p q)
  hom_inv_id := Lens.sum_hom_ext rfl rfl
  inv_hom_id := Lens.sum_hom_ext rfl rfl

/-- The data of the monoidal structure of the sum. -/
def sumMonoidalCategoryStruct : MonoidalCategoryStruct Poly.{u} where
  tensorObj p q := p +ₚ q
  whiskerLeft p _ _ f := Lens.sum (𝟙 p) f
  whiskerRight f q := Lens.sum f (𝟙 q)
  tensorHom f g := Lens.sum f g
  tensorUnit := Poly.zero
  associator := sumAssoc
  leftUnitor := sumLeftUnitor
  rightUnitor := sumRightUnitor

/-- `Poly` is a monoidal category under the sum `+`, with unit `0`. -/
def sumMonoidalCategory : MonoidalCategory Poly.{u} :=
  letI := sumMonoidalCategoryStruct.{u}
  MonoidalCategory.ofTensorHom
    (tensor_id := fun p q => Lens.sum_id p q)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensor_comp := fun f₁ f₂ g₁ g₂ => Lens.sum_comp f₁ g₁ f₂ g₂)
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      exact Lens.sum_hom_ext (Lens.sum_hom_ext rfl rfl) rfl)
    (leftUnitor_naturality := by
      intro X Y f
      exact Lens.sum_hom_ext (Lens.zero_hom_ext _ _) rfl)
    (rightUnitor_naturality := by
      intro X Y f
      exact Lens.sum_hom_ext rfl (Lens.zero_hom_ext _ _))
    (pentagon := by
      intro W X Y Z
      exact Lens.sum_hom_ext (Lens.sum_hom_ext (Lens.sum_hom_ext rfl rfl) rfl) rfl)
    (triangle := by
      intro X Y
      exact Lens.sum_hom_ext (Lens.sum_hom_ext rfl (Lens.zero_hom_ext _ _)) rfl)

/-- The sum on `Poly` is symmetric. -/
def sumSymmetricCategory : @SymmetricCategory Poly.{u} _ sumMonoidalCategory.{u} :=
  letI := sumMonoidalCategory.{u}
  { braiding := sumBraiding
    braiding_naturality_right := by
      intro X Y Z f
      exact Lens.sum_hom_ext rfl rfl
    braiding_naturality_left := by
      intro X Y f Z
      exact Lens.sum_hom_ext rfl rfl
    hexagon_forward := by
      intro X Y Z
      exact Lens.sum_hom_ext (Lens.sum_hom_ext rfl rfl) rfl
    hexagon_reverse := by
      intro X Y Z
      exact Lens.sum_hom_ext rfl (Lens.sum_hom_ext rfl rfl)
    symmetry := by
      intro X Y
      exact Lens.sum_hom_ext rfl rfl }

/-! ## The product `×`, with unit `1` -/

/-- The data of the monoidal structure of the product. -/
def prodMonoidalCategoryStruct : MonoidalCategoryStruct Poly.{u} where
  tensorObj p q := p ×ₚ q
  whiskerLeft p _ _ f := Lens.prod (𝟙 p) f
  whiskerRight f q := Lens.prod f (𝟙 q)
  tensorHom f g := Lens.prod f g
  tensorUnit := Poly.one
  associator := prodAssoc
  leftUnitor := prodLeftUnitor
  rightUnitor := prodRightUnitor

/-- `Poly` is a monoidal category under the product `×`, with unit `1`. -/
def prodMonoidalCategory : MonoidalCategory Poly.{u} :=
  letI := prodMonoidalCategoryStruct.{u}
  MonoidalCategory.ofTensorHom
    (tensor_id := fun p q => Lens.prod_id p q)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensor_comp := fun f₁ f₂ g₁ g₂ => Lens.prod_comp f₁ g₁ f₂ g₂)
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d | d <;> rfl)
    (leftUnitor_naturality := by intros; rfl)
    (rightUnitor_naturality := by intros; rfl)
    (pentagon := by
      intro W X Y Z
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d | d | d <;> rfl)
    (triangle := by
      intro X Y
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d <;> rfl)

/-- The product on `Poly` is symmetric. -/
def prodSymmetricCategory : @SymmetricCategory Poly.{u} _ prodMonoidalCategory.{u} :=
  letI := prodMonoidalCategory.{u}
  { braiding := prodBraiding
    braiding_naturality_right := by
      intro X Y Z f
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d <;> rfl
    braiding_naturality_left := by
      intro X Y f Z
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d <;> rfl
    hexagon_forward := by
      intro X Y Z
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d | d <;> rfl
    hexagon_reverse := by
      intro X Y Z
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with (d | d) | d <;> rfl
    symmetry := by
      intro X Y
      refine Lens.ext' rfl ?_
      intro o d
      rcases d with d | d <;> rfl }

/-! ## Distributivity over the sum -/

/-- Distributivity of `×` over `+`: `p × (q + r) ≅ (p × q) + (p × r)`. -/
def prodSumDistrib (p q r : Poly.{u}) : p ×ₚ (q +ₚ r) ≅ (p ×ₚ q) +ₚ (p ×ₚ r) where
  hom :=
    Lens.mk (fun o => match o with
        | (a, .inl b) => .inl (a, b)
        | (a, .inr c) => .inr (a, c))
      (fun o => match o with
        | (_, .inl _) => fun d => d
        | (_, .inr _) => fun d => d)
  inv := Lens.copair (Lens.prod (𝟙 p) (Lens.inl q r)) (Lens.prod (𝟙 p) (Lens.inr q r))
  hom_inv_id := by
    refine Lens.ext' ?_ ?_
    · funext o
      rcases o with ⟨a, b | c⟩ <;> rfl
    · rintro ⟨a, b | c⟩ d <;> cases d <;> rfl
  inv_hom_id :=
    Lens.sum_hom_ext (Lens.ext' rfl (by intro o d; cases d <;> rfl))
      (Lens.ext' rfl (by intro o d; cases d <;> rfl))

/-- Distributivity of `⊗` over `+` in the second variable:
`p ⊗ (q + r) ≅ (p ⊗ q) + (p ⊗ r)`. -/
def tensorSumDistrib (p q r : Poly.{u}) :
    Poly.tensor p (q +ₚ r) ≅ Poly.tensor p q +ₚ Poly.tensor p r where
  hom :=
    Lens.mk (fun o => match o with
        | (a, .inl b) => .inl (a, b)
        | (a, .inr c) => .inr (a, c))
      (fun o => match o with
        | (_, .inl _) => fun d => d
        | (_, .inr _) => fun d => d)
  inv :=
    Lens.copair (Lens.tensor (𝟙 p) (Lens.inl q r)) (Lens.tensor (𝟙 p) (Lens.inr q r))
  hom_inv_id := by
    refine Lens.ext' ?_ ?_
    · funext o
      rcases o with ⟨a, b | c⟩ <;> rfl
    · rintro ⟨a, b | c⟩ d <;> rfl
  inv_hom_id := Lens.sum_hom_ext rfl rfl

end Poly

end AgentHarness
