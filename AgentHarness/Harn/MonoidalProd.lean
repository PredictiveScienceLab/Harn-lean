/-
# The state-holding product is a symmetric monoidal structure on `Harn`

Paper: Proposition B.5 — `×` on objects and `×ₕ` on morphisms form a symmetric
monoidal product on `Harn` with unit `1`.

`Harn` already carries the monoidal structure of the parallel product as its
`MonoidalCategory` instance (`AgentHarness.Harn.Monoidal`), so this second
structure is given as the definitions `Harn.hprodMonoidalCategory` and
`Harn.hprodSymmetricCategory`.
-/
import AgentHarness.Poly.Monoidal
import AgentHarness.Harn.Operations

universe u

namespace AgentHarness

open Poly Lens CategoryTheory
open scoped Harness

/-! ## Naturality on representatives -/

namespace Harness

variable {p q p' q' p₁ p₂ p₃ q₁ q₂ q₃ : Poly.{u}} {K L K₁ K₂ K₃ : Type u}

/-- The singleton-state harness of a product of lenses is the state-holding
product of the singleton-state harnesses, up to `1·1 ≅ 1`. -/
theorem ofLens_hprod (f : p ⟶ q) (g : p' ⟶ q') :
    ofLens f ×ₕ ofLens g = relabel (Equiv.punitProd PUnit) (ofLens (Lens.prod f g)) := by
  refine Lens.ext' rfl ?_
  rintro ⟨⟨o, o'⟩, ⟨k, l⟩⟩ d
  cases d <;> rfl

/-- Naturality of the associator of `×` against stateful harnesses, up to the
regrouping `(K₁K₂)K₃ ≅ K₁(K₂K₃)`. -/
theorem hprod_assoc_naturality (χ₁ : Harness p₁ K₁ q₁) (χ₂ : Harness p₂ K₂ q₂)
    (χ₃ : Harness p₃ K₃ q₃) :
    ((χ₁ ×ₕ χ₂) ×ₕ χ₃).comp (ofLens (Poly.prodAssoc q₁ q₂ q₃).hom) =
      relabel
        ((Equiv.prodPUnit _).trans ((Equiv.prodAssoc K₁ K₂ K₃).trans (Equiv.punitProd _).symm))
        ((ofLens (Poly.prodAssoc p₁ p₂ p₃).hom).comp (χ₁ ×ₕ (χ₂ ×ₕ χ₃))) := by
  refine Lens.ext' rfl ?_
  rintro ⟨⟨⟨o₁, o₂⟩, o₃⟩, ⟨⟨⟨k₁, k₂⟩, k₃⟩, u⟩⟩ d
  rcases d with d | d | d <;> rfl

/-- Naturality of the left unitor of `×` against stateful harnesses. -/
theorem hprod_leftUnitor_naturality (χ : Harness p K q) :
    (Harness.id Poly.one ×ₕ χ).comp (ofLens (Poly.prodLeftUnitor q).hom) =
      relabel (Equiv.prodPUnit (PUnit × K)) ((ofLens (Poly.prodLeftUnitor p).hom).comp χ) := rfl

/-- Naturality of the right unitor of `×` against stateful harnesses. -/
theorem hprod_rightUnitor_naturality (χ : Harness p K q) :
    (χ ×ₕ Harness.id Poly.one).comp (ofLens (Poly.prodRightUnitor q).hom) =
      relabel ((Equiv.prodPUnit (K × PUnit)).trans (Equiv.prodComm K PUnit))
        ((ofLens (Poly.prodRightUnitor p).hom).comp χ) := rfl

/-- Naturality of the symmetry of `×` against stateful harnesses, up to the
swap `KL ≅ LK`. -/
theorem hprod_braiding_naturality (χ : Harness p K q) (ψ : Harness p' L q') :
    (χ ×ₕ ψ).comp (ofLens (Poly.prodBraiding q q').hom) =
      relabel
        ((Equiv.prodPUnit (K × L)).trans ((Equiv.prodComm K L).trans (Equiv.punitProd (L × K)).symm))
        ((ofLens (Poly.prodBraiding p p').hom).comp (ψ ×ₕ χ)) := by
  refine Lens.ext' rfl ?_
  rintro ⟨⟨o, o'⟩, ⟨⟨k, l⟩, u⟩⟩ d
  cases d <;> rfl

end Harness

namespace HarnClass

variable {p q p' q' : Poly.{u}}

theorem lens_hprod (f : p ⟶ q) (g : p' ⟶ q') :
    (lens f).hprod (lens g) = lens (Lens.prod f g) :=
  sound ⟨_, Harness.ofLens_hprod f g⟩

end HarnClass

/-! ## The symmetric monoidal category `(Harn, ×, ×ₕ, 1)` -/

namespace Harn

open HarnClass (lens lens_comp lens_hprod)

/-- The data of the monoidal structure of the state-holding product. -/
def hprodMonoidalCategoryStruct : MonoidalCategoryStruct Harn.{u} where
  tensorObj X Y := Harn.of (X.poly ×ₚ Y.poly)
  whiskerLeft X _ _ f := HarnClass.hprod (HarnClass.id X.poly) f
  whiskerRight f Y := HarnClass.hprod f (HarnClass.id Y.poly)
  tensorHom f g := HarnClass.hprod f g
  tensorUnit := Harn.of Poly.one
  associator X Y Z := Harn.ofLens.mapIso (Poly.prodAssoc X.poly Y.poly Z.poly)
  leftUnitor X := Harn.ofLens.mapIso (Poly.prodLeftUnitor X.poly)
  rightUnitor X := Harn.ofLens.mapIso (Poly.prodRightUnitor X.poly)

/-- **`Harn` is a monoidal category** under `×` on objects and the
state-holding product `×ₕ` on morphisms, with unit `1` (Proposition B.5). -/
def hprodMonoidalCategory : MonoidalCategory Harn.{u} :=
  letI := hprodMonoidalCategoryStruct.{u}
  MonoidalCategory.ofTensorHom
    (tensor_id := fun X Y => HarnClass.hprod_id X.poly Y.poly)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensor_comp := fun f₁ f₂ g₁ g₂ => HarnClass.hprod_comp f₁ g₁ f₂ g₂)
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      obtain ⟨K₁, χ₁, rfl⟩ := HarnClass.exists_rep f₁
      obtain ⟨K₂, χ₂, rfl⟩ := HarnClass.exists_rep f₂
      obtain ⟨K₃, χ₃, rfl⟩ := HarnClass.exists_rep f₃
      exact HarnClass.sound ⟨_, Harness.hprod_assoc_naturality χ₁ χ₂ χ₃⟩)
    (leftUnitor_naturality := by
      intro X Y f
      obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
      exact HarnClass.sound ⟨_, Harness.hprod_leftUnitor_naturality χ⟩)
    (rightUnitor_naturality := by
      intro X Y f
      obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
      exact HarnClass.sound ⟨_, Harness.hprod_rightUnitor_naturality χ⟩)
    (pentagon := by
      intro W X Y Z
      show ((lens _).hprod (lens (𝟙 (_ : Poly)))).comp
          ((lens _).comp ((lens (𝟙 (_ : Poly))).hprod (lens _))) =
        (lens _).comp (lens _)
      simp only [lens_hprod, lens_comp]
      refine congrArg lens (Lens.ext' rfl ?_)
      intro o d
      rcases d with d | d | d | d <;> rfl)
    (triangle := by
      intro X Y
      show (lens _).comp ((lens (𝟙 (_ : Poly))).hprod (lens _)) =
        (lens _).hprod (lens (𝟙 (_ : Poly)))
      simp only [lens_hprod, lens_comp]
      refine congrArg lens (Lens.ext' rfl ?_)
      intro o d
      rcases d with d | d <;> rfl)

/-- **The state-holding product on `Harn` is symmetric** (Proposition B.5). -/
def hprodSymmetricCategory : @SymmetricCategory Harn.{u} _ hprodMonoidalCategory.{u} :=
  letI := hprodMonoidalCategory.{u}
  { braiding := fun X Y => Harn.ofLens.mapIso (Poly.prodBraiding X.poly Y.poly)
    braiding_naturality_right := by
      intro X Y Z f
      obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
      exact HarnClass.sound ⟨_, Harness.hprod_braiding_naturality (Harness.id X.poly) χ⟩
    braiding_naturality_left := by
      intro X Y f Z
      obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
      exact HarnClass.sound ⟨_, Harness.hprod_braiding_naturality χ (Harness.id Z.poly)⟩
    hexagon_forward := by
      intro X Y Z
      show (lens _).comp ((lens _).comp (lens _)) =
        ((lens _).hprod (lens (𝟙 (_ : Poly)))).comp
          ((lens _).comp ((lens (𝟙 (_ : Poly))).hprod (lens _)))
      simp only [lens_hprod, lens_comp]
      refine congrArg lens (Lens.ext' rfl ?_)
      intro o d
      rcases d with d | d | d <;> rfl
    hexagon_reverse := by
      intro X Y Z
      show (lens _).comp ((lens _).comp (lens _)) =
        ((lens (𝟙 (_ : Poly))).hprod (lens _)).comp
          ((lens _).comp ((lens _).hprod (lens (𝟙 (_ : Poly)))))
      simp only [lens_hprod, lens_comp]
      refine congrArg lens (Lens.ext' rfl ?_)
      intro o d
      rcases d with (d | d) | d <;> rfl
    symmetry := by
      intro X Y
      show (lens _).comp (lens _) = lens (𝟙 (_ : Poly))
      simp only [lens_comp]
      refine congrArg lens (Lens.ext' rfl ?_)
      intro o d
      rcases d with d | d <;> rfl }

end Harn

end AgentHarness
