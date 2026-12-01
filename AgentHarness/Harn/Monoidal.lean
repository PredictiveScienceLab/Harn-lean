/-
# Symmetric monoidal structures on `Harn`

Paper: Proposition B.4 — `⊗` on objects and `⊠` on morphisms form a symmetric
monoidal product on `Harn` with unit `y`.

The associator, unitors and symmetry are the singleton-state harnesses of the
corresponding lenses of `Poly`.  Their naturality against arbitrary stateful
harnesses holds up to the canonical bijections that regroup and swap the
coordination-state coordinates; the coherence laws are inherited from `Poly`.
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

/-- The singleton-state harness of a parallel product of lenses is the
parallel product of the singleton-state harnesses, up to `1·1 ≅ 1`. -/
theorem ofLens_tensor (f : p ⟶ q) (g : p' ⟶ q') :
    ofLens f ⊠ ofLens g = relabel (Equiv.punitProd PUnit) (ofLens (f ⊗ₗ g)) := rfl

/-- Naturality of the associator of `⊗` against stateful harnesses, up to the
regrouping `(K₁K₂)K₃ ≅ K₁(K₂K₃)`. -/
theorem tensor_assoc_naturality (χ₁ : Harness p₁ K₁ q₁) (χ₂ : Harness p₂ K₂ q₂)
    (χ₃ : Harness p₃ K₃ q₃) :
    ((χ₁ ⊠ χ₂) ⊠ χ₃).comp (ofLens (Poly.tensorAssoc q₁ q₂ q₃).hom) =
      relabel
        ((Equiv.prodPUnit _).trans ((Equiv.prodAssoc K₁ K₂ K₃).trans (Equiv.punitProd _).symm))
        ((ofLens (Poly.tensorAssoc p₁ p₂ p₃).hom).comp (χ₁ ⊠ (χ₂ ⊠ χ₃))) := rfl

/-- Naturality of the left unitor of `⊗` against stateful harnesses. -/
theorem tensor_leftUnitor_naturality (χ : Harness p K q) :
    (Harness.id Poly.y ⊠ χ).comp (ofLens (Poly.tensorLeftUnitor q).hom) =
      relabel (Equiv.prodPUnit (PUnit × K)) ((ofLens (Poly.tensorLeftUnitor p).hom).comp χ) := rfl

/-- Naturality of the right unitor of `⊗` against stateful harnesses. -/
theorem tensor_rightUnitor_naturality (χ : Harness p K q) :
    (χ ⊠ Harness.id Poly.y).comp (ofLens (Poly.tensorRightUnitor q).hom) =
      relabel ((Equiv.prodPUnit (K × PUnit)).trans (Equiv.prodComm K PUnit))
        ((ofLens (Poly.tensorRightUnitor p).hom).comp χ) := rfl

/-- Naturality of the symmetry of `⊗` against stateful harnesses, up to the
swap `KL ≅ LK`. -/
theorem tensor_braiding_naturality (χ : Harness p K q) (ψ : Harness p' L q') :
    (χ ⊠ ψ).comp (ofLens (Poly.tensorBraiding q q').hom) =
      relabel
        ((Equiv.prodPUnit (K × L)).trans ((Equiv.prodComm K L).trans (Equiv.punitProd (L × K)).symm))
        ((ofLens (Poly.tensorBraiding p p').hom).comp (ψ ⊠ χ)) := rfl

end Harness

/-! ## Lenses as singleton-state harness classes -/

namespace HarnClass

variable {p q r p' q' : Poly.{u}}

theorem lens_tensor (f : p ⟶ q) (g : p' ⟶ q') :
    (lens f).tensor (lens g) = lens (f ⊗ₗ g) :=
  sound ⟨_, Harness.ofLens_tensor f g⟩

end HarnClass

/-! ## The symmetric monoidal category `(Harn, ⊗, ⊠, y)` -/

namespace Harn

open HarnClass (lens lens_comp lens_tensor)

instance monoidalCategoryStruct : MonoidalCategoryStruct Harn.{u} where
  tensorObj X Y := Harn.of (X.poly ⊗ Y.poly)
  whiskerLeft X _ _ f := HarnClass.tensor (HarnClass.id X.poly) f
  whiskerRight f Y := HarnClass.tensor f (HarnClass.id Y.poly)
  tensorHom f g := HarnClass.tensor f g
  tensorUnit := Harn.of Poly.y
  associator X Y Z := Harn.ofLens.mapIso (Poly.tensorAssoc X.poly Y.poly Z.poly)
  leftUnitor X := Harn.ofLens.mapIso (Poly.tensorLeftUnitor X.poly)
  rightUnitor X := Harn.ofLens.mapIso (Poly.tensorRightUnitor X.poly)

/-- **`Harn` is a monoidal category** under `⊗` on objects and the parallel
product `⊠` on morphisms, with unit `y` (Proposition B.4). -/
instance monoidalCategory : MonoidalCategory Harn.{u} :=
  MonoidalCategory.ofTensorHom
    (tensor_id := fun X Y => HarnClass.tensor_id X.poly Y.poly)
    (id_tensorHom := by intros; rfl)
    (tensorHom_id := by intros; rfl)
    (tensor_comp := fun f₁ f₂ g₁ g₂ => HarnClass.tensor_comp f₁ g₁ f₂ g₂)
    (associator_naturality := by
      intro X₁ X₂ X₃ Y₁ Y₂ Y₃ f₁ f₂ f₃
      obtain ⟨K₁, χ₁, rfl⟩ := HarnClass.exists_rep f₁
      obtain ⟨K₂, χ₂, rfl⟩ := HarnClass.exists_rep f₂
      obtain ⟨K₃, χ₃, rfl⟩ := HarnClass.exists_rep f₃
      exact HarnClass.sound ⟨_, Harness.tensor_assoc_naturality χ₁ χ₂ χ₃⟩)
    (leftUnitor_naturality := by
      intro X Y f
      obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
      exact HarnClass.sound ⟨_, Harness.tensor_leftUnitor_naturality χ⟩)
    (rightUnitor_naturality := by
      intro X Y f
      obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
      exact HarnClass.sound ⟨_, Harness.tensor_rightUnitor_naturality χ⟩)
    (pentagon := by
      intro W X Y Z
      show ((lens _).tensor (lens (𝟙 (_ : Poly)))).comp
          ((lens _).comp ((lens (𝟙 (_ : Poly))).tensor (lens _))) =
        (lens _).comp (lens _)
      simp only [lens_tensor, lens_comp]
      rfl)
    (triangle := by
      intro X Y
      show (lens _).comp ((lens (𝟙 (_ : Poly))).tensor (lens _)) =
        (lens _).tensor (lens (𝟙 (_ : Poly)))
      simp only [lens_tensor, lens_comp]
      rfl)

/-- The parallel product on `Harn` is braided. -/
instance braidedCategory : BraidedCategory Harn.{u} where
  braiding X Y := Harn.ofLens.mapIso (Poly.tensorBraiding X.poly Y.poly)
  braiding_naturality_right X Y Z f := by
    obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
    exact HarnClass.sound ⟨_, Harness.tensor_braiding_naturality (Harness.id X.poly) χ⟩
  braiding_naturality_left f Z := by
    obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep f
    exact HarnClass.sound ⟨_, Harness.tensor_braiding_naturality χ (Harness.id Z.poly)⟩
  hexagon_forward X Y Z := by
    show (lens _).comp ((lens _).comp (lens _)) =
      ((lens _).tensor (lens (𝟙 (_ : Poly)))).comp
        ((lens _).comp ((lens (𝟙 (_ : Poly))).tensor (lens _)))
    simp only [lens_tensor, lens_comp]
    rfl
  hexagon_reverse X Y Z := by
    show (lens _).comp ((lens _).comp (lens _)) =
      ((lens (𝟙 (_ : Poly))).tensor (lens _)).comp
        ((lens _).comp ((lens _).tensor (lens (𝟙 (_ : Poly)))))
    simp only [lens_tensor, lens_comp]
    rfl

/-- **`Harn` is a symmetric monoidal category** under the parallel product
(Proposition B.4). -/
instance symmetricCategory : SymmetricCategory Harn.{u} where
  symmetry X Y := by
    show (lens _).comp (lens _) = lens (𝟙 (_ : Poly))
    simp only [lens_comp]
    rfl

end Harn

end AgentHarness
