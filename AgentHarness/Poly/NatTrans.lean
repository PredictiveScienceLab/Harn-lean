/-
# Lenses are the natural transformations between polynomial functors

Paper: Appendix A.1 (Proposition A.1).

A polynomial interface `p` is also the functor `X ↦ p(X) = Σ_o X^{p[o]}` on
sets, `Poly.functor` of `AgentHarness.Poly.Basic`.  This file shows that the lenses `p → q` of the main text are in
canonical bijection with the natural transformations between these functors,
that the bijection respects identities and composition, and hence that `Poly`
embeds in the functor category `Set^Set` as a full subcategory.
-/
import Mathlib.CategoryTheory.Functor.FullyFaithful
import AgentHarness.Poly.Lens

universe u

namespace AgentHarness

open CategoryTheory

namespace Poly

/-- The representable `y^A`: one position, with direction set `A`. -/
abbrev yon (A : Type u) : Poly.{u} :=
  monomial PUnit A

/-- The functor of `y^A` is `X ↦ X^A`. -/
def yonObjEquiv (A X : Type u) : (yon A) X ≃ (A → X) where
  toFun x := x.2
  invFun k := ⟨PUnit.unit, k⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Poly

namespace Lens

variable {p q r : Poly.{u}}

/-! ## Evaluation classifies lenses out of a representable -/

/-- `p(A)` is in canonical bijection with the lenses `y^A → p`: the element
`(o, u)` corresponds to the lens with `f_1(1) = o` and `f♯_1 = u`. -/
def objEquiv (p : Poly.{u}) (A : Type u) : p A ≃ (Poly.yon A ⟶ p) where
  toFun x := ⟨fun _ => x.1, fun _ => x.2⟩
  invFun f := ⟨f.fwd PUnit.unit, f.bwd PUnit.unit⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- A lens `p → q` is a choice, for each position `o` of `p`, of an element of
`q(p[o])`: a position `f_1(o)` of `q` and a function `f♯_o : q[f_1(o)] → p[o]`. -/
def piEquiv (p q : Poly.{u}) : (p ⟶ q) ≃ (∀ o : p.pos, q (p.dir o)) where
  toFun f o := ⟨f.fwd o, f.bwd o⟩
  invFun g := ⟨fun o => (g o).1, fun o => (g o).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-! ## From lenses to natural transformations and back -/

/-- The natural transformation of a lens: `(o, u) ↦ (f_1(o), f♯_o ⨟ u)`. -/
def toNatTrans (f : p ⟶ q) : p.functor ⟶ q.functor where
  app _ x := ⟨f.fwd x.1, fun d => x.2 (f.bwd x.1 d)⟩
  naturality _ _ _ := rfl

/-- The lens of a natural transformation `η`: at a position `o`, its forward
and backward data are the two components of the Yoneda element
`η_{p[o]}(o, id) ∈ q(p[o])`. -/
def ofNatTrans (η : p.functor ⟶ q.functor) : p ⟶ q where
  fwd o := (η.app (p.dir o) ⟨o, fun d => d⟩).1
  bwd o := (η.app (p.dir o) ⟨o, fun d => d⟩).2

/-- A natural transformation between polynomial functors is determined by its
Yoneda elements: `η_X(o, u) = q(u)(η_{p[o]}(o, id))`.  This is the naturality
square of `u : p[o] → X`, evaluated at `(o, id)`. -/
theorem natTrans_app (η : p.functor ⟶ q.functor) (X : Type u) (x : p X) :
    η.app X x = q.map x.2 (η.app (p.dir x.1) ⟨x.1, fun d => d⟩) :=
  congrFun (η.naturality x.2) ⟨x.1, fun d => d⟩

@[simp] theorem ofNatTrans_toNatTrans (f : p ⟶ q) : ofNatTrans (toNatTrans f) = f := rfl

@[simp] theorem toNatTrans_ofNatTrans (η : p.functor ⟶ q.functor) :
    toNatTrans (ofNatTrans η) = η := by
  ext X x
  exact (natTrans_app η X x).symm

/-- **Polynomial natural transformations** (Proposition A.1).  For polynomial
interfaces `p` and `q`, the lenses `p → q` are in canonical bijection with the
natural transformations `p ⇒ q`. -/
def natTransEquiv (p q : Poly.{u}) : (p ⟶ q) ≃ (p.functor ⟶ q.functor) where
  toFun := toNatTrans
  invFun := ofNatTrans
  left_inv := ofNatTrans_toNatTrans
  right_inv := toNatTrans_ofNatTrans

/-- The identity lens corresponds to the identity natural transformation. -/
theorem toNatTrans_id (p : Poly.{u}) : toNatTrans (𝟙 p) = 𝟙 p.functor := rfl

/-- Composition of lenses corresponds to composition of natural
transformations. -/
theorem toNatTrans_comp (f : p ⟶ q) (g : q ⟶ r) :
    toNatTrans (f ≫ g) = toNatTrans f ≫ toNatTrans g := rfl

/-! ## The Yoneda lemma for polynomial functors -/

/-- The Yoneda bijection `Nat(y^A, p) ≅ p(A)`. -/
def yonedaEquiv (A : Type u) (p : Poly.{u}) : ((Poly.yon A).functor ⟶ p.functor) ≃ p A :=
  (natTransEquiv (Poly.yon A) p).symm.trans (objEquiv p A).symm

/-- The Yoneda bijection sends `η` to `η_A(id_A)`. -/
theorem yonedaEquiv_apply (A : Type u) (p : Poly.{u})
    (η : (Poly.yon A).functor ⟶ p.functor) :
    yonedaEquiv A p η = η.app A ⟨PUnit.unit, fun a => a⟩ := rfl

/-- `Nat(p, q) ≅ Π_o q(p[o])`: a natural transformation is a choice of a
Yoneda element at every position, `η ↦ (η_{p[o]}(o, id))_o`. -/
def natTransPiEquiv (p q : Poly.{u}) :
    (p.functor ⟶ q.functor) ≃ (∀ o : p.pos, q (p.dir o)) :=
  (natTransEquiv p q).symm.trans (piEquiv p q)

theorem natTransPiEquiv_apply (η : p.functor ⟶ q.functor) (o : p.pos) :
    natTransPiEquiv p q η o = η.app (p.dir o) ⟨o, fun d => d⟩ := rfl

end Lens

/-! ## `Poly` is a full subcategory of the functor category -/

namespace Poly

/-- The embedding of `Poly` in the functor category `Set^Set`: an interface
goes to its polynomial functor and a lens to its natural transformation. -/
def embedding : Poly.{u} ⥤ (Type u ⥤ Type u) where
  obj p := p.functor
  map f := Lens.toNatTrans f
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The embedding is fully faithful: `Poly(p, q) = Nat(p, q)`.  So `Poly`, with
lenses as morphisms, is the full subcategory of `Set^Set` on the polynomial
functors. -/
def embeddingFullyFaithful : embedding.{u}.FullyFaithful where
  preimage η := Lens.ofNatTrans η
  map_preimage η := Lens.toNatTrans_ofNatTrans η
  preimage_map f := Lens.ofNatTrans_toNatTrans f

instance : embedding.{u}.Full := embeddingFullyFaithful.full

instance : embedding.{u}.Faithful := embeddingFullyFaithful.faithful

end Poly

end AgentHarness
