/-
# Reusable harness abstractions

Paper: Section 4 and Appendices C.1–C.2.

* Definition 4.1 — hold extension `χ_hold(φ) = ⟨id_y, φ⟩_Harn`.
* Definition 4.2 — hierarchical insertion `(χ ⊠ id_{p₂}) ▷ ψ`.
* Definition 4.3 — controller-routing harness `χ_route(κ, w) = (id_p ⊠ κ) ▷ w`.
* Proposition C.1 — flattening hierarchical assembly.
* Proposition C.2 — the assembly identity.

Each construction is given twice: on representative lenses, where the
statements are equations between concrete lenses, and in the monoidal category
`Harn`, where Propositions C.1 and C.2 follow from the interchange, unit and
associativity laws alone.
-/
import AgentHarness.Harn.Monoidal

universe u

namespace AgentHarness

open CategoryTheory

/-! ## Representatives -/

section Representatives

open Poly Lens
open scoped Harness

/-- Relabel the states of a system along a bijection. -/
def Sys.relabel {S S' : Type u} {p : Poly.{u}} (e : S ≃ S') (φ : Sys S' p) : Sys S p :=
  Harness.stateIso e ≫ φ

namespace Harness

variable {p q r c p₁ p₂ q₁ : Poly.{u}} {K L S S₁ S₂ : Type u}

/-! ### Hold extension (Definition 4.1) -/

/-- The hold extension `χ_hold(φ) = ⟨id_y, φ⟩_Harn : y ⇝ y × p` of a system,
as the state-holding pairing of the identity harness on `y` with `φ`. -/
def hold (φ : Sys S p) : Harness Poly.y (PUnit.{u + 1} × (PUnit.{u + 1} × S)) (Poly.y ×ₚ p) :=
  hpair (Harness.id Poly.y) (ofSys φ)

/-- Under the identification `1·S ≅ S`, the hold extension is represented by
the held system `⟨ε_S, φ⟩ : S y^S → y × p` of Section 2.6. -/
theorem hold_eq (φ : Sys S p) :
    hold φ =
      relabel ((Equiv.punitProd (PUnit.{u + 1} × S)).trans (Equiv.punitProd S)) (ofSys φ.held) := by
  refine Lens.ext' rfl ?_
  rintro ⟨o, ⟨u, ⟨k, s⟩⟩⟩ d
  cases d <;> rfl

/-! ### Hierarchical insertion (Definition 4.2) -/

/-- A representative of the hierarchical insertion of `χ` into the first
component socket of `ψ`, with coordination-state set `KL`. -/
def insert (χ : Harness p₁ K q₁) (ψ : Harness (q₁ ⊗ p₂) L r) : Harness (p₁ ⊗ p₂) (K × L) r where
  fwd o := ψ.fwd ((χ.fwd (o.1.1, o.2.1), o.1.2), o.2.2)
  bwd o d :=
    (((χ.bwd (o.1.1, o.2.1) (ψ.bwd ((χ.fwd (o.1.1, o.2.1), o.1.2), o.2.2) d).1.1).1,
        (ψ.bwd ((χ.fwd (o.1.1, o.2.1), o.1.2), o.2.2) d).1.2),
      ((χ.bwd (o.1.1, o.2.1) (ψ.bwd ((χ.fwd (o.1.1, o.2.1), o.1.2), o.2.2) d).1.1).2,
        (ψ.bwd ((χ.fwd (o.1.1, o.2.1), o.1.2), o.2.2) d).2))

/-- The hierarchical insertion `(χ ⊠ id_{p₂}) ▷ ψ` has coordination-state set
`KL`: the singleton state of the identity harness is removed by the canonical
state isomorphism. -/
theorem tensor_id_comp (χ : Harness p₁ K q₁) (ψ : Harness (q₁ ⊗ p₂) L r) :
    (χ ⊠ Harness.id p₂).comp ψ =
      relabel ((Equiv.prodPUnit K).prodCongr (Equiv.refl L)) (insert χ ψ) := rfl

/-- The regrouping `((S₁K)S₂)L ≅ (S₁S₂)(KL)` of the states of a hierarchical
filling. -/
def flattenEquiv (S₁ K S₂ L : Type u) : ((S₁ × K) × S₂) × L ≃ (S₁ × S₂) × (K × L) where
  toFun x := ((x.1.1.1, x.1.2), (x.1.1.2, x.2))
  invFun y := (((y.1.1, y.2.1), y.1.2), y.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Flattening hierarchical assembly** (Proposition C.1), for assembled
systems: filling the inner harness `χ` first and then `ψ` gives the same system
as forming the insertion first and then filling its two component sockets, up
to the regrouping of the state. -/
theorem fill_insert (φ₁ : Sys S₁ p₁) (φ₂ : Sys S₂ p₂) (χ : Harness p₁ K q₁)
    (ψ : Harness (q₁ ⊗ p₂) L r) :
    ψ.fill ((χ.fill φ₁).tensor φ₂) =
      Sys.relabel (flattenEquiv S₁ K S₂ L) ((insert χ ψ).fill (φ₁.tensor φ₂)) := rfl

/-! ### Adapting a socket with a lens -/

/-- Adapt the socket of `χ : p' ⇝ q` along a lens `f : p → p'`.  The
coordination-state set is unchanged. -/
def precomp {p' : Poly.{u}} (f : p ⟶ p') (χ : Harness p' K q) : Harness p K q :=
  (f ⊗ₗ 𝟙 (stateSys K)) ≫ χ

/-- Filling the adapted socket with `φ` fills the original socket with
`φ ⨟ f`. -/
theorem precomp_fill {p' : Poly.{u}} (f : p ⟶ p') (χ : Harness p' K q) (φ : Sys S p) :
    (precomp f χ).fill φ = χ.fill (φ ≫ f) := rfl

/-- The hierarchical insertion of a lens, viewed as a singleton-state harness,
adapts the first component socket along the lens and keeps the
coordination-state set of the outer harness. -/
theorem insert_ofLens (f : p₁ ⟶ q₁) (ψ : Harness (q₁ ⊗ p₂) L r) :
    insert (ofLens f) ψ =
      relabel (Equiv.punitProd L) (precomp (f ⊗ₗ 𝟙 p₂) ψ) := rfl

/-! ### Filling one component socket -/

/-- Fill the first component socket of `χ : p₁ ⊗ p₂ ⇝ q` with a system and
leave the second open.  This is a representative of the hierarchical insertion
`(φ ⊠ id_{p₂}) ▷ χ : p₂ ⇝ q`, with coordination-state set `SK`, under the
identification `y ⊗ p₂ ≅ p₂`. -/
def fillLeft (χ : Harness (p₁ ⊗ p₂) K q) (φ : Sys S p₁) : Harness p₂ (S × K) q where
  fwd o := χ.fwd ((φ.fwd o.2.1, o.1), o.2.2)
  bwd o d :=
    ((χ.bwd ((φ.fwd o.2.1, o.1), o.2.2) d).1.2,
      (φ.bwd o.2.1 (χ.bwd ((φ.fwd o.2.1, o.1), o.2.2) d).1.1,
        (χ.bwd ((φ.fwd o.2.1, o.1), o.2.2) d).2))

/-- `fillLeft χ φ` represents `(φ ⊠ id_{p₂}) ▷ χ`, with the identification
`y ⊗ p₂ ≅ p₂` made explicit. -/
theorem leftUnitor_inv_comp_fillLeft (χ : Harness (p₁ ⊗ p₂) K q) (φ : Sys S p₁) :
    (ofLens (Poly.tensorLeftUnitor p₂).inv).comp ((ofSys φ ⊠ Harness.id p₂).comp χ) =
      relabel
        ((Equiv.punitProd ((S × PUnit) × K)).trans
          ((Equiv.prodPUnit S).prodCongr (Equiv.refl K)))
        (fillLeft χ φ) := rfl

/-- The regrouping `S₂(S₁K) ≅ (S₁S₂)K`. -/
def fillLeftEquiv (S₁ S₂ K : Type u) : S₂ × (S₁ × K) ≃ (S₁ × S₂) × K where
  toFun x := ((x.2.1, x.1), x.2.2)
  invFun y := (y.1.2, (y.1.1, y.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Filling the first component socket and then the second gives the same
system as filling both at once (an instance of Proposition C.1). -/
theorem fillLeft_fill (χ : Harness (p₁ ⊗ p₂) K q) (φ₁ : Sys S₁ p₁) (φ₂ : Sys S₂ p₂) :
    (fillLeft χ φ₁).fill φ₂ =
      Sys.relabel (fillLeftEquiv S₁ S₂ K) (χ.fill (φ₁.tensor φ₂)) := rfl

/-! ### Controller-routing harness (Definition 4.3) -/

/-- The representative `(id_p ⊗ κ) ⨟ w : p ⊗ (K y^K) → q` of the
controller-routing harness `χ_route(κ, w)`, for a controller
`κ : K y^K → c` and a wiring `w : p ⊗ c → q`. -/
def route (κ : Sys K c) (w : (p ⊗ c) ⟶ q) : Harness p K q :=
  (𝟙 p ⊗ₗ κ) ≫ w

/-- **Assembly identity** (Proposition C.2), for assembled systems: filling the
controller-routing harness with `φ` is the lens `(φ ⊗ κ) ⨟ w : SK y^{SK} → q`. -/
theorem route_fill (κ : Sys K c) (w : (p ⊗ c) ⟶ q) (φ : Sys S p) :
    (route κ w).fill φ = (φ.tensor κ) ≫ w := rfl

/-- The composite `(id_p ⊠ κ) ▷ w` of Definition 4.3, with the identification
`p ⊗ y ≅ p` made explicit, is state-isomorphic to `(id_p ⊗ κ) ⨟ w`. -/
theorem rightUnitor_inv_comp_route (κ : Sys K c) (w : (p ⊗ c) ⟶ q) :
    (ofLens (Poly.tensorRightUnitor p).inv).comp ((Harness.id p ⊠ ofSys κ).comp (ofLens w)) =
      relabel
        ((Equiv.punitProd ((PUnit × K) × PUnit)).trans
          ((Equiv.prodPUnit (PUnit × K)).trans (Equiv.punitProd K)))
        (route κ w) := rfl

/-- The parallel product of the harnesses of two systems is the harness of
their parallel product, with the identification `y ⊗ y ≅ y` made explicit. -/
theorem leftUnitor_inv_comp_ofSys_tensor (φ : Sys S p) (κ : Sys K c) :
    (ofLens (Poly.tensorLeftUnitor Poly.y).inv).comp (ofSys φ ⊠ ofSys κ) =
      relabel (Equiv.punitProd (S × K)) (ofSys (φ.tensor κ)) := rfl

end Harness

end Representatives

/-! ## In the monoidal category `Harn` -/

namespace Harn

open CategoryTheory MonoidalCategory

variable {p q r c a₁ a₂ p₁ p₂ q₁ : Harn.{u}}

/-! ### Hold extension -/

/-- The hold extension `χ_hold(φ) = ⟨id_y, φ⟩_Harn : y ⇝ y × p` of a morphism
`φ : y ⇝ p` (Definition 4.1). -/
def hold {p : Poly.{u}} (φ : HarnClass Poly.y p) : HarnClass Poly.y (Poly.prod Poly.y p) :=
  (HarnClass.id Poly.y).hpair φ

/-- The hold extension of a system is the class of its held system
`⟨ε_S, φ⟩` (Definition 4.1). -/
theorem hold_ofSys {S : Type u} {p : Poly.{u}} (φ : Sys S p) :
    hold (ofSys φ) = ofSys φ.held :=
  HarnClass.sound ⟨_, Harness.hold_eq φ⟩

/-! ### Hierarchical insertion -/

/-- Hierarchical insertion of `χ : p₁ ⇝ q₁` into the first component socket of
`ψ : q₁ ⊗ p₂ ⇝ r` (Definition 4.2): `(χ ⊠ id_{p₂}) ▷ ψ : p₁ ⊗ p₂ ⇝ r`. -/
def insert (χ : p₁ ⟶ q₁) (ψ : q₁ ⊗ p₂ ⟶ r) : p₁ ⊗ p₂ ⟶ r :=
  (χ ▷ p₂) ≫ ψ

/-- If `χ` and `ψ` have coordination-state sets `K` and `L`, their
hierarchical insertion has a representative with coordination-state set `KL`. -/
theorem insert_mk {K L : Type u} (χ : Harness p₁.poly K q₁.poly)
    (ψ : Harness (Poly.tensor q₁.poly p₂.poly) L r.poly) :
    insert (HarnClass.mk χ : p₁ ⟶ q₁) (HarnClass.mk ψ : q₁ ⊗ p₂ ⟶ r) =
      (HarnClass.mk (Harness.insert χ ψ) : p₁ ⊗ p₂ ⟶ r) :=
  HarnClass.sound ⟨_, Harness.tensor_id_comp χ ψ⟩

/-- The hierarchical insertion of a lens `f : p₁ → q₁` into a harness with
coordination-state set `L` is represented by the harness whose first component
socket is adapted along `f`, with the same coordination-state set `L`. -/
theorem insert_lens {L : Type u} (f : p₁.poly ⟶ q₁.poly)
    (ψ : Harness (Poly.tensor q₁.poly p₂.poly) L r.poly) :
    insert (HarnClass.lens f : p₁ ⟶ q₁) (HarnClass.mk ψ : q₁ ⊗ p₂ ⟶ r) =
      (HarnClass.mk (Harness.precomp (Lens.tensor f (𝟙 p₂.poly)) ψ) : p₁ ⊗ p₂ ⟶ r) :=
  (insert_mk (Harness.ofLens f) ψ).trans (HarnClass.sound ⟨_, Harness.insert_ofLens f ψ⟩)

/-- Sequential composition is the special case `p₂ = y` of hierarchical
insertion, under the identifications `p₁ ⊗ y ≅ p₁` and `q₁ ⊗ y ≅ q₁`. -/
theorem rightUnitor_inv_comp_insert (χ : p₁ ⟶ q₁) (ψ : q₁ ⊗ 𝟙_ Harn.{u} ⟶ r) :
    (ρ_ p₁).inv ≫ insert χ ψ = χ ≫ (ρ_ q₁).inv ≫ ψ := by
  rw [insert, ← Category.assoc, ← rightUnitor_inv_naturality, Category.assoc]

/-- **Flattening hierarchical assembly** (Proposition C.1):
`((φ₁ ▷ χ) ⊠ φ₂) ▷ ψ = (φ₁ ⊠ φ₂) ▷ ((χ ⊠ id_{p₂}) ▷ ψ)`.

The proof uses only the identity and interchange laws. -/
theorem flatten (φ₁ : a₁ ⟶ p₁) (φ₂ : a₂ ⟶ p₂) (χ : p₁ ⟶ q₁) (ψ : q₁ ⊗ p₂ ⟶ r) :
    ((φ₁ ≫ χ) ⊗ φ₂) ≫ ψ = (φ₁ ⊗ φ₂) ≫ insert χ ψ := by
  rw [insert, ← Category.assoc, ← tensorHom_id, ← tensor_comp, Category.comp_id]

/-- Proposition C.1 for systems `φᵢ : y ⇝ pᵢ`, as morphisms `y ⇝ r`, with the
identification `y ⊗ y ≅ y` made explicit. -/
theorem flatten_unit (φ₁ : 𝟙_ Harn.{u} ⟶ p₁) (φ₂ : 𝟙_ Harn.{u} ⟶ p₂) (χ : p₁ ⟶ q₁)
    (ψ : q₁ ⊗ p₂ ⟶ r) :
    (λ_ (𝟙_ Harn.{u})).inv ≫ ((φ₁ ≫ χ) ⊗ φ₂) ≫ ψ =
      (λ_ (𝟙_ Harn.{u})).inv ≫ (φ₁ ⊗ φ₂) ≫ insert χ ψ := by
  rw [flatten]

/-- The parallel product of two systems, as a morphism `y ⇝ p ⊗ c`, is the
parallel product of their morphisms, with the identification `y ⊗ y ≅ y` made
explicit. -/
theorem leftUnitor_inv_comp_ofSys_tensor {S K : Type u} (φ : Sys S p.poly) (κ : Sys K c.poly) :
    (λ_ (𝟙_ Harn.{u})).inv ≫ ((ofSys φ : 𝟙_ Harn.{u} ⟶ p) ⊗ (ofSys κ : 𝟙_ Harn.{u} ⟶ c)) =
      (ofSys (φ.tensor κ) : 𝟙_ Harn.{u} ⟶ p ⊗ c) :=
  HarnClass.sound ⟨_, Harness.leftUnitor_inv_comp_ofSys_tensor φ κ⟩

/-- Inserting a system `φ : y ⇝ p₁` into the first component socket of a
harness with coordination-state set `K` gives a harness `p₂ ⇝ q` with
coordination-state set `SK`, represented by `Harness.fillLeft`.  The
identification `y ⊗ p₂ ≅ p₂` is made explicit. -/
theorem leftUnitor_inv_comp_insert_ofSys {S K : Type u} (φ : Sys S p₁.poly)
    (χ : Harness (Poly.tensor p₁.poly p₂.poly) K q.poly) :
    (λ_ p₂).inv ≫ insert (ofSys φ : 𝟙_ Harn.{u} ⟶ p₁) (HarnClass.mk χ : p₁ ⊗ p₂ ⟶ q) =
      (HarnClass.mk (Harness.fillLeft χ φ) : p₂ ⟶ q) :=
  HarnClass.sound ⟨_, Harness.leftUnitor_inv_comp_fillLeft χ φ⟩

/-! ### Controller-routing harness -/

/-- The controller-routing harness
`χ_route(κ, w) = (id_p ⊠ κ) ▷ w : p ⇝ q` (Definition 4.3), for a controller
`κ : y ⇝ c` and a wiring `w : p ⊗ c ⇝ q`, with the identification
`p ⊗ y ≅ p` made explicit. -/
def route (κ : 𝟙_ Harn.{u} ⟶ c) (w : p ⊗ c ⟶ q) : p ⟶ q :=
  (ρ_ p).inv ≫ (p ◁ κ) ≫ w

/-- The controller-routing harness of a system `κ : K y^K → c` and a lens
`w : p ⊗ c → q` is represented by `(id_p ⊗ κ) ⨟ w` (Definition 4.3). -/
theorem route_mk {K : Type u} (κ : Sys K c.poly) (w : Poly.tensor p.poly c.poly ⟶ q.poly) :
    route (ofSys κ : 𝟙_ Harn.{u} ⟶ c) (HarnClass.lens w : p ⊗ c ⟶ q) =
      (HarnClass.mk (Harness.route κ w) : p ⟶ q) :=
  HarnClass.sound ⟨_, Harness.rightUnitor_inv_comp_route κ w⟩

/-- The two unitors of the unit `y` agree in `Harn`. -/
theorem unitors_inv_eq : (λ_ (𝟙_ Harn.{u})).inv = (ρ_ (𝟙_ Harn.{u})).inv := rfl

/-- **Assembly identity** (Proposition C.2):
`φ ▷ χ_route(κ, w) = (φ ⊠ κ) ▷ w : y ⇝ q`.

The proof uses only associativity and the unit and interchange laws. -/
theorem assembly (φ : 𝟙_ Harn.{u} ⟶ p) (κ : 𝟙_ Harn.{u} ⟶ c) (w : p ⊗ c ⟶ q) :
    φ ≫ route κ w = (λ_ (𝟙_ Harn.{u})).inv ≫ (φ ⊗ κ) ≫ w := by
  rw [route, ← Category.assoc, rightUnitor_inv_naturality, Category.assoc, ← Category.assoc
    (φ ▷ 𝟙_ Harn.{u}), ← tensorHom_def, unitors_inv_eq]

/-- Both sides of the assembly identity are represented by the lens
`(φ ⊗ κ) ⨟ w : SK y^{SK} → q` (Proposition C.2). -/
theorem assembly_mk {S K : Type u} (φ : Sys S p.poly) (κ : Sys K c.poly)
    (w : Poly.tensor p.poly c.poly ⟶ q.poly) :
    (ofSys φ : 𝟙_ Harn.{u} ⟶ p) ≫ route (ofSys κ : 𝟙_ Harn.{u} ⟶ c) (HarnClass.lens w : p ⊗ c ⟶ q) =
      (ofSys (φ.tensor κ ≫ w) : 𝟙_ Harn.{u} ⟶ q) := by
  rw [route_mk]
  exact (ofSys_comp φ (Harness.route κ w)).trans (congrArg ofSys (Harness.route_fill κ w φ))

end Harn

end AgentHarness
