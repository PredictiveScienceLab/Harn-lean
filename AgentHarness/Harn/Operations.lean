/-
# Operations in `Harn`

Paper: Section 3.6 (parallel product, state-holding product and state-holding
pairing of harnesses), with the laws of Appendix B.2 (Proposition B.4) and
Appendix B.3 (Proposition B.5): independence of representatives, interchange
with sequential composition, and preservation of identities.
-/
import AgentHarness.Harn.Category

universe u

namespace AgentHarness

open Poly Lens CategoryTheory
open scoped Harness

namespace Harness

variable {p q r p' q' r' a : Poly.{u}} {K K' L L' K₁ K₂ L₁ L₂ : Type u}

/-! ## Parallel product -/

/-- The canonical identification
`(p ⊗ p') ⊗ (KL y^{KL}) ≅ (p ⊗ (K y^K)) ⊗ (p' ⊗ (L y^L))`. -/
def interchangeState (p p' : Poly.{u}) (K L : Type u) :
    ((p ⊗ p') ⊗ stateSys (K × L)) ⟶ ((p ⊗ stateSys K) ⊗ (p' ⊗ stateSys L)) :=
  ⟨fun o => ((o.1.1, o.2.1), (o.1.2, o.2.2)), fun _ d => ((d.1.1, d.2.1), (d.1.2, d.2.2))⟩

/-- The representative `χ ⊗ ψ` of the parallel product `χ ⊠ ψ` of harnesses
(Definition "Parallel product of harnesses"). -/
def tensor (χ : Harness p K q) (ψ : Harness p' L q') : Harness (p ⊗ p') (K × L) (q ⊗ q') :=
  interchangeState p p' K L ≫ (χ ⊗ₗ ψ)

@[inherit_doc] scoped infixl:70 " ⊠ " => Harness.tensor

/-- The parallel product is compatible with relabelings. -/
theorem tensor_relabel (b : K ≃ K') (c : L ≃ L') (χ' : Harness p K' q) (ψ' : Harness p' L' q') :
    relabel b χ' ⊠ relabel c ψ' = relabel (b.prodCongr c) (χ' ⊠ ψ') := rfl

/-- The parallel product is independent of the chosen representatives. -/
theorem tensor_congr {χ : Harness p K q} {χ' : Harness p K' q} {ψ : Harness p' L q'}
    {ψ' : Harness p' L' q'} (hχ : χ ∼ χ') (hψ : ψ ∼ ψ') : χ ⊠ ψ ∼ χ' ⊠ ψ' := by
  obtain ⟨b, rfl⟩ := hχ
  obtain ⟨c, rfl⟩ := hψ
  exact ⟨b.prodCongr c, tensor_relabel b c χ' ψ'⟩

/-- Interchange law for the parallel product, up to the canonical permutation
`(K₁L₁)(K₂L₂) ≅ (K₁K₂)(L₁L₂)`. -/
theorem tensor_comp (χ₁ : Harness p K₁ q) (ψ₁ : Harness q L₁ r) (χ₂ : Harness p' K₂ q')
    (ψ₂ : Harness q' L₂ r') :
    χ₁.comp ψ₁ ⊠ χ₂.comp ψ₂ =
      relabel (Equiv.prodProdProdComm K₁ L₁ K₂ L₂) ((χ₁ ⊠ χ₂).comp (ψ₁ ⊠ ψ₂)) := rfl

/-- The parallel product of identity harnesses is the identity harness, up to
the bijection `1·1 ≅ 1`. -/
theorem tensor_id (p p' : Poly.{u}) :
    Harness.id p ⊠ Harness.id p' = relabel (Equiv.punitProd PUnit) (Harness.id (p ⊗ p')) := rfl

/-! ## State-holding product -/

/-- The representative `θ` of the state-holding product `χ ×ₕ ψ`
(Definition "State-holding product of harnesses").  The tag of the external
direction selects one of the two harnesses, and the coordination state of the
other is held fixed. -/
def hprod (χ : Harness p K q) (ψ : Harness p' L q') : Harness (p ×ₚ p') (K × L) (q ×ₚ q') where
  fwd o := (χ.fwd (o.1.1, o.2.1), ψ.fwd (o.1.2, o.2.2))
  bwd o :=
    Sum.elim
      (fun i' => (.inl (χ.bwd (o.1.1, o.2.1) i').1, ((χ.bwd (o.1.1, o.2.1) i').2, o.2.2)))
      (fun j' => (.inr (ψ.bwd (o.1.2, o.2.2) j').1, (o.2.1, (ψ.bwd (o.1.2, o.2.2) j').2)))

@[inherit_doc] scoped infixl:70 " ×ₕ " => Harness.hprod

/-- A direction from `q` updates the coordination state of `χ` and holds that
of `ψ`. -/
@[simp] theorem hprod_bwd_inl (χ : Harness p K q) (ψ : Harness p' L q') (o : p.pos) (o' : p'.pos)
    (k : K) (l : L) (i' : q.dir (χ.fwd (o, k))) :
    (χ ×ₕ ψ).bwd ((o, o'), (k, l)) (.inl i') =
      (.inl (χ.bwd (o, k) i').1, ((χ.bwd (o, k) i').2, l)) := rfl

/-- A direction from `q'` updates the coordination state of `ψ` and holds that
of `χ`. -/
@[simp] theorem hprod_bwd_inr (χ : Harness p K q) (ψ : Harness p' L q') (o : p.pos) (o' : p'.pos)
    (k : K) (l : L) (j' : q'.dir (ψ.fwd (o', l))) :
    (χ ×ₕ ψ).bwd ((o, o'), (k, l)) (.inr j') =
      (.inr (ψ.bwd (o', l) j').1, (k, (ψ.bwd (o', l) j').2)) := rfl

/-- The state-holding product is compatible with relabelings. -/
theorem hprod_relabel (b : K ≃ K') (c : L ≃ L') (χ' : Harness p K' q) (ψ' : Harness p' L' q') :
    relabel b χ' ×ₕ relabel c ψ' = relabel (b.prodCongr c) (χ' ×ₕ ψ') := by
  refine Lens.ext' rfl ?_
  rintro ⟨⟨o, o'⟩, ⟨k, l⟩⟩ d
  cases d with
  | inl i' =>
    show (_, (_, l)) = (_, (_, c.symm (c l)))
    rw [Equiv.symm_apply_apply]
    rfl
  | inr j' =>
    show (_, (k, _)) = (_, (b.symm (b k), _))
    rw [Equiv.symm_apply_apply]
    rfl

/-- The state-holding product is independent of the chosen representatives. -/
theorem hprod_congr {χ : Harness p K q} {χ' : Harness p K' q} {ψ : Harness p' L q'}
    {ψ' : Harness p' L' q'} (hχ : χ ∼ χ') (hψ : ψ ∼ ψ') : χ ×ₕ ψ ∼ χ' ×ₕ ψ' := by
  obtain ⟨b, rfl⟩ := hχ
  obtain ⟨c, rfl⟩ := hψ
  exact ⟨b.prodCongr c, hprod_relabel b c χ' ψ'⟩

/-- Interchange law for the state-holding product, up to the canonical
permutation `(K₁K₂)(L₁L₂) ≅ (K₁L₁)(K₂L₂)`. -/
theorem hprod_comp (χ₁ : Harness p K₁ q) (χ₂ : Harness q K₂ r) (ψ₁ : Harness p' L₁ q')
    (ψ₂ : Harness q' L₂ r') :
    χ₁.comp χ₂ ×ₕ ψ₁.comp ψ₂ =
      relabel (Equiv.prodProdProdComm K₁ K₂ L₁ L₂) ((χ₁ ×ₕ ψ₁).comp (χ₂ ×ₕ ψ₂)) := by
  refine Lens.ext' rfl ?_
  rintro ⟨⟨o, o'⟩, ⟨⟨k₁, k₂⟩, ⟨l₁, l₂⟩⟩⟩ d
  cases d <;> rfl

/-- The state-holding product of identity harnesses is the identity harness,
up to the bijection `1·1 ≅ 1`. -/
theorem hprod_id (p p' : Poly.{u}) :
    Harness.id p ×ₕ Harness.id p' = relabel (Equiv.punitProd PUnit) (Harness.id (p ×ₚ p')) := by
  refine Lens.ext' rfl ?_
  rintro ⟨⟨o, o'⟩, ⟨k, l⟩⟩ d
  cases d <;> rfl

/-! ## State-holding pairing -/

/-- The stateless diagonal `Δ_a = ⟨id_a, id_a⟩ : a → a × a`, as a
singleton-state harness. -/
def diag (a : Poly.{u}) : Harness a PUnit (a ×ₚ a) :=
  ofLens (Lens.pair (𝟙 a) (𝟙 a))

/-- The representative of the state-holding pairing
`⟨χ, ψ⟩_Harn = Δ_a ▷ (χ ×ₕ ψ)` (Definition "State-holding pairing"). -/
def hpair (χ : Harness a K p) (ψ : Harness a L q) : Harness a (PUnit × (K × L)) (p ×ₚ q) :=
  (diag a).comp (χ ×ₕ ψ)

@[simp] theorem hpair_fwd (χ : Harness a K p) (ψ : Harness a L q) (o : a.pos) (k : K) (l : L) :
    (hpair χ ψ).fwd (o, (PUnit.unit, (k, l))) = (χ.fwd (o, k), ψ.fwd (o, l)) := rfl

/-- In the pairing, a direction from `p` is sent back to the common socket
through `χ`; it updates the coordination state of `χ` and holds that of `ψ`. -/
@[simp] theorem hpair_bwd_inl (χ : Harness a K p) (ψ : Harness a L q) (o : a.pos) (k : K) (l : L)
    (i' : p.dir (χ.fwd (o, k))) :
    (hpair χ ψ).bwd (o, (PUnit.unit, (k, l))) (.inl i') =
      ((χ.bwd (o, k) i').1, (PUnit.unit, ((χ.bwd (o, k) i').2, l))) := rfl

/-- In the pairing, a direction from `q` is sent back to the common socket
through `ψ`; it updates the coordination state of `ψ` and holds that of `χ`. -/
@[simp] theorem hpair_bwd_inr (χ : Harness a K p) (ψ : Harness a L q) (o : a.pos) (k : K) (l : L)
    (j' : q.dir (ψ.fwd (o, l))) :
    (hpair χ ψ).bwd (o, (PUnit.unit, (k, l))) (.inr j') =
      ((ψ.bwd (o, l) j').1, (PUnit.unit, (k, (ψ.bwd (o, l) j').2))) := rfl

/-- The state-holding pairing is independent of the chosen representatives. -/
theorem hpair_congr {χ : Harness a K p} {χ' : Harness a K' p} {ψ : Harness a L q}
    {ψ' : Harness a L' q} (hχ : χ ∼ χ') (hψ : ψ ∼ ψ') : hpair χ ψ ∼ hpair χ' ψ' :=
  comp_congr (StateIso.refl _) (hprod_congr hχ hψ)

end Harness

/-! ## The operations on harness classes -/

namespace HarnClass

variable {p q r p' q' r' a : Poly.{u}}

/-- The parallel product `χ ⊠ ψ : p ⊗ p' ⇝ q ⊗ q'` of harness classes. -/
def tensor (c : HarnClass p q) (d : HarnClass p' q') : HarnClass (p ⊗ p') (q ⊗ q') :=
  Quotient.liftOn₂ c d (fun x y => mk (x.lens ⊠ y.lens))
    (fun _ _ _ _ hx hy =>
      sound (Harness.tensor_congr (HarnessRep.equiv_iff.mp hx) (HarnessRep.equiv_iff.mp hy)))

/-- The state-holding product `χ ×ₕ ψ : p × p' ⇝ q × q'` of harness classes. -/
def hprod (c : HarnClass p q) (d : HarnClass p' q') : HarnClass (p ×ₚ p') (q ×ₚ q') :=
  Quotient.liftOn₂ c d (fun x y => mk (x.lens ×ₕ y.lens))
    (fun _ _ _ _ hx hy =>
      sound (Harness.hprod_congr (HarnessRep.equiv_iff.mp hx) (HarnessRep.equiv_iff.mp hy)))

/-- The state-holding pairing `⟨χ, ψ⟩_Harn : a ⇝ p × q` of harness classes. -/
def hpair (c : HarnClass a p) (d : HarnClass a q) : HarnClass a (p ×ₚ q) :=
  (mk (Harness.diag a)).comp (c.hprod d)

@[simp] theorem mk_tensor_mk {K L : Type u} (χ : Harness p K q) (ψ : Harness p' L q') :
    (mk χ).tensor (mk ψ) = mk (χ ⊠ ψ) := rfl

@[simp] theorem mk_hprod_mk {K L : Type u} (χ : Harness p K q) (ψ : Harness p' L q') :
    (mk χ).hprod (mk ψ) = mk (χ ×ₕ ψ) := rfl

@[simp] theorem mk_hpair_mk {K L : Type u} (χ : Harness a K p) (ψ : Harness a L q) :
    (mk χ).hpair (mk ψ) = mk (Harness.hpair χ ψ) := rfl

/-- Interchange law for the parallel product (Proposition B.4):
`(χ₁ ▷ ψ₁) ⊠ (χ₂ ▷ ψ₂) = (χ₁ ⊠ χ₂) ▷ (ψ₁ ⊠ ψ₂)`. -/
theorem tensor_comp (c₁ : HarnClass p q) (d₁ : HarnClass q r) (c₂ : HarnClass p' q')
    (d₂ : HarnClass q' r') :
    (c₁.comp d₁).tensor (c₂.comp d₂) = (c₁.tensor c₂).comp (d₁.tensor d₂) := by
  induction c₁ using ind with
  | h K₁ χ₁ =>
    induction d₁ using ind with
    | h L₁ ψ₁ =>
      induction c₂ using ind with
      | h K₂ χ₂ =>
        induction d₂ using ind with
        | h L₂ ψ₂ => exact sound ⟨_, Harness.tensor_comp χ₁ ψ₁ χ₂ ψ₂⟩

/-- Identity law for the parallel product (Proposition B.4):
`id_p ⊠ id_p' = id_{p ⊗ p'}`. -/
theorem tensor_id (p p' : Poly.{u}) :
    (HarnClass.id p).tensor (HarnClass.id p') = HarnClass.id (p ⊗ p') :=
  sound ⟨_, Harness.tensor_id p p'⟩

/-- Interchange law for the state-holding product (Proposition B.5):
`(χ₁ ▷ χ₂) ×ₕ (ψ₁ ▷ ψ₂) = (χ₁ ×ₕ ψ₁) ▷ (χ₂ ×ₕ ψ₂)`. -/
theorem hprod_comp (c₁ : HarnClass p q) (c₂ : HarnClass q r) (d₁ : HarnClass p' q')
    (d₂ : HarnClass q' r') :
    (c₁.comp c₂).hprod (d₁.comp d₂) = (c₁.hprod d₁).comp (c₂.hprod d₂) := by
  induction c₁ using ind with
  | h K₁ χ₁ =>
    induction c₂ using ind with
    | h K₂ χ₂ =>
      induction d₁ using ind with
      | h L₁ ψ₁ =>
        induction d₂ using ind with
        | h L₂ ψ₂ => exact sound ⟨_, Harness.hprod_comp χ₁ χ₂ ψ₁ ψ₂⟩

/-- Identity law for the state-holding product (Proposition B.5):
`id_p ×ₕ id_p' = id_{p × p'}`. -/
theorem hprod_id (p p' : Poly.{u}) :
    (HarnClass.id p).hprod (HarnClass.id p') = HarnClass.id (p ×ₚ p') :=
  sound ⟨_, Harness.hprod_id p p'⟩

end HarnClass

end AgentHarness
