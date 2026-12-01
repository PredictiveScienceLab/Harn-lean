/-
# Universal properties fail in `Harn`

Paper: Appendix B.4.

* Lemma B.6 — coordination state at a trivial boundary: for every set `K`
  there is exactly one lens `0 ⊗ (K y^K) → p` and exactly one lens
  `p ⊗ (K y^K) → 1`, and two such lenses represent the same morphism of `Harn`
  exactly when their state sets are in bijection.
* Theorem B.7 — `Harn` has no initial object, no terminal object, and no
  binary products or coproducts.
-/
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.HomCongr
import AgentHarness.Harn.Category

universe u

namespace AgentHarness

open Poly Lens CategoryTheory
open scoped Harness

/-! ## Lemma B.6: coordination state at a trivial boundary -/

namespace Harness

variable {p : Poly.{u}} {K K' : Type u}

/-- There is exactly one lens `0 ⊗ (K y^K) → p` (Lemma B.6): the domain has no
positions. -/
instance uniqueOfZero (K : Type u) (p : Poly.{u}) : Unique (Harness Poly.zero K p) where
  default := ⟨fun o => PEmpty.elim o.1, fun o => PEmpty.elim o.1⟩
  uniq _ := Lens.ext' (funext fun o => PEmpty.elim o.1) (fun o => PEmpty.elim o.1)

/-- There is exactly one lens `p ⊗ (K y^K) → 1` (Lemma B.6): the codomain has
one position and no directions. -/
instance uniqueToOne (p : Poly.{u}) (K : Type u) : Unique (Harness p K Poly.one) where
  default := ⟨fun _ => PUnit.unit, fun _ d => PEmpty.elim d⟩
  uniq _ := Lens.ext' rfl (fun _ d => PEmpty.elim d)

/-- Two lenses `0 ⊗ (K y^K) → p` and `0 ⊗ (K' y^{K'}) → p` represent the same
morphism of `Harn` if and only if `K ≅ K'` (Lemma B.6). -/
theorem mk_eq_mk_iff_of_zero (χ : Harness Poly.zero K p) (χ' : Harness Poly.zero K' p) :
    HarnClass.mk χ = HarnClass.mk χ' ↔ Nonempty (K ≃ K') := by
  rw [HarnClass.mk_eq_mk_iff]
  exact ⟨fun ⟨b, _⟩ => ⟨b⟩, fun ⟨b⟩ => ⟨b, Subsingleton.elim _ _⟩⟩

/-- Two lenses `p ⊗ (K y^K) → 1` and `p ⊗ (K' y^{K'}) → 1` represent the same
morphism of `Harn` if and only if `K ≅ K'` (Lemma B.6). -/
theorem mk_eq_mk_iff_to_one (χ : Harness p K Poly.one) (χ' : Harness p K' Poly.one) :
    HarnClass.mk χ = HarnClass.mk χ' ↔ Nonempty (K ≃ K') := by
  rw [HarnClass.mk_eq_mk_iff]
  exact ⟨fun ⟨b, _⟩ => ⟨b⟩, fun ⟨b⟩ => ⟨b, Subsingleton.elim _ _⟩⟩

end Harness

namespace Harn

/-- The zero interface as an object of `Harn`. -/
def zero : Harn.{u} := Harn.of Poly.zero

/-- The constant interface `1` as an object of `Harn`. -/
def one : Harn.{u} := Harn.of Poly.one

/-- The morphism `0 ⇝ t` represented with coordination-state set `K`. -/
def fromZero (K : Type u) (t : Harn.{u}) : zero ⟶ t :=
  HarnClass.mk (default : Harness Poly.zero K t.poly)

/-- The morphism `t ⇝ 1` represented with coordination-state set `K`. -/
def toOne (t : Harn.{u}) (K : Type u) : t ⟶ one :=
  HarnClass.mk (default : Harness t.poly K Poly.one)

variable {t t' : Harn.{u}} {K K' L : Type u}

theorem fromZero_eq_iff : fromZero K t = fromZero K' t ↔ Nonempty (K ≃ K') :=
  Harness.mk_eq_mk_iff_of_zero _ _

theorem toOne_eq_iff : toOne t K = toOne t K' ↔ Nonempty (K ≃ K') :=
  Harness.mk_eq_mk_iff_to_one _ _

/-- Every morphism `0 ⇝ t` is determined by a coordination-state set. -/
theorem exists_fromZero (c : zero ⟶ t) : ∃ K : Type u, c = fromZero K t := by
  obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep c
  exact ⟨K, congrArg HarnClass.mk ((Harness.uniqueOfZero K t.poly).uniq χ)⟩

/-- Every morphism `t ⇝ 1` is determined by a coordination-state set. -/
theorem exists_toOne (c : t ⟶ one) : ∃ K : Type u, c = toOne t K := by
  obtain ⟨K, χ, rfl⟩ := HarnClass.exists_rep c
  exact ⟨K, congrArg HarnClass.mk ((Harness.uniqueToOne t.poly K).uniq χ)⟩

/-- Sequential composition multiplies representative state sets: composing
`0 ⇝ t` (state set `K`) with a harness of state set `L` gives state set `KL`. -/
theorem fromZero_comp_mk (K : Type u) (χ : Harness t.poly L t'.poly) :
    fromZero K t ≫ (HarnClass.mk χ : t ⟶ t') = fromZero (K × L) t' :=
  congrArg HarnClass.mk ((Harness.uniqueOfZero (K × L) t'.poly).uniq _)

/-- Sequential composition multiplies representative state sets: composing a
harness of state set `L` with `t' ⇝ 1` (state set `K`) gives state set `LK`. -/
theorem mk_comp_toOne (χ : Harness t.poly L t'.poly) (K : Type u) :
    (HarnClass.mk χ : t ⟶ t') ≫ toOne t' K = toOne t (L × K) :=
  congrArg HarnClass.mk ((Harness.uniqueToOne t.poly (L × K)).uniq _)

/-! ## Theorem B.7: no initial or terminal object, no products or coproducts -/

/-- A two-element set is not a singleton. -/
private theorem not_subsingleton_two : ¬ Subsingleton (ULift.{u} Bool) := fun h =>
  Bool.noConfusion (congrArg ULift.down (h.elim ⟨true⟩ ⟨false⟩))

private theorem not_punit_equiv_two : ¬ Nonempty (PUnit.{u + 1} ≃ ULift.{u} Bool) := fun ⟨e⟩ =>
  not_subsingleton_two e.symm.subsingleton

/-- If `XY ≅ 1` then `X` is a singleton or empty: it has at most one element. -/
private theorem subsingleton_fst {X Y : Type u} (e : X × Y ≃ PUnit.{u + 1}) : Subsingleton X :=
  ⟨fun x x' =>
    (Prod.mk.inj (e.injective (Subsingleton.elim (e (x, (e.symm PUnit.unit).2))
      (e (x', (e.symm PUnit.unit).2))))).1⟩

/-- If `XY ≅ 1` then `Y` has at most one element. -/
private theorem subsingleton_snd {X Y : Type u} (e : X × Y ≃ PUnit.{u + 1}) : Subsingleton Y :=
  ⟨fun y y' =>
    (Prod.mk.inj (e.injective (Subsingleton.elim (e ((e.symm PUnit.unit).1, y))
      (e ((e.symm PUnit.unit).1, y'))))).2⟩

/-- No object of `Harn` is terminal: there are distinct morphisms `0 ⇝ t` with
state sets `1` and a two-element set (Theorem B.7). -/
theorem not_isTerminal (t : Harn.{u}) : IsEmpty (Limits.IsTerminal t) :=
  ⟨fun h =>
    not_punit_equiv_two
      (fromZero_eq_iff.mp (h.hom_ext (fromZero PUnit t) (fromZero (ULift.{u} Bool) t)))⟩

/-- No object of `Harn` is initial: there are distinct morphisms `t ⇝ 1` with
state sets `1` and a two-element set (Theorem B.7). -/
theorem not_isInitial (t : Harn.{u}) : IsEmpty (Limits.IsInitial t) :=
  ⟨fun h =>
    not_punit_equiv_two
      (toOne_eq_iff.mp (h.hom_ext (toOne t PUnit) (toOne t (ULift.{u} Bool))))⟩

/-- `Harn` has no terminal object (Theorem B.7). -/
theorem not_hasTerminal : ¬ Limits.HasTerminal Harn.{u} := fun _ =>
  (not_isTerminal (⊤_ Harn.{u})).false Limits.terminalIsTerminal

/-- `Harn` has no initial object (Theorem B.7). -/
theorem not_hasInitial : ¬ Limits.HasInitial Harn.{u} := fun _ =>
  (not_isInitial (⊥_ Harn.{u})).false Limits.initialIsInitial

/-- No two objects of `Harn` have a categorical product (Theorem B.7).

Take representatives of the projections with state sets `A` and `B`.  Pairing
the singleton-state morphisms `0 ⇝ p` and `0 ⇝ q` forces `B` to be a singleton.
Pairing the singleton-state `0 ⇝ p` with the two-state `0 ⇝ q` then needs a
mediator whose state set `N` satisfies `NA ≅ 1` and `NB ≅ 2`, which is
impossible. -/
theorem not_hasBinaryProduct (p q : Harn.{u}) : ¬ Limits.HasBinaryProduct p q := by
  intro _
  obtain ⟨A, α, hα⟩ := HarnClass.exists_rep (Limits.prod.fst : p ⨯ q ⟶ p)
  obtain ⟨B, β, hβ⟩ := HarnClass.exists_rep (Limits.prod.snd : p ⨯ q ⟶ q)
  -- The mediator for the two singleton-state morphisms.
  obtain ⟨M, hM⟩ := exists_fromZero (Limits.prod.lift (fromZero PUnit p) (fromZero PUnit q))
  have e₁ : Nonempty (M × B ≃ PUnit.{u + 1}) := by
    have h := Limits.prod.lift_snd (fromZero PUnit p) (fromZero PUnit q)
    rw [hM, ← hβ] at h
    exact fromZero_eq_iff.mp ((fromZero_comp_mk M β).symm.trans h)
  -- The mediator for the singleton-state and the two-state morphism.
  obtain ⟨N, hN⟩ :=
    exists_fromZero (Limits.prod.lift (fromZero PUnit p) (fromZero (ULift.{u} Bool) q))
  have e₂ : Nonempty (N × A ≃ PUnit.{u + 1}) := by
    have h := Limits.prod.lift_fst (fromZero PUnit p) (fromZero (ULift.{u} Bool) q)
    rw [hN, ← hα] at h
    exact fromZero_eq_iff.mp ((fromZero_comp_mk N α).symm.trans h)
  have e₃ : Nonempty (N × B ≃ ULift.{u} Bool) := by
    have h := Limits.prod.lift_snd (fromZero PUnit p) (fromZero (ULift.{u} Bool) q)
    rw [hN, ← hβ] at h
    exact fromZero_eq_iff.mp ((fromZero_comp_mk N β).symm.trans h)
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  obtain ⟨e₃⟩ := e₃
  have hB : Subsingleton B := subsingleton_snd e₁
  have hN' : Subsingleton N := subsingleton_fst e₂
  exact not_subsingleton_two e₃.symm.subsingleton

/-- No two objects of `Harn` have a categorical coproduct (Theorem B.7). -/
theorem not_hasBinaryCoproduct (p q : Harn.{u}) : ¬ Limits.HasBinaryCoproduct p q := by
  intro _
  obtain ⟨C, γ, hγ⟩ := HarnClass.exists_rep (Limits.coprod.inl : p ⟶ p ⨿ q)
  obtain ⟨D, δ, hδ⟩ := HarnClass.exists_rep (Limits.coprod.inr : q ⟶ p ⨿ q)
  -- The mediator for the two singleton-state morphisms.
  obtain ⟨M, hM⟩ := exists_toOne (Limits.coprod.desc (toOne p PUnit) (toOne q PUnit))
  have e₁ : Nonempty (D × M ≃ PUnit.{u + 1}) := by
    have h := Limits.coprod.inr_desc (toOne p PUnit) (toOne q PUnit)
    rw [hM, ← hδ] at h
    exact toOne_eq_iff.mp ((mk_comp_toOne δ M).symm.trans h)
  -- The mediator for the singleton-state and the two-state morphism.
  obtain ⟨N, hN⟩ :=
    exists_toOne (Limits.coprod.desc (toOne p PUnit) (toOne q (ULift.{u} Bool)))
  have e₂ : Nonempty (C × N ≃ PUnit.{u + 1}) := by
    have h := Limits.coprod.inl_desc (toOne p PUnit) (toOne q (ULift.{u} Bool))
    rw [hN, ← hγ] at h
    exact toOne_eq_iff.mp ((mk_comp_toOne γ N).symm.trans h)
  have e₃ : Nonempty (D × N ≃ ULift.{u} Bool) := by
    have h := Limits.coprod.inr_desc (toOne p PUnit) (toOne q (ULift.{u} Bool))
    rw [hN, ← hδ] at h
    exact toOne_eq_iff.mp ((mk_comp_toOne δ N).symm.trans h)
  obtain ⟨e₁⟩ := e₁
  obtain ⟨e₂⟩ := e₂
  obtain ⟨e₃⟩ := e₃
  have hD : Subsingleton D := subsingleton_fst e₁
  have hN' : Subsingleton N := subsingleton_snd e₂
  exact not_subsingleton_two e₃.symm.subsingleton

/-- `Harn` does not have binary products (Theorem B.7). -/
theorem not_hasBinaryProducts : ¬ Limits.HasBinaryProducts Harn.{u} := fun _ =>
  not_hasBinaryProduct zero zero inferInstance

/-- `Harn` does not have binary coproducts (Theorem B.7). -/
theorem not_hasBinaryCoproducts : ¬ Limits.HasBinaryCoproducts Harn.{u} := fun _ =>
  not_hasBinaryCoproduct zero zero inferInstance

end Harn

/-! ## What survives: the fixed-state bijections

The universal properties of `Poly` still hold for representative lenses that
share one coordination-state set `K`.  What fails in `Harn` is their
compatibility with harnesses whose state sets are independent. -/

/-- Distributivity of `⊗` over `+`: `(p + q) ⊗ s ≅ (p ⊗ s) + (q ⊗ s)`. -/
def Poly.sumTensorDistrib (p q s : Poly.{u}) : (p +ₚ q) ⊗ s ≅ (p ⊗ s) +ₚ (q ⊗ s) where
  hom :=
    Lens.mk (fun o => match o with
        | (.inl a, x) => .inl (a, x)
        | (.inr b, x) => .inr (b, x))
      (fun o => match o with
        | (.inl _, _) => fun d => d
        | (.inr _, _) => fun d => d)
  inv :=
    Lens.mk (fun o => match o with
        | .inl y => (.inl y.1, y.2)
        | .inr y => (.inr y.1, y.2))
      (fun o => match o with
        | .inl _ => fun d => d
        | .inr _ => fun d => d)
  hom_inv_id := by
    refine Lens.ext' ?_ ?_
    · funext ⟨o, x⟩; cases o <;> rfl
    · rintro ⟨o, x⟩ d; cases o <;> rfl
  inv_hom_id := by
    refine Lens.ext' ?_ ?_
    · funext o; cases o <;> rfl
    · rintro o d; cases o <;> rfl

namespace Harness

/-- For a fixed state set `K`, a harness into `p × q` is a pair of harnesses
into `p` and `q` on the same state set:
`Poly(a ⊗ K y^K, p × q) ≅ Poly(a ⊗ K y^K, p) × Poly(a ⊗ K y^K, q)`. -/
def pairEquiv (a p q : Poly.{u}) (K : Type u) :
    Harness a K (p ×ₚ q) ≃ Harness a K p × Harness a K q :=
  Lens.pairEquiv (a ⊗ stateSys K) p q

/-- For a fixed state set `K`, a harness out of `p + q` is a pair of harnesses
out of `p` and `q` that share that state:
`Poly((p + q) ⊗ K y^K, r) ≅ Poly(p ⊗ K y^K, r) × Poly(q ⊗ K y^K, r)`. -/
def copairEquiv (p q r : Poly.{u}) (K : Type u) :
    Harness (p +ₚ q) K r ≃ Harness p K r × Harness q K r :=
  ((Poly.sumTensorDistrib p q (stateSys K)).homCongr (Iso.refl r)).trans
    (Lens.copairEquiv (p ⊗ stateSys K) (q ⊗ stateSys K) r)

end Harness

end AgentHarness
