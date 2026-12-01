/-
# Harnesses

Paper: Section 3.2 (typed sockets and harness boundaries), Section 3.3 (filling
sockets with dynamical systems), Section 3.4 (harness classes and
coordination-state relabelings) and Definition 3.4 (sequential composition),
at the level of representative lenses.

The quotient by state isomorphism and the category `Harn` are in
`AgentHarness.Harn.Category`.
-/
import AgentHarness.Poly.System

universe u

namespace AgentHarness

open Poly Lens CategoryTheory

/-- A harness with socket `p`, coordination-state set `K` and external
interface `q` is a lens `χ : p ⊗ (K y^K) → q` (Definition "Harness"). -/
abbrev Harness (p : Poly.{u}) (K : Type u) (q : Poly.{u}) : Type u :=
  (p ⊗ stateSys K) ⟶ q

namespace Harness

variable {p q r s : Poly.{u}} {K K' K'' L L' M S : Type u}

/-! ## Socket filling -/

/-- Socket filling (Definition "Socket filling"): attaching a `p`-system `φ` to
the socket of `χ` gives the assembled system
`(φ ⊗ id_{K y^K}) ⨟ χ : SK y^{SK} → q`. -/
def fill (χ : Harness p K q) (φ : Sys S p) : Sys (S × K) q :=
  (φ ⊗ₗ 𝟙 (stateSys K)) ≫ χ

@[simp] theorem fill_readout (χ : Harness p K q) (φ : Sys S p) (x : S × K) :
    (χ.fill φ).readout x = χ.fwd (φ.readout x.1, x.2) := rfl

@[simp] theorem fill_update (χ : Harness p K q) (φ : Sys S p) (x : S × K)
    (d : q.dir ((χ.fill φ).readout x)) :
    (χ.fill φ).update x d =
      (φ.update x.1 (χ.bwd (φ.readout x.1, x.2) d).1, (χ.bwd (φ.readout x.1, x.2) d).2) := rfl

/-! ## Coordination-state relabelings -/

/-- The state-system isomorphism `b̂ : K y^K → K' y^{K'}` induced by a bijection
`b : K → K'`. -/
def stateIso (b : K ≃ K') : stateSys K ⟶ stateSys K' :=
  ⟨fun k => b k, fun _ k' => b.symm k'⟩

@[simp] theorem stateIso_refl (K : Type u) : stateIso (Equiv.refl K) = 𝟙 (stateSys K) := rfl

theorem stateIso_trans (b : K ≃ K') (c : K' ≃ K'') :
    stateIso (b.trans c) = stateIso b ≫ stateIso c := rfl

/-- `b̂ ⊗ ĉ` is the isomorphism induced by `b × c` (under the identification
`(K y^K) ⊗ (L y^L) = KL y^{KL}`). -/
theorem stateIso_prodCongr (b : K ≃ K') (c : L ≃ L') :
    (stateIso (b.prodCongr c) : stateSys (K × L) ⟶ stateSys (K' × L')) =
      stateIso b ⊗ₗ stateIso c := rfl

/-- Relabel the coordination states of a harness along a bijection:
`(id_p ⊗ b̂) ⨟ χ'`. -/
def relabel (b : K ≃ K') (χ' : Harness p K' q) : Harness p K q :=
  (𝟙 p ⊗ₗ stateIso b) ≫ χ'

@[simp] theorem relabel_refl (χ : Harness p K q) : relabel (Equiv.refl K) χ = χ := rfl

theorem relabel_trans (b : K ≃ K') (c : K' ≃ K'') (χ : Harness p K'' q) :
    relabel b (relabel c χ) = relabel (b.trans c) χ := rfl

@[simp] theorem relabel_symm_relabel (b : K ≃ K') (χ : Harness p K' q) :
    relabel b.symm (relabel b χ) = χ := by
  rw [relabel_trans, Equiv.symm_trans_self, relabel_refl]

@[simp] theorem relabel_relabel_symm (b : K ≃ K') (χ : Harness p K q) :
    relabel b (relabel b.symm χ) = χ := by
  rw [relabel_trans, Equiv.self_trans_symm, relabel_refl]

/-- State isomorphism of harnesses (Definition "State isomorphism of
harnesses"): `χ ∼ χ'` when `χ = (id_p ⊗ b̂) ⨟ χ'` for some bijection `b`. -/
def StateIso (χ : Harness p K q) (χ' : Harness p K' q) : Prop :=
  ∃ b : K ≃ K', χ = relabel b χ'

@[inherit_doc] scoped infix:50 " ∼ " => Harness.StateIso

namespace StateIso

/-- State isomorphism is reflexive. -/
theorem refl (χ : Harness p K q) : χ ∼ χ :=
  ⟨Equiv.refl K, rfl⟩

/-- State isomorphism is symmetric. -/
theorem symm {χ : Harness p K q} {χ' : Harness p K' q} (h : χ ∼ χ') : χ' ∼ χ := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨b.symm, (relabel_symm_relabel b χ').symm⟩

/-- State isomorphism is transitive. -/
theorem trans {χ : Harness p K q} {χ' : Harness p K' q} {χ'' : Harness p K'' q}
    (h : χ ∼ χ') (h' : χ' ∼ χ'') : χ ∼ χ'' := by
  obtain ⟨b, rfl⟩ := h
  obtain ⟨c, rfl⟩ := h'
  exact ⟨b.trans c, relabel_trans b c χ''⟩

end StateIso

/-- State-isomorphic harnesses assemble state-isomorphic systems: filling
commutes with relabeling. -/
theorem fill_relabel (b : K ≃ K') (χ' : Harness p K' q) (φ : Sys S p) :
    (relabel b χ').fill φ =
      (stateIso ((Equiv.refl S).prodCongr b) : stateSys (S × K) ⟶ stateSys (S × K')) ≫
        χ'.fill φ := rfl

/-! ## Sequential composition of representatives -/

/-- The canonical identification
`p ⊗ (KL y^{KL}) ≅ (p ⊗ (K y^K)) ⊗ (L y^L)`. -/
def assocState (p : Poly.{u}) (K L : Type u) :
    (p ⊗ stateSys (K × L)) ⟶ ((p ⊗ stateSys K) ⊗ stateSys L) :=
  ⟨fun o => ((o.1, o.2.1), o.2.2), fun _ d => (d.1.1, (d.1.2, d.2))⟩

/-- The representative of the sequential composition `[χ] ▷ [ψ]`
(Definition "Sequential composition of harnesses"):
`(χ ⊗ id_{L y^L}) ⨟ ψ`, with coordination-state set `KL`. -/
def comp (χ : Harness p K q) (ψ : Harness q L r) : Harness p (K × L) r :=
  assocState p K L ≫ (χ ⊗ₗ 𝟙 (stateSys L)) ≫ ψ

@[simp] theorem comp_fwd (χ : Harness p K q) (ψ : Harness q L r) (o : p.pos) (k : K) (l : L) :
    (χ.comp ψ).fwd (o, (k, l)) = ψ.fwd (χ.fwd (o, k), l) := rfl

theorem comp_bwd (χ : Harness p K q) (ψ : Harness q L r) (o : p.pos) (k : K) (l : L)
    (d : r.dir ((χ.comp ψ).fwd (o, (k, l)))) :
    (χ.comp ψ).bwd (o, (k, l)) d =
      ((χ.bwd (o, k) (ψ.bwd (χ.fwd (o, k), l) d).1).1,
        ((χ.bwd (o, k) (ψ.bwd (χ.fwd (o, k), l) d).1).2, (ψ.bwd (χ.fwd (o, k), l) d).2)) := rfl

/-- Sequential composition is compatible with relabelings: if `χ ∼ χ'`
through `b` and `ψ ∼ ψ'` through `c`, the composites are state-isomorphic
through `b × c`. -/
theorem comp_relabel (b : K ≃ K') (c : L ≃ L') (χ' : Harness p K' q) (ψ' : Harness q L' r) :
    (relabel b χ').comp (relabel c ψ') = relabel (b.prodCongr c) (χ'.comp ψ') := rfl

/-- Well-definedness of sequential composition on harness classes
(Proposition "Well-definedness of sequential composition"). -/
theorem comp_congr {χ : Harness p K q} {χ' : Harness p K' q} {ψ : Harness q L r}
    {ψ' : Harness q L' r} (hχ : χ ∼ χ') (hψ : ψ ∼ ψ') : χ.comp ψ ∼ χ'.comp ψ' := by
  obtain ⟨b, rfl⟩ := hχ
  obtain ⟨c, rfl⟩ := hψ
  exact ⟨b.prodCongr c, comp_relabel b c χ' ψ'⟩

/-- Associativity of sequential composition, up to the canonical bijection
`(KL)M ≅ K(LM)`. -/
theorem comp_assoc (χ : Harness p K q) (ψ : Harness q L r) (ω : Harness r M s) :
    (χ.comp ψ).comp ω = relabel (Equiv.prodAssoc K L M) (χ.comp (ψ.comp ω)) := rfl

/-- The identity harness on `p`: the singleton-state harness
`p ⊗ (1 y^1) ≅ p --id_p--> p`. -/
protected def id (p : Poly.{u}) : Harness p PUnit p :=
  ⟨fun o => o.1, fun _ d => (d, PUnit.unit)⟩

/-- Left identity law, up to the canonical bijection `1 K ≅ K`. -/
theorem id_comp (χ : Harness p K q) :
    (Harness.id p).comp χ = relabel (Equiv.punitProd K) χ := rfl

/-- Right identity law, up to the canonical bijection `K 1 ≅ K`. -/
theorem comp_id (χ : Harness p K q) :
    χ.comp (Harness.id q) = relabel (Equiv.prodPUnit K) χ := rfl

/-! ## Lenses and systems as harnesses -/

/-- A lens `f : p → q` as a singleton-state harness. -/
def ofLens (f : p ⟶ q) : Harness p PUnit q :=
  Harness.id p ≫ f

@[simp] theorem ofLens_id (p : Poly.{u}) : ofLens (𝟙 p) = Harness.id p := rfl

/-- The singleton-state harness of a composite lens is state-isomorphic to
the sequential composition of the singleton-state harnesses. -/
theorem ofLens_comp (f : p ⟶ q) (g : q ⟶ r) :
    (ofLens f).comp (ofLens g) = relabel (Equiv.punitProd PUnit) (ofLens (f ≫ g)) := rfl

/-- A harness with a singleton coordination-state set is precisely a lens
(Definition 3.1): `p ⊗ (1 y^1) → q` corresponds to `p → q` through the
canonical isomorphisms `1 y^1 ≅ y` and `p ⊗ y ≅ p`.  Both round trips are the
identity by definition. -/
def lensEquiv : Harness p PUnit q ≃ (p ⟶ q) where
  toFun χ := ⟨fun o => χ.fwd (o, PUnit.unit), fun o d => (χ.bwd (o, PUnit.unit) d).1⟩
  invFun := ofLens
  left_inv _ := rfl
  right_inv _ := rfl

/-- A `p`-system as a harness `y ⇝ p`, using `y ⊗ (S y^S) ≅ S y^S`. -/
def ofSys (φ : Sys S p) : Harness Poly.y S p :=
  ⟨fun o => φ.fwd o.2, fun o d => (PUnit.unit, φ.bwd o.2 d)⟩

/-- Socket filling is sequential composition in `Harn`: composing the harness
of a system with `χ` gives the harness of the assembled system. -/
theorem ofSys_comp (φ : Sys S p) (χ : Harness p K q) :
    (ofSys φ).comp χ = ofSys (χ.fill φ) := rfl

end Harness

end AgentHarness
