/-
# Initialized systems and harnesses

Paper: the clauses on initial states in Definition 2.2 (initialized dynamical
system), Definition 3.1 (initialized harness), Definition 3.2 (the assembled
system is initialized at the pair of initial states), Definition 3.3 (state
isomorphism of initialized harnesses), Definition 3.4 (the composite of
initialized harnesses) and Proposition B.1 (state isomorphism of initialized
harnesses is an equivalence relation).

Elsewhere in the library an initial state is an argument, as in
`Sys.state φ s₀ t`.  This file pairs a system or a harness with its initial
state and proves the clauses of the paper about such pairs.
-/
import AgentHarness.Harn.Category

universe u

namespace AgentHarness

open Poly Lens CategoryTheory

/-- An initialized dynamical system over `p` with state set `S`
(Definition 2.2): a system together with an initial state. -/
structure InitSys (S : Type u) (p : Poly.{u}) : Type u where
  /-- The system `φ : S y^S → p`. -/
  sys : Sys S p
  /-- The initial state `s₀`. -/
  s₀ : S

namespace InitSys

variable {S T : Type u} {p q : Poly.{u}}

/-- The parallel product of two initialized systems, initialized at the pair of
their initial states. -/
def tensor (φ : InitSys S p) (ψ : InitSys T q) : InitSys (S × T) (p ⊗ q) :=
  ⟨φ.sys.tensor ψ.sys, (φ.s₀, ψ.s₀)⟩

/-- The parallel product of a family of initialized systems, initialized at
the family of their initial states `(s_{1,0}, …, s_{n,0})` (Definition 3.2). -/
def pi {ι : Type u} {S : ι → Type u} {p : ι → Poly.{u}} (φ : ∀ k, InitSys (S k) (p k)) :
    InitSys (∀ k, S k) (Poly.pi p) :=
  ⟨Sys.pi fun k => (φ k).sys, fun k => (φ k).s₀⟩

end InitSys

/-- An initialized harness (Definition 3.1): a harness with socket `p`,
coordination-state set `K` and external interface `q`, together with an
initial coordination state. -/
structure InitHarness (p : Poly.{u}) (K : Type u) (q : Poly.{u}) : Type u where
  /-- The harness `χ : p ⊗ (K y^K) → q`. -/
  lens : Harness p K q
  /-- The initial coordination state `k₀`. -/
  k₀ : K

namespace InitHarness

variable {p q r : Poly.{u}} {K K' K'' L L' S : Type u}

/-- Socket filling (Definition 3.2): the assembled system of a harness
initialized at `k₀` and a system initialized at `s₀` is initialized at
`(s₀, k₀)`. -/
def fill (χ : InitHarness p K q) (φ : InitSys S p) : InitSys (S × K) q :=
  ⟨χ.lens.fill φ.sys, (φ.s₀, χ.k₀)⟩

/-- Sequential composition (Definition 3.4): the representative composite of
harnesses initialized at `k₀` and `ℓ₀` is initialized at `(k₀, ℓ₀)`. -/
def comp (χ : InitHarness p K q) (ψ : InitHarness q L r) : InitHarness p (K × L) r :=
  ⟨χ.lens.comp ψ.lens, (χ.k₀, ψ.k₀)⟩

/-- State isomorphism of initialized harnesses (Definition 3.3): `χ` and `χ'`
are state-isomorphic through a bijection `b` when `χ = (id_p ⊗ b̂) ⨟ χ'` and
`b(k₀) = k₀'`. -/
def StateIso (χ : InitHarness p K q) (χ' : InitHarness p K' q) : Prop :=
  ∃ b : K ≃ K', χ.lens = Harness.relabel b χ'.lens ∧ b χ.k₀ = χ'.k₀

namespace StateIso

/-- State isomorphism of initialized harnesses is reflexive. -/
theorem refl (χ : InitHarness p K q) : StateIso χ χ :=
  ⟨Equiv.refl K, rfl, rfl⟩

/-- State isomorphism of initialized harnesses is symmetric. -/
theorem symm {χ : InitHarness p K q} {χ' : InitHarness p K' q} (h : StateIso χ χ') :
    StateIso χ' χ := by
  obtain ⟨b, hb, hb₀⟩ := h
  refine ⟨b.symm, ?_, ?_⟩
  · rw [hb, Harness.relabel_symm_relabel]
  · rw [← hb₀, Equiv.symm_apply_apply]

/-- State isomorphism of initialized harnesses is transitive. -/
theorem trans {χ : InitHarness p K q} {χ' : InitHarness p K' q} {χ'' : InitHarness p K'' q}
    (h : StateIso χ χ') (h' : StateIso χ' χ'') : StateIso χ χ'' := by
  obtain ⟨b, hb, hb₀⟩ := h
  obtain ⟨c, hc, hc₀⟩ := h'
  refine ⟨b.trans c, ?_, ?_⟩
  · rw [hb, hc, Harness.relabel_trans]
  · rw [Equiv.trans_apply, hb₀, hc₀]

end StateIso

/-- Sequential composition is compatible with state isomorphism of
initialized harnesses: if `χ ∼ χ'` through `b` and `ψ ∼ ψ'` through `c`, the
composites are state-isomorphic through `b × c`, which sends `(k₀, ℓ₀)` to
`(k₀', ℓ₀')`. -/
theorem comp_congr {χ : InitHarness p K q} {χ' : InitHarness p K' q}
    {ψ : InitHarness q L r} {ψ' : InitHarness q L' r}
    (hχ : StateIso χ χ') (hψ : StateIso ψ ψ') : StateIso (χ.comp ψ) (χ'.comp ψ') := by
  obtain ⟨b, hb, hb₀⟩ := hχ
  obtain ⟨c, hc, hc₀⟩ := hψ
  refine ⟨b.prodCongr c, ?_, ?_⟩
  · show χ.lens.comp ψ.lens = Harness.relabel (b.prodCongr c) (χ'.lens.comp ψ'.lens)
    rw [hb, hc]
    exact Harness.comp_relabel b c χ'.lens ψ'.lens
  · show (b χ.k₀, c ψ.k₀) = (χ'.k₀, ψ'.k₀)
    rw [hb₀, hc₀]

end InitHarness

/-- A representative of a class of initialized harnesses: a coordination-state
set together with an initialized harness on it. -/
structure InitHarnessRep (p q : Poly.{u}) : Type (u + 1) where
  /-- The coordination-state set of the representative. -/
  K : Type u
  /-- The initialized harness. -/
  harness : InitHarness p K q

/-- State isomorphism is an equivalence relation on the initialized harnesses
with socket `p` and external interface `q` (Proposition B.1, last
sentence). -/
instance InitHarnessRep.setoid (p q : Poly.{u}) : Setoid (InitHarnessRep p q) where
  r a b := InitHarness.StateIso a.harness b.harness
  iseqv :=
    { refl := fun a => InitHarness.StateIso.refl a.harness
      symm := fun h => h.symm
      trans := fun h h' => h.trans h' }

end AgentHarness
