/-
# Dynamical systems

Paper: Section 2.5 (from polynomial interfaces to dynamical systems) and the
parts of Section 2.6 that concern systems (parallel product of systems, the
do-nothing section, held systems).
-/
import Mathlib.Logic.Function.Iterate
import AgentHarness.Poly.Lens

universe u

namespace AgentHarness

open Poly Lens CategoryTheory

/-- A deterministic dynamical system over `p` with state set `S` is a lens
`S y^S → p` (Definition "Dynamical system"). -/
abbrev Sys (S : Type u) (p : Poly.{u}) : Type u :=
  stateSys S ⟶ p

namespace Sys

variable {S U V : Type u} {p q : Poly.{u}}

/-- The readout `r : S → p(1)`: the position emitted from the current state. -/
def readout (φ : Sys S p) : S → p.pos :=
  φ.fwd

/-- The update `u_s : p[r s] → S`: the next state after an admissible direction. -/
def update (φ : Sys S p) (s : S) : p.dir (φ.readout s) → S :=
  φ.bwd s

/-- Build a system from its readout and update. -/
def mk' (r : S → p.pos) (u : ∀ s, p.dir (r s) → S) : Sys S p :=
  ⟨r, u⟩

@[simp] theorem readout_mk' (r : S → p.pos) (u : ∀ s, p.dir (r s) → S) :
    (mk' r u).readout = r := rfl
@[simp] theorem update_mk' (r : S → p.pos) (u : ∀ s, p.dir (r s) → S) (s : S)
    (d : p.dir (r s)) : (mk' r u).update s d = u s d := rfl

/-- The parallel product of two systems is again a system, on the product of
the state sets: `φ ⊗ ψ : UV y^{UV} → p ⊗ q`. -/
def tensor (φ : Sys U p) (ψ : Sys V q) : Sys (U × V) (p ⊗ q) :=
  φ ⊗ₗ ψ

/-- The do-nothing section `ε_S : S y^S → y`, which leaves the state unchanged. -/
def doNothing (S : Type u) : Sys S Poly.y :=
  ⟨fun _ => PUnit.unit, fun s _ => s⟩

/-- The held system `⟨ε_S, φ⟩ : S y^S → y × p`.  It accepts either the `hold`
direction, which leaves the state unchanged, or a direction of `p`. -/
def held (φ : Sys S p) : Sys S (Poly.y ×ₚ p) :=
  Lens.pair (doNothing S) φ

/-- The `hold` direction of a held interface `y × p`. -/
abbrev hold {o : (Poly.y ×ₚ p).pos} : (Poly.y ×ₚ p).dir o :=
  .inl PUnit.unit

/-- The `deliver` direction of a held interface `y × p`. -/
abbrev deliver {o : (Poly.y ×ₚ p).pos} (d : p.dir o.2) : (Poly.y ×ₚ p).dir o :=
  .inr d

@[simp] theorem held_readout (φ : Sys S p) (s : S) :
    φ.held.readout s = (PUnit.unit, φ.readout s) := rfl

/-- The `hold` input leaves the state of a held system unchanged. -/
@[simp] theorem held_update_hold (φ : Sys S p) (s : S) : φ.held.update s hold = s := rfl

/-- A `deliver` input updates a held system as the original system. -/
@[simp] theorem held_update_deliver (φ : Sys S p) (s : S) (d : p.dir (φ.readout s)) :
    φ.held.update s (deliver d) = φ.update s d := rfl

/-- The held form `id_y × f` of a lens turns the held system of `φ` into the
held system of `φ ⨟ f`. -/
theorem held_comp (φ : Sys S p) (f : p ⟶ q) :
    φ.held ≫ Lens.prod (𝟙 Poly.y) f = held (φ ≫ f) := by
  refine Lens.ext' rfl ?_
  intro s d
  cases d <;> rfl

/-! ## Updating at a known output -/

/-- The update `u(s, d)` of `φ` at a state `s` whose output is known to be `o`,
for a direction `d` at `o`. -/
def updateAt (φ : Sys S p) (s : S) {o : p.pos} (h : φ.readout s = o) (d : p.dir o) : S :=
  φ.update s (cast (congrArg p.dir h.symm) d)

@[simp] theorem updateAt_rfl (φ : Sys S p) (s : S) (d : p.dir (φ.readout s)) :
    φ.updateAt s rfl d = φ.update s d := rfl

/-- An input of `φ ⨟ f` acts on the state as the input of `φ` that the
backward function of `f` produces. -/
theorem updateAt_comp (φ : Sys S p) (f : p ⟶ q) (s : S) {o : p.pos} (h : φ.readout s = o)
    (d : q.dir (f.fwd o)) :
    updateAt (φ ≫ f) s (congrArg f.fwd h) d = φ.updateAt s h (f.bwd o d) := by
  subst h
  rfl

/-! ## Indexed parallel products -/

/-- The parallel product `⊗_k φ_k` of an indexed family of systems, on the
product of the state sets. -/
def pi {ι : Type u} {S : ι → Type u} {p : ι → Poly.{u}} (φ : ∀ k, Sys (S k) (p k)) :
    Sys (∀ k, S k) (Poly.pi p) :=
  ⟨fun s k => (φ k).readout (s k), fun s d k => (φ k).update (s k) (d k)⟩

/-! ## Closed systems -/

/-- One tick of a closed system: `s ↦ u(s, 1)`. -/
def step (φ : Sys S Poly.y) (s : S) : S :=
  φ.update s PUnit.unit

/-- The state of a closed system after `t` ticks from the initial state `s₀`. -/
def state (φ : Sys S Poly.y) (s₀ : S) (t : ℕ) : S :=
  φ.step^[t] s₀

@[simp] theorem state_zero (φ : Sys S Poly.y) (s₀ : S) : φ.state s₀ 0 = s₀ := rfl

/-- `s_{t+1} = u(s_t, 1)`. -/
theorem state_succ (φ : Sys S Poly.y) (s₀ : S) (t : ℕ) :
    φ.state s₀ (t + 1) = φ.step (φ.state s₀ t) :=
  Function.iterate_succ_apply' _ _ _

end Sys

end AgentHarness
