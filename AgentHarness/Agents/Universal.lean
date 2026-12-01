/-
# The universal harness with several capabilities

Paper: Section 5.3 (interfaces, coordination states, controller, wiring and
harness for a family of capabilities) and Appendix C.3 (Proposition C.3,
reachable positions of the universal wiring).

The capabilities are indexed by a type `ι` with decidable equality.  The paper
indexes them by the finite set `n`, but uses it only as an index set.
`T` is the set of messages; `U k` and `V k` are the `call` and `result` sets of
capability `k`.
-/
import AgentHarness.Examples.Chat

universe u

namespace AgentHarness

open CategoryTheory

namespace Universal

open Poly Lens Sys Chat

variable {ι : Type u}

/-! ## Interfaces and coordination states -/

/-- The agent interface `p_agent^n(U, V) = T y^T + Σ_k U_k y^{V_k}`: a
`message` output is answered by a `message`, and a `call` of capability `k` by
a `result` of capability `k`. -/
def pAgent (T : Type u) (U V : ι → Type u) : Poly.{u} :=
  pChat T +ₚ Poly.sigma fun k => monomial (U k) (V k)

/-- The held agent interface `p̄_agent^n = y × p_agent^n`. -/
def pAgentHeld (T : Type u) (U V : ι → Type u) : Poly.{u} :=
  Poly.y ×ₚ pAgent T U V

/-- The executor interface `p_{exec,k} = V_k y^{U_k}` of capability `k`. -/
def pExec (U V : ι → Type u) (k : ι) : Poly.{u} :=
  monomial (V k) (U k)

/-- The held executor interfaces side by side:
`p̄_exec^n = ⊗_k (y × p_{exec,k})`. -/
def pExecHeld (U V : ι → Type u) : Poly.{u} :=
  Poly.pi fun k => Poly.y ×ₚ pExec U V k

/-- The universal socket
`P_univ^{n,sock} = p̄_agent^n ⊗ p̄_chat ⊗ p̄_exec^n`. -/
def socket (T : Type u) (U V : ι → Type u) : Poly.{u} :=
  pAgentHeld T U V ⊗ (pChatHeld T ⊗ pExecHeld U V)

/-- The coordination-state set
`Q_univ^n = {agent, human} ∪ {exec_k : k ∈ n}`, recording whose output is
routed next. -/
inductive Coord (ι : Type u) : Type u
  | agent
  | human
  | exec (k : ι)

/-- The universal controller `κ_univ^n`, with identity readout and update: it
reads out the coordination state and stores the one the wiring supplies. -/
def controller (ι : Type u) : Sys (Coord ι) (stateSys (Coord ι)) :=
  𝟙 (stateSys (Coord ι))

/-! ## The wiring -/

section Wiring

variable (T : Type u) (U V : ι → Type u)

/-- The directions the wiring supplies at a position with agent output `a`:
an input for the agent, the human and every executor, and the next
coordination state. -/
abbrev Dir (a : T ⊕ (Σ k, U k)) : Type u :=
  ((PUnit.{u + 1} ⊕ (pAgent T U V).dir a) × ((PUnit.{u + 1} ⊕ T) × (∀ k, PUnit.{u + 1} ⊕ U k))) ×
    Coord ι

/-- The tuple of executor inputs all of whose entries are `hold`. -/
def holdAll : ∀ j, PUnit.{u + 1} ⊕ U j :=
  fun _ => .inl PUnit.unit

variable [DecidableEq ι]

/-- `deliver_k(u)`: the tuple of executor inputs whose `k`th entry is
`deliver(u)` and whose remaining entries are `hold`. -/
def deliverAt (k : ι) (u : U k) : ∀ j, PUnit.{u + 1} ⊕ U j :=
  fun j => if h : k = j then .inr (h ▸ u) else .inl PUnit.unit

/-- Transport a result along an equality of capabilities. -/
def castResult {k k' : ι} (h : k = k') (y : V k) : V k' :=
  h ▸ y

/-- The value of the universal wiring `σ_univ^n` at agent output `a`, human
output `x`, executor outputs `v` and coordination state `q` (Section 5.3):

* `q = agent`, `a = ι_T t`: deliver `t` to the human; next state `human`;
* `q = agent`, `a = ι_k u`: deliver `u` to executor `k`; next state `exec_k`;
* `q = human`, `a = ι_T t`: deliver `x` to the agent; next state `agent`;
* `q = exec_k`, `a = ι_k u`: deliver `v_k` to the agent; next state `agent`;
* otherwise: hold every component and keep `q`. -/
def route (x : T) (v : ∀ k, V k) : (q : Coord ι) → (a : T ⊕ (Σ k, U k)) → Dir T U V a
  | .agent, .inl t => ((.inl PUnit.unit, (.inr t, holdAll U)), .human)
  | .agent, .inr ⟨k, u⟩ => ((.inl PUnit.unit, (.inl PUnit.unit, deliverAt U k u)), .exec k)
  | .human, .inl _ => ((.inr x, (.inl PUnit.unit, holdAll U)), .agent)
  | .human, .inr _ => ((.inl PUnit.unit, (.inl PUnit.unit, holdAll U)), .human)
  | .exec k, .inl _ => ((.inl PUnit.unit, (.inl PUnit.unit, holdAll U)), .exec k)
  | .exec k, .inr ⟨k', _⟩ =>
    if h : k = k' then ((.inr (castResult V h (v k)), (.inl PUnit.unit, holdAll U)), .agent)
    else ((.inl PUnit.unit, (.inl PUnit.unit, holdAll U)), .exec k)

/-- The universal wiring
`σ_univ^n : P_univ^{n,sock} ⊗ (Q y^Q) → y`. -/
def wiring : (socket T U V ⊗ stateSys (Coord ι)) ⟶ Poly.y :=
  Section.mk' (p := socket T U V ⊗ stateSys (Coord ι)) fun o =>
    route T U V o.1.2.1.2 (fun k => (o.1.2.2 k).2) o.2 o.1.1.2

/-- The `n`-capability universal harness
`χ_univ^n(U, V) = χ_route(κ_univ^n, σ_univ^n(U, V)) : P_univ^{n,sock} ⇝ y`. -/
def harness : Harness (socket T U V) (Coord ι) Poly.y :=
  Harness.route (controller ι) (wiring T U V)

variable {T U V}

/-- The guards of the first four cases of the wiring. -/
def FirstFour (a : T ⊕ (Σ k, U k)) (q : Coord ι) : Prop :=
  q = .agent ∨ (q = .human ∧ ∃ t, a = .inl t) ∨ ∃ k u, q = .exec k ∧ a = .inr ⟨k, u⟩

/-- From the coordination state `agent`, the wiring holds the agent. -/
theorem route_agent_fst (x : T) (v : ∀ k, V k) (a : T ⊕ (Σ k, U k)) :
    (route T U V x v .agent a).1.1 = .inl PUnit.unit := by
  rcases a with t | ⟨k, u⟩ <;> rfl

theorem route_agent_inl (x : T) (v : ∀ k, V k) (t : T) :
    (route T U V x v .agent (.inl t)).2 = .human := rfl

theorem route_agent_inr (x : T) (v : ∀ k, V k) (k : ι) (u : U k) :
    (route T U V x v .agent (.inr ⟨k, u⟩)).2 = .exec k := rfl

theorem route_human_inl (x : T) (v : ∀ k, V k) (t : T) :
    (route T U V x v .human (.inl t)).2 = .agent := rfl

theorem route_exec_inr (x : T) (v : ∀ k, V k) (k : ι) (u : U k) :
    (route T U V x v (.exec k) (.inr ⟨k, u⟩)).2 = .agent := by
  simp [route]

/-- Outside the first four cases, the wiring is in its final case: it holds
every component and keeps the coordination state. -/
theorem route_of_not_firstFour (x : T) (v : ∀ k, V k) (q : Coord ι) (a : T ⊕ (Σ k, U k))
    (h : ¬ FirstFour a q) :
    route T U V x v q a = ((.inl PUnit.unit, (.inl PUnit.unit, holdAll U)), q) := by
  rcases q with _ | _ | k
  · exact absurd (Or.inl rfl) h
  · rcases a with t | a
    · exact absurd (Or.inr (Or.inl ⟨rfl, t, rfl⟩)) h
    · rfl
  · rcases a with t | ⟨k', u⟩
    · rfl
    · by_cases hk : k = k'
      · subst hk
        exact absurd (Or.inr (Or.inr ⟨k, u, rfl, rfl⟩)) h
      · simp [route, hk]

omit [DecidableEq ι] in
/-- The hypothesis on the initial coordination state is needed: at the
coordination state `human` with the agent showing a call, the wiring is in its
final case. -/
theorem not_firstFour_human_call (k : ι) (u : U k) :
    ¬ FirstFour (T := T) (.inr ⟨k, u⟩) .human := by
  rintro (h | ⟨_, t, h⟩ | ⟨k', u', h, _⟩)
  · exact Coord.noConfusion h
  · exact Sum.noConfusion h
  · exact Coord.noConfusion h

end Wiring

/-! ## Proposition C.3: reachable positions of the universal wiring -/

section Reachable

variable {T : Type u} {U V : ι → Type u} [DecidableEq ι] {S S' : Type u}

/-- The closed system
`(χ_hold(φ) ⊠ ψ) ▷ χ_univ^n(U, V) : y ⇝ y`, in which the hold extension of
`φ` fills the agent socket and an arbitrary system `ψ` fills the human and
executor sockets.  Its state is a state of `φ`, a state of `ψ` and a
coordination state. -/
def closed (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) :
    Sys ((S × S') × Coord ι) Poly.y :=
  (harness T U V).fill (φ.held.tensor ψ)

/-- By the assembly identity, the closed system is represented by
`(⟨ε_S, φ⟩ ⊗ ψ ⊗ κ_univ^n) ⨟ σ_univ^n`. -/
theorem closed_eq (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) :
    closed φ ψ = ((φ.held.tensor ψ).tensor (controller ι)) ≫ wiring T U V :=
  Harness.route_fill (controller ι) (wiring T U V) (φ.held.tensor ψ)

open CategoryTheory MonoidalCategory in
/-- The system `closed φ ψ` is the morphism
`(χ_hold(φ) ⊠ ψ) ▷ χ_univ^n(U, V) : y ⇝ y` of `Harn` that Proposition C.3
considers, with the identification `y ⊗ y ≅ y` made explicit. -/
theorem closed_harn (φ : Sys S (pAgent T U V))
    (ψ : Sys S' (Poly.tensor (pChatHeld T) (pExecHeld U V))) :
    (λ_ (𝟙_ Harn.{u})).inv ≫
        ((Harn.hold (Harn.ofSys φ) : 𝟙_ Harn.{u} ⟶ Harn.of (pAgentHeld T U V)) ⊗
          (Harn.ofSys ψ : 𝟙_ Harn.{u} ⟶ Harn.of (Poly.tensor (pChatHeld T) (pExecHeld U V)))) ≫
        (HarnClass.mk (harness T U V) : Harn.of (socket T U V) ⟶ 𝟙_ Harn.{u}) =
      (Harn.ofSys (closed φ ψ) : 𝟙_ Harn.{u} ⟶ 𝟙_ Harn.{u}) := by
  rw [Harn.hold_ofSys, ← Category.assoc]
  exact (congrArg (· ≫ (HarnClass.mk (harness T U V) : Harn.of (socket T U V) ⟶ 𝟙_ Harn.{u}))
    (Harn.leftUnitor_inv_comp_ofSys_tensor (p := Harn.of (pAgentHeld T U V))
      (c := Harn.of (Poly.tensor (pChatHeld T) (pExecHeld U V))) φ.held ψ)).trans
    (Harn.ofSys_comp (φ.held.tensor ψ) (harness T U V))

/-- The human's current output, read out of `ψ`. -/
abbrev humanOut (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s' : S') : T :=
  (ψ.readout s').1.2

/-- The executors' current outputs, read out of `ψ`. -/
abbrev execOut (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s' : S') : ∀ k, V k :=
  fun k => ((ψ.readout s').2 k).2

/-- The next coordination state is the one the wiring supplies, evaluated at
the position `(r(s), x, v, q)`. -/
theorem closed_step_coord (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V))
    (s : S) (s' : S') (q : Coord ι) :
    ((closed φ ψ).step ((s, s'), q)).2 =
      (route T U V (humanOut ψ s') (execOut ψ s') q (φ.readout s)).2 := rfl

/-- If the wiring holds the agent, the agent's state is unchanged: this is the
only property of the hold extension that the proof uses. -/
theorem closed_step_agent_of_hold (φ : Sys S (pAgent T U V))
    (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s : S) (s' : S') (q : Coord ι)
    (h : (route T U V (humanOut ψ s') (execOut ψ s') q (φ.readout s)).1.1 = .inl PUnit.unit) :
    ((closed φ ψ).step ((s, s'), q)).1.1 = s := by
  show φ.held.update s (route T U V (humanOut ψ s') (execOut ψ s') q (φ.readout s)).1.1 = s
  rw [h]
  rfl

/-- The invariant of Proposition C.3 is preserved by one tick: if the wiring is
evaluated under one of its first four cases, it is again at the next state. -/
theorem firstFour_step (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V))
    (st : (S × S') × Coord ι) (h : FirstFour (φ.readout st.1.1) st.2) :
    FirstFour (φ.readout ((closed φ ψ).step st).1.1) ((closed φ ψ).step st).2 := by
  obtain ⟨⟨s, s'⟩, q⟩ := st
  have hc := closed_step_coord φ ψ s s' q
  rcases h with hq | ⟨hq, t, ht⟩ | ⟨k, u, hq, hk⟩
  · -- `q = agent`: the wiring holds the agent and passes control on.
    dsimp only at hq
    subst hq
    rw [closed_step_agent_of_hold φ ψ s s' .agent (route_agent_fst _ _ _)]
    rcases ha : φ.readout s with t | ⟨k, u⟩
    · rw [ha] at hc
      exact Or.inr (Or.inl ⟨hc.trans (route_agent_inl _ _ t), t, rfl⟩)
    · rw [ha] at hc
      exact Or.inr (Or.inr ⟨k, u, hc.trans (route_agent_inr _ _ k u), rfl⟩)
  · -- `q = human` and the agent shows a message: control returns to the agent.
    dsimp only at hq ht
    subst hq
    rw [ht] at hc
    exact Or.inl (hc.trans (route_human_inl _ _ t))
  · -- `q = exec_k` and the agent shows a call of capability `k`.
    dsimp only at hq hk
    subst hq
    rw [hk] at hc
    exact Or.inl (hc.trans (route_exec_inr _ _ k u))

/-- **Reachable positions of the universal wiring** (Proposition C.3).  If the
closed system starts in a state whose coordination state is `agent`, then on
every tick the position at which `σ_univ^n` is evaluated falls under one of its
first four cases.  No property of `φ` or `ψ` is used. -/
theorem closed_firstFour (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V))
    (s₀ : S) (s₀' : S') (n : ℕ) :
    FirstFour (φ.readout ((closed φ ψ).state ((s₀, s₀'), .agent) n).1.1)
      ((closed φ ψ).state ((s₀, s₀'), .agent) n).2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Sys.state_succ]
    exact firstFour_step φ ψ _ ih

end Reachable

end Universal

end AgentHarness
