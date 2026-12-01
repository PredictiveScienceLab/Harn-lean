/-
# The universal harness for one capability, and the Bash exchange

Paper: Section 5.1 (adding a capability), Section 5.2 (the universal harness
`χ_univ(U, V)` for one executor), Section 5.5 (the stateful executor) and
Appendix D (Lemma D.1, the Bash exchange).

`T` is the set of messages, and `(U, V)` is the signature of the capability:
`U` is the set of calls and `V` the set of results.  The Bash harness is the
case `U = B`, `V = O`.
-/
import AgentHarness.Examples.Chat

universe u

namespace AgentHarness

open CategoryTheory

namespace Single

open Poly Lens Sys Chat

/-! ## Interfaces, coordination states and controller (Section 5.1) -/

/-- The agent interface `p_agent = T y^T + U y^V`: a `message` output is
answered by a `message`, and a `call` by a `result`. -/
def pAgent (T U V : Type u) : Poly.{u} :=
  pChat T +ₚ monomial U V

/-- The held agent interface `p̄_agent = y × p_agent`. -/
def pAgentHeld (T U V : Type u) : Poly.{u} :=
  Poly.y ×ₚ pAgent T U V

/-- The executor interface `p_exec = V y^U`: after a `result` output it
accepts a new `call`. -/
def pExec (U V : Type u) : Poly.{u} :=
  monomial V U

/-- The held executor interface `p̄_exec = y × p_exec`. -/
def pExecHeld (U V : Type u) : Poly.{u} :=
  Poly.y ×ₚ pExec U V

/-- The universal socket
`P_univ^sock = p̄_agent ⊗ p̄_chat ⊗ p̄_exec`. -/
def socket (T U V : Type u) : Poly.{u} :=
  pAgentHeld T U V ⊗ (pChatHeld T ⊗ pExecHeld U V)

/-- The coordination-state set `Q_univ = {agent, human, exec}`, recording
whose output is routed next. -/
inductive Coord : Type u
  | agent
  | human
  | exec

/-- The universal controller `κ_univ`, the identity lens on `Q y^Q`. -/
def controller : Sys Coord.{u} (stateSys Coord.{u}) :=
  𝟙 (stateSys Coord.{u})

/-! ## The wiring and the harness (Sections 5.1–5.2) -/

/-- The directions the wiring supplies at a position with agent output `a`:
an input for the agent, the human and the executor, and the next coordination
state. -/
abbrev Dir (T U V : Type u) (a : T ⊕ U) : Type u :=
  ((PUnit.{u + 1} ⊕ (pAgent T U V).dir a) × ((PUnit.{u + 1} ⊕ T) × (PUnit.{u + 1} ⊕ U))) ×
    Coord.{u}

section Wiring

variable {T U V : Type u}

/-- The value of the universal wiring `σ_univ` at agent output `a`, human
output `x`, executor output `v` and coordination state `q` (Section 5.1):

* `q = agent`, `a = ι_T t`: deliver `t` to the human; next state `human`;
* `q = agent`, `a = ι_U u`: deliver `u` to the executor; next state `exec`;
* `q = human`, `a = ι_T t`: deliver `x` to the agent; next state `agent`;
* `q = exec`, `a = ι_U u`: deliver `v` to the agent; next state `agent`;
* otherwise: hold every component and keep `q`. -/
def route (x : T) (v : V) : (q : Coord.{u}) → (a : T ⊕ U) → Dir T U V a
  | .agent, .inl t => ((.inl PUnit.unit, (.inr t, .inl PUnit.unit)), .human)
  | .agent, .inr u => ((.inl PUnit.unit, (.inl PUnit.unit, .inr u)), .exec)
  | .human, .inl _ => ((.inr x, (.inl PUnit.unit, .inl PUnit.unit)), .agent)
  | .human, .inr _ => ((.inl PUnit.unit, (.inl PUnit.unit, .inl PUnit.unit)), .human)
  | .exec, .inl _ => ((.inl PUnit.unit, (.inl PUnit.unit, .inl PUnit.unit)), .exec)
  | .exec, .inr _ => ((.inr v, (.inl PUnit.unit, .inl PUnit.unit)), .agent)

/-- The guards of the first four cases of the wiring. -/
def FirstFour (a : T ⊕ U) (q : Coord.{u}) : Prop :=
  q = .agent ∨ (q = .human ∧ ∃ t, a = .inl t) ∨ (q = .exec ∧ ∃ u, a = .inr u)

/-- From the coordination state `agent`, the wiring holds the agent. -/
theorem route_agent_fst (x : T) (v : V) (a : T ⊕ U) :
    (route x v .agent a).1.1 = .inl PUnit.unit := by
  cases a <;> rfl

/-- The input the wiring gives the agent from the coordination state `exec`:
the executor's result after a call, and `hold` otherwise. -/
def resultDir (a : T ⊕ U) (v : V) : PUnit.{u + 1} ⊕ (pAgent T U V).dir a :=
  match a with
  | .inl _ => .inl PUnit.unit
  | .inr _ => .inr v

theorem route_exec_fst (x : T) (v : V) (a : T ⊕ U) :
    (route x v .exec a).1.1 = resultDir a v := by
  cases a <;> rfl

/-- Only the second case of the wiring delivers to the executor: in every
other case the executor is held. -/
theorem route_holds_exec (x : T) (v : V) (q : Coord.{u}) (a : T ⊕ U)
    (h : ¬ (q = .agent ∧ ∃ u, a = .inr u)) :
    (route x v q a).1.2.2 = .inl PUnit.unit := by
  cases q <;> cases a <;> first | rfl | exact absurd ⟨rfl, _, rfl⟩ h

/-- Outside the first four cases, the wiring is in its final case. -/
theorem route_of_not_firstFour (x : T) (v : V) (q : Coord.{u}) (a : T ⊕ U)
    (h : ¬ FirstFour a q) :
    route x v q a = ((.inl PUnit.unit, (.inl PUnit.unit, .inl PUnit.unit)), q) := by
  cases q <;> cases a <;>
    first
    | rfl
    | exact absurd (Or.inl rfl) h
    | exact absurd (Or.inr (Or.inl ⟨rfl, _, rfl⟩)) h
    | exact absurd (Or.inr (Or.inr ⟨rfl, _, rfl⟩)) h

end Wiring

/-- The universal wiring
`σ_univ : P_univ^sock ⊗ (Q y^Q) → y`. -/
def wiring (T U V : Type u) : (socket T U V ⊗ stateSys Coord.{u}) ⟶ Poly.y :=
  Section.mk' (p := socket T U V ⊗ stateSys Coord.{u}) fun o =>
    route o.1.2.1.2 o.1.2.2.2 o.2 o.1.1.2

/-- The universal harness
`χ_univ(U, V) = χ_route(κ_univ, σ_univ(U, V)) : P_univ^sock ⇝ y` (Section 5.2).
The Bash harness `χ_bash` is `harness T B O`. -/
def harness (T U V : Type u) : Harness (socket T U V) Coord.{u} Poly.y :=
  Harness.route controller (wiring T U V)

/-! ## The closed system and its reachable positions -/

section Closed

variable {T U V S S' : Type u}

/-- The closed system `(χ_hold(φ) ⊠ ψ) ▷ χ_univ(U, V) : y ⇝ y`: the hold
extension of `φ` fills the agent socket and an arbitrary system `ψ` fills the
human and executor sockets. -/
def closed (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) :
    Sys ((S × S') × Coord.{u}) Poly.y :=
  (harness T U V).fill (φ.held.tensor ψ)

/-- The human's current output, read out of `ψ`. -/
abbrev humanOut (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s' : S') : T :=
  (ψ.readout s').1.2

/-- The executor's current output, read out of `ψ`. -/
abbrev execOut (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s' : S') : V :=
  (ψ.readout s').2.2

variable (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V))

/-- The next coordination state is the one the wiring supplies. -/
theorem closed_step_coord (s : S) (s' : S') (q : Coord.{u}) :
    ((closed φ ψ).step ((s, s'), q)).2 =
      (route (humanOut ψ s') (execOut ψ s') q (φ.readout s)).2 := rfl

/-- The agent's next state: its held system updated by the wiring's input. -/
theorem closed_step_agent (s : S) (s' : S') (q : Coord.{u}) :
    ((closed φ ψ).step ((s, s'), q)).1.1 =
      φ.held.update s (route (humanOut ψ s') (execOut ψ s') q (φ.readout s)).1.1 := rfl

/-- The next state of the system filling the human and executor sockets. -/
theorem closed_step_rest (s : S) (s' : S') (q : Coord.{u}) :
    ((closed φ ψ).step ((s, s'), q)).1.2 =
      ψ.update s' (route (humanOut ψ s') (execOut ψ s') q (φ.readout s)).1.2 := rfl

/-- On every tick, the agent's state is either unchanged or updated by one
input of its own system. -/
theorem closed_step_agent_cases (st : (S × S') × Coord.{u}) :
    ((closed φ ψ).step st).1.1 = st.1.1 ∨
      ∃ d, ((closed φ ψ).step st).1.1 = φ.update st.1.1 d := by
  obtain ⟨⟨s, s'⟩, q⟩ := st
  have key : ∀ D : PUnit.{u + 1} ⊕ (pAgent T U V).dir (φ.readout s),
      φ.held.update s D = s ∨ ∃ d, φ.held.update s D = φ.update s d := by
    rintro (_ | d)
    · exact Or.inl rfl
    · exact Or.inr ⟨d, rfl⟩
  exact key _

/-- The invariant of the reachability argument is preserved by one tick. -/
theorem firstFour_step (st : (S × S') × Coord.{u}) (h : FirstFour (φ.readout st.1.1) st.2) :
    FirstFour (φ.readout ((closed φ ψ).step st).1.1) ((closed φ ψ).step st).2 := by
  obtain ⟨⟨s, s'⟩, q⟩ := st
  have hc := closed_step_coord φ ψ s s' q
  rcases h with hq | ⟨hq, t, ht⟩ | ⟨hq, u, hu⟩
  · dsimp only at hq
    subst hq
    have hs : ((closed φ ψ).step ((s, s'), .agent)).1.1 = s := by
      rw [closed_step_agent, route_agent_fst]
      rfl
    rw [hs]
    rcases ha : φ.readout s with t | u
    · rw [ha] at hc
      exact Or.inr (Or.inl ⟨hc, t, rfl⟩)
    · rw [ha] at hc
      exact Or.inr (Or.inr ⟨hc, u, rfl⟩)
  · dsimp only at hq ht
    subst hq
    rw [ht] at hc
    exact Or.inl hc
  · dsimp only at hq hu
    subst hq
    rw [hu] at hc
    exact Or.inl hc

/-- Under the invariant, the coordination state `exec` is entered only from the
coordination state `agent` with a call output of the agent, and that tick
leaves the agent's state unchanged. -/
theorem closed_step_exec (st : (S × S') × Coord.{u}) (inv : FirstFour (φ.readout st.1.1) st.2)
    (h : ((closed φ ψ).step st).2 = .exec) :
    st.2 = .agent ∧ (∃ u, φ.readout st.1.1 = .inr u) ∧ ((closed φ ψ).step st).1.1 = st.1.1 := by
  obtain ⟨⟨s, s'⟩, q⟩ := st
  have hc := closed_step_coord φ ψ s s' q
  rcases inv with hq | ⟨hq, t, ht⟩ | ⟨hq, u, hu⟩
  · dsimp only at hq
    subst hq
    refine ⟨rfl, ?_, ?_⟩
    · rcases ha : φ.readout s with t | u
      · rw [ha] at hc
        exact Coord.noConfusion (hc.symm.trans h)
      · exact ⟨u, rfl⟩
    · rw [closed_step_agent, route_agent_fst]
      rfl
  · dsimp only at hq ht
    subst hq
    rw [ht] at hc
    exact Coord.noConfusion (hc.symm.trans h)
  · dsimp only at hq hu
    subst hq
    rw [hu] at hc
    exact Coord.noConfusion (hc.symm.trans h)

/-- **Reachable positions of the universal wiring** (Proposition C.3, for one
capability).  From the coordination state `agent`, the wiring is evaluated
under one of its first four cases on every tick. -/
theorem closed_firstFour (s₀ : S) (s₀' : S') (n : ℕ) :
    FirstFour (φ.readout ((closed φ ψ).state ((s₀, s₀'), .agent) n).1.1)
      ((closed φ ψ).state ((s₀, s₀'), .agent) n).2 := by
  induction n with
  | zero => exact Or.inl rfl
  | succ n ih =>
    rw [Sys.state_succ]
    exact firstFour_step φ ψ _ ih

end Closed

/-! ## The stateful executor (Section 5.5) -/

/-- The stateful executor `φ_exec(F) : (WV) y^{WV} → p_exec` of an execution
function `F : W U → W V`.  Its state pairs the world state with the result it
exposes; its update executes the incoming call in the stored world state. -/
def executor {W U V : Type u} (F : W × U → W × V) : Sys (W × V) (pExec U V) :=
  Sys.mk' (p := pExec U V) (fun e => e.2) (fun e (u : U) => F (e.1, u))

@[simp] theorem executor_readout {W U V : Type u} (F : W × U → W × V) (e : W × V) :
    (executor F).readout e = e.2 := rfl

@[simp] theorem executor_update {W U V : Type u} (F : W × U → W × V) (e : W × V) (u : U) :
    (executor F).update e u = F (e.1, u) := rfl

/-! ## Lemma D.1: the exchange between the agent and the executor -/

section Exchange

variable {T U V S S' W : Type u}

/-- The closed system
`(χ_hold(φ) ⊠ ψ ⊠ φ̄_exec(F)) ▷ χ_univ(U, V) : y ⇝ y` of Lemma D.1: a system
`φ` behind a hold extension in the agent socket, any system `ψ` over the held
chat interface in the human socket, and the held stateful executor of `F`.
Its state is `((s, (s', (w, v))), q)`. -/
def closedExec (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T)) (F : W × U → W × V) :
    Sys ((S × (S' × (W × V))) × Coord.{u}) Poly.y :=
  closed φ (ψ.tensor (executor F).held)

/-- The agent's state after it receives the result `v` in state `s`: this is
`u(s, v)` when the agent's output at `s` is a call. -/
def recv (φ : Sys S (pAgent T U V)) (s : S) (v : V) : S :=
  φ.held.update s (resultDir (φ.readout s) v)

/-- When the agent's output at `s` is a call, `recv φ s v` is the update
`u(s, v)` of `φ` by the result `v`. -/
theorem recv_eq (φ : Sys S (pAgent T U V)) (s : S) (v : V) (u : U) (h : φ.readout s = .inr u) :
    ∃ d : (pAgent T U V).dir (φ.readout s), HEq d v ∧ recv φ s v = φ.update s d := by
  have key : ∀ (a : T ⊕ U) (f : (pAgent T U V).dir a → S), a = .inr u →
      ∃ d : (pAgent T U V).dir a, HEq d v ∧
        Sum.elim (fun _ : PUnit.{u + 1} => s) f (resultDir a v) = f d := by
    rintro a f rfl
    exact ⟨v, HEq.rfl, rfl⟩
  exact key (φ.readout s) (φ.update s) h

/-- When the agent's output at `s` is the call `u`, `recv φ s v` is the update
`u(s, v)` of `φ` by the result `v`, written with `Sys.updateAt`. -/
theorem recv_eq_updateAt (φ : Sys S (pAgent T U V)) (s : S) (v : V) (u : U)
    (h : φ.readout s = .inr u) : recv φ s v = φ.updateAt s h v := by
  have key : ∀ (a : T ⊕ U) (f : (pAgent T U V).dir a → S) (h : a = .inr u),
      Sum.elim (fun _ : PUnit.{u + 1} => s) f (resultDir a v) =
        f (cast (congrArg (pAgent T U V).dir h.symm) v) := by
    rintro a f rfl
    rfl
  exact key (φ.readout s) (φ.update s) h

variable (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T)) (F : W × U → W × V)

/-- **Bash exchange, first tick** (Lemma D.1).  A tick that starts in the
coordination state `agent` with the agent showing the call `u` and the executor
in state `(w, v)` leaves the agent's state unchanged, puts the executor in
state `F(w, u)`, and sets the coordination state to `exec`. -/
theorem closedExec_step_call (s : S) (s' : S') (e : W × V) (u : U) (h : φ.readout s = .inr u) :
    (closedExec φ ψ F).step ((s, (s', e)), .agent) =
      ((s, (ψ.update s' (.inl PUnit.unit), F (e.1, u))), .exec) := by
  have h1 : ((closedExec φ ψ F).step ((s, (s', e)), .agent)).1.1 = s := by
    show ((closed φ (ψ.tensor (executor F).held)).step ((s, (s', e)), .agent)).1.1 = s
    rw [closed_step_agent, route_agent_fst]
    rfl
  have h2 : ((closedExec φ ψ F).step ((s, (s', e)), .agent)).1.2 =
      (ψ.update s' (.inl PUnit.unit), F (e.1, u)) := by
    show ((closed φ (ψ.tensor (executor F).held)).step ((s, (s', e)), .agent)).1.2 = _
    rw [closed_step_rest, h]
    rfl
  have h3 : ((closedExec φ ψ F).step ((s, (s', e)), .agent)).2 = .exec := by
    show ((closed φ (ψ.tensor (executor F).held)).step ((s, (s', e)), .agent)).2 = _
    rw [closed_step_coord, h]
    rfl
  exact Prod.ext (Prod.ext h1 h2) h3

/-- **Bash exchange, second tick** (Lemma D.1).  A tick that starts in the
coordination state `exec` with the agent still showing a call delivers the
executor's result `v` to the agent, holds the executor, and sets the
coordination state to `agent`. -/
theorem closedExec_step_result (s : S) (s' : S') (e : W × V) (u : U) (h : φ.readout s = .inr u) :
    (closedExec φ ψ F).step ((s, (s', e)), .exec) =
      ((recv φ s e.2, (ψ.update s' (.inl PUnit.unit), e)), .agent) := by
  have h1 : ((closedExec φ ψ F).step ((s, (s', e)), .exec)).1.1 = recv φ s e.2 := by
    show ((closed φ (ψ.tensor (executor F).held)).step ((s, (s', e)), .exec)).1.1 = _
    rw [closed_step_agent, route_exec_fst]
    rfl
  have h2 : ((closedExec φ ψ F).step ((s, (s', e)), .exec)).1.2 =
      (ψ.update s' (.inl PUnit.unit), e) := by
    show ((closed φ (ψ.tensor (executor F).held)).step ((s, (s', e)), .exec)).1.2 = _
    rw [closed_step_rest, h]
    rfl
  have h3 : ((closedExec φ ψ F).step ((s, (s', e)), .exec)).2 = .agent := by
    show ((closed φ (ψ.tensor (executor F).held)).step ((s, (s', e)), .exec)).2 = _
    rw [closed_step_coord, h]
    rfl
  exact Prod.ext (Prod.ext h1 h2) h3

/-- **Bash exchange** (Lemma D.1): the two ticks together.  The call `u` is
executed once, in the current world state, and its result is returned to the
agent before the agent's next output is routed. -/
theorem closedExec_exchange (s : S) (s' : S') (e : W × V) (u : U) (h : φ.readout s = .inr u) :
    (closedExec φ ψ F).step ((closedExec φ ψ F).step ((s, (s', e)), .agent)) =
      ((recv φ s (F (e.1, u)).2,
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit), F (e.1, u))),
        .agent) := by
  rw [closedExec_step_call φ ψ F s s' e u h, closedExec_step_result φ ψ F s _ _ u h]

/-- **The executor runs only on a call** (Lemma D.1).  On every tick that does
not start in the coordination state `agent` with a call output of the agent,
the state of the executor is unchanged. -/
theorem closedExec_step_exec_unchanged (s : S) (s' : S') (e : W × V) (q : Coord.{u})
    (h : ¬ (q = .agent ∧ ∃ u, φ.readout s = .inr u)) :
    ((closedExec φ ψ F).step ((s, (s', e)), q)).1.2.2 = e := by
  have key : ((closedExec φ ψ F).step ((s, (s', e)), q)).1.2.2 =
      (executor F).held.update e
        (route (humanOut (ψ.tensor (executor F).held) (s', e))
          (execOut (ψ.tensor (executor F).held) (s', e)) q (φ.readout s)).1.2.2 := rfl
  rw [key, route_holds_exec _ _ _ _ h]
  rfl

/-- **Every result follows a call** (Lemma D.1).  In a run from the
coordination state `agent`, a tick that starts in the coordination state
`exec`, which is when the agent receives a result, comes directly after a tick
that started in the coordination state `agent` with a call output of the agent,
and the agent's state is the same at both. -/
theorem closedExec_result_follows_call (s₀ : S) (s₀' : S') (e₀ : W × V) (n : ℕ)
    (h : ((closedExec φ ψ F).state ((s₀, (s₀', e₀)), .agent) n).2 = .exec) :
    ∃ m u, n = m + 1 ∧
      ((closedExec φ ψ F).state ((s₀, (s₀', e₀)), .agent) m).2 = .agent ∧
      φ.readout ((closedExec φ ψ F).state ((s₀, (s₀', e₀)), .agent) m).1.1 = .inr u ∧
      ((closedExec φ ψ F).state ((s₀, (s₀', e₀)), .agent) n).1.1 =
        ((closedExec φ ψ F).state ((s₀, (s₀', e₀)), .agent) m).1.1 := by
  cases n with
  | zero => exact Coord.noConfusion h
  | succ m =>
    rw [Sys.state_succ] at h ⊢
    obtain ⟨hq, ⟨u, hu⟩, hs⟩ :=
      closed_step_exec φ (ψ.tensor (executor F).held) _
        (closed_firstFour φ (ψ.tensor (executor F).held) s₀ (s₀', e₀) m) h
    exact ⟨m, u, rfl, hq, hu, hs⟩

end Exchange

end Single

end AgentHarness
