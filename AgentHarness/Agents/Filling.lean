/-
# The governing system, the executors and the exchange, for several capabilities

Paper: Section 5.4 (the agent's governing system), Section 5.6 (filling the
universal harness socket) and Lemma D.1 for a family of capabilities.

The capabilities are indexed by a type `ι` with decidable equality, as in
`AgentHarness.Agents.Universal`.  Capability `k` has world-state set `W k` and
execution function `F k : W k × U k → W k × V k`.
-/
import Mathlib.Logic.Function.Basic
import AgentHarness.Agents.Universal
import AgentHarness.Agents.Single

universe u

namespace AgentHarness

namespace Universal

open Poly Lens Sys Chat

variable {ι : Type u} {T : Type u} {U V W : ι → Type u}

/-! ## The agent's governing system (Section 5.4) -/

/-- The agent's actions `T + Σ_k U_k`: a message or a call of a capability.
These are the positions of `p_agent^n`. -/
abbrev Act (T : Type u) (U : ι → Type u) : Type u :=
  T ⊕ (Σ k, U k)

/-- The completed pairs `T T + Σ_k U_k V_k`: a message exchange, or a call of
capability `k` with its result. -/
abbrev Pair (T : Type u) (U V : ι → Type u) : Type u :=
  (T × T) ⊕ (Σ k, U k × V k)

/-- The extended history set `H_agent^n = (T T + Σ_k U_k V_k)*`. -/
abbrev History (T : Type u) (U V : ι → Type u) : Type u :=
  List (Pair T U V)

/-- The pair completed when the input `d` answers the action `a`:
`ȷ_message(t, x)` or `ȷ_{call,k}(u, v)`. -/
def complete : (a : Act T U) → (pAgent T U V).dir a → Pair T U V
  | .inl t, x => .inl (t, x)
  | .inr ⟨k, u⟩, v => .inr ⟨k, (u, v)⟩

/-- The agent's governing system `φ_agent^n` of a next-action function
`M_agent^n`.  A state pairs the history with the next action; the readout
exposes that action; the update appends the completed pair and computes the
next action. -/
def agent (M : History T U V → Pair T U V → Act T U) :
    Sys (History T U V × Act T U) (pAgent T U V) :=
  Sys.mk' (p := pAgent T U V) (fun s => s.2)
    (fun s d => (s.1 ++ [complete s.2 d], M s.1 (complete s.2 d)))

/-- The initial state `((), ι_T(t⁰))` of the governing system. -/
def agentInit (t₀ : T) : History T U V × Act T U :=
  ([], .inl t₀)

theorem agent_update_message (M : History T U V → Pair T U V → Act T U) (h : History T U V)
    (t x : T) :
    (agent M).update (h, .inl t) x = (h ++ [.inl (t, x)], M h (.inl (t, x))) := rfl

theorem agent_update_call (M : History T U V → Pair T U V → Act T U) (h : History T U V)
    (k : ι) (u : U k) (v : V k) :
    (agent M).update (h, .inr ⟨k, u⟩) v =
      (h ++ [.inr ⟨k, (u, v)⟩], M h (.inr ⟨k, (u, v)⟩)) := rfl

/-- Every input of the governing system extends the history. -/
theorem agent_update_history (M : History T U V → Pair T U V → Act T U)
    (s : History T U V × Act T U) (d : (pAgent T U V).dir ((agent M).readout s)) :
    s.1 <+: ((agent M).update s d).1 :=
  ⟨[complete s.2 d], rfl⟩

/-! ## The executors side by side (Section 5.6) -/

/-- The held executors side by side,
`φ̄_exec^n(F) = ⊠_k φ̄_{exec,k}(F_k)`, on the product of their state sets. -/
def executors (F : ∀ k, W k × U k → W k × V k) : Sys (∀ k, W k × V k) (pExecHeld U V) :=
  Sys.pi fun k => (Single.executor (F k)).held

/-- Holding every executor leaves every executor state unchanged. -/
theorem executors_update_holdAll (F : ∀ k, W k × U k → W k × V k) (e : ∀ k, W k × V k) :
    (executors F).update e (holdAll U) = e := rfl

variable [DecidableEq ι]

theorem deliverAt_same (k : ι) (u : U k) : deliverAt U k u k = .inr u := by
  unfold deliverAt
  exact dif_pos rfl

theorem deliverAt_ne (k : ι) (u : U k) (j : ι) (h : k ≠ j) :
    deliverAt U k u j = .inl PUnit.unit := by
  unfold deliverAt
  exact dif_neg h

/-- Delivering the call `u` to executor `k` and holding the others executes
`u` in the world state of executor `k` and leaves the other executors
unchanged. -/
theorem executors_update_deliverAt (F : ∀ k, W k × U k → W k × V k) (e : ∀ k, W k × V k)
    (k : ι) (u : U k) :
    (executors F).update e (deliverAt U k u) = Function.update e k (F k ((e k).1, u)) := by
  funext j
  by_cases h : k = j
  · subst h
    have h1 : (executors F).update e (deliverAt U k u) k = F k ((e k).1, u) :=
      congrArg ((Single.executor (F k)).held.update (e k)) (deliverAt_same k u)
    have h2 : Function.update e k (F k ((e k).1, u)) k = F k ((e k).1, u) :=
      Function.update_self k _ e
    exact h1.trans h2.symm
  · have h1 : (executors F).update e (deliverAt U k u) j = e j :=
      congrArg ((Single.executor (F j)).held.update (e j)) (deliverAt_ne k u j h)
    have h2 : Function.update e k (F k ((e k).1, u)) j = e j :=
      Function.update_of_ne (Ne.symm h) _ e
    exact h1.trans h2.symm

/-! ## The wiring at the coordination states `exec_k` -/

/-- The input the wiring gives the agent from the coordination state `exec_k`:
the result `v` of executor `k` after a call of capability `k`, and `hold`
otherwise. -/
def resultDir (k : ι) (v : V k) : (a : Act T U) → PUnit.{u + 1} ⊕ (pAgent T U V).dir a
  | .inl _ => .inl PUnit.unit
  | .inr ⟨k', _⟩ => if h : k = k' then .inr (castResult V h v) else .inl PUnit.unit

theorem resultDir_same (k : ι) (u : U k) (v : V k) :
    resultDir (T := T) k v (.inr ⟨k, u⟩) = .inr v := by
  unfold resultDir
  exact dif_pos rfl

theorem route_exec_fst (x : T) (v : ∀ k, V k) (k : ι) (a : Act T U) :
    (route T U V x v (.exec k) a).1.1 = resultDir k (v k) a := by
  rcases a with t | ⟨k', u⟩
  · rfl
  · by_cases h : k = k'
    · simp [route, resultDir, h]
    · simp [route, resultDir, h]

/-- From the coordination state `exec_k`, the wiring holds the human and every
executor. -/
theorem route_exec_rest (x : T) (v : ∀ k, V k) (k : ι) (a : Act T U) :
    (route T U V x v (.exec k) a).1.2 = (.inl PUnit.unit, holdAll U) := by
  rcases a with t | ⟨k', u⟩
  · rfl
  · by_cases h : k = k'
    · simp [route, h]
    · simp [route, h]

/-- Only the second case of the wiring delivers to executor `j`, and only when
the call is of capability `j`: in every other case executor `j` is held. -/
theorem route_holds_exec (x : T) (v : ∀ k, V k) (q : Coord ι) (a : Act T U) (j : ι)
    (h : ¬ (q = .agent ∧ ∃ u, a = .inr ⟨j, u⟩)) :
    (route T U V x v q a).1.2.2 j = .inl PUnit.unit := by
  rcases q with _ | _ | k
  · rcases a with t | ⟨k, u⟩
    · rfl
    · have hk : k ≠ j := by
        rintro rfl
        exact h ⟨rfl, u, rfl⟩
      exact deliverAt_ne k u j hk
  · rcases a with t | ⟨k', u⟩ <;> rfl
  · exact congrFun (congrArg Prod.snd (route_exec_rest x v k a)) j

/-! ## The closed system with stateful executors -/

section Exchange

variable {S S' : Type u}

/-- The agent's next state: its held system updated by the wiring's input. -/
theorem closed_step_agent (φ : Sys S (pAgent T U V))
    (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s : S) (s' : S') (q : Coord ι) :
    ((closed φ ψ).step ((s, s'), q)).1.1 =
      φ.held.update s (route T U V (humanOut ψ s') (execOut ψ s') q (φ.readout s)).1.1 := rfl

/-- The next state of the system filling the human and executor sockets. -/
theorem closed_step_rest (φ : Sys S (pAgent T U V))
    (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (s : S) (s' : S') (q : Coord ι) :
    ((closed φ ψ).step ((s, s'), q)).1.2 =
      ψ.update s' (route T U V (humanOut ψ s') (execOut ψ s') q (φ.readout s)).1.2 := rfl

/-- On every tick, the agent's state is either unchanged or updated by one
input of its own system. -/
theorem closed_step_agent_cases (φ : Sys S (pAgent T U V))
    (ψ : Sys S' (pChatHeld T ⊗ pExecHeld U V)) (st : (S × S') × Coord ι) :
    ((closed φ ψ).step st).1.1 = st.1.1 ∨
      ∃ d, ((closed φ ψ).step st).1.1 = φ.update st.1.1 d := by
  obtain ⟨⟨s, s'⟩, q⟩ := st
  have key : ∀ D : PUnit.{u + 1} ⊕ (pAgent T U V).dir (φ.readout s),
      φ.held.update s D = s ∨ ∃ d, φ.held.update s D = φ.update s d := by
    rintro (_ | d)
    · exact Or.inl rfl
    · exact Or.inr ⟨d, rfl⟩
  exact key _

/-- The agent's state after the wiring's input from the coordination state
`exec_k`, when executor `k` shows the result `v`. -/
def recv (φ : Sys S (pAgent T U V)) (s : S) (k : ι) (v : V k) : S :=
  φ.held.update s (resultDir k v (φ.readout s))

/-- When the agent's output at `s` is the call `u` of capability `k`,
`recv φ s k v` is the update `u(s, v)` of `φ` by the result `v`. -/
theorem recv_eq (φ : Sys S (pAgent T U V)) (s : S) (k : ι) (u : U k) (v : V k)
    (h : φ.readout s = .inr ⟨k, u⟩) : recv φ s k v = φ.updateAt s h v := by
  have key : ∀ (a : Act T U) (f : (pAgent T U V).dir a → S) (h : a = .inr ⟨k, u⟩),
      Sum.elim (fun _ : PUnit.{u + 1} => s) f (resultDir k v a) =
        f (cast (congrArg (pAgent T U V).dir h.symm) v) := by
    rintro a f rfl
    exact congrArg (Sum.elim (fun _ : PUnit.{u + 1} => s) f) (resultDir_same k u v)
  exact key (φ.readout s) (φ.update s) h

/-- The closed system
`(χ_hold(φ) ⊠ ψ ⊠ φ̄_exec^n(F)) ▷ χ_univ^n(U, V) : y ⇝ y`: a system `φ`
behind a hold extension in the agent socket, any system `ψ` over the held chat
interface in the human socket, and the held stateful executors of `F`.  A
state is `((s, (s', e)), q)`, where `e k = (w_k, v_k)` is the state of
executor `k`. -/
def closedExec (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T))
    (F : ∀ k, W k × U k → W k × V k) :
    Sys ((S × (S' × ∀ k, W k × V k)) × Coord ι) Poly.y :=
  closed φ (ψ.tensor (executors F))

variable (φ : Sys S (pAgent T U V)) (ψ : Sys S' (pChatHeld T))
  (F : ∀ k, W k × U k → W k × V k)

/-- **The exchange, first tick** (Lemma D.1 for a family of capabilities).  A
tick that starts in the coordination state `agent` with the agent showing the
call `u` of capability `k` leaves the agent's state unchanged, executes `u` in
the world state of executor `k`, leaves the other executors unchanged, and sets
the coordination state to `exec_k`. -/
theorem closedExec_step_call (s : S) (s' : S') (e : ∀ k, W k × V k) (k : ι) (u : U k)
    (h : φ.readout s = .inr ⟨k, u⟩) :
    (closedExec φ ψ F).step ((s, (s', e)), .agent) =
      ((s, (ψ.update s' (.inl PUnit.unit), Function.update e k (F k ((e k).1, u)))),
        .exec k) := by
  have h1 : ((closedExec φ ψ F).step ((s, (s', e)), .agent)).1.1 = s :=
    closed_step_agent_of_hold φ (ψ.tensor (executors F)) s (s', e) .agent
      (route_agent_fst _ _ _)
  have h2 : ((closedExec φ ψ F).step ((s, (s', e)), .agent)).1.2 =
      (ψ.update s' (.inl PUnit.unit), Function.update e k (F k ((e k).1, u))) := by
    have key := closed_step_rest φ (ψ.tensor (executors F)) s (s', e) .agent
    rw [h] at key
    exact key.trans (Prod.ext rfl (executors_update_deliverAt F e k u))
  have h3 : ((closedExec φ ψ F).step ((s, (s', e)), .agent)).2 = .exec k := by
    have key := closed_step_coord φ (ψ.tensor (executors F)) s (s', e) .agent
    rw [h] at key
    exact key
  exact Prod.ext (Prod.ext h1 h2) h3

/-- **The exchange, second tick** (Lemma D.1 for a family of capabilities).  A
tick that starts in the coordination state `exec_k` with the agent still
showing the call `u` of capability `k` delivers the result of executor `k` to
the agent, whose state becomes `u(s, v)`, holds every executor, and sets the
coordination state to `agent`. -/
theorem closedExec_step_result (s : S) (s' : S') (e : ∀ k, W k × V k) (k : ι) (u : U k)
    (h : φ.readout s = .inr ⟨k, u⟩) :
    (closedExec φ ψ F).step ((s, (s', e)), .exec k) =
      ((φ.updateAt s h (e k).2, (ψ.update s' (.inl PUnit.unit), e)), .agent) := by
  have h1 : ((closedExec φ ψ F).step ((s, (s', e)), .exec k)).1.1 =
      φ.updateAt s h (e k).2 := by
    have key := closed_step_agent φ (ψ.tensor (executors F)) s (s', e) (.exec k)
    rw [route_exec_fst] at key
    exact key.trans (recv_eq φ s k u (e k).2 h)
  have h2 : ((closedExec φ ψ F).step ((s, (s', e)), .exec k)).1.2 =
      (ψ.update s' (.inl PUnit.unit), e) := by
    have key := closed_step_rest φ (ψ.tensor (executors F)) s (s', e) (.exec k)
    rw [route_exec_rest] at key
    exact key
  have h3 : ((closedExec φ ψ F).step ((s, (s', e)), .exec k)).2 = .agent := by
    have key := closed_step_coord φ (ψ.tensor (executors F)) s (s', e) (.exec k)
    rw [h] at key
    exact key.trans (route_exec_inr _ _ k u)
  exact Prod.ext (Prod.ext h1 h2) h3

/-- **The exchange** (Lemma D.1 for a family of capabilities): the two ticks
together.  The call `u` of capability `k` is executed once, in the current
world state of executor `k`, and its result is returned to the agent before
the agent's next output is routed. -/
theorem closedExec_exchange (s : S) (s' : S') (e : ∀ k, W k × V k) (k : ι) (u : U k)
    (h : φ.readout s = .inr ⟨k, u⟩) :
    (closedExec φ ψ F).step ((closedExec φ ψ F).step ((s, (s', e)), .agent)) =
      ((φ.updateAt s h (F k ((e k).1, u)).2,
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e k (F k ((e k).1, u)))),
        .agent) := by
  rw [closedExec_step_call φ ψ F s s' e k u h, closedExec_step_result φ ψ F s _ _ k u h,
    Function.update_self]

/-- **An executor runs only on a call of its capability** (Lemma D.1 for a
family of capabilities).  On every tick that does not start in the
coordination state `agent` with a call of capability `j`, the state of
executor `j` is unchanged. -/
theorem closedExec_step_exec_unchanged (s : S) (s' : S') (e : ∀ k, W k × V k) (q : Coord ι)
    (j : ι) (h : ¬ (q = .agent ∧ ∃ u, φ.readout s = .inr ⟨j, u⟩)) :
    ((closedExec φ ψ F).step ((s, (s', e)), q)).1.2.2 j = e j := by
  have key : ((closedExec φ ψ F).step ((s, (s', e)), q)).1.2.2 j =
      (Single.executor (F j)).held.update (e j)
        ((route T U V (humanOut (ψ.tensor (executors F)) (s', e))
          (execOut (ψ.tensor (executors F)) (s', e)) q (φ.readout s)).1.2.2 j) := rfl
  rw [route_holds_exec (T := T) (U := U) (V := V) (humanOut (ψ.tensor (executors F)) (s', e))
    (execOut (ψ.tensor (executors F)) (s', e)) q (φ.readout s) j h] at key
  exact key

end Exchange

/-! ## The assembled system (Section 5.6) -/

section Assembled

variable {S' : Type u} (M : History T U V → Pair T U V → Act T U)
  (ψ : Sys S' (pChatHeld T)) (F : ∀ k, W k × U k → W k × V k)

/-- The assembled system
`Φ_univ^n(F) = (φ̄_agent^n ⊠ ψ ⊠ φ̄_exec^n(F)) ▷ χ_univ^n(U, V)`, with the
governing system of `M` in the agent socket.  Any system `ψ` over the held
chat interface fills the human socket. -/
def assembled :
    Sys (((History T U V × Act T U) × (S' × ∀ k, W k × V k)) × Coord ι) Poly.y :=
  closedExec (agent M) ψ F

/-- **A call and its result enter the history.**  When the governing system
issues the call `u` of capability `k` from the coordination state `agent`, two
ticks later its history ends with the pair `ȷ_{call,k}(u, v)`, where `v` is the
result of executing `u` in the world state of executor `k`. -/
theorem assembled_call_exchange (h : History T U V) (k : ι) (u : U k) (s' : S')
    (e : ∀ k, W k × V k) :
    (assembled M ψ F).step ((assembled M ψ F).step (((h, .inr ⟨k, u⟩), (s', e)), .agent)) =
      (((h ++ [.inr ⟨k, (u, (F k ((e k).1, u)).2)⟩],
            M h (.inr ⟨k, (u, (F k ((e k).1, u)).2)⟩)),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e k (F k ((e k).1, u)))),
        .agent) :=
  closedExec_exchange (agent M) ψ F (h, .inr ⟨k, u⟩) s' e k u rfl

/-- One tick of the assembled system extends the history or leaves it
unchanged. -/
theorem assembled_step_history
    (st : ((History T U V × Act T U) × (S' × ∀ k, W k × V k)) × Coord ι) :
    st.1.1.1 <+: ((assembled M ψ F).step st).1.1.1 := by
  rcases closed_step_agent_cases (agent M) (ψ.tensor (executors F)) st with h | ⟨d, h⟩
  · exact ⟨[], (List.append_nil _).trans (congrArg Prod.fst h).symm⟩
  · exact (agent_update_history M st.1.1 d).trans
      ⟨[], (List.append_nil _).trans (congrArg Prod.fst h).symm⟩

/-- **The history only grows.**  Along every run of the assembled system, the
history at a time is a prefix of the history at every later time. -/
theorem assembled_history_prefix
    (st₀ : ((History T U V × Act T U) × (S' × ∀ k, W k × V k)) × Coord ι) (m k : ℕ) :
    ((assembled M ψ F).state st₀ m).1.1.1 <+: ((assembled M ψ F).state st₀ (m + k)).1.1.1 := by
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    show _ <+: ((assembled M ψ F).state st₀ (m + k + 1)).1.1.1
    rw [Sys.state_succ]
    exact ih.trans (assembled_step_history M ψ F _)

end Assembled

end Universal

end AgentHarness
