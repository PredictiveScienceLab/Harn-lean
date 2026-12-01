/-
# The autoresearch protocol and the monotone-score guarantee

Paper: Section 7 (autoresearch in the Bash harness), Proposition 7.1 (monotone
current-best score) and Appendix D (the resolution contract and its
consequence).

The protocol is built from nine sets, collected in `Sets`.  The paper takes
`C_edit` to be the coproduct `Patch + StructuredEdit + B_edit`; the protocol
uses `C_edit` only as a set, so it is a field here.  The paper scores a report
in `ℝ≥0`; the guarantee uses only that scores are preordered, so the score
takes values in any preorder with a decidable strict order.
-/
import Mathlib.Order.Monotone.Defs
import AgentHarness.Agents.Single

universe u v

namespace AgentHarness

open CategoryTheory

namespace Autoresearch

open Poly Lens Sys Chat

/-! ## Capabilities, records and the next current best (Section 7.1) -/

/-- The sets from which the autoresearch protocol is built. -/
structure Sets : Type (u + 1) where
  /-- The set `T` of messages. -/
  T : Type u
  /-- The set `B` of Bash commands. -/
  B : Type u
  /-- The set `O` of Bash results. -/
  O : Type u
  /-- The set `C_edit` of edit calls. -/
  CEdit : Type u
  /-- The set `C_eval` of evaluation calls: the programs. -/
  CEval : Type u
  /-- The set `Fail_edit` of edit-failure reports. -/
  FailEdit : Type u
  /-- The set `Report` of evaluation reports. -/
  Report : Type u
  /-- The set `Fail_eval` of evaluation-failure reports. -/
  FailEval : Type u
  /-- The set `Fail_resolve` of resolution-failure reports. -/
  FailResolve : Type u

namespace Sets

variable (X : Sets.{u})

/-- Edit results `R_edit = C_eval + Fail_edit`, with tags `candidate` and
`editFailure`. -/
abbrev REdit : Type u := X.CEval ⊕ X.FailEdit

/-- Evaluation results `R_eval = Report + Fail_eval`, with tags `success` and
`evalFailure`. -/
abbrev REval : Type u := X.Report ⊕ X.FailEval

/-- Current-best pairs `J = C_eval × Report`: a program and its report. -/
abbrev Best : Type u := X.CEval × X.Report

/-- Trial results `Y = Fail_edit + C_eval × R_eval`, with tags `failed` and
`evaluated`. -/
abbrev Trial : Type u := X.FailEdit ⊕ (X.CEval × X.REval)

/-- Resolution results `R_resolve = 1 + Fail_resolve`, with tags `resolved` and
`resolutionFailure`. -/
abbrev RResolve : Type u := PUnit.{u + 1} ⊕ X.FailResolve

end Sets

/-- The decisions `D = {keep, discard}`. -/
inductive Decision : Type u
  | keep
  | discard

/-- A record `(j, δ, y, d)`: the current best at the start of a trial, the edit
that was attempted, the trial result, and the decision made on the trial.  The
set of records is the set `C_resolve` of resolution calls. -/
structure Record (X : Sets.{u}) : Type u where
  /-- The current best `j` at the start of the trial. -/
  best : X.Best
  /-- The edit `δ` that was attempted. -/
  edit : X.CEdit
  /-- The trial result `y`. -/
  result : X.Trial
  /-- The decision `d` made on the trial. -/
  decision : Decision.{u}

variable {X : Sets.{u}}

/-- The current best after a record is resolved: the evaluated program and its
report when the decision is `keep` and the trial evaluated successfully, and
the previous current best otherwise. -/
def Record.next (ℓ : Record X) : X.Best :=
  match ℓ.decision, ℓ.result with
  | .keep, .inr (x, .inl r) => (x, r)
  | _, _ => ℓ.best

theorem Record.next_keep_success (j : X.Best) (δ : X.CEdit) (x : X.CEval) (r : X.Report) :
    (Record.mk j δ (.inr (x, .inl r)) .keep : Record X).next = (x, r) := rfl

/-- A discarded trial leaves the current best unchanged. -/
theorem Record.next_of_discard (ℓ : Record X) (h : ℓ.decision = .discard) :
    ℓ.next = ℓ.best := by
  obtain ⟨j, δ, y, d⟩ := ℓ
  dsimp only at h
  subst h
  rcases y with f | ⟨x, r | g⟩ <;> rfl

/-- A trial whose edit failed leaves the current best unchanged. -/
theorem Record.next_of_failed (ℓ : Record X) (f : X.FailEdit) (h : ℓ.result = .inl f) :
    ℓ.next = ℓ.best := by
  obtain ⟨j, δ, y, d⟩ := ℓ
  dsimp only at h
  subst h
  cases d <;> rfl

/-- A trial whose evaluation failed leaves the current best unchanged. -/
theorem Record.next_of_evalFailure (ℓ : Record X) (x : X.CEval) (g : X.FailEval)
    (h : ℓ.result = .inr (x, .inr g)) : ℓ.next = ℓ.best := by
  obtain ⟨j, δ, y, d⟩ := ℓ
  dsimp only at h
  subst h
  cases d <;> rfl

/-! ## Interfaces and the translation lens (Section 7.2) -/

/-- The positions of the agent's internal interface: a message, an edit call,
an evaluation call or a resolution call. -/
abbrev Action (X : Sets.{u}) : Type u :=
  X.T ⊕ (X.CEdit ⊕ (X.CEval ⊕ Record X))

/-- The agent's internal interface
`p_research = T y^T + C_edit y^{R_edit} + C_eval y^{R_eval} + C_resolve y^{R_resolve}`. -/
def pResearch (X : Sets.{u}) : Poly.{u} :=
  pChat X.T +ₚ
    (monomial X.CEdit X.REdit +ₚ (monomial X.CEval X.REval +ₚ monomial (Record X) X.RResolve))

/-- The coding agent interface `p_code = T y^T + B y^O`, the agent's external
interface. -/
abbrev pCode (X : Sets.{u}) : Poly.{u} :=
  Single.pAgent X.T X.B X.O

/-- A `(B, O)`-compilation `τ_k : C_k y^{R_k} → B y^O` of each of the three
capabilities. -/
structure Compilations (X : Sets.{u}) : Type u where
  /-- The edit compilation `τ_edit`. -/
  edit : monomial X.CEdit X.REdit ⟶ monomial X.B X.O
  /-- The evaluation compilation `τ_eval`. -/
  eval : monomial X.CEval X.REval ⟶ monomial X.B X.O
  /-- The resolution compilation `τ_resolve`. -/
  resolve : monomial (Record X) X.RResolve ⟶ monomial X.B X.O

/-- The Bash command `τ_{resolve,1}(ℓ)` that enacts the record `ℓ`. -/
def Compilations.resolveCmd (τ : Compilations X) (ℓ : Record X) : X.B :=
  τ.resolve.fwd ℓ

/-- The resolution result `τ♯_{resolve,ℓ}(o)` parsed from the Bash result `o`. -/
def Compilations.parseResolve (τ : Compilations X) (ℓ : Record X) (o : X.O) : X.RResolve :=
  τ.resolve.bwd ℓ o

/-- The translation lens `ω_research : p_research → p_code`: the identity on
messages, and the compilation `τ_k` on each capability. -/
def omega (τ : Compilations X) : pResearch X ⟶ pCode X :=
  Lens.sum (𝟙 (pChat X.T)) (Lens.copair τ.edit (Lens.copair τ.eval τ.resolve))

/-! ## Histories and selection policies (Section 7.2) -/

/-- The history set `H_research = (C_resolve + T T)*` of resolution records and
completed message exchanges. -/
abbrev History (X : Sets.{u}) : Type u :=
  List (Record X ⊕ (X.T × X.T))

/-- A selection policy returns `keep` only for a successful evaluation. -/
def IsSelection (select : X.Best → X.Trial → Decision.{u}) : Prop :=
  ∀ j y, select j y = .keep → ∃ x r, y = .inr (x, .inl r)

section Strict

variable {α : Type v} [Preorder α] [DecidableRel (fun a b : α => a < b)]

/-- The strict-improvement policy `select_strict`: keep a candidate when its
evaluation succeeded with a score strictly below the score of the current
best. -/
def selectStrict (score : X.Report → α) (j : X.Best) : X.Trial → Decision.{u}
  | .inr (_, .inl r) => if score r < score j.2 then .keep else .discard
  | _ => .discard

variable (score : X.Report → α)

theorem selectStrict_success (j : X.Best) (x : X.CEval) (r : X.Report) :
    selectStrict score j (.inr (x, .inl r)) =
      if score r < score j.2 then .keep else .discard := rfl

theorem selectStrict_failed (j : X.Best) (f : X.FailEdit) :
    selectStrict score j (.inl f) = .discard := rfl

theorem selectStrict_evalFailure (j : X.Best) (x : X.CEval) (g : X.FailEval) :
    selectStrict score j (.inr (x, .inr g)) = .discard := rfl

/-- The strict-improvement policy is a selection policy. -/
theorem selectStrict_isSelection : IsSelection (selectStrict score) := by
  intro j y hk
  rcases y with f | ⟨x, r | g⟩
  · have hk' : (Decision.discard : Decision.{u}) = .keep := hk
    cases hk'
  · exact ⟨x, r, rfl⟩
  · have hk' : (Decision.discard : Decision.{u}) = .keep := hk
    cases hk'

/-- The decision of the record is the one the strict-improvement policy makes
on its current best and trial result. -/
def Record.Strict (ℓ : Record X) : Prop :=
  ℓ.decision = selectStrict score ℓ.best ℓ.result

variable {score}

/-- Under the strict-improvement policy, a record either keeps a candidate
whose score is strictly below the score of the current best, or discards the
trial and retains the current best. -/
theorem Record.Strict.cases {ℓ : Record X} (hℓ : ℓ.Strict score) :
    (ℓ.decision = .keep ∧ score ℓ.next.2 < score ℓ.best.2) ∨
      (ℓ.decision = .discard ∧ ℓ.next = ℓ.best) := by
  obtain ⟨j, δ, y, d⟩ := ℓ
  have hd : d = selectStrict score j y := hℓ
  subst hd
  rcases y with f | ⟨x, r | g⟩
  · exact Or.inr ⟨rfl, rfl⟩
  · by_cases hlt : score r < score j.2
    · have hk : selectStrict score j (.inr (x, .inl r)) = .keep :=
        (selectStrict_success score j x r).trans (if_pos hlt)
      refine Or.inl ⟨hk, ?_⟩
      show score (Record.next
        ⟨j, δ, .inr (x, .inl r), selectStrict score j (.inr (x, .inl r))⟩).2 < score j.2
      rw [hk]
      exact hlt
    · have hk : selectStrict score j (.inr (x, .inl r)) = .discard :=
        (selectStrict_success score j x r).trans (if_neg hlt)
      refine Or.inr ⟨hk, ?_⟩
      show Record.next
        ⟨j, δ, .inr (x, .inl r), selectStrict score j (.inr (x, .inl r))⟩ = j
      rw [hk]
      rfl
  · exact Or.inr ⟨rfl, rfl⟩

/-- **Monotone current-best score** (Proposition 7.1), for one record: the
score of the current best never increases. -/
theorem Record.Strict.score_next_le {ℓ : Record X} (hℓ : ℓ.Strict score) :
    score ℓ.next.2 ≤ score ℓ.best.2 := by
  rcases hℓ.cases with ⟨-, hlt⟩ | ⟨-, heq⟩
  · exact le_of_lt hlt
  · rw [heq]

/-- **Monotone current-best score** (Proposition 7.1), for one record: the
score decreases strictly when a candidate is kept. -/
theorem Record.Strict.score_next_lt {ℓ : Record X} (hℓ : ℓ.Strict score)
    (hk : ℓ.decision = .keep) : score ℓ.next.2 < score ℓ.best.2 := by
  rcases hℓ.cases with ⟨-, hlt⟩ | ⟨hd, -⟩
  · exact hlt
  · rw [hk] at hd
    cases hd

/-- **Monotone current-best score** (Proposition 7.1), for one record: the
score decreases strictly exactly when a candidate is kept. -/
theorem Record.Strict.score_next_lt_iff {ℓ : Record X} (hℓ : ℓ.Strict score) :
    score ℓ.next.2 < score ℓ.best.2 ↔ ℓ.decision = .keep := by
  refine ⟨fun hlt => ?_, hℓ.score_next_lt⟩
  rcases hℓ.cases with ⟨hk, -⟩ | ⟨-, heq⟩
  · exact hk
  · rw [heq] at hlt
    exact absurd hlt (lt_irrefl _)

end Strict

/-! ## The protocol system (Section 7.3) -/

/-- The state set `S_research`, with tags `edit`, `message`, `eval` and
`resolve`.  A state caches the action the protocol issues next. -/
inductive State (X : Sets.{u}) : Type u
  /-- `(edit, j, h, δ)`: the edit `δ` is issued next. -/
  | edit (j : X.Best) (h : History X) (δ : X.CEdit)
  /-- `(message, j, h, t)`: the message `t` is sent next. -/
  | message (j : X.Best) (h : History X) (t : X.T)
  /-- `(eval, j, h, δ, x)`: the candidate `x` returned by the edit `δ` is
  evaluated next. -/
  | eval (j : X.Best) (h : History X) (δ : X.CEdit) (x : X.CEval)
  /-- `(resolve, h, ℓ)`: the record `ℓ` is resolved next. -/
  | resolve (h : History X) (ℓ : Record X)

/-- The state `(j, h, a)` for an output `a ∈ C_edit + T` of the next-action
function: `(edit, j, h, δ)` or `(message, j, h, t)`. -/
def State.ofAction (j : X.Best) (h : History X) : X.CEdit ⊕ X.T → State X
  | .inl δ => .edit j h δ
  | .inr t => .message j h t

/-- The current best held in a state of the protocol system.  At a
`resolve`-tagged state it is the current best the record started from. -/
def State.best : State X → X.Best
  | .edit j _ _ => j
  | .message j _ _ => j
  | .eval j _ _ _ => j
  | .resolve _ ℓ => ℓ.best

@[simp] theorem State.best_ofAction (j : X.Best) (h : History X) (a : X.CEdit ⊕ X.T) :
    (State.ofAction j h a).best = j := by
  cases a <;> rfl

/-- The record `record_fail(j, δ, f)` of a trial whose edit failed. -/
def recordFail (j : X.Best) (δ : X.CEdit) (f : X.FailEdit) : Record X :=
  ⟨j, δ, .inl f, .discard⟩

/-- The record `record_eval(j, δ, x, z)` of an evaluated trial, with the
decision of the selection policy. -/
def recordEval (select : X.Best → X.Trial → Decision.{u}) (j : X.Best) (δ : X.CEdit)
    (x : X.CEval) (z : X.REval) : Record X :=
  ⟨j, δ, .inr (x, z), select j (.inr (x, z))⟩

/-- The readout `r_research`: the cached action. -/
def readout : State X → Action X
  | .edit _ _ δ => .inr (.inl δ)
  | .message _ _ t => .inl t
  | .eval _ _ _ x => .inr (.inr (.inl x))
  | .resolve _ ℓ => .inr (.inr (.inr ℓ))

section Update

variable (select : X.Best → X.Trial → Decision.{u})
  (M : X.Best → History X → X.CEdit ⊕ X.T)

/-- The update at `(edit, j, h, δ)`: a candidate is evaluated next, and an edit
failure is recorded and resolved next. -/
def afterEdit (j : X.Best) (h : History X) (δ : X.CEdit) : X.REdit → State X
  | .inl x => .eval j h δ x
  | .inr f => .resolve h (recordFail j δ f)

/-- The update at `(message, j, h, t)`: the exchange `(t, t')` is appended to
the history and the next-action function chooses the next action. -/
def afterMessage (j : X.Best) (h : History X) (t t' : X.T) : State X :=
  .ofAction j (h ++ [.inr (t, t')]) (M j (h ++ [.inr (t, t')]))

/-- The update at `(eval, j, h, δ, x)`: the evaluated trial is recorded, with
the decision of the selection policy, and resolved next. -/
def afterEval (j : X.Best) (h : History X) (δ : X.CEdit) (x : X.CEval) (z : X.REval) :
    State X :=
  .resolve h (recordEval select j δ x z)

/-- The update at `(resolve, h, ℓ)`: after a successful resolution the current
best becomes `next(ℓ)`, the record is appended to the history and the
next-action function chooses the next action; a failed resolution is retried
with the same record. -/
def afterResolve (h : History X) (ℓ : Record X) : X.RResolve → State X
  | .inl _ => .ofAction ℓ.next (h ++ [.inl ℓ]) (M ℓ.next (h ++ [.inl ℓ]))
  | .inr _ => .resolve h ℓ

/-- The update `u_research`. -/
def update : (s : State X) → (pResearch X).dir (readout s) → State X
  | .edit j h δ => afterEdit j h δ
  | .message j h t => afterMessage M j h t
  | .eval j h δ x => afterEval select j h δ x
  | .resolve h ℓ => afterResolve M h ℓ

/-- The protocol system `φ_research : S_research y^{S_research} → p_research`. -/
def protocol : Sys (State X) (pResearch X) :=
  Sys.mk' (p := pResearch X) readout (update select M)

/-- The `p_code`-system `ψ_research = φ_research ⨟ ω_research`. -/
def coded (τ : Compilations X) : Sys (State X) (pCode X) :=
  protocol select M ≫ omega τ

/-- The initial state `(j⁰, (), M(j⁰, ()))` of the protocol system. -/
def init (j₀ : X.Best) : State X :=
  .ofAction j₀ [] (M j₀ [])

/-! ### How one input changes the current best -/

theorem best_afterEdit (j : X.Best) (h : History X) (δ : X.CEdit) (r : X.REdit) :
    (afterEdit j h δ r).best = j := by
  cases r <;> rfl

theorem best_afterMessage (j : X.Best) (h : History X) (t t' : X.T) :
    (afterMessage M j h t t').best = j :=
  State.best_ofAction _ _ _

theorem best_afterEval (j : X.Best) (h : History X) (δ : X.CEdit) (x : X.CEval) (z : X.REval) :
    (afterEval select j h δ x z).best = j := rfl

theorem afterResolve_resolved (h : History X) (ℓ : Record X) :
    afterResolve M h ℓ (.inl PUnit.unit) =
      .ofAction ℓ.next (h ++ [.inl ℓ]) (M ℓ.next (h ++ [.inl ℓ])) := rfl

theorem afterResolve_failure (h : History X) (ℓ : Record X) (g : X.FailResolve) :
    afterResolve M h ℓ (.inr g) = .resolve h ℓ := rfl

theorem best_afterResolve (h : History X) (ℓ : Record X) (r : X.RResolve) :
    (afterResolve M h ℓ r).best = ℓ.best ∨ (afterResolve M h ℓ r).best = ℓ.next := by
  rcases r with _ | g
  · exact Or.inr (State.best_ofAction _ _ _)
  · exact Or.inl rfl

/-- One input of the protocol system changes the current best only at a
`resolve`-tagged state, where the new current best is `next(ℓ)`.  This holds
for every selection policy and every next-action function. -/
theorem best_update (s : State X) (d : (pResearch X).dir (readout s)) :
    (update select M s d).best = s.best ∨
      ∃ h ℓ, s = .resolve h ℓ ∧ (update select M s d).best = ℓ.next := by
  cases s with
  | edit j h δ => exact Or.inl (best_afterEdit j h δ d)
  | message j h t => exact Or.inl (best_afterMessage M j h t d)
  | eval j h δ x => exact Or.inl (best_afterEval select j h δ x d)
  | resolve h ℓ =>
    rcases best_afterResolve M h ℓ d with hb | hb
    · exact Or.inl hb
    · exact Or.inr ⟨h, ℓ, rfl, hb⟩

/-- Every input of `ψ_research` acts on the state as an input of the protocol
system: the translation lens parses it first. -/
theorem coded_update (τ : Compilations X) (s : State X)
    (d : (pCode X).dir ((coded select M τ).readout s)) :
    (coded select M τ).update s d = update select M s ((omega τ).bwd (readout s) d) := rfl

/-- At a `resolve`-tagged state, the output of `ψ_research` is the Bash command
`τ_{resolve,1}(ℓ)`. -/
theorem coded_readout_resolve (τ : Compilations X) (h : History X) (ℓ : Record X) :
    (coded select M τ).readout (.resolve h ℓ) = .inr (τ.resolveCmd ℓ) := rfl

/-- At a `message`-tagged state, the output of `ψ_research` is the message. -/
theorem coded_readout_message (τ : Compilations X) (j : X.Best) (h : History X) (t : X.T) :
    (coded select M τ).readout (.message j h t) = .inl t := rfl

end Update

/-! ## Proposition 7.1 for the protocol system -/

section Monotone

variable {α : Type v} [Preorder α] [DecidableRel (fun a b : α => a < b)]
  (score : X.Report → α) (M : X.Best → History X → X.CEdit ⊕ X.T)

theorem recordFail_strict (j : X.Best) (δ : X.CEdit) (f : X.FailEdit) :
    (recordFail j δ f).Strict score := rfl

theorem recordEval_strict (j : X.Best) (δ : X.CEdit) (x : X.CEval) (z : X.REval) :
    (recordEval (selectStrict score) j δ x z).Strict score := rfl

/-- **Monotone current-best score** (Proposition 7.1): resolving
`record_fail(j, δ, f)` leaves the current best unchanged. -/
theorem next_recordFail (j : X.Best) (δ : X.CEdit) (f : X.FailEdit) :
    (recordFail j δ f).next = j := rfl

/-- **Monotone current-best score** (Proposition 7.1): after an evaluated
trial, the score of the current best never increases. -/
theorem score_next_recordEval_le (j : X.Best) (δ : X.CEdit) (x : X.CEval) (z : X.REval) :
    score (recordEval (selectStrict score) j δ x z).next.2 ≤ score j.2 :=
  (recordEval_strict score j δ x z).score_next_le

/-- **Monotone current-best score** (Proposition 7.1): a failed evaluation
leaves the current best unchanged, under every selection function. -/
theorem next_recordEval_evalFailure (select : X.Best → X.Trial → Decision.{u}) (j : X.Best)
    (δ : X.CEdit) (x : X.CEval) (g : X.FailEval) :
    (recordEval select j δ x (.inr g)).next = j :=
  Record.next_of_evalFailure _ x g rfl

/-- **Monotone current-best score** (Proposition 7.1): a successful report
whose score is not strictly below the score of the current best leaves the
current best unchanged. -/
theorem next_recordEval_of_not_lt (j : X.Best) (δ : X.CEdit) (x : X.CEval) (r : X.Report)
    (h : ¬ score r < score j.2) :
    (recordEval (selectStrict score) j δ x (.inl r)).next = j :=
  Record.next_of_discard _ ((selectStrict_success score j x r).trans (if_neg h))

/-- **Monotone current-best score** (Proposition 7.1): a successful report
with a strictly lower score is kept, and the candidate with its report becomes
the current best. -/
theorem next_recordEval_of_lt (j : X.Best) (δ : X.CEdit) (x : X.CEval) (r : X.Report)
    (h : score r < score j.2) :
    (recordEval (selectStrict score) j δ x (.inl r)).next = (x, r) := by
  have hk : selectStrict score j (.inr (x, .inl r)) = .keep :=
    (selectStrict_success score j x r).trans (if_pos h)
  show Record.next ⟨j, δ, .inr (x, .inl r), selectStrict score j (.inr (x, .inl r))⟩ = (x, r)
  rw [hk]
  rfl

/-- The record of a `resolve`-tagged state carries the decision of the
strict-improvement policy.  This is the invariant of the protocol system on
which Proposition 7.1 rests. -/
def State.Strict : State X → Prop
  | .resolve _ ℓ => ℓ.Strict score
  | _ => True

theorem State.strict_ofAction (j : X.Best) (h : History X) (a : X.CEdit ⊕ X.T) :
    (State.ofAction j h a).Strict score := by
  cases a <;> exact trivial

/-- The initial state of the protocol system satisfies the invariant. -/
theorem init_strict (j₀ : X.Best) : (init M j₀).Strict score :=
  State.strict_ofAction score _ _ _

/-- Every input of the protocol system preserves the invariant. -/
theorem strict_update (s : State X) (hs : s.Strict score)
    (d : (pResearch X).dir (readout s)) :
    (update (selectStrict score) M s d).Strict score := by
  cases s with
  | edit j h δ =>
    have key : ∀ r : X.REdit, (afterEdit j h δ r).Strict score := by
      rintro (x | f)
      · exact trivial
      · exact recordFail_strict score j δ f
    exact key d
  | message j h t => exact State.strict_ofAction score _ _ _
  | eval j h δ x => exact recordEval_strict score j δ x d
  | resolve h ℓ =>
    have key : ∀ r : X.RResolve, (afterResolve M h ℓ r).Strict score := by
      rintro (_ | g)
      · exact State.strict_ofAction score _ _ _
      · exact hs
    exact key d

/-- **Monotone current-best score** (Proposition 7.1), for the protocol
system: under the strict-improvement policy, no input increases the score of
the current best. -/
theorem score_best_update_le (s : State X) (hs : s.Strict score)
    (d : (pResearch X).dir (readout s)) :
    score (update (selectStrict score) M s d).best.2 ≤ score s.best.2 := by
  rcases best_update (selectStrict score) M s d with hb | ⟨h, ℓ, rfl, hb⟩
  · exact le_of_eq (congrArg (fun b : X.Best => score b.2) hb)
  · exact (le_of_eq (congrArg (fun b : X.Best => score b.2) hb)).trans
      (Record.Strict.score_next_le hs)

end Monotone

/-! ## The autoresearch harness and the assembled system (Section 7.3) -/

section Harness

variable (select : X.Best → X.Trial → Decision.{u})
  (M : X.Best → History X → X.CEdit ⊕ X.T) (τ : Compilations X)

/-- A representative of the autoresearch harness
`χ_research = (ψ̄_research ⊠ id) ▷ χ_bash : p̄_chat ⊗ p̄_bash ⇝ y`, with
coordination-state set `S_research × Q_univ`: the hold extension of
`ψ_research` fills the agent socket of the Bash harness. -/
def harness :
    Harness (Poly.tensor (pChatHeld X.T) (Single.pExecHeld X.B X.O))
      (State X × Single.Coord.{u}) Poly.y :=
  Harness.fillLeft (Single.harness X.T X.B X.O) (coded select M τ).held

open CategoryTheory MonoidalCategory in
/-- `harness` represents the hierarchical insertion
`(χ_hold(ψ_research) ⊠ id) ▷ χ_bash` in `Harn`, with the identification
`y ⊗ p̄_chat ⊗ p̄_bash ≅ p̄_chat ⊗ p̄_bash` made explicit. -/
theorem harness_harn :
    (λ_ (Harn.of (Poly.tensor (pChatHeld X.T) (Single.pExecHeld X.B X.O)))).inv ≫
        Harn.insert
          (Harn.hold (Harn.ofSys (coded select M τ)) :
            𝟙_ Harn.{u} ⟶ Harn.of (Single.pAgentHeld X.T X.B X.O))
          (HarnClass.mk (Single.harness X.T X.B X.O) :
            MonoidalCategory.tensorObj (Harn.of (Single.pAgentHeld X.T X.B X.O))
              (Harn.of (Poly.tensor (pChatHeld X.T) (Single.pExecHeld X.B X.O))) ⟶
              𝟙_ Harn.{u}) =
      (HarnClass.mk (harness select M τ) :
        Harn.of (Poly.tensor (pChatHeld X.T) (Single.pExecHeld X.B X.O)) ⟶ 𝟙_ Harn.{u}) := by
  rw [Harn.hold_ofSys]
  exact Harn.leftUnitor_inv_comp_insert_ofSys
    (p₁ := Harn.of (Single.pAgentHeld X.T X.B X.O))
    (p₂ := Harn.of (Poly.tensor (pChatHeld X.T) (Single.pExecHeld X.B X.O)))
    (q := 𝟙_ Harn.{u}) (coded select M τ).held (Single.harness X.T X.B X.O)

variable {S' W : Type u}

/-- The assembled system `Φ_research` in its second form,
`(ψ̄_research ⊠ ψ ⊠ φ̄_bash(F)) ▷ χ_bash : y ⇝ y`: the closed system of
Lemma D.1 with `ψ_research` in the agent socket.  Any system `ψ` over the held
chat interface fills the human socket.  A state is `((s, (s', (w, o))), q)`. -/
def assembled (ψ : Sys S' (pChatHeld X.T)) (F : W × X.B → W × X.O) :
    Sys ((State X × (S' × (W × X.O))) × Single.Coord.{u}) Poly.y :=
  Single.closedExec (coded select M τ) ψ F

/-- The two forms of `Φ_research` agree: filling the component sockets of the
autoresearch harness gives the closed system of the Bash harness, up to the
regrouping of the state (Proposition C.1). -/
theorem harness_fill (ψ : Sys S' (pChatHeld X.T)) (F : W × X.B → W × X.O) :
    (harness select M τ).fill (ψ.tensor (Single.executor F).held) =
      Sys.relabel (Harness.fillLeftEquiv (State X) (S' × (W × X.O)) Single.Coord.{u})
        (assembled select M τ ψ F) := rfl

/-- In `Harn`, filling the two component sockets of the autoresearch harness
gives the class of the assembled system:
`(ψ ⊠ φ̄_bash(F)) ▷ χ_research = Φ_research : y ⇝ y`. -/
theorem assembled_harn (ψ : Sys S' (pChatHeld X.T)) (F : W × X.B → W × X.O) :
    (Harn.ofSys (ψ.tensor (Single.executor F).held)).comp (HarnClass.mk (harness select M τ)) =
      Harn.ofSys (assembled select M τ ψ F) :=
  (Harn.ofSys_comp _ _).trans
    (HarnClass.sound ⟨Harness.fillLeftEquiv (State X) (S' × (W × X.O)) Single.Coord.{u}, rfl⟩)

variable (ψ : Sys S' (pChatHeld X.T)) (F : W × X.B → W × X.O)

/-- On every tick of `Φ_research`, the state of the protocol system is either
unchanged or updated by one input of the protocol system. -/
theorem assembled_step_agent (st : (State X × (S' × (W × X.O))) × Single.Coord.{u}) :
    ((assembled select M τ ψ F).step st).1.1 = st.1.1 ∨
      ∃ d, ((assembled select M τ ψ F).step st).1.1 = update select M st.1.1 d := by
  rcases Single.closed_step_agent_cases (coded select M τ)
    (ψ.tensor (Single.executor F).held) st with h | ⟨d, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨(omega τ).bwd (readout st.1.1) d, h⟩

/-- On every tick of `Φ_research`, the current best changes only by the
resolution of the record `ℓ` of a `resolve`-tagged state, and then it becomes
`next(ℓ)`. -/
theorem assembled_step_best (st : (State X × (S' × (W × X.O))) × Single.Coord.{u}) :
    ((assembled select M τ ψ F).step st).1.1.best = st.1.1.best ∨
      ∃ h ℓ, st.1.1 = .resolve h ℓ ∧
        ((assembled select M τ ψ F).step st).1.1.best = ℓ.next := by
  rcases assembled_step_agent select M τ ψ F st with h | ⟨d, h⟩
  · exact Or.inl (congrArg State.best h)
  · rw [h]
    exact best_update select M st.1.1 d

end Harness

/-! ## Proposition 7.1 along every run -/

section Run

variable {α : Type v} [Preorder α] [DecidableRel (fun a b : α => a < b)]
  (score : X.Report → α) (M : X.Best → History X → X.CEdit ⊕ X.T) (τ : Compilations X)
  {S' W : Type u} (ψ : Sys S' (pChatHeld X.T)) (F : W × X.B → W × X.O)

/-- One tick of `Φ_research` preserves the invariant. -/
theorem assembled_step_strict (st : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (hs : st.1.1.Strict score) :
    ((assembled (selectStrict score) M τ ψ F).step st).1.1.Strict score := by
  rcases assembled_step_agent (selectStrict score) M τ ψ F st with h | ⟨d, h⟩
  · rw [h]
    exact hs
  · rw [h]
    exact strict_update score M st.1.1 hs d

/-- The invariant holds along every run of `Φ_research` that starts in a state
satisfying it. -/
theorem assembled_state_strict (st₀ : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (h₀ : st₀.1.1.Strict score) (n : ℕ) :
    ((assembled (selectStrict score) M τ ψ F).state st₀ n).1.1.Strict score := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [Sys.state_succ]
    exact assembled_step_strict score M τ ψ F _ ih

/-- **Monotone current-best score** (Proposition 7.1), for one tick of
`Φ_research`: the score of the current best does not increase. -/
theorem assembled_step_score_le (st : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (hs : st.1.1.Strict score) :
    score ((assembled (selectStrict score) M τ ψ F).step st).1.1.best.2 ≤
      score st.1.1.best.2 := by
  rcases assembled_step_agent (selectStrict score) M τ ψ F st with h | ⟨d, h⟩
  · rw [h]
  · rw [h]
    exact score_best_update_le score M st.1.1 hs d

/-- Over any number of ticks of `Φ_research`, the score of the current best
does not increase. -/
theorem assembled_score_add_le (st₀ : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (h₀ : st₀.1.1.Strict score) (m k : ℕ) :
    score ((assembled (selectStrict score) M τ ψ F).state st₀ (m + k)).1.1.best.2 ≤
      score ((assembled (selectStrict score) M τ ψ F).state st₀ m).1.1.best.2 := by
  induction k with
  | zero => exact le_refl _
  | succ k ih =>
    show score ((assembled (selectStrict score) M τ ψ F).state st₀ (m + k + 1)).1.1.best.2 ≤ _
    rw [Sys.state_succ]
    exact le_trans
      (assembled_step_score_le score M τ ψ F _
        (assembled_state_strict score M τ ψ F st₀ h₀ (m + k))) ih

/-- **Monotone current-best score** (Proposition 7.1).  Under the
strict-improvement policy, the score of the current best is a non-increasing
function of time along every run of `Φ_research`, for every next-action
function `M`, every execution function `F`, every system in the human socket
and every choice of the three compilations. -/
theorem assembled_score_antitone (st₀ : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (h₀ : st₀.1.1.Strict score) :
    Antitone fun n =>
      score ((assembled (selectStrict score) M τ ψ F).state st₀ n).1.1.best.2 := by
  intro m n hmn
  have h := assembled_score_add_le score M τ ψ F st₀ h₀ m (n - m)
  rw [Nat.add_sub_of_le hmn] at h
  exact h

/-- **Monotone current-best score** (Proposition 7.1), from the initial state
of Section 7.3: at every time, the score of the current best is at most the
score of the baseline. -/
theorem assembled_score_le_baseline (j₀ : X.Best) (s₀' : S') (e₀ : W × X.O) (n : ℕ) :
    score ((assembled (selectStrict score) M τ ψ F).state
        ((init M j₀, (s₀', e₀)), .agent) n).1.1.best.2 ≤ score j₀.2 := by
  have h := assembled_score_antitone score M τ ψ F ((init M j₀, (s₀', e₀)), .agent)
    (init_strict score M j₀) (Nat.zero_le n)
  have h0 : (init M j₀).best = j₀ := State.best_ofAction _ _ _
  exact le_trans h (le_of_eq (congrArg (fun b : X.Best => score b.2) h0))

end Run

/-! ## The resolution contract (Appendix D) -/

/-- The well-formed computer states `W_research ⊆ W`, with the functions
`program` and `ledger` that read `train.py` and `results.tsv` off them. -/
structure World (X : Sets.{u}) (W : Type u) where
  /-- Membership in `W_research`. -/
  WellFormed : W → Prop
  /-- The program in `train.py`. -/
  program : { w // WellFormed w } → X.CEval
  /-- The sequence of records in `results.tsv`. -/
  ledger : { w // WellFormed w } → List (Record X)

/-- The resolution contract, a hypothesis on the execution function, the
resolution compilation and the functions `program` and `ledger`: a successful
resolution leaves a well-formed computer state, installs the next program, and,
from a well-formed computer state, appends exactly one record. -/
def ResolutionContract {W : Type u} (τ : Compilations X) (F : W × X.B → W × X.O)
    (𝒲 : World X W) : Prop :=
  ∀ (w : W) (ℓ : Record X),
    τ.parseResolve ℓ (F (w, τ.resolveCmd ℓ)).2 = .inl PUnit.unit →
      ∃ hw' : 𝒲.WellFormed (F (w, τ.resolveCmd ℓ)).1,
        𝒲.program ⟨_, hw'⟩ = ℓ.next.1 ∧
          ∀ hw : 𝒲.WellFormed w, 𝒲.ledger ⟨_, hw'⟩ = 𝒲.ledger ⟨w, hw⟩ ++ [ℓ]

section Contract

variable (select : X.Best → X.Trial → Decision.{u})
  (M : X.Best → History X → X.CEdit ⊕ X.T) (τ : Compilations X)
  {S' W : Type u} (ψ : Sys S' (pChatHeld X.T)) (F : W × X.B → W × X.O) (𝒲 : World X W)

/-- **The resolution exchange.**  From the coordination state `agent` at a
`resolve`-tagged state, two ticks execute the Bash command of the record once,
in the current computer state `w`, and return its parsed result to the protocol
system (Lemma D.1 for `ψ_research`). -/
theorem assembled_resolve_exchange (h : History X) (ℓ : Record X) (s' : S') (e : W × X.O) :
    (assembled select M τ ψ F).step
        ((assembled select M τ ψ F).step ((.resolve h ℓ, (s', e)), .agent)) =
      ((afterResolve M h ℓ (τ.parseResolve ℓ (F (e.1, τ.resolveCmd ℓ)).2),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            F (e.1, τ.resolveCmd ℓ))),
        .agent) :=
  Single.closedExec_exchange (coded select M τ) ψ F (.resolve h ℓ) s' e (τ.resolveCmd ℓ) rfl

/-- After a successful resolution the protocol system holds the current best
`next(ℓ)`, the history extended by the record, and the next action. -/
theorem assembled_resolve_exchange_resolved (h : History X) (ℓ : Record X) (s' : S')
    (e : W × X.O) (hres : τ.parseResolve ℓ (F (e.1, τ.resolveCmd ℓ)).2 = .inl PUnit.unit) :
    (assembled select M τ ψ F).step
        ((assembled select M τ ψ F).step ((.resolve h ℓ, (s', e)), .agent)) =
      ((State.ofAction ℓ.next (h ++ [.inl ℓ]) (M ℓ.next (h ++ [.inl ℓ])),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            F (e.1, τ.resolveCmd ℓ))),
        .agent) := by
  rw [assembled_resolve_exchange, hres]
  rfl

/-- The computer state is well-formed and `train.py` holds the program of the
current best. -/
def Synced (st : (State X × (S' × (W × X.O))) × Single.Coord.{u}) : Prop :=
  ∃ hw : 𝒲.WellFormed st.1.2.2.1, 𝒲.program ⟨_, hw⟩ = st.1.1.best.1

variable {𝒲}

theorem Synced.of_eq {st st' : (State X × (S' × (W × X.O))) × Single.Coord.{u}}
    (hs : Synced 𝒲 st) (hw : st'.1.2.2.1 = st.1.2.2.1) (hb : st'.1.1.best = st.1.1.best) :
    Synced 𝒲 st' := by
  obtain ⟨⟨s, s', w, o⟩, q⟩ := st
  obtain ⟨⟨t, t', w', o'⟩, q'⟩ := st'
  dsimp only at hw hb
  subst hw
  obtain ⟨hwf, hp⟩ := hs
  exact ⟨hwf, hp.trans (congrArg Prod.fst hb.symm)⟩

/-- **After a successful resolution, `train.py` holds the program of the
current best** (Appendix D).  Under the resolution contract, the state reached
by the resolution exchange has a well-formed computer state whose program is
the program of the current best `next(ℓ)`. -/
theorem synced_after_resolution (hC : ResolutionContract τ F 𝒲) (h : History X)
    (ℓ : Record X) (s' : S') (e : W × X.O)
    (hres : τ.parseResolve ℓ (F (e.1, τ.resolveCmd ℓ)).2 = .inl PUnit.unit) :
    Synced 𝒲 ((assembled select M τ ψ F).step
      ((assembled select M τ ψ F).step ((.resolve h ℓ, (s', e)), .agent))) := by
  rw [assembled_resolve_exchange_resolved select M τ ψ F h ℓ s' e hres]
  obtain ⟨hw', hp, -⟩ := hC e.1 ℓ hres
  exact ⟨hw', hp.trans (congrArg Prod.fst (State.best_ofAction _ _ _).symm)⟩

/-- **A successful resolution appends exactly one record** (Appendix D).  Under
the resolution contract, from a well-formed computer state, the ledger after
the resolution exchange is the previous ledger followed by the record. -/
theorem ledger_after_resolution (hC : ResolutionContract τ F 𝒲) (h : History X)
    (ℓ : Record X) (s' : S') (e : W × X.O)
    (hres : τ.parseResolve ℓ (F (e.1, τ.resolveCmd ℓ)).2 = .inl PUnit.unit)
    (hw : 𝒲.WellFormed e.1) :
    ∃ hw' : 𝒲.WellFormed ((assembled select M τ ψ F).step
        ((assembled select M τ ψ F).step ((.resolve h ℓ, (s', e)), .agent))).1.2.2.1,
      𝒲.ledger ⟨_, hw'⟩ = 𝒲.ledger ⟨e.1, hw⟩ ++ [ℓ] := by
  rw [assembled_resolve_exchange_resolved select M τ ψ F h ℓ s' e hres]
  obtain ⟨hw', -, hl⟩ := hC e.1 ℓ hres
  exact ⟨hw', hl hw⟩

/-- A tick that starts with the protocol system at a `message`-tagged state
changes neither the computer state nor the current best. -/
theorem synced_step_message (st : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (hmsg : ∃ j h t, st.1.1 = .message j h t) (hs : Synced 𝒲 st) :
    Synced 𝒲 ((assembled select M τ ψ F).step st) := by
  obtain ⟨⟨s, s', e⟩, q⟩ := st
  obtain ⟨j, h, t, hst⟩ := hmsg
  dsimp only at hst
  subst hst
  have hexec : ((assembled select M τ ψ F).step ((.message j h t, (s', e)), q)).1.2.2 = e :=
    Single.closedExec_step_exec_unchanged (coded select M τ) ψ F (.message j h t) s' e q
      (by
        rintro ⟨-, u, hu⟩
        have hu' : (Sum.inl t : X.T ⊕ X.B) = .inr u := hu
        cases hu')
  have hbest : ((assembled select M τ ψ F).step ((.message j h t, (s', e)), q)).1.1.best = j := by
    rcases assembled_step_agent select M τ ψ F ((.message j h t, (s', e)), q) with hh | ⟨d, hh⟩
    · rw [hh]
      rfl
    · rw [hh]
      exact best_afterMessage M j h t d
  exact hs.of_eq (congrArg Prod.fst hexec) hbest

/-- **Until the next Bash command, `train.py` holds the program of the current
best** (Appendix D).  If `train.py` holds the program of the current best at
some state, as it does after a successful resolution, then it does so at every
later time up to and including the first time at which the protocol system
leaves its `message`-tagged states, which is when it issues its next Bash
command. -/
theorem synced_until_command (st₀ : (State X × (S' × (W × X.O))) × Single.Coord.{u})
    (hs : Synced 𝒲 st₀) (n : ℕ)
    (hmsg : ∀ m < n, ∃ j h t,
      ((assembled select M τ ψ F).state st₀ m).1.1 = .message j h t) :
    Synced 𝒲 ((assembled select M τ ψ F).state st₀ n) := by
  induction n with
  | zero => exact hs
  | succ n ih =>
    rw [Sys.state_succ]
    exact synced_step_message select M τ ψ F _ (hmsg n (Nat.lt_succ_self n))
      (ih fun m hm => hmsg m (Nat.lt_succ_of_lt hm))

end Contract

end Autoresearch

end AgentHarness
