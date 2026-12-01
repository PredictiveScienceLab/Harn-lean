/-
# Adapting agent interfaces with compilation

Paper: Section 5.7.

A capability with a `(B, O)`-compilation has no executor of its own: a lens
translates each of its calls into a Bash command and each Bash result back
into one of its results.

The capabilities without a compilation are indexed by a type `κ`, and the
compilable ones by a type `μ`.  The paper indexes the Bash capability and the
capabilities without a compilation by `{bash} + n`; here that index set is
`Option κ`, with `none` the Bash capability.
-/
import AgentHarness.Agents.Filling

universe u

namespace AgentHarness

open CategoryTheory

namespace Compilation

open Poly Lens Sys Chat

variable {κ μ : Type u}

/-- A family of sets extended by the Bash set, indexed by `{bash} + n`. -/
abbrev withBash (B : Type u) (U : κ → Type u) : Option κ → Type u :=
  fun o => o.elim B U

section Interfaces

variable (T B O : Type u) (U V : κ → Type u) (C R : μ → Type u)

/-- The agent's external interface
`p_agent^ext = T y^T + B y^O + Σ_k U_k y^{V_k}`: the universal agent interface
of the Bash capability and the capabilities without a compilation. -/
abbrev pExt : Poly.{u} :=
  Universal.pAgent T (withBash B U) (withBash O V)

/-- The agent's internal interface
`p_agent^int = p_agent^ext + Σ_j C_j y^{R_j}`, which also includes the
compilable capabilities. -/
abbrev pInt : Poly.{u} :=
  pExt T B O U V +ₚ Poly.sigma fun j => monomial (C j) (R j)

/-- A `(B, O)`-compilation `τ_j : C_j y^{R_j} → B y^O` of every compilable
capability. -/
abbrev Compilations : Type u :=
  ∀ j, monomial (C j) (R j) ⟶ monomial B O

end Interfaces

variable {T B O : Type u} {U V : κ → Type u} {C R : μ → Type u}

/-- The compilable capabilities translated into the Bash capability of the
external interface. -/
def compile (τ : Compilations B O C R) :
    (Poly.sigma fun j => monomial (C j) (R j)) ⟶ pExt T B O U V where
  fwd c := Sum.inr (Sigma.mk (β := withBash B U) none ((τ c.1).fwd c.2))
  bwd c o := (τ c.1).bwd c.2 o

/-- The translation lens `ω : p_agent^int → p_agent^ext`: the identity on the
external interface, and the compilation `τ_j` on compilable capability `j`. -/
def omega (τ : Compilations B O C R) : pInt T B O U V C R ⟶ pExt T B O U V :=
  Lens.copair (𝟙 (pExt T B O U V)) (compile τ)

/-- The held form `ω̄ = id_y × ω` of the translation lens. -/
def omegaHeld (τ : Compilations B O C R) :
    (Poly.y ×ₚ pInt T B O U V C R) ⟶ (Poly.y ×ₚ pExt T B O U V) :=
  Lens.prod (𝟙 Poly.y) (omega τ)

section Equations

variable (τ : Compilations B O C R)

/-- `ω` is the identity on the positions of the external interface. -/
theorem omega_fwd_ext (a : (pExt T B O U V).pos) :
    (omega (C := C) (R := R) τ).fwd (Sum.inl a) = a := rfl

/-- `ω` sends a call of compilable capability `j` to the Bash command
`τ_{j,1}(c)`. -/
theorem omega_fwd_compiled (j : μ) (c : C j) :
    (omega (T := T) (U := U) (V := V) τ).fwd (Sum.inr ⟨j, c⟩) =
      Sum.inr (Sigma.mk (β := withBash B U) none ((τ j).fwd c)) := rfl

/-- `ω` passes the inputs of the external interface back unchanged. -/
theorem omega_bwd_ext (a : (pExt T B O U V).pos) (d : (pExt T B O U V).dir a) :
    (omega (C := C) (R := R) τ).bwd (Sum.inl a) d = d := rfl

/-- `ω` parses a Bash result as a result of compilable capability `j`, by
`τ♯_{j,c}`. -/
theorem omega_bwd_compiled (j : μ) (c : C j) (o : O) :
    (omega (T := T) (U := U) (V := V) τ).bwd (Sum.inr ⟨j, c⟩) o = (τ j).bwd c o := rfl

end Equations

/-! ## The harness with an adapted agent socket -/

section Harness

variable [DecidableEq κ]

/-- A representative of the hierarchical insertion
`(ω̄ ⊠ id) ▷ χ_univ^{1+n}(U, V) : p̄_agent^int ⊗ p̄_chat ⊗ p̄_exec^{1+n} ⇝ y`,
with the coordination-state set `Q_univ^{1+n}` of the universal harness.  Its
socket has an executor component for Bash and for each capability without a
compilation, and none for the compilable capabilities. -/
def harness (τ : Compilations B O C R) :
    Harness
      (Poly.tensor (Poly.y ×ₚ pInt T B O U V C R)
        (Poly.tensor (pChatHeld T) (Universal.pExecHeld (withBash B U) (withBash O V))))
      (Universal.Coord (Option κ)) Poly.y :=
  Harness.precomp
    (omegaHeld τ ⊗ₗ
      𝟙 (Poly.tensor (pChatHeld T) (Universal.pExecHeld (withBash B U) (withBash O V))))
    (Universal.harness T (withBash B U) (withBash O V))

open CategoryTheory MonoidalCategory in
/-- `harness τ` represents the hierarchical insertion of the singleton-state
harness `ω̄` into the agent socket of the universal harness. -/
theorem harness_harn (τ : Compilations B O C R) :
    Harn.insert
        (HarnClass.lens (omegaHeld (T := T) (U := U) (V := V) τ) :
          Harn.of (Poly.y ×ₚ pInt T B O U V C R) ⟶ Harn.of (Poly.y ×ₚ pExt T B O U V))
        (HarnClass.mk (Universal.harness T (withBash B U) (withBash O V)) :
          MonoidalCategory.tensorObj (Harn.of (Poly.y ×ₚ pExt T B O U V))
              (Harn.of (Poly.tensor (pChatHeld T)
                (Universal.pExecHeld (withBash B U) (withBash O V)))) ⟶
            𝟙_ Harn.{u}) =
      (HarnClass.mk (harness τ) :
        MonoidalCategory.tensorObj (Harn.of (Poly.y ×ₚ pInt T B O U V C R))
            (Harn.of (Poly.tensor (pChatHeld T)
              (Universal.pExecHeld (withBash B U) (withBash O V)))) ⟶
          𝟙_ Harn.{u}) :=
  Harn.insert_lens
    (p₁ := Harn.of (Poly.y ×ₚ pInt T B O U V C R))
    (q₁ := Harn.of (Poly.y ×ₚ pExt T B O U V))
    (p₂ := Harn.of (Poly.tensor (pChatHeld T)
      (Universal.pExecHeld (withBash B U) (withBash O V))))
    (r := 𝟙_ Harn.{u}) (omegaHeld τ) (Universal.harness T (withBash B U) (withBash O V))

variable {S S' : Type u}

/-- **Filling the adapted agent socket.**  Filling the agent socket of
`harness τ` with the hold extension of a system `φ` over the internal
interface gives the closed system of the universal harness with
`φ ⨟ ω` in its agent socket. -/
theorem harness_fill (τ : Compilations B O C R) (φ : Sys S (pInt T B O U V C R))
    (ψ : Sys S' (Poly.tensor (pChatHeld T)
      (Universal.pExecHeld (withBash B U) (withBash O V)))) :
    (harness τ).fill (φ.held.tensor ψ) = Universal.closed (φ ≫ omega τ) ψ :=
  congrArg (Universal.harness T (withBash B U) (withBash O V)).fill
    (congrArg (fun x => Sys.tensor x ψ) (Sys.held_comp φ (omega τ)))

variable {W : Option κ → Type u}

/-- **A compiled call runs on the Bash executor.**  Let a system `φ` over the
internal interface show the call `c` of compilable capability `j`, from the
coordination state `agent`.  Two ticks later the Bash executor has executed the
command `τ_{j,1}(c)` once, in the current computer state, the other executors
are unchanged, and `φ` has received the parsed result `τ♯_{j,c}(o)`. -/
theorem compiled_exchange (τ : Compilations B O C R) (φ : Sys S (pInt T B O U V C R))
    (ψ : Sys S' (pChatHeld T))
    (F : ∀ o, W o × withBash B U o → W o × withBash O V o)
    (s : S) (s' : S') (e : ∀ o, W o × withBash O V o) (j : μ) (c : C j)
    (h : φ.readout s = Sum.inr ⟨j, c⟩) :
    (Universal.closedExec (φ ≫ omega τ) ψ F).step
        ((Universal.closedExec (φ ≫ omega τ) ψ F).step ((s, (s', e)), .agent)) =
      ((φ.updateAt s h ((τ j).bwd c (F none ((e none).1, (τ j).fwd c)).2),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e none (F none ((e none).1, (τ j).fwd c)))),
        .agent) := by
  have key := Universal.closedExec_exchange (φ ≫ omega τ) ψ F s s' e none ((τ j).fwd c)
    (congrArg (omega τ).fwd h)
  exact key.trans
    (Prod.ext (Prod.ext (Sys.updateAt_comp φ (omega τ) s h _) rfl) rfl)

end Harness

end Compilation

end AgentHarness
