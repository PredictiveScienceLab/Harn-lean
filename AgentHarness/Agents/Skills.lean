/-
# Skills

Paper: Section 6.

A skill gives a coding agent instructions and capabilities.  Section 6.1
treats the instructions: Markdown files that the agent reads with one Bash
command.  Section 6.2 adds the capabilities: scripts that compile to Bash, and
capabilities with executors of their own.
-/
import AgentHarness.Agents.Compilation

universe u

namespace AgentHarness

open Poly Lens Sys Chat CategoryTheory

/-! ## Markdown skills as workspace files (Section 6.1) -/

/-- The instructions of a skill: an ordered list `f = (f_1, …, f_m)` of paths,
the Bash command `b_f` that prints each path and the document stored there, the
successful Bash result `o_d` for each tuple `d` of documents, and the Bash
result `o_read-fail` of a failed read. -/
structure MarkdownSkill (Path Doc B O : Type u) : Type u where
  /-- The number `m` of files. -/
  m : ℕ
  /-- The ordered path list `f`. -/
  paths : Fin m → Path
  /-- The Bash command `b_f`. -/
  cmd : B
  /-- The successful Bash result `o_d` listing the documents `d`. -/
  listing : (Fin m → Doc) → O
  /-- The Bash result `o_read-fail`. -/
  readFail : O

namespace MarkdownSkill

variable {Path Doc B O : Type u}

/-- The assumption on the execution function of Bash: the command `b_f` only
reads files.  Here `content w f` is the document that path `f` holds in the
computer state `w`, and `none` when the path is missing or unreadable. -/
structure Reads {W : Type u} (sk : MarkdownSkill Path Doc B O)
    (content : W → Path → Option Doc) (F : W × B → W × O) : Prop where
  /-- If every path holds a document, the command returns the listing and
  leaves the computer state unchanged. -/
  success : ∀ (w : W) (d : Fin sk.m → Doc),
    (∀ i, content w (sk.paths i) = some (d i)) → F (w, sk.cmd) = (w, sk.listing d)
  /-- If some path is missing or unreadable, the command returns the failure
  result and leaves the computer state unchanged. -/
  failure : ∀ (w : W),
    (∃ i, content w (sk.paths i) = none) → F (w, sk.cmd) = (w, sk.readFail)

section Universal

variable {ι : Type u} [DecidableEq ι] {T : Type u} {U V W : ι → Type u} {S S' : Type u}
  (bash : ι) (sk : MarkdownSkill Path Doc (U bash) (V bash))
  (content : W bash → Path → Option Doc) (F : ∀ k, W k × U k → W k × V k)

/-- **Reading a Markdown skill.**  In a universal harness whose families
contain the Bash signature, indexed by `bash`, let the agent show the command
`b_f` from the coordination state `agent`, in a computer state where every
path holds a document.  Two ticks later the agent has received the listing
`o_d`, the computer state is unchanged, and the other executors are
unchanged. -/
theorem read_exchange (hR : sk.Reads content (F bash)) (φ : Sys S (Universal.pAgent T U V))
    (ψ : Sys S' (pChatHeld T)) (s : S) (s' : S') (e : ∀ k, W k × V k)
    (h : φ.readout s = Sum.inr ⟨bash, sk.cmd⟩) (d : Fin sk.m → Doc)
    (hd : ∀ i, content (e bash).1 (sk.paths i) = some (d i)) :
    (Universal.closedExec φ ψ F).step
        ((Universal.closedExec φ ψ F).step ((s, (s', e)), .agent)) =
      ((φ.updateAt s h (sk.listing d),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e bash ((e bash).1, sk.listing d))),
        .agent) := by
  have key := Universal.closedExec_exchange φ ψ F s s' e bash sk.cmd h
  rw [hR.success (e bash).1 d hd] at key
  exact key

/-- If some path is missing or unreadable, the agent receives the failure
result and the computer state is unchanged. -/
theorem read_exchange_failure (hR : sk.Reads content (F bash))
    (φ : Sys S (Universal.pAgent T U V)) (ψ : Sys S' (pChatHeld T)) (s : S) (s' : S')
    (e : ∀ k, W k × V k) (h : φ.readout s = Sum.inr ⟨bash, sk.cmd⟩)
    (hd : ∃ i, content (e bash).1 (sk.paths i) = none) :
    (Universal.closedExec φ ψ F).step
        ((Universal.closedExec φ ψ F).step ((s, (s', e)), .agent)) =
      ((φ.updateAt s h sk.readFail,
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e bash ((e bash).1, sk.readFail))),
        .agent) := by
  have key := Universal.closedExec_exchange φ ψ F s s' e bash sk.cmd h
  rw [hR.failure (e bash).1 hd] at key
  exact key

variable (M : Universal.History T U V → Universal.Pair T U V → Universal.Act T U)
  (ψ : Sys S' (pChatHeld T))

/-- **The update appends the read to the history.**  With the governing
system of Section 5.4 in the agent socket, two ticks after the agent issues
`b_f` its history ends with the pair `ȷ_{call,bash}(b_f, o_d)`. -/
theorem read_history (hR : sk.Reads content (F bash)) (h : Universal.History T U V) (s' : S')
    (e : ∀ k, W k × V k) (d : Fin sk.m → Doc)
    (hd : ∀ i, content (e bash).1 (sk.paths i) = some (d i)) :
    (Universal.assembled M ψ F).step
        ((Universal.assembled M ψ F).step (((h, Sum.inr ⟨bash, sk.cmd⟩), (s', e)), .agent)) =
      (((h ++ [Sum.inr ⟨bash, (sk.cmd, sk.listing d)⟩],
            M h (Sum.inr ⟨bash, (sk.cmd, sk.listing d)⟩)),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e bash ((e bash).1, sk.listing d))),
        .agent) := by
  have key := Universal.assembled_call_exchange M ψ F h bash sk.cmd s' e
  rw [hR.success (e bash).1 d hd] at key
  exact key

/-- **The history retains the documents.**  From two ticks after the agent
issues `b_f`, the pair `ȷ_{call,bash}(b_f, o_d)` is in the agent's history at
every later time. -/
theorem read_retained (hR : sk.Reads content (F bash)) (h : Universal.History T U V) (s' : S')
    (e : ∀ k, W k × V k) (d : Fin sk.m → Doc)
    (hd : ∀ i, content (e bash).1 (sk.paths i) = some (d i)) (n : ℕ) :
    (Sum.inr ⟨bash, (sk.cmd, sk.listing d)⟩ : Universal.Pair T U V) ∈
      ((Universal.assembled M ψ F).state
        (((h, Sum.inr ⟨bash, sk.cmd⟩), (s', e)), .agent) (2 + n)).1.1.1 := by
  have h2 : ((Universal.assembled M ψ F).state
      (((h, Sum.inr ⟨bash, sk.cmd⟩), (s', e)), .agent) 2).1.1.1 =
        h ++ [Sum.inr ⟨bash, (sk.cmd, sk.listing d)⟩] :=
    congrArg (fun st => st.1.1.1) (read_history bash sk content F M ψ hR h s' e d hd)
  have hpre := Universal.assembled_history_prefix M ψ F
    (((h, Sum.inr ⟨bash, sk.cmd⟩), (s', e)), .agent) 2 n
  rw [h2] at hpre
  exact List.IsPrefix.mem (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl))) hpre

end Universal

end MarkdownSkill

/-! ## Compilable skill capabilities (Section 6.2) -/

/-- A skill
`S_Λ = (f, b_f, (C_ℓ, R_ℓ, τ_ℓ)_{ℓ ∈ L}, (C_ℓ', R_ℓ')_{ℓ' ∈ L'})`: Markdown
instructions, scripts `ℓ ∈ L` with a `(B, O)`-compilation, and capabilities
`ℓ' ∈ L'` with no compilation.  The label sets `L` and `L'` are the types `μ`
and `κ`. -/
structure Skill (Path Doc B O : Type u) (κ μ : Type u) extends MarkdownSkill Path Doc B O where
  /-- The arguments `C_ℓ` of script `ℓ`. -/
  C : μ → Type u
  /-- The structured results `R_ℓ` of script `ℓ`. -/
  R : μ → Type u
  /-- The `(B, O)`-compilation `τ_ℓ` of script `ℓ`. -/
  τ : ∀ ℓ, monomial (C ℓ) (R ℓ) ⟶ monomial B O
  /-- The calls `C_ℓ'` of a capability with no compilation. -/
  C' : κ → Type u
  /-- The results `R_ℓ'` of a capability with no compilation. -/
  R' : κ → Type u

namespace Skill

variable {Path Doc B O κ μ : Type u} (sk : Skill Path Doc B O κ μ) (T : Type u)

/-- The call sets `C' = (B, (C_ℓ')_{ℓ'})`, indexed by `{bash} + L'`. -/
abbrev U' : Option κ → Type u :=
  Compilation.withBash B sk.C'

/-- The result sets `R' = (O, (R_ℓ')_{ℓ'})`, indexed by `{bash} + L'`. -/
abbrev V' : Option κ → Type u :=
  Compilation.withBash O sk.R'

/-- The external interface
`p_agent^ext = T y^T + B y^O + Σ_{ℓ'} C_ℓ' y^{R_ℓ'}`. -/
abbrev pExt : Poly.{u} :=
  Compilation.pExt T B O sk.C' sk.R'

/-- The internal interface `p_agent^int = p_agent^ext + Σ_ℓ C_ℓ y^{R_ℓ}`. -/
abbrev pInt : Poly.{u} :=
  Compilation.pInt T B O sk.C' sk.R' sk.C sk.R

/-- The translation lens `ω` of the skill. -/
def omega : sk.pInt T ⟶ sk.pExt T :=
  Compilation.omega sk.τ

section Harness

variable [DecidableEq κ]

/-- The harness `χ_L' = χ_univ^n(C', R')` for Bash and the capabilities with
no compilation. -/
def baseHarness : Harness (Universal.socket T sk.U' sk.V') (Universal.Coord (Option κ)) Poly.y :=
  Universal.harness T sk.U' sk.V'

/-- A representative of the coding harness with the skill,
`χ_Λ = (ω̄ ⊠ id) ▷ χ_L' : p̄_agent^int ⊗ p̄_chat ⊗ p̄_exec^n(C', R') ⇝ y`.
Its socket has one executor component for Bash, one for each `ℓ' ∈ L'`, and
none for the scripts `ℓ ∈ L`. -/
def harness :
    Harness
      (Poly.tensor (Poly.y ×ₚ sk.pInt T)
        (Poly.tensor (pChatHeld T) (Universal.pExecHeld sk.U' sk.V')))
      (Universal.Coord (Option κ)) Poly.y :=
  Compilation.harness sk.τ

open CategoryTheory MonoidalCategory in
/-- `harness` represents the hierarchical insertion of `ω̄` into the agent
socket of `χ_L'`. -/
theorem harness_harn :
    Harn.insert
        (HarnClass.lens (Compilation.omegaHeld (T := T) (U := sk.C') (V := sk.R') sk.τ) :
          Harn.of (Poly.y ×ₚ sk.pInt T) ⟶ Harn.of (Poly.y ×ₚ sk.pExt T))
        (HarnClass.mk (sk.baseHarness T) :
          MonoidalCategory.tensorObj (Harn.of (Poly.y ×ₚ sk.pExt T))
              (Harn.of (Poly.tensor (pChatHeld T) (Universal.pExecHeld sk.U' sk.V'))) ⟶
            𝟙_ Harn.{u}) =
      (HarnClass.mk (sk.harness T) :
        MonoidalCategory.tensorObj (Harn.of (Poly.y ×ₚ sk.pInt T))
            (Harn.of (Poly.tensor (pChatHeld T) (Universal.pExecHeld sk.U' sk.V'))) ⟶
          𝟙_ Harn.{u}) :=
  Compilation.harness_harn sk.τ

variable {S S' : Type u} {W : Option κ → Type u}

/-- The coding harness with the skill, filled: a system `φ` over the internal
interface behind a hold extension in the agent socket, any system `ψ` over the
held chat interface in the human socket, and the held executors of Bash and of
the capabilities with no compilation.  A state is `((s, (s', e)), q)`, and
`e none = (w, o)` is the state of the Bash executor. -/
def assembled (φ : Sys S (sk.pInt T)) (ψ : Sys S' (pChatHeld T))
    (F : ∀ o, W o × sk.U' o → W o × sk.V' o) :
    Sys ((S × (S' × ∀ o, W o × sk.V' o)) × Universal.Coord (Option κ)) Poly.y :=
  Universal.closedExec (φ ≫ sk.omega T) ψ F

/-- Filling the sockets of `χ_Λ` gives `assembled`. -/
theorem harness_fill (φ : Sys S (sk.pInt T)) (ψ : Sys S' (pChatHeld T))
    (F : ∀ o, W o × sk.U' o → W o × sk.V' o) :
    (sk.harness T).fill (φ.held.tensor (ψ.tensor (Universal.executors F))) =
      sk.assembled T φ ψ F :=
  Compilation.harness_fill sk.τ φ (ψ.tensor (Universal.executors F))

variable (φ : Sys S (sk.pInt T)) (ψ : Sys S' (pChatHeld T))
  (F : ∀ o, W o × sk.U' o → W o × sk.V' o)

/-- **The Bash executor runs the scripts.**  When the agent shows the call of
script `ℓ` with arguments `c`, from the coordination state `agent`, two ticks
later the Bash executor has run the command `τ_{ℓ,1}(c)` once, in the current
computer state, every other executor is unchanged, and the agent has received
the structured result `τ♯_{ℓ,c}(o)`. -/
theorem script_exchange (s : S) (s' : S') (e : ∀ o, W o × sk.V' o) (ℓ : μ) (c : sk.C ℓ)
    (h : φ.readout s = Sum.inr ⟨ℓ, c⟩) :
    (sk.assembled T φ ψ F).step ((sk.assembled T φ ψ F).step ((s, (s', e)), .agent)) =
      ((φ.updateAt s h ((sk.τ ℓ).bwd c (F none ((e none).1, (sk.τ ℓ).fwd c)).2),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e none (F none ((e none).1, (sk.τ ℓ).fwd c)))),
        .agent) :=
  Compilation.compiled_exchange sk.τ φ ψ F s s' e ℓ c h

/-- **Reading the instructions in the coding harness with the skill.**  When
the agent shows the Bash command `b_f`, from the coordination state `agent`, in
a computer state where every path holds a document, two ticks later the agent
has received the listing `o_d` and the computer state is unchanged. -/
theorem read_exchange (content : W none → Path → Option Doc)
    (hR : sk.toMarkdownSkill.Reads content (F none)) (s : S) (s' : S')
    (e : ∀ o, W o × sk.V' o)
    (h : φ.readout s = Sum.inl (Sum.inr (Sigma.mk (β := sk.U') none sk.cmd)))
    (d : Fin sk.m → Doc) (hd : ∀ i, content (e none).1 (sk.paths i) = some (d i)) :
    (sk.assembled T φ ψ F).step ((sk.assembled T φ ψ F).step ((s, (s', e)), .agent)) =
      ((φ.updateAt s h (sk.listing d),
          (ψ.update (ψ.update s' (.inl PUnit.unit)) (.inl PUnit.unit),
            Function.update e none ((e none).1, sk.listing d))),
        .agent) := by
  have key := MarkdownSkill.read_exchange (U := sk.U') (V := sk.V') none sk.toMarkdownSkill
    content F hR (φ ≫ sk.omega T) ψ s s' e (congrArg (sk.omega T).fwd h) d hd
  exact key.trans
    (Prod.ext (Prod.ext (Sys.updateAt_comp φ (sk.omega T) s h _) rfl) rfl)

end Harness

end Skill

end AgentHarness
