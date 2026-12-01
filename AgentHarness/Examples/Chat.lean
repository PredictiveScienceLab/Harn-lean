/-
# A chatbot and a human

Paper: the running example of Sections 2.2–2.7 (chat interface, chatbot
system, turn controller, turn-taking closed system) and its reframing as the
chat harness in Sections 3.1 and 3.3.

`T` is the set of messages.
-/
import AgentHarness.Harn.Abstractions

universe u

namespace AgentHarness

open CategoryTheory

namespace Chat

open Poly Lens Sys

/-! ## Interfaces -/

/-- The chat interface `p_chat = T y^T`: output a message, then accept a message. -/
def pChat (T : Type u) : Poly.{u} :=
  monomial T T

/-- The held chat interface `p̄_chat = y × p_chat ≅ T y^{1 + T}`: after a
message output, accept either `hold` or `deliver x`. -/
def pChatHeld (T : Type u) : Poly.{u} :=
  Poly.y ×ₚ pChat T

/-- The turn set `Q = {chatbot, human}`, recording whose turn it is to receive
a message. -/
inductive Turn : Type u
  | chatbot
  | human

/-- The other turn. -/
def Turn.next : Turn.{u} → Turn.{u}
  | .chatbot => .human
  | .human => .chatbot

@[simp] theorem Turn.next_next (q : Turn.{u}) : q.next.next = q := by
  cases q <;> rfl

/-- The turn interface `p_turn = Q y`. -/
def pTurn : Poly.{u} :=
  monomial Turn.{u} PUnit

/-- The combined interface `P_cct = p̄_chat ⊗ p̄_chat ⊗ p_turn`. -/
def pCct (T : Type u) : Poly.{u} :=
  (pChatHeld T ⊗ pChatHeld T) ⊗ pTurn

/-! ## Systems -/

/-- Finite conversation histories `H = (TT)^*`. -/
abbrev History (T : Type u) : Type u :=
  List (T × T)

/-- The chatbot system `φ_bot : S_bot y^{S_bot} → p_chat` with state
`S_bot = H T`, for a response function `M : H T T → T`.  The readout exposes the
current message; the update appends the exchange and stores the next message. -/
def bot {T : Type u} (M : History T → T → T → T) : Sys (History T × T) (pChat T) :=
  Sys.mk' (p := pChat T) (fun s => s.2) (fun s (x : T) => (s.1 ++ [(s.2, x)], M s.1 s.2 x))

@[simp] theorem bot_readout {T : Type u} (M : History T → T → T → T) (h : History T) (b : T) :
    (bot M).readout (h, b) = b := rfl

@[simp] theorem bot_update {T : Type u} (M : History T → T → T → T) (h : History T) (b x : T) :
    (bot M).update (h, b) x = (h ++ [(b, x)], M h b x) := rfl

/-- The turn controller `κ : Q y^Q → p_turn`: it reads out the turn and flips
it on every tick. -/
def turnController : Sys Turn.{u} pTurn :=
  Sys.mk' (p := pTurn) (fun q => q) (fun q _ => q.next)

/-! ## Routing sections -/

/-- The routing section `σ̄ : p̄_chat ⊗ p̄_chat → y` of Section 2.4,
`σ̄(b, x) = (deliver(x), deliver(b))`: each participant receives the other's
message. -/
def sigmaHeld (T : Type u) : Section (pChatHeld T ⊗ pChatHeld T) :=
  Section.mk' (p := pChatHeld T ⊗ pChatHeld T) fun o => (.inr o.2.2, .inr o.1.2)

/-- The value of `σ_cct` as an ordinary function on the monomial `P_cct`. -/
def routeCct {T : Type u} (b x : T) : Turn.{u} → ((PUnit.{u + 1} ⊕ T) × (PUnit.{u + 1} ⊕ T)) × PUnit.{u + 1}
  | .human => ((.inl PUnit.unit, .inr b), PUnit.unit)
  | .chatbot => ((.inr x, .inl PUnit.unit), PUnit.unit)

/-- The turn-taking section `σ_cct : P_cct → y`.  On the human's turn the
chatbot holds and the human receives the chatbot's message; on the chatbot's
turn the roles are exchanged. -/
def sigmaCct (T : Type u) : Section (pCct T) :=
  Section.mk' (p := pCct T) fun o => routeCct o.1.1.2 o.1.2.2 o.2

/-! ## The closed systems (Section 2.7) -/

section Closed

variable {T Sb Sh : Type u}

/-- The closed system `(φ̄_bot ⊗ φ̄_human) ⨟ σ̄`, which has no turn controller. -/
def closedHeld (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T)) : Sys (Sb × Sh) Poly.y :=
  (φb.held.tensor φh.held) ≫ sigmaHeld T

/-- On every tick `σ̄` delivers a message to both participants and never uses
the `hold` inputs: the chatbot receives the human's current message and the
human receives the chatbot's. -/
@[simp] theorem closedHeld_step (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T))
    (sb : Sb) (sh : Sh) :
    (closedHeld φb φh).step (sb, sh) =
      (φb.update sb (φh.readout sh), φh.update sh (φb.readout sb)) := rfl

/-- The closed turn-taking system
`(φ̄_bot ⊗ φ̄_human ⊗ κ) ⨟ σ_cct`. -/
def closed (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T)) : Sys ((Sb × Sh) × Turn.{u}) Poly.y :=
  ((φb.held.tensor φh.held).tensor turnController) ≫ sigmaCct T

/-- On the chatbot's turn, the chatbot receives the human's current message,
the human holds, and the turn passes to the human. -/
@[simp] theorem closed_step_chatbot (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T))
    (sb : Sb) (sh : Sh) :
    (closed φb φh).step ((sb, sh), .chatbot) =
      ((φb.update sb (φh.readout sh), sh), .human) := rfl

/-- On the human's turn, the human receives the chatbot's current message, the
chatbot holds, and the turn passes to the chatbot. -/
@[simp] theorem closed_step_human (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T))
    (sb : Sb) (sh : Sh) :
    (closed φb φh).step ((sb, sh), .human) =
      ((sb, φh.update sh (φb.readout sb)), .chatbot) := rfl

/-- Every tick flips the turn. -/
theorem closed_step_turn (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T))
    (x : (Sb × Sh) × Turn.{u}) : ((closed φb φh).step x).2 = x.2.next := by
  obtain ⟨⟨sb, sh⟩, q⟩ := x
  cases q <;> rfl

/-- The conversation alternates strictly: after `t` ticks the turn has been
flipped `t` times. -/
theorem closed_state_turn (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T))
    (x : (Sb × Sh) × Turn.{u}) (t : ℕ) :
    ((closed φb φh).state x t).2 = Turn.next^[t] x.2 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Sys.state_succ, closed_step_turn, ih, Function.iterate_succ_apply']

/-- Exactly one participant is updated per tick: on the chatbot's turn the
human's state is unchanged, and on the human's turn the chatbot's state is. -/
theorem closed_step_holds (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T))
    (sb : Sb) (sh : Sh) :
    ((closed φb φh).step ((sb, sh), .chatbot)).1.2 = sh ∧
      ((closed φb φh).step ((sb, sh), .human)).1.1 = sb :=
  ⟨rfl, rfl⟩

end Closed

/-! ## The chat harness (Sections 3.1 and 3.3) -/

/-- The chat harness
`χ_chat = (id ⊗ id ⊗ κ) ⨟ σ_cct`, with socket `p̄_chat ⊗ p̄_chat`,
coordination-state set `Q` and external interface `y`. -/
def chatHarness (T : Type u) : Harness (pChatHeld T ⊗ pChatHeld T) Turn.{u} Poly.y :=
  ((𝟙 (pChatHeld T) ⊗ₗ 𝟙 (pChatHeld T)) ⊗ₗ turnController) ≫ sigmaCct T

section Fill

variable {T Sb Sh : Type u}

/-- Filling after the turn controller: `(φ̄_bot ⊗ φ̄_human ⊗ id) ⨟ (id ⊗ id ⊗ κ)
= φ̄_bot ⊗ φ̄_human ⊗ κ`. -/
theorem tensor_id_comp_id_tensor (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T)) :
    ((φb.held.tensor φh.held) ⊗ₗ 𝟙 (stateSys Turn.{u})) ≫
        ((𝟙 (pChatHeld T) ⊗ₗ 𝟙 (pChatHeld T)) ⊗ₗ turnController) =
      (φb.held.tensor φh.held) ⊗ₗ turnController := rfl

/-- **Filling the chat harness recovers the closed chatbot–human system**
(Section 3.3):
`(φ̄_bot ⊗ φ̄_human ⊗ id_{Q y^Q}) ⨟ χ_chat = (φ̄_bot ⊗ φ̄_human ⊗ κ) ⨟ σ_cct`. -/
theorem chatHarness_fill (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T)) :
    (chatHarness T).fill (φb.held.tensor φh.held) = closed φb φh := rfl

/-- The same statement in `Harn`: composing the two participants with the chat
harness is the closed system, as a morphism `y ⇝ y`. -/
theorem ofSys_comp_chatHarness (φb : Sys Sb (pChat T)) (φh : Sys Sh (pChat T)) :
    (Harn.ofSys (φb.held.tensor φh.held)).comp (HarnClass.mk (chatHarness T)) =
      Harn.ofSys (closed φb φh) := by
  rw [Harn.ofSys_comp, chatHarness_fill]

end Fill

/-! ## The chat harness through the abstractions of Section 4 -/

/-- The chat harness is the controller-routing harness of the turn controller
`κ` and the routing section `σ_cct` (Section 4.3):
`χ_chat = χ_route(κ, σ_cct)`. -/
theorem chatHarness_eq_route (T : Type u) :
    chatHarness T =
      Harness.route (p := pChatHeld T ⊗ pChatHeld T) turnController (sigmaCct T) := rfl

/-- The hold extension of the chatbot system is the held chatbot system
`⟨ε, φ_bot⟩` of Section 2.6 (Section 4.1). -/
theorem hold_bot {T : Type u} (M : History T → T → T → T) :
    Harn.hold (Harn.ofSys (bot M)) = Harn.ofSys (bot M).held :=
  Harn.hold_ofSys (bot M)

/-! ## The concrete chatbot -/

/-- With the chatbot `bot M`, a tick on the chatbot's turn appends the exchange
`(b, x)` to the history and stores the reply `M h b x`. -/
theorem closed_bot_step_chatbot {T Sh : Type u} (M : History T → T → T → T)
    (φh : Sys Sh (pChat T)) (h : History T) (b : T) (sh : Sh) :
    (closed (bot M) φh).step (((h, b), sh), .chatbot) =
      (((h ++ [((b, φh.readout sh) : T × T)], M h b (φh.readout sh)), sh), .human) := rfl

end Chat

end AgentHarness
