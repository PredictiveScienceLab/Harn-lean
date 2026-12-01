# Harn-lean

A Lean 4 formalization of the paper *A Compositional Theory of Agent Harnesses*
by Maurice Reimer and Ilias Bilionis.

The statement numbers below are those of the version of the paper that
describes this formalization. The earlier preprint
([doi:10.5281/zenodo.24202617](https://doi.org/10.5281/zenodo.24202617)) lacks
that description and the comparison with `𝕆rg`, and it numbers Section 2
differently; the note after the table gives its numbers.

## Status

Every numbered definition and every numbered result of the paper is formalized:
the thirteen definitions, the ten propositions, the two lemmas and the theorem,
with their clauses on initial states. So are the constructions of the paper's
examples, from the chatbot conversing with a human to the autoresearch harness,
and the correspondence of Section 3.5 between harnesses and the coalgebras of
the internal hom `[p, q]`, which the paper identifies with the one-input
morphisms of `𝕆rg`. Everything compiles with no `sorry` and no warning.

The declarations depend only on the axioms `propext` and `Quot.sound`, with one
exception. The proofs of six theorems of `Harn/Universal.lean`
(`Harn.not_hasInitial`, `Harn.not_hasTerminal`, `Harn.not_hasBinaryProduct`,
`Harn.not_hasBinaryProducts`, `Harn.not_hasBinaryCoproduct`,
`Harn.not_hasBinaryCoproducts`) use limits that Mathlib chooses, such as `⊤_`,
`prod.fst` and `coprod.inl`, and Mathlib makes these choices with
`Classical.choice`. `Audit.lean` checks this for every declaration; see
[Checking the axioms](#checking-the-axioms).

These claims, made in the paper's prose, are left unformalized:

- Section 5.3: that the case `n = 1` of the universal harness recovers the
  one-capability harness (the two are formalized separately);
- Section 5.5: that the initial result `v⁰` is never delivered to the agent (for
  one capability it follows from `Single.closedExec_result_follows_call`);
- Section 5.6: that the execution function of a stateless tool reduces to a
  function `C_ℓ → R_ℓ`;
- Appendix A.2: that the bijections of the two universal properties are natural
  in `r` and in `a`, and that `×` distributes over `+` with the sum in the first
  variable;
- Appendix B.4: that projecting a state-holding pairing retains the state of
  the other harness, and the harness `p + q ⇝ r` with coordination-state set
  `KL`;
- Appendix C.1: that any finite nesting flattens (the library proves one
  level);
- Appendix C.3: the second example showing that both hypotheses of
  Proposition C.3 are needed (the first is `Universal.not_firstFour_human_call`);
- Appendix D: the last clause of Lemma D.1, that every result follows a call,
  for a family of capabilities (it is proved for one capability).

Section 2 also uses three identifications that the library leaves implicit: the
parallel product of two monomials, which holds by definition; the isomorphism
`y × p_chat ≅ T y^{1+T}`; and the description of an isomorphism of polynomials
by bijections of positions and directions. Section 3.5 compares `Harn` with
**Hier**, **Para**, **Learn** and Mealy machines, none of which the library
defines.

Declarations of this library are named relative to the namespace
`AgentHarness`.

| Paper | Statement | Lean | Status |
|---|---|---|---|
| §2.2 | Polynomial interface: positions `p(1)`, directions `p[o]`; the functor `p : Set → Set`; the chat interface | `Poly`, `Poly.Obj`, `Poly.map`, `Poly.functor`, `Chat.pChat` | done |
| §2.3 | Sum, product, parallel product; the held chat interface | `Poly.sum`, `Poly.prod`, `Poly.tensor`, `Chat.pChatHeld` | done |
| Def. 2.1, §2.4 | Lens, composition, identity | `Lens` (`p ⟶ q`), `Lens.comp` (`f ≫ g`), `𝟙 p` | done |
| §2.4 | Lenses form the category **Poly** | `Poly.category` | done |
| §2.4 | Section of an interface | `Lens.Section`, `Lens.sectionEquiv` | done |
| Def. 2.2, §2.5 | Dynamical system; initialized system; closed system and its run | `Sys`, `InitSys`, `Sys.step`, `Sys.state` | done |
| §2.6 | Lens operations, product pairing, held system | `Lens.sum`, `Lens.prod`, `Lens.tensor`, `Lens.pair`, `Sys.held` | done |
| §2.4, §2.7 | Routing section `σ̄` and the closed system it gives | `Chat.sigmaHeld`, `Chat.closedHeld`, `Chat.closedHeld_step` | done |
| §2.5, §2.7 | Chatbot, turn controller, turn-taking closed system | `Chat.bot`, `Chat.turnController`, `Chat.closed` | done |
| §3.1 | The chat harness `χ_chat` | `Chat.chatHarness` | done |
| Def. 3.1 | Harness; initialized harness; a singleton-state harness is a lens | `Harness`, `InitHarness`, `Harness.lensEquiv` | done |
| Def. 3.2 | Socket filling; the initialized assembled system | `Harness.fill`, `InitHarness.fill`, `InitSys.tensor`, `InitSys.pi` | done |
| §3.3 | Filling the chat harness recovers the closed system | `Chat.chatHarness_fill` | done |
| Def. 3.3 | State isomorphism, also of initialized harnesses | `Harness.StateIso`, `InitHarness.StateIso` | done |
| Def. 3.4 | Sequential composition, also of initialized harnesses | `Harness.comp`, `HarnClass.comp`, `InitHarness.comp` | done |
| Def. 3.5 | The category **Harn** | `Harn`, `Harn.category` | done |
| §3.5 | Socket filling is composition in **Harn** | `Harn.ofSys_comp` | done |
| §3.5 | A harness `p ⊗ (K y^K) → q` is a coalgebra `K → [p, q](K)` of the internal hom of `⊗` | `ihom`, `curryLens`, `curry`, `Sys.coalgEquiv` | done |
| §3.5 | State isomorphism is isomorphism of these coalgebras | `Harness.stateIso_iff_isCoalgHom`, `Harness.stateIso_iff_readout_update`, `Harness.stateIso_iff_nonempty_iso` | done |
| §3.5 | Sequential composition and identities are those of the coalgebras | `ihomComp`, `curry_comp`, `ihomId`, `curry_id` | done |
| §3.5 | The morphisms of **Harn** are the isomorphism classes of these coalgebras | `HarnClass.curryEquiv`, `Harn.curryFunctor`, `Harn.curryFunctor_map_bijective` | done |
| Def. 3.6 | Parallel product of harnesses | `Harness.tensor`, `HarnClass.tensor` | done |
| Def. 3.7 | State-holding product | `Harness.hprod`, `HarnClass.hprod` | done |
| Def. 3.8 | State-holding pairing | `Harness.hpair`, `HarnClass.hpair` | done |
| Prop. B.1 | State isomorphism is an equivalence relation, also for initialized harnesses | `HarnessRep.setoid`, `InitHarnessRep.setoid` | done |
| Prop. B.2 | Sequential composition is well defined | `Harness.comp_congr`, `InitHarness.comp_congr` | done |
| Prop. B.3 | **Harn** is a category | `Harn.category` | done |
| Prop. B.4 | Parallel product: well defined, interchange, identity | `Harness.tensor_congr`, `HarnClass.tensor_comp`, `HarnClass.tensor_id` | done |
| Prop. B.4 | **Harn** is symmetric monoidal under `⊗`, `⊠`, unit `y` | `Harn.monoidalCategory`, `Harn.symmetricCategory` | done |
| Prop. B.5 | State-holding product: well defined, interchange, identity | `Harness.hprod_congr`, `HarnClass.hprod_comp`, `HarnClass.hprod_id` | done |
| Prop. B.5 | **Harn** is symmetric monoidal under `×`, `×ₕ`, unit `1` | `Harn.hprodMonoidalCategory`, `Harn.hprodSymmetricCategory` | done |
| App. A.1 | `Nat(p, q) ≅ Π_o q(p[o])` and the Yoneda bijection `Nat(y^A, q) ≅ q(A)`, both derived here from Proposition A.1; the Yoneda step of the paper's argument is `Lens.natTrans_app` | `Lens.natTransPiEquiv`, `Lens.natTransPiEquiv_apply`, `Lens.yonedaEquiv`, `Lens.yonedaEquiv_apply`, `Lens.objEquiv`, `Lens.piEquiv` | done |
| Prop. A.1 | Lenses `p → q` are the natural transformations `p ⇒ q` | `Lens.natTransEquiv`, `Lens.natTrans_app` | done |
| App. A.1 | Identities and composites agree; **Poly** is a full subcategory of `Set^Set` | `Lens.toNatTrans_id`, `Lens.toNatTrans_comp`, `Poly.embedding`, `Poly.embeddingFullyFaithful` | done |
| App. A.2 | **Poly** is symmetric monoidal under `⊗`, unit `y` | `Poly.monoidalCategory`, `Poly.symmetricCategory` | done |
| App. A.2 | `×` and `+` are the product and coproduct of **Poly** | `Lens.pairEquiv`, `Lens.copairEquiv` | done |
| App. A.2 | **Poly** is symmetric monoidal under `×`, unit `1` | `Poly.prodMonoidalCategory`, `Poly.prodSymmetricCategory` | done |
| App. A.2 | **Poly** is symmetric monoidal under `+`, unit `0` | `Poly.sumMonoidalCategory`, `Poly.sumSymmetricCategory` | done |
| App. A.2 | Distributivity of `×` and `⊗` over `+` | `Poly.prodSumDistrib`, `Poly.tensorSumDistrib`, `Poly.sumTensorDistrib` | done |
| Lemma B.6 | Coordination state at a trivial boundary | `Harness.uniqueOfZero`, `Harness.uniqueToOne`, `Harness.mk_eq_mk_iff_of_zero`, `Harness.mk_eq_mk_iff_to_one` | done |
| Thm. B.7 | **Harn** has no initial or terminal object, no binary products or coproducts | `Harn.not_isInitial`, `Harn.not_isTerminal`, `Harn.not_hasBinaryProduct`, `Harn.not_hasBinaryCoproduct` | done |
| App. B.4 | Fixed-state product and coproduct bijections | `Harness.pairEquiv`, `Harness.copairEquiv` | done |
| Def. 4.1 | Hold extension; it is the class of the held system `⟨ε_S, φ⟩` | `Harn.hold`, `Harn.hold_ofSys` | done |
| Def. 4.2 | Hierarchical insertion; sequential composition as a special case | `Harn.insert`, `Harn.insert_mk`, `Harn.rightUnitor_inv_comp_insert` | done |
| Def. 4.3 | Controller-routing harness, represented by `(id_p ⊗ κ) ; w` | `Harn.route`, `Harness.route`, `Harn.route_mk` | done |
| §4.3 | The chat harness is `χ_route(κ, σ_cct)` | `Chat.chatHarness_eq_route` | done |
| Prop. C.1 | Flattening hierarchical assembly | `Harn.flatten`, `Harness.fill_insert` | done |
| Prop. C.2 | Assembly identity | `Harn.assembly`, `Harn.assembly_mk`, `Harness.route_fill` | done |
| §5.3 | Universal harness for a family of capabilities: interfaces, controller, wiring | `Universal.pAgent`, `Universal.socket`, `Universal.controller`, `Universal.wiring`, `Universal.harness` | done |
| Prop. C.3 | Reachable positions of the universal wiring | `Universal.closed_firstFour`, `Universal.route_of_not_firstFour` | done |
| §5.1–5.2 | Universal harness for one capability; the Bash harness is the case `(B, O)` | `Single.pAgent`, `Single.socket`, `Single.wiring`, `Single.harness` | done |
| Prop. C.3, `n = 1` | Reachable positions of the one-capability wiring | `Single.closed_firstFour`, `Single.route_of_not_firstFour` | done |
| §5.5 | Stateful executor of an execution function | `Single.executor` | done |
| Lemma D.1 | Bash exchange: a call runs once, in the current world state, and its result returns to the agent on the next tick | `Single.closedExec_step_call`, `Single.closedExec_step_result`, `Single.closedExec_exchange` | done |
| Lemma D.1 | The executor's state changes only on a call; every result follows a call | `Single.closedExec_step_exec_unchanged`, `Single.closedExec_result_follows_call` | done |
| §5.4 | The agent's governing system for a family of capabilities | `Universal.agent`, `Universal.agentInit`, `Universal.agent_update_message`, `Universal.agent_update_call` | done |
| §5.6 | Executors side by side; the assembled system `Φ_univ^n(F)` | `Universal.executors`, `Universal.closedExec`, `Universal.assembled` | done |
| Lemma D.1, family | The exchange for a family of capabilities | `Universal.closedExec_step_call`, `Universal.closedExec_step_result`, `Universal.closedExec_exchange`, `Universal.closedExec_step_exec_unchanged` | done |
| §5.7 | External and internal interfaces, translation lens `ω` and its held form | `Compilation.pExt`, `Compilation.pInt`, `Compilation.omega`, `Compilation.omegaHeld` | done |
| §5.7 | Harness with the adapted agent socket, with coordination-state set `Q_univ^{1+n}` | `Compilation.harness`, `Compilation.harness_harn`, `Compilation.harness_fill` | done |
| §5.7 | A compiled call runs on the Bash executor | `Compilation.compiled_exchange` | done |
| §6.1 | Markdown skill; the assumption that `b_f` only reads files | `MarkdownSkill`, `MarkdownSkill.Reads` | done |
| §6.1 | The Bash executor runs `b_f`; the update appends `(b_f, o_d)` to the history; the history retains the documents | `MarkdownSkill.read_exchange`, `MarkdownSkill.read_history`, `MarkdownSkill.read_retained` | done |
| §6.2 | Skill `S_Λ`, its interfaces, `χ_{L'}` and the coding harness `χ_Λ` | `Skill`, `Skill.pExt`, `Skill.pInt`, `Skill.baseHarness`, `Skill.harness`, `Skill.harness_harn` | done |
| §6.2 | The Bash executor runs the scripts; reading the instructions in `χ_Λ` | `Skill.harness_fill`, `Skill.script_exchange`, `Skill.read_exchange` | done |
| §7.1 | Autoresearch capabilities, records, `next`, compilations | `Autoresearch.Sets`, `Autoresearch.Record`, `Autoresearch.Record.next`, `Autoresearch.Compilations` | done |
| §7.2 | Internal interface, translation lens, selection policy, strict-improvement policy | `Autoresearch.pResearch`, `Autoresearch.omega`, `Autoresearch.IsSelection`, `Autoresearch.selectStrict` | done |
| §7.3 | Protocol system `φ_research` and `ψ_research` | `Autoresearch.State`, `Autoresearch.protocol`, `Autoresearch.coded` | done |
| §7.3 | Autoresearch harness, with coordination-state set `S_research Q_univ` | `Autoresearch.harness`, `Autoresearch.harness_harn` | done |
| §7.3 | Assembled system `Φ_research`; its two forms agree | `Autoresearch.assembled`, `Autoresearch.harness_fill`, `Autoresearch.assembled_harn` | done |
| Prop. 7.1 | Monotone current-best score, for one record | `Autoresearch.Record.Strict.cases`, `Autoresearch.Record.Strict.score_next_le`, `Autoresearch.Record.Strict.score_next_lt_iff` | done |
| Prop. 7.1 | Monotone current-best score, along every run of `Φ_research` that starts in a state satisfying the invariant `Autoresearch.State.Strict`, such as the initial state of Section 7.3 | `Autoresearch.assembled_score_antitone`, `Autoresearch.assembled_score_le_baseline`, `Autoresearch.init_strict` | done |
| App. D | Resolution contract | `Autoresearch.World`, `Autoresearch.ResolutionContract` | done |
| App. D | After a successful resolution, until the next Bash command, `train.py` holds the program of the current best | `Autoresearch.synced_after_resolution`, `Autoresearch.ledger_after_resolution`, `Autoresearch.synced_until_command` | done |

In the preprint, Definitions 2.1 and 2.2 are Definitions 2.5 and 2.7, and
Sections 2.2 to 2.7 are Sections 2.3 to 2.8. The polynomial interface and the
section of an interface, which this version defines in the text of Sections 2.2
and 2.4, are Definitions 2.4 and 2.6 there. The preprint's Section 2.2 and its
Definitions 2.1 to 2.3 (dependent interface, category, functor) are absent from
this version; in Lean a dependent interface is the structure `Poly`, and
categories and functors are Mathlib's. The rows on `𝕆rg` have no counterpart in
the preprint. All other numbers agree.

Some facts are proved that the paper uses without stating as numbered results:

- the functor `Harn.ofLens : Poly ⥤ Harn`: a lens is a singleton-state harness;
- the strict alternation of turns in the chatbot–human system
  (`Chat.closed_state_turn`);
- partial socket filling: inserting a system into the first component socket of
  a harness with coordination-state set `K` gives a harness with
  coordination-state set `SK` (`Harness.fillLeft`,
  `Harn.leftUnitor_inv_comp_insert_ofSys`);
- inserting a lens into a component socket keeps the coordination-state set
  (`Harness.precomp`, `Harn.insert_lens`);
- Lemma D.1 for a family of capabilities, which the paper states for Bash
  (`Universal.closedExec_exchange`, `Universal.closedExec_step_exec_unchanged`),
  except its last clause, which is proved for one capability;
- the history of the governing system only grows along a run
  (`Universal.assembled_history_prefix`).

## How the formalization reads the paper

- **An interface is a pair, and it is a functor.** Section 2.2 defines a
  polynomial as a functor `Set → Set` isomorphic to a sum of representables,
  `Σ_o y^{p[o]}`, and describes it by its positions and by its directions at
  each position. `Poly` is that pair. `Poly.functor` is the functor it
  determines, and a coercion lets `p` stand wherever a functor
  `Type u ⥤ Type u` is expected. A second coercion lets `p` be applied to a
  set: `p X` is the paper's `p(X)`, short for `p.Obj X`.
- **Relation to Mathlib.** Mathlib's `PFunctor` is the same pair, with fields
  `A` and `B` for the positions and the directions. `Poly.equivPFunctor` is the
  bijection between the two, and `Poly.toPFunctor_obj` and
  `Poly.toPFunctor_map` state that they agree on sets and on functions.
  Mathlib's `PFunctor` has no sums, products, parallel products or lenses, so
  these are defined here on `Poly`.
- **Lenses are morphisms.** `Poly` is a category in Mathlib's sense
  (`Poly.category`), and the code uses Mathlib's notation for it. A lens
  `f : p → q` is typed `f : p ⟶ q`, where `p ⟶ q` denotes the set `Lens p q`.
  The identity lens `id_p` is `𝟙 p`. The paper's composite `f ; g`, first `f`
  and then `g`, is `f ≫ g`. The same three symbols serve for functions between
  sets and for the morphisms of `Harn`. Docstrings write the paper's composite
  as `f ⨟ g`.
- **Notation in `Harn`.** In `Harn` the paper's composite `χ ▷ ψ` is `χ ≫ ψ`
  and its parallel product `χ ⊠ ψ` is `χ ⊗ ψ`; on representatives `⊠` is
  `Harness.tensor`. In the code, `χ ▷ p` and `p ◁ χ` are Mathlib's whiskerings,
  `χ ⊠ id_p` and `id_p ⊠ χ`. Docstrings keep the paper's `▷`.
- **State systems multiply by definition.** The paper identifies
  `(K y^K) ⊗ (L y^L)` with `KL y^{KL}`. In Lean the two are equal by definition
  (`Poly.stateSys_tensor`), so a system on a product state set needs no
  transport.
- **Equality in Harn is equality of classes.** A harness class is a quotient of
  representatives by `Harness.StateIso`. Each law is first proved on
  representatives as an equation up to an explicit relabeling, for example
  `Harness.comp_assoc` with the bijection `(KL)M ≅ K(LM)`.
- **Initial states.** An initial state is an argument of a run, as in
  `Sys.state φ s₀ t`. `Harn/Initialized.lean` pairs systems and harnesses with
  their initial states for the clauses of Definitions 2.2 and 3.1–3.4 and of
  Proposition B.1 that concern such pairs.
- **Size.** The coordination-state set ranges over a universe `u`, so
  `Harn.{u}` has objects and hom-sets in `Type (u+1)`. This is the universe
  bookkeeping the paper sets aside.
- **Several monoidal structures.** Mathlib allows one `MonoidalCategory`
  instance per category. The parallel product is the instance on `Poly` and on
  `Harn`. The product and the sum on `Poly`, and the state-holding product on
  `Harn`, are given as definitions: `Poly.prodMonoidalCategory`,
  `Poly.sumMonoidalCategory`, `Harn.hprodMonoidalCategory`, each with its
  symmetric structure.
- **Proposition A.1.** `Lens.natTransEquiv` is the bijection between lenses
  and natural transformations of the polynomial functors. Appendix A.1 obtains
  it by applying the Yoneda lemma at each position, and the lens of a natural
  transformation `η` is accordingly built from the Yoneda element
  `η_{p[o]}(o, id)` at each position `o`. `Poly.embeddingFullyFaithful`
  packages the bijection with the identity and composition laws as a fully
  faithful functor from `Poly` to the functor category.
- **Section 3.5 and `𝕆rg`.** `Harn/Org.lean` defines the internal hom `[p, q]`
  of `⊗` and the coalgebras of a polynomial functor, with their morphisms.
  `Harn.curryFunctor` is a functor from `Harn` to the category whose morphisms
  `p → q` are the isomorphism classes of `[p, q]`-coalgebras. It is the
  identity on objects and a bijection on every hom-set. That a
  `[p, q]`-coalgebra is a one-input morphism of `𝕆rg` as the cited works define
  it is a comparison of formulas, which the paper makes.
- **Unit identifications are explicit.** Definition 4.3 and Propositions C.1–C.2
  read `p ⊗ y` as `p` and `y ⊗ y` as `y`. In `Harn` these appear as the unitors
  `ρ` and `λ`. Each statement also has a concrete form, an equation between
  assembled systems, where no unitor appears (`Harness.fill_insert`,
  `Harness.route_fill`).
- **Capabilities are indexed by a type.** Section 5.3 indexes the capabilities
  by the finite set `n` and uses it only as an index set. The formalization
  takes any index type with decidable equality.
- **Proposition C.3.** `Universal.FirstFour a q` is the disjunction of the guards
  of the first four cases of the wiring. `Universal.route_of_not_firstFour`
  shows that outside it the wiring is in its final case, and
  `Universal.closed_firstFour` shows that every state reached from the
  coordination state `agent` satisfies it.
- **The update at a known output.** The paper writes `u(s, v)` for the state
  after the agent, showing a call at `s`, receives the result `v`. The type of
  `v` depends on the output at `s`, so the formalization writes
  `φ.updateAt s h v`, where `h` is a proof that the output at `s` is that call.
- **Bash among the capabilities.** Section 5.7 indexes Bash and the
  capabilities without a compilation by `{bash} + n`, and Section 6.2 by
  `{bash} + L'`. Here both index sets are `Option κ`, with `none` the Bash
  capability. The label sets `L` and `L'` of a skill are arbitrary types, and a
  Markdown skill may list any number of paths, including none.
- **Section 6 as theorems.** Section 6 makes three claims in prose, and each is
  a theorem here. `MarkdownSkill.read_exchange`: the Bash executor runs `b_f`
  like any other command. `MarkdownSkill.read_history` and
  `MarkdownSkill.read_retained`: after the agent issues `b_f`, its history ends
  with the pair `(b_f, o_d)` and keeps that pair at every later time.
  `Skill.script_exchange`: a call of a script is executed by the Bash executor,
  once, in the current computer state, and the agent receives the parsed
  structured result. `Skill.harness_harn` shows that `Skill.harness` represents
  the paper's definition of `χ_Λ`: the hierarchical insertion of `ω̄`, with the
  coordination-state set of `χ_{L'}`.
- **The autoresearch sets.** Section 7 builds the protocol from nine sets,
  collected in the structure `Autoresearch.Sets`. The set `C_edit` of edits is a
  field of that structure, since the protocol uses it only as a set. The score
  takes values in any preorder with a decidable strict order; the paper's `ℝ≥0`
  is one instance.
- **Proposition 7.1 is proved at three levels.** For one record,
  `Autoresearch.Record.Strict.cases` says that under the strict-improvement
  policy the record either keeps a candidate with a strictly lower score or
  retains the current best. For the protocol system,
  `Autoresearch.score_best_update_le` says that no input increases the score of
  the current best. For the assembled system,
  `Autoresearch.assembled_score_antitone` says that the score of the current
  best is a non-increasing function of time along every run that starts in a
  state satisfying the invariant `Autoresearch.State.Strict`, for every
  next-action function, execution function, human system and choice of
  compilations. The invariant says that the record of every `resolve`-tagged
  state carries the decision of the strict-improvement policy. The initial
  state of Section 7.3 satisfies it (`Autoresearch.init_strict`).
- **Edit failures and failed evaluations.** `Autoresearch.Record.next_of_failed`
  and `Autoresearch.Record.next_of_evalFailure` show that these trials leave the
  current best unchanged under every selection function, because `next` itself
  requires a successful evaluation.
- **Appendix D.** `Autoresearch.World` packages `W_research`, `program` and
  `ledger`, and `Autoresearch.Synced` says that the computer state is
  well-formed and `train.py` holds the program of the current best.
  `Autoresearch.synced_until_command` reads "until the next Bash command" as
  every time up to and including the first at which the protocol system has
  left its `message`-tagged states.
- **Theorem B.7 is stated for every pair of objects.** `Harn.not_hasBinaryProduct p q`
  says that no two objects have a product, which is what the paper's proof
  shows and is stronger than "`Harn` lacks some product".

## Layout

```
AgentHarness.lean                     imports every module
AgentHarness/Poly/Basic.lean          polynomial interfaces and their operations
AgentHarness/Poly/Lens.lean           lenses, lens operations, sections, the category Poly
AgentHarness/Poly/NatTrans.lean       lenses are the natural transformations (Proposition A.1)
AgentHarness/Poly/System.lean         dynamical systems, held systems, closed systems
AgentHarness/Poly/Monoidal.lean       symmetric monoidal structure of ⊗; isomorphisms for ×
AgentHarness/Poly/Cartesian.lean      symmetric monoidal structures of × and +; distributivity
AgentHarness/Harn/Basic.lean          harnesses, socket filling, state isomorphism, composition
AgentHarness/Harn/Category.lean       harness classes and the category Harn
AgentHarness/Harn/Initialized.lean    initialized systems and harnesses
AgentHarness/Harn/Operations.lean     parallel product, state-holding product and pairing
AgentHarness/Harn/Monoidal.lean       Harn is symmetric monoidal under the parallel product
AgentHarness/Harn/MonoidalProd.lean   Harn is symmetric monoidal under the state-holding product
AgentHarness/Harn/Universal.lean      Lemma B.6, Theorem B.7, the fixed-state bijections of
                                      Appendix B.4, distributivity of ⊗ with the sum first
AgentHarness/Harn/Abstractions.lean   Section 4, Propositions C.1–C.2 and partial socket filling
AgentHarness/Harn/Org.lean            harnesses as coalgebras: the comparison with 𝕆rg (Section 3.5)
AgentHarness/Examples/Chat.lean       the chatbot–human example and the chat harness
AgentHarness/Agents/Universal.lean    the universal harness (Section 5.3) and Proposition C.3
AgentHarness/Agents/Single.lean       the one-capability harness, the executor and Lemma D.1
AgentHarness/Agents/Filling.lean      governing system, executors and the exchange for a family
                                      (Sections 5.4, 5.6); continues the namespace Universal
AgentHarness/Agents/Compilation.lean  compilation and the adapted agent socket (Section 5.7)
AgentHarness/Agents/Skills.lean       skills (Section 6)
AgentHarness/Agents/Autoresearch.lean Section 7, Proposition 7.1 and the resolution contract
Audit.lean                            the axiom check described below
```

## Build

The file `lean-toolchain` pins Lean 4.19.0, and `lake-manifest.json` pins
Mathlib v4.19.0 and the packages it requires. With
[elan](https://github.com/leanprover/elan) installed, run in a checkout of this
repository:

```sh
lake exe cache get
lake build
```

The first command downloads the compiled files of Mathlib, and the second
compiles the library, which takes about a minute. If the compiled files of this
version of Mathlib are no longer served, `lake build` compiles Mathlib from
source, which takes hours. `lake build --wfail` fails on any warning, as the
continuous integration of this repository does.

## Checking the axioms

After `lake build`, run:

```sh
lake env lean Audit.lean
```

This first checks that `AgentHarness.lean` imports every Lean file under
`AgentHarness/`, since `lake build` compiles only the imported modules. Then it
computes the axioms of every declaration of the library, as `#print axioms`
does for one declaration. It fails if a declaration depends on an axiom other
than `propext`, `Quot.sound` and `Classical.choice`, or if a declaration outside
`Harn/Universal.lean` depends on `Classical.choice`. An unfinished proof would
appear as a dependence on `sorryAx`. On success it prints the number of
declarations it examined and the six that depend on `Classical.choice`. Like
`#print axioms`, it trusts the compiled library; the header of `Audit.lean`
says what that leaves out.

## How the formalization was written

The Lean source was written with Anthropic's Claude (Claude Fable 5.2 and
Claude Opus 5.5, used through Claude Code) under the direction of the authors,
to check the definitions and proofs of the paper. Lean checks every proof. The
table above pairs each statement of the paper with its Lean declaration, so
that a reader can compare the two.

## Citing

Please cite the paper: Maurice Reimer and Ilias Bilionis, *A Compositional
Theory of Agent Harnesses* (2026). Until the version that describes this
formalization is public, `CITATION.cff` and `codemeta.json` cite the earlier
preprint, [doi:10.5281/zenodo.24202617](https://doi.org/10.5281/zenodo.24202617),
whose Section 2 numbers are given after the table.

## License

Released under the Apache License 2.0; see `LICENSE`.
