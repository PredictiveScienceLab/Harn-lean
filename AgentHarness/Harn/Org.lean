/-
# Harnesses as coalgebras: the comparison with `𝕆rg`

Paper: Section 3.5, the paragraph that compares `Harn` with the operad `𝕆rg`.

The parallel product `⊗` of polynomial interfaces is closed.  Its internal hom
`[p, q]` has the lenses `p → q` as positions, and its direction set at a lens
`f` is `Σ_{o ∈ p(1)} q[f₁ o]`.  Lenses `p ⊗ a → q` correspond to lenses
`a → [p, q]`.  A harness `χ : p ⊗ (K y^K) → q` therefore corresponds to a lens
`K y^K → [p, q]`, which is a dynamical system over `[p, q]` with state set `K`,
that is, a coalgebra `K → [p, q](K)` of the polynomial functor `[p, q]`.  Such
a coalgebra is a one-input morphism from `p` to `q` of `𝕆rg`.

The paper's comparison makes the following statements about harnesses, and
each is a declaration of this file.

* The internal hom of `⊗` from `p` to `q`: `ihom`, with `curryLens`,
  `curryLens_precomp` and `ihomEval`.
* A harness provides exactly the data of a coalgebra of `[p, q]`: `curry`,
  with `curry_readout_fwd`, `curry_readout_bwd`, `curry_update` and
  `Sys.coalgEquiv`.
* The maps between two coalgebras are the functions that preserve the lenses
  and the next states: `Sys.IsCoalgHom`, `Sys.isCoalgHom_iff`.
* The bijective maps are the state isomorphisms.  For a given bijection:
  `Harness.eq_relabel_iff_isCoalgHom`, `Harness.eq_relabel_iff_readout_update`,
  and `Sys.IsCoalgHom.symm`, by which such a map is an isomorphism of
  coalgebras.  For the relation `∼`: `Harness.stateIso_iff_isCoalgHom`,
  `Harness.stateIso_iff_readout_update`, `Harness.stateIso_iff_nonempty_iso`.
* Composition is the formula of sequential composition, with state set `KL`:
  `ihomComp`, `ihomComp_eq_curryLens`, `curry_comp`.
* The identity on `p` is the singleton-state harness: `ihomId`,
  `ihomId_eq_curryLens`, `curry_id`.
* `Harn` has the objects of `𝕆rg`, and its morphisms are the isomorphism
  classes of the one-input morphisms: `HarnClass.curryEquiv`,
  `Harn.curryFunctor`, `Harn.curryFunctor_map_bijective`.

The file also expresses on coalgebras the two products of harnesses of
Section 3.6: the parallel product (`ihomTensor`, `curry_tensor`) and the
state-holding product (`ihomProd`, `curry_hprod`).

`ihom`, `Coalg`, `CoalgClass.seq` and `IHomCoalg` are defined in this file.
Their agreement with the constructions of the works cited below is a comparison
of formulas, which the paper makes.

## Sources

* David I. Spivak, "Learners' languages", Electronic Proceedings in Theoretical
  Computer Science 372 (2022), 14–28.  Definition 2.19 introduces the operad,
  named `𝕊ys` in this published version and `𝕆rg` in the versions
  arXiv:2103.01189v1 and v3.
* Brandon T. Shapiro and David I. Spivak, "Dynamic operads, dynamic categories:
  from deep learning to prediction markets", Electronic Proceedings in
  Theoretical Computer Science 380 (2023), 183–202.  Definitions 2.1 and 2.2
  give the coalgebras of the internal hom, and Proposition 2.4 the bicategory
  of the one-input morphisms.
* Nelson Niu and David I. Spivak, *Polynomial Functors: A Mathematical Theory
  of Interaction*, London Mathematical Society Lecture Note Series 498,
  Cambridge University Press (2025).  Statement numbers follow the version
  arXiv:2312.00990v2.
  Section 4.5 defines the closure `[−, −]` of `⊗` by formula (4.75),
  `[q, r] := Π_{j ∈ q(1)} r ∘ (q[j] y)`.  Exercise 4.78 states the isomorphism
  (4.79), `[q, r] ≅ Σ_{f : q → r} y^{Σ_{j ∈ q(1)} r[f₁ j]}`, and the definition
  of `ihom` below is its right-hand side.  Proposition 4.85 is the natural
  isomorphism (4.86), `Poly(p ⊗ q, r) ≅ Poly(p, [q, r])`.  `curryLens` below is
  a bijection of this type for `ihom`, natural in the parameter interface
  (`curryLens_precomp`).  The monograph curries the second factor of `⊗` and
  this file curries the first, the socket; the two agree up to the symmetry of
  `⊗`.  The evaluation lens is (4.88).  Example 6.67 identifies the dynamical
  systems `S y^S → p` with the functions `S → p(S)`, the coalgebras of the
  functor `p`, and Exercise 8.16 defines a morphism of `p`-coalgebras by a
  commuting square.  These are `Sys.coalgEquiv` and `Sys.IsCoalgHom` below.

## How the statements are typed

* `curry_comp` and `curry_tensor`.  The lens `curry χ ⊗ₗ curry ψ` has domain
  `(K y^K) ⊗ (L y^L)`, and `curry (χ.comp ψ)` has domain `KL y^{KL}`.  The two
  interfaces are equal by definition (`Poly.stateSys_tensor`), so a type
  ascription `Sys (K × L) _` on the right-hand side is all that the statement
  needs.  `curry_comp'` and `curry_tensor'` state the same equations with the
  library's `Sys.tensor`, which is `⊗ₗ` typed on the state set `K × L`.
* Morphisms of coalgebras.  The update condition needs a transport; see "The
  statement of the update condition" below.
* `curryLens` holds for every parameter interface `a`, and `curry` is the case
  `a = K y^K`.  Likewise `curryLens_comp` and `curryLens_tensor` hold for
  arbitrary parameter interfaces in place of the state systems.
-/
import AgentHarness.Harn.Operations
import AgentHarness.Poly.Monoidal

universe u

namespace AgentHarness

open Poly Lens CategoryTheory
open scoped Harness

variable {p q r p' q' a b : Poly.{u}} {K K' L S S' : Type u}

/-! ## The internal hom of the parallel product -/

/-- The internal hom `[p, q]` of the parallel product.  Its positions are the
lenses `p → q`.  Its direction set at a lens `f` is `Σ_{o ∈ p(1)} q[f₁ o]`: a
position `o` of `p` together with a direction of `q` at `f₁ o`. -/
def ihom (p q : Poly.{u}) : Poly.{u} :=
  ⟨p ⟶ q, fun f => Σ o : p.pos, q.dir (f.fwd o)⟩

theorem ihom_pos (p q : Poly.{u}) : (ihom p q).pos = (p ⟶ q) := rfl

theorem ihom_dir (p q : Poly.{u}) (f : p ⟶ q) :
    (ihom p q).dir f = Σ o : p.pos, q.dir (f.fwd o) := rfl

/-! ## Currying -/

/-- The closure of the parallel product: lenses `p ⊗ a → q` are the lenses
`a → [p, q]`.

The lens `a → [p, q]` of `χ : p ⊗ a → q` sends a position `k` of `a` to the
lens `χ(−, k) : p → q`, whose forward map is `o ↦ χ₁(o, k)` and whose backward
map at `o` is the `p`-component of `χ♯_{(o,k)}`.  Its backward map at `k` sends
the direction `(o, d)` of `[p, q]` to the `a`-component of `χ♯_{(o,k)}(d)`.

Both round trips are the identity by definition. -/
def curryLens (p a q : Poly.{u}) : ((p ⊗ a) ⟶ q) ≃ (a ⟶ ihom p q) where
  toFun χ :=
    ⟨fun k => ⟨fun o => χ.fwd (o, k), fun o d => (χ.bwd (o, k) d).1⟩,
      fun k od => (χ.bwd (od.1, k) od.2).2⟩
  invFun φ :=
    ⟨fun ok => (φ.fwd ok.2).fwd ok.1,
      fun ok d => ((φ.fwd ok.2).bwd ok.1 d, φ.bwd ok.2 ⟨ok.1, d⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The evaluation lens `eval : p ⊗ [p, q] → q`, the transpose of the identity
lens on `[p, q]`. -/
def ihomEval (p q : Poly.{u}) : (p ⊗ ihom p q) ⟶ q :=
  (curryLens p (ihom p q) q).symm (𝟙 (ihom p q))

theorem ihomEval_fwd (o : p.pos) (f : p ⟶ q) : (ihomEval p q).fwd (o, f) = f.fwd o := rfl

theorem ihomEval_bwd (o : p.pos) (f : p ⟶ q) (d : q.dir (f.fwd o)) :
    (ihomEval p q).bwd (o, f) d = (f.bwd o d, ⟨o, d⟩) := rfl

/-- The universal property of the evaluation lens: the lens `p ⊗ a → q` that
corresponds to `φ : a → [p, q]` is `(id_p ⊗ φ) ⨟ eval`. -/
theorem curryLens_symm_apply (φ : a ⟶ ihom p q) :
    (curryLens p a q).symm φ = (𝟙 p ⊗ₗ φ) ≫ ihomEval p q := rfl

/-- Currying is natural in the parameter interface: for `g : a → b`,
the transpose of `(id_p ⊗ g) ⨟ χ` is `g ⨟ (transpose of χ)`. -/
theorem curryLens_precomp (g : a ⟶ b) (χ : (p ⊗ b) ⟶ q) :
    curryLens p a q ((𝟙 p ⊗ₗ g) ≫ χ) = g ≫ curryLens p b q χ := rfl

/-- A harness `χ : p ⊗ (K y^K) → q` is the same thing as a
dynamical system `K y^K → [p, q]` with state set `K`.  This is `curryLens` at
the parameter interface `K y^K`. -/
def curry : Harness p K q ≃ Sys K (ihom p q) :=
  curryLens p (stateSys K) q

/-- The system of a harness, in terms of its readout and update.  At the
coordination state `k` the readout is the lens `χ(−, k) : p → q`.  On the
direction `(o, d)` the update is the next coordination state `k'`, where
`χ♯_{(o,k)}(d) = (i, k')`. -/
theorem curry_apply (χ : Harness p K q) :
    curry χ = Sys.mk' (p := ihom p q)
      (fun k => ⟨fun o => χ.fwd (o, k), fun o d => (χ.bwd (o, k) d).1⟩)
      (fun k od => (χ.bwd (od.1, k) od.2).2) := rfl

/-- The forward map of the readout lens at `k` is `o ↦ χ₁(o, k)`. -/
theorem curry_readout_fwd (χ : Harness p K q) (k : K) (o : p.pos) :
    ((curry χ).readout k).fwd o = χ.fwd (o, k) := rfl

/-- The backward map of the readout lens at `k` sends an external direction `d`
to the socket direction `i`, where `χ♯_{(o,k)}(d) = (i, k')`. -/
theorem curry_readout_bwd (χ : Harness p K q) (k : K) (o : p.pos) (d : q.dir (χ.fwd (o, k))) :
    ((curry χ).readout k).bwd o d = (χ.bwd (o, k) d).1 := rfl

/-- The update at `k` on the direction `(o, d)` is the next coordination state
`k'`, where `χ♯_{(o,k)}(d) = (i, k')`. -/
theorem curry_update (χ : Harness p K q) (k : K) (o : p.pos) (d : q.dir (χ.fwd (o, k))) :
    (curry χ).update k ⟨o, d⟩ = (χ.bwd (o, k) d).2 := rfl

/-- The harness of a system over `[p, q]`. -/
theorem curry_symm_apply (φ : Sys K (ihom p q)) :
    curry.symm φ =
      ⟨fun ok => (φ.readout ok.2).fwd ok.1,
        fun ok d => ((φ.readout ok.2).bwd ok.1 d, φ.update ok.2 ⟨ok.1, d⟩)⟩ := rfl

/-! ## Relabeling and state isomorphism -/

/-- Relabeling the coordination states of a harness along a
bijection `b` precomposes its system with the state-system isomorphism `b̂`:
`curry ((id_p ⊗ b̂) ⨟ χ') = b̂ ⨟ curry χ'`. -/
theorem curry_relabel (b : K ≃ K') (χ' : Harness p K' q) :
    curry (Harness.relabel b χ') = Harness.stateIso b ≫ curry χ' := rfl

/-- `χ` and `χ'` are state-isomorphic through `b` exactly when
`curry χ = b̂ ⨟ curry χ'`. -/
theorem Harness.eq_relabel_iff_curry (b : K ≃ K') (χ : Harness p K q) (χ' : Harness p K' q) :
    χ = Harness.relabel b χ' ↔ curry χ = Harness.stateIso b ≫ curry χ' := by
  rw [← curry_relabel]
  exact curry.apply_eq_iff_eq.symm

/-- Two harnesses are state-isomorphic exactly when some bijection
`b` of their coordination-state sets satisfies `curry χ = b̂ ⨟ curry χ'`. -/
theorem Harness.stateIso_iff_curry (χ : Harness p K q) (χ' : Harness p K' q) :
    χ ∼ χ' ↔ ∃ b : K ≃ K', curry χ = Harness.stateIso b ≫ curry χ' :=
  exists_congr fun b => Harness.eq_relabel_iff_curry b χ χ'

/-! ### Coalgebras

A system `φ : S y^S → r` is a coalgebra `S → r(S)` of the polynomial functor
`r`: the state `s` goes to the pair of the readout at `s` and the update at
`s`.  A morphism of coalgebras is a function between the state sets that
commutes with these structure maps.

### The statement of the update condition

A morphism of coalgebras `f` from `φ` to `φ'` has to commute with the readouts
and with the updates.  The readout condition is an equation
`φ'.readout (f s) = φ.readout s` between positions of `r`.  The update
condition compares `f (φ.update s d)` with the update of `φ'` at `f s` on the
same direction `d`.  Here `d` is a direction at the position `φ.readout s`,
and `φ'.update (f s)` expects a direction at `φ'.readout (f s)`.  The two
positions are equal only through the readout condition, so Lean rejects
`φ'.update (f s) d`.  Three statements are available.

1. Pack both conditions into one equation in `r(S') = Σ_o (r[o] → S')`:
   `r(f) (φ.readout s, φ.update s) = (φ'.readout (f s), φ'.update (f s))`.
   The sigma type carries the dependence of the update on the readout, so no
   transport appears.  This is the commuting square that defines a morphism of
   coalgebras of the functor `r`.
2. Keep two conditions and transport `d` along the readout condition.  The
   library has this transport: `φ'.updateAt (f s) h d` is the update of `φ'`
   at a state whose readout is known, by `h`, to be the position of `d`
   (`Sys.updateAt`, a `cast`).
3. Keep two conditions and state the second with heterogeneous equality,
   `HEq (fun d => f (φ.update s d)) (φ'.update (f s))`.

Statement 1 is the definition `Sys.IsCoalgHom`, because it is the standard one
and needs no transport.  Statement 2 is the elementary form, in which the
function commutes with the readouts and with the updates; the paper words it
as preserving the lenses `f_k` and the next states.  `Sys.isCoalgHom_iff`
proves it equivalent to statement 1.  The characterization of state
isomorphism is given in both forms: `Harness.stateIso_iff_isCoalgHom` for
statement 1 and `Harness.stateIso_iff_readout_update` for statement 2.
Statement 3 is proved equivalent as well (`Sys.isCoalgHom_iff_heq`) and is used
nowhere else: an `HEq` between functions with different domains is awkward to
apply, and statement 2 says the same thing with the library's own transport. -/

/-- Two elements of `r(X) = Σ_o (r[o] → X)` are equal exactly when their
positions agree and their functions agree after transport along that
agreement. -/
theorem Poly.obj_eq_iff {X : Type u} (x y : r X) :
    x = y ↔
      ∃ h : y.1 = x.1, ∀ d : r.dir x.1, x.2 d = y.2 (cast (congrArg r.dir h.symm) d) := by
  constructor
  · rintro rfl
    exact ⟨rfl, fun _ => rfl⟩
  · obtain ⟨o, f⟩ := x
    obtain ⟨o', f'⟩ := y
    rintro ⟨h, hd⟩
    obtain rfl : o' = o := h
    exact congrArg (Sigma.mk o') (funext hd)

namespace Sys

/-- The coalgebra `S → r(S)` of a system `φ : S y^S → r`: the state `s` goes to
the pair of the readout at `s` and the update at `s`. -/
def coalg (φ : Sys S r) (s : S) : r S :=
  ⟨φ.readout s, φ.update s⟩

/-- Systems over `r` with state set `S` are the coalgebras `S → r(S)` of the
polynomial functor `r`. -/
def coalgEquiv (S : Type u) (r : Poly.{u}) : Sys S r ≃ (S → r S) where
  toFun := coalg
  invFun c := ⟨fun s => (c s).1, fun s => (c s).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `f : S → S'` is a morphism of `r`-coalgebras from `φ` to `φ'`: the square
`φ ⨟ r(f) = f ⨟ φ'` of functions `S → r(S')` commutes. -/
def IsCoalgHom (φ : Sys S r) (φ' : Sys S' r) (f : S → S') : Prop :=
  ∀ s, r.map f (φ.coalg s) = φ'.coalg (f s)

/-- A morphism of coalgebras in elementary terms: `f` commutes with the
readouts and with the updates.  The update of `φ'` at `f s` is taken on the
direction `d` of `φ` at `s`, which the readout condition makes admissible
(`Sys.updateAt`). -/
theorem isCoalgHom_iff (φ : Sys S r) (φ' : Sys S' r) (f : S → S') :
    IsCoalgHom φ φ' f ↔
      ∃ h : ∀ s, φ'.readout (f s) = φ.readout s,
        ∀ (s : S) (d : r.dir (φ.readout s)), f (φ.update s d) = φ'.updateAt (f s) (h s) d := by
  constructor
  · intro H
    exact ⟨fun s => ((Poly.obj_eq_iff _ _).mp (H s)).fst,
      fun s => ((Poly.obj_eq_iff _ _).mp (H s)).snd⟩
  · rintro ⟨h, hd⟩ s
    exact (Poly.obj_eq_iff _ _).mpr ⟨h s, hd s⟩

/-- A morphism of coalgebras, with the update condition stated by
heterogeneous equality. -/
theorem isCoalgHom_iff_heq (φ : Sys S r) (φ' : Sys S' r) (f : S → S') :
    IsCoalgHom φ φ' f ↔
      ∀ s, φ.readout s = φ'.readout (f s) ∧
        HEq (fun d => f (φ.update s d)) (φ'.update (f s)) :=
  forall_congr' fun _ => Sigma.ext_iff

/-- A system `φ` equals `b̂ ⨟ φ'` exactly when the bijection `b` is a morphism of
coalgebras from `φ` to `φ'`. -/
theorem eq_stateIso_comp_iff_isCoalgHom (b : K ≃ K') (φ : Sys K r) (φ' : Sys K' r) :
    φ = Harness.stateIso b ≫ φ' ↔ IsCoalgHom φ φ' b := by
  constructor
  · rintro rfl k
    exact congrArg (Sigma.mk (φ'.readout (b k))) (funext fun d => b.apply_symm_apply _)
  · intro h
    refine (coalgEquiv K r).injective (funext fun k => ?_)
    have h' : r.map (b.symm : K' → K) (r.map (b : K → K') (φ.coalg k)) =
        r.map (b.symm : K' → K) (φ'.coalg (b k)) :=
      congrArg (r.map (b.symm : K' → K)) (h k)
    exact (congrArg (Sigma.mk (φ.readout k))
      (funext fun d => (b.symm_apply_apply _).symm)).trans h'

/-- A system `φ` equals `b̂ ⨟ φ'` exactly when the bijection `b` commutes with
the readouts and with the updates of the two systems. -/
theorem eq_stateIso_comp_iff (b : K ≃ K') (φ : Sys K r) (φ' : Sys K' r) :
    φ = Harness.stateIso b ≫ φ' ↔
      ∃ h : ∀ k, φ'.readout (b k) = φ.readout k,
        ∀ (k : K) (d : r.dir (φ.readout k)), b (φ.update k d) = φ'.updateAt (b k) (h k) d :=
  (eq_stateIso_comp_iff_isCoalgHom b φ φ').trans (isCoalgHom_iff φ φ' b)

/-- The inverse of a bijective morphism of coalgebras is a morphism of
coalgebras.  A bijection that is a morphism of coalgebras is therefore an
isomorphism of coalgebras. -/
theorem IsCoalgHom.symm {φ : Sys K r} {φ' : Sys K' r} {b : K ≃ K'} (h : IsCoalgHom φ φ' b) :
    IsCoalgHom φ' φ b.symm := by
  have e : φ = Harness.stateIso b ≫ φ' := (eq_stateIso_comp_iff_isCoalgHom b φ φ').mpr h
  refine (eq_stateIso_comp_iff_isCoalgHom b.symm φ' φ).mp ?_
  rw [e, ← Category.assoc, ← Harness.stateIso_trans, Equiv.symm_trans_self,
    Harness.stateIso_refl, Category.id_comp]

end Sys

/-- `χ` and `χ'` are state-isomorphic through `b` exactly when `b` is a
morphism of `[p, q]`-coalgebras from `curry χ` to `curry χ'`. -/
theorem Harness.eq_relabel_iff_isCoalgHom (b : K ≃ K') (χ : Harness p K q)
    (χ' : Harness p K' q) :
    χ = Harness.relabel b χ' ↔ Sys.IsCoalgHom (curry χ) (curry χ') b :=
  (Harness.eq_relabel_iff_curry b χ χ').trans
    (Sys.eq_stateIso_comp_iff_isCoalgHom b (curry χ) (curry χ'))

/-- `χ` and `χ'` are state-isomorphic through `b` exactly when `b` commutes with
the readouts and with the updates of `curry χ` and `curry χ'`. -/
theorem Harness.eq_relabel_iff_readout_update (b : K ≃ K') (χ : Harness p K q)
    (χ' : Harness p K' q) :
    χ = Harness.relabel b χ' ↔
      ∃ h : ∀ k, (curry χ').readout (b k) = (curry χ).readout k,
        ∀ (k : K) (d : (ihom p q).dir ((curry χ).readout k)),
          b ((curry χ).update k d) = (curry χ').updateAt (b k) (h k) d :=
  (Harness.eq_relabel_iff_curry b χ χ').trans
    (Sys.eq_stateIso_comp_iff b (curry χ) (curry χ'))

/-- Two harnesses are state-isomorphic exactly when their
`[p, q]`-coalgebras are isomorphic: some bijection of the coordination-state
sets is a morphism of coalgebras. -/
theorem Harness.stateIso_iff_isCoalgHom (χ : Harness p K q) (χ' : Harness p K' q) :
    χ ∼ χ' ↔ ∃ b : K ≃ K', Sys.IsCoalgHom (curry χ) (curry χ') b :=
  exists_congr fun b => Harness.eq_relabel_iff_isCoalgHom b χ χ'

/-- The same in elementary terms.  Two harnesses are state-isomorphic exactly
when some bijection `b` of the coordination-state sets commutes with the
readouts and with the updates of the two systems: the readout lens of `χ'` at
`b k` is the readout lens of `χ` at `k`, and `b` sends the next coordination
state of `χ` to the next coordination state of `χ'`. -/
theorem Harness.stateIso_iff_readout_update (χ : Harness p K q) (χ' : Harness p K' q) :
    χ ∼ χ' ↔
      ∃ (b : K ≃ K') (h : ∀ k, (curry χ').readout (b k) = (curry χ).readout k),
        ∀ (k : K) (d : (ihom p q).dir ((curry χ).readout k)),
          b ((curry χ).update k d) = (curry χ').updateAt (b k) (h k) d :=
  exists_congr fun b => Harness.eq_relabel_iff_readout_update b χ χ'

/-! ## The composition lens -/

/-- The composition lens `[p, q] ⊗ [q, r] → [p, r]`.  Forward, it
composes the two lenses: `(f, g) ↦ f ⨟ g`.  Backward at `(f, g)`, the direction
`(o, d)` of `[p, r]` at `f ⨟ g` goes to the pair of the direction
`(o, g♯_{f₁ o}(d))` of `[p, q]` at `f` and the direction `(f₁ o, d)` of
`[q, r]` at `g`. -/
def ihomComp (p q r : Poly.{u}) : (ihom p q ⊗ ihom q r) ⟶ ihom p r where
  fwd fg := fg.1 ≫ fg.2
  bwd fg od := (⟨od.1, fg.2.bwd (fg.1.fwd od.1) od.2⟩, ⟨fg.1.fwd od.1, od.2⟩)

theorem ihomComp_fwd (f : p ⟶ q) (g : q ⟶ r) : (ihomComp p q r).fwd (f, g) = f ≫ g := rfl

theorem ihomComp_bwd (f : p ⟶ q) (g : q ⟶ r) (o : p.pos) (d : r.dir (g.fwd (f.fwd o))) :
    (ihomComp p q r).bwd (f, g) ⟨o, d⟩ = (⟨o, g.bwd (f.fwd o) d⟩, ⟨f.fwd o, d⟩) := rfl

/-- The composition lens is the one that the closed structure determines: it is
the transpose of evaluating twice,
`p ⊗ ([p, q] ⊗ [q, r]) ≅ (p ⊗ [p, q]) ⊗ [q, r] → q ⊗ [q, r] → r`. -/
theorem ihomComp_eq_curryLens (p q r : Poly.{u}) :
    ihomComp p q r =
      curryLens p (ihom p q ⊗ ihom q r) r
        ((tensorAssoc p (ihom p q) (ihom q r)).inv ≫
          (ihomEval p q ⊗ₗ 𝟙 (ihom q r)) ≫ ihomEval q r) := rfl

/-! ## Sequential composition -/

/-- Sequential composition for arbitrary parameter interfaces.  For
`χ : p ⊗ a → q` and
`ψ : q ⊗ b → r`, the transpose of the composite
`p ⊗ (a ⊗ b) ≅ (p ⊗ a) ⊗ b → q ⊗ b → r` is the parallel product of the two
transposes followed by the composition lens. -/
theorem curryLens_comp (χ : (p ⊗ a) ⟶ q) (ψ : (q ⊗ b) ⟶ r) :
    curryLens p (a ⊗ b) r ((tensorAssoc p a b).inv ≫ (χ ⊗ₗ 𝟙 b) ≫ ψ) =
      (curryLens p a q χ ⊗ₗ curryLens q b r ψ) ≫ ihomComp p q r := rfl

/-- Currying carries the sequential composition of harnesses to
the parallel product of their systems followed by the composition lens:
`curry (χ ▷ ψ) = (curry χ ⊗ curry ψ) ⨟ comp`, as systems on the state set
`KL`.  The left-hand side is the system of the representative
`(χ ⊗ id_{L y^L}) ⨟ ψ` of the composite.  The type ascription uses
`(K y^K) ⊗ (L y^L) = KL y^{KL}`, which holds by definition. -/
theorem curry_comp (χ : Harness p K q) (ψ : Harness q L r) :
    curry (χ.comp ψ) = ((curry χ ⊗ₗ curry ψ) ≫ ihomComp p q r : Sys (K × L) (ihom p r)) := rfl

/-- The equation `curry_comp` with the library's parallel product of systems
`Sys.tensor`. -/
theorem curry_comp' (χ : Harness p K q) (ψ : Harness q L r) :
    curry (χ.comp ψ) = Sys.tensor (curry χ) (curry ψ) ≫ ihomComp p q r := rfl

/-! ## The identity -/

/-- The lens `1 y^1 → [p, p]` that names the identity: its one
position goes to the identity lens `id_p`, and every direction goes back to the
one state.  It is a system over `[p, p]` with one state. -/
def ihomId (p : Poly.{u}) : stateSys PUnit ⟶ ihom p p :=
  ⟨fun _ => 𝟙 p, fun _ _ => PUnit.unit⟩

/-- The lens that names the identity is the transpose of the right unitor
`p ⊗ y ≅ p`.  Here `1 y^1` and `y` are the same interface by definition. -/
theorem ihomId_eq_curryLens (p : Poly.{u}) :
    ihomId p = curryLens p Poly.y p (tensorRightUnitor p).hom := rfl

/-- Currying carries the identity harness on `p` to the lens that
names the identity. -/
theorem curry_id (p : Poly.{u}) : curry (Harness.id p) = ihomId p := rfl

/-! ## The parallel product -/

/-- The lens `[p, q] ⊗ [p', q'] → [p ⊗ p', q ⊗ q']`.  Forward, it
takes the parallel product of the two lenses: `(f, g) ↦ f ⊗ g`.  Backward at
`(f, g)`, the direction `((o, o'), (d, d'))` goes to the pair of the direction
`(o, d)` at `f` and the direction `(o', d')` at `g`. -/
def ihomTensor (p q p' q' : Poly.{u}) : (ihom p q ⊗ ihom p' q') ⟶ ihom (p ⊗ p') (q ⊗ q') where
  fwd fg := fg.1 ⊗ₗ fg.2
  bwd _ od := (⟨od.1.1, od.2.1⟩, ⟨od.1.2, od.2.2⟩)

theorem ihomTensor_fwd (f : p ⟶ q) (g : p' ⟶ q') :
    (ihomTensor p q p' q').fwd (f, g) = f ⊗ₗ g := rfl

theorem ihomTensor_bwd (f : p ⟶ q) (g : p' ⟶ q') (o : p.pos) (o' : p'.pos)
    (d : q.dir (f.fwd o)) (d' : q'.dir (g.fwd o')) :
    (ihomTensor p q p' q').bwd (f, g) ⟨(o, o'), (d, d')⟩ = (⟨o, d⟩, ⟨o', d'⟩) := rfl

/-- The canonical identification `(p ⊗ p') ⊗ (a ⊗ b) ≅ (p ⊗ a) ⊗ (p' ⊗ b)` that
exchanges the two middle factors.  The library's `Harness.interchangeState` is
the case of two state systems. -/
def tensorInterchange (p p' a b : Poly.{u}) : ((p ⊗ p') ⊗ (a ⊗ b)) ⟶ ((p ⊗ a) ⊗ (p' ⊗ b)) :=
  ⟨fun o => ((o.1.1, o.2.1), (o.1.2, o.2.2)), fun _ d => ((d.1.1, d.2.1), (d.1.2, d.2.2))⟩

theorem interchangeState_eq (p p' : Poly.{u}) (K L : Type u) :
    Harness.interchangeState p p' K L = tensorInterchange p p' (stateSys K) (stateSys L) := rfl

/-- The lens `ihomTensor` is the one that the closed structure determines: it is
the transpose of the parallel product of the two evaluation lenses. -/
theorem ihomTensor_eq_curryLens (p q p' q' : Poly.{u}) :
    ihomTensor p q p' q' =
      curryLens (p ⊗ p') (ihom p q ⊗ ihom p' q') (q ⊗ q')
        (tensorInterchange p p' (ihom p q) (ihom p' q') ≫ (ihomEval p q ⊗ₗ ihomEval p' q')) := rfl

/-- The parallel product for arbitrary parameter interfaces. -/
theorem curryLens_tensor (χ : (p ⊗ a) ⟶ q) (ψ : (p' ⊗ b) ⟶ q') :
    curryLens (p ⊗ p') (a ⊗ b) (q ⊗ q') (tensorInterchange p p' a b ≫ (χ ⊗ₗ ψ)) =
      (curryLens p a q χ ⊗ₗ curryLens p' b q' ψ) ≫ ihomTensor p q p' q' := rfl

/-- Currying carries the parallel product `χ ⊠ ψ` of harnesses to
the parallel product of their systems followed by the lens
`[p, q] ⊗ [p', q'] → [p ⊗ p', q ⊗ q']`, as systems on the state set `KL`. -/
theorem curry_tensor (χ : Harness p K q) (ψ : Harness p' L q') :
    curry (χ ⊠ ψ) =
      ((curry χ ⊗ₗ curry ψ) ≫ ihomTensor p q p' q' : Sys (K × L) (ihom (p ⊗ p') (q ⊗ q'))) := rfl

/-- The equation `curry_tensor` with the library's parallel product of systems
`Sys.tensor`. -/
theorem curry_tensor' (χ : Harness p K q) (ψ : Harness p' L q') :
    curry (χ ⊠ ψ) = Sys.tensor (curry χ) (curry ψ) ≫ ihomTensor p q p' q' := rfl

/-! ## The category of coalgebras -/

/-- A coalgebra of the polynomial functor `r`: a state set together with a
system over `r` on it. -/
structure Coalg (r : Poly.{u}) : Type (u + 1) where
  /-- The state set. -/
  carrier : Type u
  /-- The structure map `carrier → r(carrier)`, given as a system. -/
  sys : Sys carrier r

namespace Coalg

/-- A morphism of `r`-coalgebras: a function between the state sets that
commutes with the structure maps. -/
structure Hom (A B : Coalg r) : Type u where
  /-- The function between the state sets. -/
  toFun : A.carrier → B.carrier
  /-- It commutes with the structure maps. -/
  isCoalgHom : Sys.IsCoalgHom A.sys B.sys toFun

theorem Hom.ext {A B : Coalg r} : ∀ {f g : Hom A B}, f.toFun = g.toFun → f = g
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

/-- The coalgebras of the polynomial functor `r` and their morphisms form a
category. -/
instance category (r : Poly.{u}) : Category.{u} (Coalg r) where
  Hom := Hom
  id _ := ⟨fun s => s, fun _ => rfl⟩
  comp f g := ⟨fun s => g.toFun (f.toFun s),
    fun s => (congrArg (r.map g.toFun) (f.isCoalgHom s)).trans (g.isCoalgHom (f.toFun s))⟩
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- Two coalgebras are isomorphic exactly when some bijection of their state
sets is a morphism of coalgebras. -/
theorem nonempty_iso_iff (A B : Coalg r) :
    Nonempty (A ≅ B) ↔ ∃ b : A.carrier ≃ B.carrier, Sys.IsCoalgHom A.sys B.sys b := by
  constructor
  · rintro ⟨i⟩
    exact ⟨⟨i.hom.toFun, i.inv.toFun,
        fun s => congrFun (congrArg Hom.toFun i.hom_inv_id) s,
        fun s => congrFun (congrArg Hom.toFun i.inv_hom_id) s⟩, i.hom.isCoalgHom⟩
  · rintro ⟨b, hb⟩
    exact ⟨⟨⟨b, hb⟩, ⟨b.symm, hb.symm⟩, Hom.ext (funext b.symm_apply_apply),
        Hom.ext (funext b.apply_symm_apply)⟩⟩

end Coalg

/-- The `[p, q]`-coalgebra of a harness: its coordination-state set with its
system. -/
def Harness.toCoalg (χ : Harness p K q) : Coalg (ihom p q) :=
  ⟨K, curry χ⟩

/-- Two harnesses are state-isomorphic exactly when their coalgebras are
isomorphic in the category of `[p, q]`-coalgebras. -/
theorem Harness.stateIso_iff_nonempty_iso (χ : Harness p K q) (χ' : Harness p K' q) :
    χ ∼ χ' ↔ Nonempty (χ.toCoalg ≅ χ'.toCoalg) :=
  (Harness.stateIso_iff_isCoalgHom χ χ').trans
    (Coalg.nonempty_iso_iff χ.toCoalg χ'.toCoalg).symm

/-! ## The hom-sets of `Harn` -/

namespace Coalg

/-- Isomorphism of coalgebras, as an equivalence relation. -/
def isoSetoid (r : Poly.{u}) : Setoid (Coalg r) :=
  ⟨fun A B => Nonempty (A ≅ B),
    ⟨fun A => ⟨Iso.refl A⟩, fun ⟨i⟩ => ⟨i.symm⟩, fun ⟨i⟩ ⟨j⟩ => ⟨i ≪≫ j⟩⟩⟩

/-- The composite of a `[p, q]`-coalgebra and a `[q, r]`-coalgebra: the parallel
product of the two systems followed by the composition lens, on the product of
the state sets. -/
def seq (A : Coalg (ihom p q)) (B : Coalg (ihom q r)) : Coalg (ihom p r) :=
  ⟨A.carrier × B.carrier, Sys.tensor A.sys B.sys ≫ ihomComp p q r⟩

/-- The one-state `[p, p]`-coalgebra given by the lens that names the
identity. -/
def one (p : Poly.{u}) : Coalg (ihom p p) :=
  ⟨PUnit, ihomId p⟩

/-- The composite of coalgebras respects isomorphism. -/
theorem seq_congr {A A' : Coalg (ihom p q)} {B B' : Coalg (ihom q r)}
    (hA : Nonempty (A ≅ A')) (hB : Nonempty (B ≅ B')) : Nonempty (A.seq B ≅ A'.seq B') := by
  obtain ⟨b, hb⟩ := (nonempty_iso_iff A A').mp hA
  obtain ⟨c, hc⟩ := (nonempty_iso_iff B B').mp hB
  refine (nonempty_iso_iff _ _).mpr ⟨b.prodCongr c, ?_⟩
  have eb := (Sys.eq_stateIso_comp_iff_isCoalgHom b A.sys A'.sys).mpr hb
  have ec := (Sys.eq_stateIso_comp_iff_isCoalgHom c B.sys B'.sys).mpr hc
  refine (Sys.eq_stateIso_comp_iff_isCoalgHom (b.prodCongr c) (A.seq B).sys (A'.seq B').sys).mp ?_
  show Sys.tensor A.sys B.sys ≫ ihomComp p q r = _
  rw [eb, ec]
  rfl

end Coalg

/-- The coalgebra of a sequential composite is the composite of the
coalgebras (`curry_comp`). -/
theorem Harness.toCoalg_comp (χ : Harness p K q) (ψ : Harness q L r) :
    (χ.comp ψ).toCoalg = χ.toCoalg.seq ψ.toCoalg := rfl

/-- The coalgebra of the identity harness (`curry_id`). -/
theorem Harness.toCoalg_id (p : Poly.{u}) : (Harness.id p).toCoalg = Coalg.one p := rfl

/-- The set of isomorphism classes of `r`-coalgebras.  The state sets range
over the universe `u`, so it lives in `Type (u + 1)`, as the hom-sets of `Harn`
do. -/
def CoalgClass (r : Poly.{u}) : Type (u + 1) :=
  Quotient (Coalg.isoSetoid r)

namespace CoalgClass

/-- The isomorphism class of a coalgebra. -/
def mk (A : Coalg r) : CoalgClass r :=
  Quotient.mk _ A

/-- The composite of a class of `[p, q]`-coalgebras and a class of
`[q, r]`-coalgebras. -/
def seq (c : CoalgClass (ihom p q)) (d : CoalgClass (ihom q r)) : CoalgClass (ihom p r) :=
  Quotient.liftOn₂ c d (fun A B => mk (A.seq B))
    (fun _ _ _ _ hA hB => Quotient.sound (Coalg.seq_congr hA hB))

end CoalgClass

/-- Harnesses with socket `p` and external interface `q`, with any
coordination-state set, are the `[p, q]`-coalgebras. -/
def HarnessRep.curryEquiv (p q : Poly.{u}) : HarnessRep p q ≃ Coalg (ihom p q) where
  toFun x := x.lens.toCoalg
  invFun A := ⟨A.carrier, curry.symm A.sys⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The hom-set `Harn(p, q)` is in bijection with the set of isomorphism
classes of `[p, q]`-coalgebras. -/
def HarnClass.curryEquiv (p q : Poly.{u}) : HarnClass p q ≃ CoalgClass (ihom p q) :=
  Quotient.congr (HarnessRep.curryEquiv p q)
    fun x y => Harness.stateIso_iff_nonempty_iso x.lens y.lens

theorem HarnClass.curryEquiv_mk (χ : Harness p K q) :
    HarnClass.curryEquiv p q (HarnClass.mk χ) = CoalgClass.mk χ.toCoalg := rfl

/-- The bijection carries sequential composition in `Harn` to the composite of
classes of coalgebras. -/
theorem HarnClass.curryEquiv_comp (c : HarnClass p q) (d : HarnClass q r) :
    HarnClass.curryEquiv p r (c.comp d) =
      (HarnClass.curryEquiv p q c).seq (HarnClass.curryEquiv q r d) := by
  induction c using HarnClass.ind with
  | h K χ =>
    induction d using HarnClass.ind with
    | h L ψ => rfl

/-- The bijection carries the identity of `Harn` to the class of the lens that
names the identity. -/
theorem HarnClass.curryEquiv_id (p : Poly.{u}) :
    HarnClass.curryEquiv p p (HarnClass.id p) = CoalgClass.mk (Coalg.one p) := rfl

/-- The polynomial interfaces, as the objects of the category whose morphisms
`p → q` are the isomorphism classes of `[p, q]`-coalgebras. -/
def IHomCoalg : Type (u + 1) :=
  Poly.{u}

namespace IHomCoalg

/-- Regard a polynomial interface as an object of `IHomCoalg`. -/
def of (p : Poly.{u}) : IHomCoalg.{u} := p

/-- The polynomial interface underlying an object of `IHomCoalg`. -/
def poly (p : IHomCoalg.{u}) : Poly.{u} := p

/-- The category whose objects are the polynomial interfaces and whose
morphisms `p → q` are the isomorphism classes of `[p, q]`-coalgebras.
Composition is `CoalgClass.seq`, and the identity on `p` is the class of the
lens that names the identity.  The category laws are transported from `Harn`
along the bijections `HarnClass.curryEquiv`, which carry composition to
composition and identities to identities. -/
instance category : Category.{u + 1} IHomCoalg.{u} where
  Hom p q := CoalgClass (ihom p.poly q.poly)
  id p := CoalgClass.mk (Coalg.one p.poly)
  comp c d := CoalgClass.seq c d
  id_comp {p q} x := by
    obtain ⟨c, rfl⟩ := (HarnClass.curryEquiv p.poly q.poly).surjective x
    show (CoalgClass.mk (Coalg.one p.poly)).seq (HarnClass.curryEquiv p.poly q.poly c) = _
    rw [← HarnClass.curryEquiv_id, ← HarnClass.curryEquiv_comp, HarnClass.id_comp]
  comp_id {p q} x := by
    obtain ⟨c, rfl⟩ := (HarnClass.curryEquiv p.poly q.poly).surjective x
    show (HarnClass.curryEquiv p.poly q.poly c).seq (CoalgClass.mk (Coalg.one q.poly)) = _
    rw [← HarnClass.curryEquiv_id, ← HarnClass.curryEquiv_comp, HarnClass.comp_id]
  assoc {p q r s} x y z := by
    obtain ⟨c, rfl⟩ := (HarnClass.curryEquiv p.poly q.poly).surjective x
    obtain ⟨d, rfl⟩ := (HarnClass.curryEquiv q.poly r.poly).surjective y
    obtain ⟨e, rfl⟩ := (HarnClass.curryEquiv r.poly s.poly).surjective z
    show ((HarnClass.curryEquiv p.poly q.poly c).seq (HarnClass.curryEquiv q.poly r.poly d)).seq
        (HarnClass.curryEquiv r.poly s.poly e) =
      (HarnClass.curryEquiv p.poly q.poly c).seq
        ((HarnClass.curryEquiv q.poly r.poly d).seq (HarnClass.curryEquiv r.poly s.poly e))
    rw [← HarnClass.curryEquiv_comp, ← HarnClass.curryEquiv_comp, ← HarnClass.curryEquiv_comp,
      ← HarnClass.curryEquiv_comp, HarnClass.assoc]

end IHomCoalg

/-- Currying as a functor from `Harn`.  It is the identity on objects and sends
a harness class to the isomorphism class of its coalgebra. -/
def Harn.curryFunctor : Harn.{u} ⥤ IHomCoalg.{u} where
  obj p := IHomCoalg.of p.poly
  map {p q} c := HarnClass.curryEquiv p.poly q.poly c
  map_id p := HarnClass.curryEquiv_id p.poly
  map_comp c d := HarnClass.curryEquiv_comp c d

/-- The functor is the identity on objects. -/
theorem Harn.curryFunctor_obj (p : Harn.{u}) : (Harn.curryFunctor.obj p).poly = p.poly := rfl

/-- The functor is a bijection on every hom-set.  A functor that is the
identity on objects (`Harn.curryFunctor_obj`) and a bijection on every hom-set
is an isomorphism of categories. -/
theorem Harn.curryFunctor_map_bijective (p q : Harn.{u}) :
    Function.Bijective (Harn.curryFunctor.map (X := p) (Y := q)) :=
  (HarnClass.curryEquiv p.poly q.poly).bijective

/-! ## The state-holding product -/

/-- The state-holding product of two systems, a system over the product
interface on the product of the state sets.  It shows both readouts.  A
direction of the first interface updates the first state and holds the second,
and a direction of the second interface updates the second state and holds the
first. -/
def Sys.hprod (φ : Sys K a) (ψ : Sys L b) : Sys (K × L) (a ×ₚ b) :=
  ⟨fun s => (φ.readout s.1, ψ.readout s.2),
    fun s => Sum.elim (fun d => (φ.update s.1 d, s.2)) (fun d => (s.1, ψ.update s.2 d))⟩

/-- The lens `[p, q] × [p', q'] → [p × p', q × q']`.  Forward, it takes the
product of the two lenses: `(f, g) ↦ f × g`.  Backward at `(f, g)`, a direction
`((o, o'), d)` with `d` from `q` goes to the direction `(o, d)` at `f`, and one
with `d` from `q'` goes to the direction `(o', d)` at `g`. -/
def ihomProd (p q p' q' : Poly.{u}) : (ihom p q ×ₚ ihom p' q') ⟶ ihom (p ×ₚ p') (q ×ₚ q') where
  fwd fg := Lens.prod fg.1 fg.2
  bwd _ od := Sum.elim (fun d => .inl ⟨od.1.1, d⟩) (fun d => .inr ⟨od.1.2, d⟩) od.2

/-- Currying carries the state-holding product `χ ×ₕ ψ` of harnesses to the
state-holding product of their systems followed by the lens
`[p, q] × [p', q'] → [p × p', q × q']`. -/
theorem curry_hprod (χ : Harness p K q) (ψ : Harness p' L q') :
    curry (χ ×ₕ ψ) = Sys.hprod (curry χ) (curry ψ) ≫ ihomProd p q p' q' := by
  refine Lens.ext' ?_ ?_
  · funext kl
    exact Lens.ext' rfl (by rintro o (d | d) <;> rfl)
  · rintro kl ⟨o, d | d⟩ <;> rfl

end AgentHarness
