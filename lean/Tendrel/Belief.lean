/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Tactic.Ring
public import Tendrel.Fixtures

/-!
# The belief at a variable of a factor graph

`FactorGraph.incidence G` is the graph on the variables and the factors of `G`.
`FactorGraph.Messages.belief m v` is the product of the messages of `m` to the variable `v`.
`FactorGraph.belief_iterate_step_eq_marginal` is for a graph whose incidence graph is a tree,
over a commutative semiring and finite domains with decidable equality. It takes `n + 1` as the
count of the nodes or more. It states that the belief after `n` rounds of `FactorGraph.step`
from each start is `FactorGraph.marginal`. `FactorGraph.stepWith`, `FactorGraph.marginalWith` and
`FactorGraph.Messages.beliefWith` are the round, the marginal and the belief with a weight for
each value of each variable. `FactorGraph.eliminateWith` is the graph without a variable, and
`FactorGraph.erase` is the graph without a factor. `apart φ ψ` is the graph of two factors on
two variables with one variable in each scope. `belief_iterate_one_chain_two_ne` and
`belief_iterate_apart_zero_ne` give a belief that is not the marginal, in a chain after one
round and in `apart` after each count of rounds.
-/

@[expose] public section

universe u v w x

namespace Tendrel

namespace FactorGraph

variable {V : Type u} {F : Type v} {R : Type w}

/-- The graph on `V ⊕ F` where `inl v` is adjacent to `inr f` exactly when `v ∈ G.scope f`. -/
def incidence (G : FactorGraph V F R) : SimpleGraph (V ⊕ F) where
  Adj
    | .inl v, .inr f => v ∈ G.scope f
    | .inr f, .inl v => v ∈ G.scope f
    | _, _ => False
  symm := ⟨by rintro (v | f) (w | g) h <;> exact h⟩
  loopless := ⟨by rintro (v | f) h <;> exact h⟩

/-- The product, over the factors with `v` in their scope, of the messages to `v`. -/
def Messages.belief {G : FactorGraph V F R} [Fintype F] [DecidableEq V] [CommMonoid R]
    (m : G.Messages) (v : V) (x : G.dom v) : R :=
  ∏ f : {f : F // v ∈ G.scope f}, m.toVar f ⟨v, f.property⟩ x

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `v` be the one variable of the scope of `f`. One round gives the message from `f` to
`v` as a sum of the factor. The sum is over the assignments of the scope with the value `x` at
`v`. -/
theorem toVar_step_of_forall_eq (G : FactorGraph V F R) [Fintype F] [DecidableEq V]
    [DecidableEq F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (m : G.Messages) {f : F} {v : G.scope f} (hv : ∀ u : G.scope f, u = v) (x : G.dom v) :
    (G.step m).toVar f v x = ∑ a : ((u : G.scope f) → G.dom u) with a v = x, G.factor f a := by
  have : IsEmpty {u : G.scope f // u ≠ v} := ⟨fun u => u.property (hv u.val)⟩
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Two families of messages with the same messages to the factors and the same messages to
the variables are equal. -/
theorem Messages.ext {G : FactorGraph V F R} {m m' : G.Messages}
    (hf : m.toFactor = m'.toFactor) (hv : m.toVar = m'.toVar) : m = m' := by
  cases m
  cases m'
  cases hf
  cases hv
  rfl

section Weight

variable [Fintype F] [DecidableEq V] [DecidableEq F] [CommSemiring R]

/-- One round with a weight `π v x` for each value of each variable. The message from a
variable is the message of `G.step` times the weight. The message from a factor is the message
of `G.step`. -/
def stepWith (G : FactorGraph V F R) [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)]
    (π : ∀ v, G.dom v → R) (m : G.Messages) : G.Messages where
  toFactor f v x := π v x * (G.step m).toFactor f v x
  toVar := (G.step m).toVar

/-- The belief of `m` at `v` times the weight `π v x`. -/
def Messages.beliefWith {G : FactorGraph V F R} (m : G.Messages) (π : ∀ v, G.dom v → R) (v : V)
    (x : G.dom v) : R :=
  π v x * m.belief v x

/-- The sum, over the full assignments with value `x` at `v`, of the product of the weights
and of the factors. -/
def marginalWith (G : FactorGraph V F R) [Fintype V] [∀ u, Fintype (G.dom u)]
    [∀ u, DecidableEq (G.dom u)] (π : ∀ v, G.dom v → R) (v : V) (x : G.dom v) : R :=
  ∑ a : (∀ u, G.dom u) with a v = x, (∏ u, π u (a u)) * ∏ f, G.factor f (fun u => a u)

omit [Fintype F] [DecidableEq F] [CommSemiring R] in
/-- The assignment of the scope of `f` with the value `y` at `u` and the values of `a` at the
other variables. -/
def extendScope (G : FactorGraph V F R) {u : V} {f : F}
    (a : (s : (G.scope f).subtype (· ≠ u)) → G.dom s) (y : G.dom u) : (s : G.scope f) → G.dom s :=
  fun w => if h : (w : V) = u then h ▸ y else a ⟨⟨w, h⟩, Finset.mem_subtype.mpr w.property⟩

omit [Fintype F] [DecidableEq F] in
/-- The graph on the variables other than `u`. A factor with `u` in its scope sums over the
values of `u` with the weights `π u`. Each other factor keeps its values. -/
def eliminateWith (G : FactorGraph V F R) [∀ t, Fintype (G.dom t)] (π : ∀ v, G.dom v → R)
    (u : V) : FactorGraph {t : V // t ≠ u} F R where
  dom t := G.dom t
  scope f := (G.scope f).subtype (· ≠ u)
  factor f a :=
    if hu : u ∈ G.scope f then ∑ y : G.dom u, π u y * G.factor f (G.extendScope a y)
    else G.factor f fun w => a ⟨⟨w, fun h => hu (h ▸ w.property)⟩,
      Finset.mem_subtype.mpr w.property⟩

omit [Fintype F] [DecidableEq F] in
instance (G : FactorGraph V F R) [∀ t, Fintype (G.dom t)] (π : ∀ v, G.dom v → R) (u : V) :
    ∀ t, Fintype ((G.eliminateWith π u).dom t) :=
  fun t => inferInstanceAs (Fintype (G.dom t))

omit [Fintype F] [DecidableEq F] in
instance (G : FactorGraph V F R) [∀ t, Fintype (G.dom t)] [∀ t, DecidableEq (G.dom t)]
    (π : ∀ v, G.dom v → R) (u : V) : ∀ t, DecidableEq ((G.eliminateWith π u).dom t) :=
  fun t => inferInstanceAs (DecidableEq (G.dom t))

omit [Fintype F] [DecidableEq V] [DecidableEq F] [CommSemiring R] in
/-- The graph on the factors other than `g`. -/
def erase (G : FactorGraph V F R) (g : F) : FactorGraph V {k : F // k ≠ g} R where
  dom := G.dom
  scope k := G.scope k
  factor k := G.factor k

omit [Fintype F] [DecidableEq V] [DecidableEq F] [CommSemiring R] in
instance (G : FactorGraph V F R) [∀ t, Fintype (G.dom t)] (g : F) :
    ∀ t, Fintype ((G.erase g).dom t) :=
  fun t => inferInstanceAs (Fintype (G.dom t))

omit [Fintype F] [DecidableEq V] [DecidableEq F] [CommSemiring R] in
instance (G : FactorGraph V F R) [∀ t, DecidableEq (G.dom t)] (g : F) :
    ∀ t, DecidableEq ((G.erase g).dom t) :=
  fun t => inferInstanceAs (DecidableEq (G.dom t))

omit [Fintype F] [DecidableEq F] in
/-- For `v` in the scope of `g`, the weight `π v x` times a sum of the factor `g`. The sum is
over the assignments of the scope with the value `x` at `v`. For each other `v`, the weight
`π v x`. -/
def weightErase (G : FactorGraph V F R) [∀ t, Fintype (G.dom t)] [∀ t, DecidableEq (G.dom t)]
    (π : ∀ v, G.dom v → R) (g : F) (v : V) (x : G.dom v) : R :=
  π v x * if h : v ∈ G.scope g then
    ∑ a : ((s : G.scope g) → G.dom s) with a ⟨v, h⟩ = x, G.factor g a else 1

omit [Fintype F] [DecidableEq F] in
/-- The messages of `m` between the factors and the variables other than `u`. -/
def Messages.eliminate {G : FactorGraph V F R} [∀ t, Fintype (G.dom t)] (m : G.Messages)
    (π : ∀ v, G.dom v → R) (u : V) : (G.eliminateWith π u).Messages where
  toFactor f t x := m.toFactor f ⟨t.val.val, Finset.mem_subtype.mp t.property⟩ x
  toVar f t x := m.toVar f ⟨t.val.val, Finset.mem_subtype.mp t.property⟩ x

omit [Fintype F] [DecidableEq V] [DecidableEq F] [CommSemiring R] in
/-- The messages of `m` between the variables and the factors other than `g`. -/
def Messages.erase {G : FactorGraph V F R} (m : G.Messages) (g : F) : (G.erase g).Messages where
  toFactor k := m.toFactor k
  toVar k := m.toVar k

omit [DecidableEq V] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `q k` be equivalent to `p k`. A product over the `k` with `p k` is a term for `g` times
a product over the `k` other than `g` with `q k`. The term for `g` is the term at `g` when
`p g` holds, and `1` when it does not. -/
theorem prod_subtype_eq_dite_mul_prod_subtype (g : F) (p : F → Prop) [DecidablePred p]
    (q : {k : F // k ≠ g} → Prop) [DecidablePred q] (hpq : ∀ k, q k ↔ p k)
    (φ : {k : F // p k} → R) :
    ∏ k : {k : F // p k}, φ k =
      (if h : p g then φ ⟨g, h⟩ else 1) *
        ∏ k : {k : {k : F // k ≠ g} // q k}, φ ⟨k.val, (hpq k.val).mp k.property⟩ := by
  by_cases h : p g
  · rw [dite_eq_left h, Fintype.prod_eq_mul_prod_subtype_ne φ ⟨g, h⟩]
    congr 1
    exact Fintype.prod_equiv
      ⟨fun i => ⟨⟨i.val.val, fun e => i.property (Subtype.ext e)⟩, (hpq _).mpr i.val.property⟩,
        fun k => ⟨⟨k.val.val, (hpq _).mp k.property⟩,
          fun e => k.val.property (congrArg Subtype.val e)⟩,
        fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl
  · rw [dite_eq_right h, one_mul]
    exact Fintype.prod_equiv
      ⟨fun i => ⟨⟨i.val, fun e => h (e ▸ i.property)⟩, (hpq _).mpr i.property⟩,
        fun k => ⟨k.val.val, (hpq _).mp k.property⟩, fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

section Erase

variable (G : FactorGraph V F R) [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)]
  (π : ∀ v, G.dom v → R) (g : F)

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let the message from `g` to each variable of its scope be the sum of `g`. Take the messages
of one weighted round of `G` between the variables and the factors other than `g`. They are one
weighted round of `G.erase g` with the weights `G.weightErase π g`. -/
theorem erase_stepWith (m : G.Messages)
    (hm : ∀ (t : V) (h : t ∈ G.scope g) (x : G.dom t), m.toVar g ⟨t, h⟩ x =
      ∑ a : ((s : G.scope g) → G.dom s) with a ⟨t, h⟩ = x, G.factor g a) :
    (G.stepWith π m).erase g = (G.erase g).stepWith (G.weightErase π g) (m.erase g) := by
  have htf : ((G.stepWith π m).erase g).toFactor =
      ((G.erase g).stepWith (G.weightErase π g) (m.erase g)).toFactor := by
    funext k t x
    change π t x * ∏ k' : {k' : F // k' ≠ k.val ∧ (t : V) ∈ G.scope k'},
        m.toVar k' ⟨t, k'.property.2⟩ x =
      (π t x * if h : (t : V) ∈ G.scope g then
        ∑ a : ((s : G.scope g) → G.dom s) with a ⟨t, h⟩ = x, G.factor g a else 1) *
      ∏ k' : {k' : {k : F // k ≠ g} // k' ≠ k ∧ (t : V) ∈ G.scope k'},
        m.toVar k' ⟨t, k'.property.2⟩ x
    rw [prod_subtype_eq_dite_mul_prod_subtype g _ (fun k' => k' ≠ k ∧ (t : V) ∈ G.scope k')
      (fun k' => by simp [Subtype.ext_iff]), ← mul_assoc]
    congr 2
    by_cases ht : (t : V) ∈ G.scope g
    · rw [dite_eq_left ht, dite_eq_left ⟨fun e => k.property e.symm, ht⟩]
      exact hm _ ht x
    · rw [dite_eq_right ht, dite_eq_right fun h => ht h.2]
  exact Messages.ext htf rfl

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let the message from `g` to each variable of its scope be the sum of `g`. The weighted
belief of the messages of `G.erase g` is the weighted belief of `m`. -/
theorem beliefWith_erase (m : G.Messages)
    (hm : ∀ (t : V) (h : t ∈ G.scope g) (x : G.dom t), m.toVar g ⟨t, h⟩ x =
      ∑ a : ((s : G.scope g) → G.dom s) with a ⟨t, h⟩ = x, G.factor g a)
    (v : V) (x : G.dom v) :
    (m.erase g).beliefWith (G.weightErase π g) v x = m.beliefWith π v x := by
  change (π v x * if h : v ∈ G.scope g then
      ∑ a : ((s : G.scope g) → G.dom s) with a ⟨v, h⟩ = x, G.factor g a else 1) *
    ∏ k : {k : {k : F // k ≠ g} // v ∈ G.scope k}, m.toVar k ⟨v, k.property⟩ x =
      π v x * ∏ k : {k : F // v ∈ G.scope k}, m.toVar k ⟨v, k.property⟩ x
  rw [prod_subtype_eq_dite_mul_prod_subtype g _ (fun k => v ∈ G.scope k) (fun _ => Iff.rfl),
    ← mul_assoc]
  congr 2
  by_cases ht : v ∈ G.scope g
  · rw [dite_eq_left ht, dite_eq_left ht]
    exact (hm _ ht x).symm
  · rw [dite_eq_right ht, dite_eq_right ht]

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `w` be the one variable of the scope of `g`. The weighted marginal of `G.erase g` with
the weights `G.weightErase π g` is the weighted marginal of `G`. -/
theorem marginalWith_erase [Fintype V] {w : V} (hw : ∀ t, t ∈ G.scope g ↔ t = w) (v : V)
    (x : G.dom v) :
    (G.erase g).marginalWith (G.weightErase π g) v x = G.marginalWith π v x := by
  have hwm : w ∈ G.scope g := (hw w).mpr rfl
  change ∑ a : (∀ u, G.dom u) with a v = x, (∏ u, G.weightErase π g u (a u)) *
    ∏ k : {k : F // k ≠ g}, G.factor k (fun u => a u) = _
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∏ u, G.weightErase π g u (a u) =
      (∏ u, π u (a u)) * G.factor g (fun u => a u) := by
    unfold weightErase
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [Fintype.prod_eq_single w (fun t ht => dite_eq_right fun h => ht ((hw t).mp h)),
      dite_eq_left hwm]
    refine Finset.sum_eq_single_of_mem (f := G.factor g) (fun u : G.scope g => a u)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
      fun b hb hne => absurd (funext fun s => ?_) hne
    obtain ⟨s, hs⟩ := s
    obtain rfl := (hw s).mp hs
    exact (Finset.mem_filter.mp hb).2
  rw [Fintype.prod_eq_mul_prod_subtype_ne (fun f => G.factor f fun u => a u) g, ← mul_assoc,
    ← h1]

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `w` be the one variable of the scope of `g`. One weighted round gives the message from
`g` to each variable of its scope as the sum of `g`. -/
theorem toVar_stepWith_of_scope_eq {w : V} (hw : ∀ t, t ∈ G.scope g ↔ t = w) (m : G.Messages)
    (t : V) (h : t ∈ G.scope g) (x : G.dom t) :
    (G.stepWith π m).toVar g ⟨t, h⟩ x =
      ∑ a : ((s : G.scope g) → G.dom s) with a ⟨t, h⟩ = x, G.factor g a :=
  G.toVar_step_of_forall_eq m (v := ⟨t, h⟩)
    (fun s => Subtype.ext (((hw s).mp s.property).trans ((hw t).mp h).symm)) x

end Erase

section Eliminate

variable (G : FactorGraph V F R) (u : V)

omit [Fintype F] [DecidableEq F] [CommSemiring R] in
/-- Let `u` be in the scope of `f`. An assignment of the scope of `f` is a value of `u` and an
assignment of the other variables of the scope. -/
def scopeSplitEquiv {f : F} (hu : u ∈ G.scope f) :
    ((s : G.scope f) → G.dom s) ≃ G.dom u × ((s : (G.scope f).subtype (· ≠ u)) → G.dom s) where
  toFun a := (a ⟨u, hu⟩, fun s => a ⟨s.val, Finset.mem_subtype.mp s.property⟩)
  invFun p := G.extendScope p.2 p.1
  left_inv a := by
    funext s
    obtain ⟨s, hs⟩ := s
    by_cases h : s = u
    · subst h
      simp [extendScope]
    · simp [extendScope, h]
  right_inv p := by
    refine Prod.ext ?_ (funext fun s => ?_)
    · simp [extendScope]
    · exact dite_eq_right s.val.property

omit [Fintype F] [DecidableEq F] [CommSemiring R] in
/-- Let `u` not be in the scope of `f`. An assignment of the scope of `f` is an assignment of
the variables of the scope other than `u`. -/
def scopeSubtypeEquiv {f : F} (hu : u ∉ G.scope f) :
    ((s : G.scope f) → G.dom s) ≃ ((s : (G.scope f).subtype (· ≠ u)) → G.dom s) where
  toFun a s := a ⟨s.val, Finset.mem_subtype.mp s.property⟩
  invFun a w := a ⟨⟨w, fun h => hu (h ▸ w.property)⟩, Finset.mem_subtype.mpr w.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

omit [Fintype F] [DecidableEq F] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `u` be in the scope of `f`. A product over the variables of the scope other than `t` is
the term at `u` times a second product. The second product is over the variables of the scope
other than `u` and `t`. -/
theorem prod_scope_ne_of_mem {f : F} (hu : u ∈ G.scope f) (t : (G.scope f).subtype (· ≠ u))
    (ψ : G.scope f → R) :
    ∏ s : {s : G.scope f // s ≠ ⟨t.val, Finset.mem_subtype.mp t.property⟩}, ψ s =
      ψ ⟨u, hu⟩ * ∏ s : {s : (G.scope f).subtype (· ≠ u) // s ≠ t},
        ψ ⟨s.val.val, Finset.mem_subtype.mp s.val.property⟩ := by
  rw [Fintype.prod_eq_mul_prod_subtype_ne
    (fun s : {s : G.scope f // s ≠ ⟨t.val, Finset.mem_subtype.mp t.property⟩} => ψ s)
    ⟨⟨u, hu⟩, fun e => t.val.property (congrArg Subtype.val e).symm⟩]
  congr 1
  exact Fintype.prod_equiv
    ⟨fun i => ⟨⟨⟨i.val.val.val, fun e => i.property (Subtype.ext (Subtype.ext e))⟩,
        Finset.mem_subtype.mpr i.val.val.property⟩,
        fun e => i.val.property (Subtype.ext (congrArg (fun z => z.val.val) e))⟩,
      fun s => ⟨⟨⟨s.val.val.val, Finset.mem_subtype.mp s.val.property⟩,
        fun e => s.property
          (Subtype.ext (Subtype.ext (congrArg (fun z : G.scope f => (z : V)) e)))⟩,
        fun e => s.val.val.property (congrArg (fun z => z.val.val) e)⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

omit [Fintype F] [DecidableEq F] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `u` not be in the scope of `f`. A product over the variables of the scope other than
`t` is the product over the variables of the scope other than `u` and `t`. -/
theorem prod_scope_ne_of_notMem {f : F} (hu : u ∉ G.scope f)
    (t : (G.scope f).subtype (· ≠ u)) (ψ : G.scope f → R) :
    ∏ s : {s : G.scope f // s ≠ ⟨t.val, Finset.mem_subtype.mp t.property⟩}, ψ s =
      ∏ s : {s : (G.scope f).subtype (· ≠ u) // s ≠ t},
        ψ ⟨s.val.val, Finset.mem_subtype.mp s.val.property⟩ :=
  Fintype.prod_equiv
    ⟨fun i => ⟨⟨⟨i.val.val, fun e => hu (e ▸ i.val.property)⟩,
        Finset.mem_subtype.mpr i.val.property⟩,
        fun e => i.property (Subtype.ext (congrArg (fun z => z.val.val) e))⟩,
      fun s => ⟨⟨s.val.val.val, Finset.mem_subtype.mp s.val.property⟩,
        fun e => s.property
          (Subtype.ext (Subtype.ext (congrArg (fun z : G.scope f => (z : V)) e)))⟩,
      fun _ => rfl, fun _ => rfl⟩ _ _ fun _ => rfl

variable [∀ t, Fintype (G.dom t)] [∀ t, DecidableEq (G.dom t)] (π : ∀ v, G.dom v → R)

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let the message from `u` to each factor be the weight of `u`. Take the messages of one
weighted round of `G` between the factors and the variables other than `u`. They are one
weighted round of `G.eliminateWith π u`. -/
theorem eliminate_stepWith (m : G.Messages)
    (hm : ∀ (k : F) (h : u ∈ G.scope k) (y : G.dom u), m.toFactor k ⟨u, h⟩ y = π u y) :
    (G.stepWith π m).eliminate π u =
      (G.eliminateWith π u).stepWith (fun t => π t) (m.eliminate π u) := by
  refine Messages.ext ?_ ?_
  · funext k t x
    change π t.val.val x * ∏ k' : {k' : F // k' ≠ k ∧ (t.val : V) ∈ G.scope k'},
        m.toVar k' ⟨t.val.val, k'.property.2⟩ x =
      π t.val.val x * ∏ k' : {k' : F // k' ≠ k ∧ t.val ∈ (G.scope k').subtype (· ≠ u)},
        m.toVar k' ⟨t.val.val, Finset.mem_subtype.mp k'.property.2⟩ x
    congr 1
    exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun k' => by simp [Finset.mem_subtype])
      _ _ fun _ => rfl
  · funext k
    refine funext fun (t : (G.scope k).subtype (· ≠ u)) => funext fun (x : G.dom t.val) => ?_
    change ∑ a : ((s : G.scope k) → G.dom s) with
        a ⟨t.val.val, Finset.mem_subtype.mp t.property⟩ = x,
        G.factor k a * ∏ s : {s : G.scope k // s ≠ ⟨t.val.val, Finset.mem_subtype.mp t.property⟩},
          m.toFactor k s (a s) =
      ∑ a : ((s : (G.scope k).subtype (· ≠ u)) → G.dom s) with a t = x,
        (G.eliminateWith π u).factor k a * ∏ s : {s : (G.scope k).subtype (· ≠ u) // s ≠ t},
          m.toFactor k ⟨s.val.val, Finset.mem_subtype.mp s.val.property⟩ (a s)
    rw [Finset.sum_filter, Finset.sum_filter]
    by_cases hu : u ∈ G.scope k
    · rw [← (G.scopeSplitEquiv u hu).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
      refine Fintype.sum_congr _ _ fun a => ?_
      have e1 : ∀ y, (G.scopeSplitEquiv u hu).symm (y, a)
          ⟨t.val.val, Finset.mem_subtype.mp t.property⟩ = a t :=
        fun y => dite_eq_right t.val.property
      have e2 : (G.eliminateWith π u).factor k a =
          ∑ y, π u y * G.factor k ((G.scopeSplitEquiv u hu).symm (y, a)) := dite_eq_left hu
      have e3 : ∀ y, ∏ s : {s : G.scope k // s ≠ ⟨t.val.val, Finset.mem_subtype.mp t.property⟩},
          m.toFactor k s ((G.scopeSplitEquiv u hu).symm (y, a) s) =
            π u y * ∏ s : {s : (G.scope k).subtype (· ≠ u) // s ≠ t},
              m.toFactor k ⟨s.val.val, Finset.mem_subtype.mp s.val.property⟩ (a s) := by
        intro y
        rw [G.prod_scope_ne_of_mem u hu t
          (fun s => m.toFactor k s ((G.scopeSplitEquiv u hu).symm (y, a) s)), hm k hu]
        congr 1
        · congr 1
          exact dite_eq_left rfl
        · refine Fintype.prod_congr _ _ fun s => ?_
          congr 1
          exact dite_eq_right s.val.val.property
      simp only [e1, e3]
      by_cases hx : a t = x
      · rw [ite_eq_left hx, e2, Finset.sum_mul]
        refine Fintype.sum_congr _ _ fun y => ?_
        rw [ite_eq_left hx]
        ring
      · rw [ite_eq_right hx]
        simp only [ite_eq_right hx, Finset.sum_const_zero]
    · refine Fintype.sum_equiv (G.scopeSubtypeEquiv u hu) _ _ fun a => ?_
      have e2 : (G.eliminateWith π u).factor k (G.scopeSubtypeEquiv u hu a) = G.factor k a :=
        dite_eq_right hu
      rw [e2, G.prod_scope_ne_of_notMem u hu t (fun s => m.toFactor k s (a s))]
      rfl

omit [DecidableEq F] [∀ t, DecidableEq (G.dom t)] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- The weighted belief of the messages of `G.eliminateWith π u` at a variable other than `u`
is the weighted belief of `m` at that variable. -/
theorem beliefWith_eliminate (m : G.Messages) (v : {t : V // t ≠ u}) (x : G.dom v) :
    (m.eliminate π u).beliefWith (fun t => π t) v x = m.beliefWith π v x := by
  change π v.val x * ∏ k : {k : F // v ∈ (G.scope k).subtype (· ≠ u)},
      m.toVar k ⟨v.val, Finset.mem_subtype.mp k.property⟩ x =
    π v.val x * ∏ k : {k : F // (v : V) ∈ G.scope k}, m.toVar k ⟨v.val, k.property⟩ x
  congr 1
  exact Fintype.prod_equiv (Equiv.subtypeEquivRight fun k => Finset.mem_subtype) _ _ fun _ => rfl

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `u` be in the scope of `f` and of no other factor. One weighted round gives the message
from `u` to each factor as the weight of `u`. -/
theorem toFactor_stepWith_of_scope_iff {f : F} (hf : ∀ k, u ∈ G.scope k ↔ k = f)
    (m : G.Messages) (k : F) (h : u ∈ G.scope k) (y : G.dom u) :
    (G.stepWith π m).toFactor k ⟨u, h⟩ y = π u y := by
  have : IsEmpty {k' : F // k' ≠ k ∧ u ∈ G.scope k'} :=
    ⟨fun k' => k'.property.1 (((hf _).mp k'.property.2).trans ((hf _).mp h).symm)⟩
  change π u y * ∏ k' : {k' : F // k' ≠ k ∧ u ∈ G.scope k'}, m.toVar k' ⟨u, k'.property.2⟩ y = π u y
  rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one]

omit [DecidableEq F] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `u` be in the scope of `f` and of no other factor. The weighted marginal of
`G.eliminateWith π u` at a variable is the weighted marginal of `G` at that variable. -/
theorem marginalWith_eliminateWith [Fintype V] {f : F} (hf : ∀ k, u ∈ G.scope k ↔ k = f)
    (t : {t : V // t ≠ u}) (x : G.dom t) :
    (G.eliminateWith π u).marginalWith (fun t => π t) t x = G.marginalWith π t x := by
  classical
  have hsplit : ∀ (p : G.dom u × ∀ j : {j // j ≠ u}, G.dom j) (w : V) (h : w ≠ u),
      (Equiv.piSplitAt u G.dom).symm p w = p.2 ⟨w, h⟩ := fun p w h => dite_eq_right h
  have key : ∀ b : (∀ j : {j // j ≠ u}, G.dom j),
      (if b t = x then (∏ j : {j // j ≠ u}, π j (b j)) *
          ∏ g, (G.eliminateWith π u).factor g (fun w => b w) else 0) =
        ∑ y, if b t = x then
          (∏ j, π j ((Equiv.piSplitAt u G.dom).symm (y, b) j)) *
            ∏ g, G.factor g (fun w => (Equiv.piSplitAt u G.dom).symm (y, b) w) else 0 := by
    intro b
    by_cases hx : b t = x
    swap
    · simp only [ite_eq_right hx, Finset.sum_const_zero]
    have hπ : ∀ y, ∏ j, π j ((Equiv.piSplitAt u G.dom).symm (y, b) j) =
        π u y * ∏ j : {j // j ≠ u}, π j (b j) := by
      intro y
      rw [Fintype.prod_eq_mul_prod_subtype_ne _ u]
      congr 1
      · congr 1
        exact dite_eq_left rfl
      · refine Fintype.prod_congr _ _ fun j => ?_
        rw [hsplit _ _ j.property]
    have hrest : ∀ y, ∀ g ∈ Finset.univ.erase f,
        G.factor g (fun w => (Equiv.piSplitAt u G.dom).symm (y, b) ↑w) =
          (G.eliminateWith π u).factor g fun w => b ↑w := by
      intro y g hg
      have hg' : u ∉ G.scope g := fun h => Finset.ne_of_mem_erase hg ((hf g).mp h)
      refine Eq.trans ?_ (dite_eq_right hg').symm
      congr 1
      funext w
      exact hsplit _ _ _
    have hfst : (G.eliminateWith π u).factor f (fun w => b ↑w) =
        ∑ y, π u y * G.factor f (fun w => (Equiv.piSplitAt u G.dom).symm (y, b) ↑w) :=
      dite_eq_left ((hf f).mpr rfl)
    simp only [ite_eq_left hx]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), hfst, Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_congr _ _ fun y => ?_
    rw [hπ y, ← Finset.mul_prod_erase _ _ (Finset.mem_univ f), Finset.prod_congr rfl (hrest y)]
    ring
  unfold FactorGraph.marginalWith
  rw [Finset.sum_filter, Finset.sum_filter,
    ← (Equiv.piSplitAt u G.dom).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun b => ?_
  refine (key b).trans (Fintype.sum_congr _ _ fun y => ?_)
  rw [hsplit _ _ t.property]

end Eliminate

section Tree

omit [Fintype F] [DecidableEq F] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- With the incidence graph of `G` without the variable `u` a tree, the incidence graph of
`G.eliminateWith π u` is a tree. -/
theorem isTree_incidence_eliminateWith (G : FactorGraph V F R) [∀ t, Fintype (G.dom t)]
    (π : ∀ v, G.dom v → R) {u : V} (h : (G.incidence.induce {Sum.inl u}ᶜ).IsTree) :
    (G.eliminateWith π u).incidence.IsTree := by
  refine (SimpleGraph.Iso.isTree_iff
    ⟨⟨fun
        | .inl t => ⟨.inl t.val, fun e => t.property (Sum.inl.inj e)⟩
        | .inr k => ⟨.inr k, fun e => nomatch e⟩,
      fun
        | ⟨.inl t, h⟩ => .inl ⟨t, fun e => h (congrArg Sum.inl e)⟩
        | ⟨.inr k, _⟩ => .inr k,
      by rintro (t | k) <;> rfl, by rintro ⟨t | k, h⟩ <;> rfl⟩, ?_⟩).mpr h
  rintro (t | k) (t' | k')
  · exact Iff.rfl
  · exact Finset.mem_subtype.symm
  · exact Finset.mem_subtype.symm
  · exact Iff.rfl

omit [Fintype F] [DecidableEq V] [DecidableEq F] [CommSemiring R] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- With the incidence graph of `G` without the factor `g` a tree, the incidence graph of
`G.erase g` is a tree. -/
theorem isTree_incidence_erase (G : FactorGraph V F R) {g : F}
    (h : (G.incidence.induce {Sum.inr g}ᶜ).IsTree) : (G.erase g).incidence.IsTree := by
  refine (SimpleGraph.Iso.isTree_iff
    ⟨⟨fun
        | .inl t => ⟨.inl t, fun e => nomatch e⟩
        | .inr k => ⟨.inr k.val, fun e => k.property (Sum.inr.inj e)⟩,
      fun
        | ⟨.inl t, _⟩ => .inl t
        | ⟨.inr k, h⟩ => .inr ⟨k, fun e => h (congrArg Sum.inr e)⟩,
      by rintro (t | k) <;> rfl, by rintro ⟨t | k, h⟩ <;> rfl⟩, ?_⟩).mpr h
  rintro (t | k) (t' | k') <;> exact Iff.rfl

omit [DecidableEq V] [DecidableEq F] [CommSemiring R] in
-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- Let `G` have two or more nodes and an incidence graph that is a tree. `G` has a variable
other than `v` in the scope of one factor, or a factor with one variable in its scope. The
incidence graph without that node is a tree. -/
theorem exists_leaf_of_isTree [Fintype V] (G : FactorGraph V F R) (hG : G.incidence.IsTree)
    (v : V) (hc : 2 ≤ Fintype.card V + Fintype.card F) :
    (∃ u f, u ≠ v ∧ (∀ k, u ∈ G.scope k ↔ k = f) ∧
      (G.incidence.induce {Sum.inl u}ᶜ).IsTree) ∨
    (∃ g w, (∀ t, t ∈ G.scope g ↔ t = w) ∧ (G.incidence.induce {Sum.inr g}ᶜ).IsTree) := by
  classical
  have : Nontrivial (V ⊕ F) :=
    Fintype.one_lt_card_iff_nontrivial.mp (by rw [Fintype.card_sum]; omega)
  obtain ⟨a, b, hab, ha, hb⟩ := hG.exists_ne_and_degree_eq_one
  obtain ⟨l, hlv, hl⟩ : ∃ l, l ≠ Sum.inl v ∧ G.incidence.degree l = 1 := by
    by_cases h : a = Sum.inl v
    · exact ⟨b, fun e => hab (h.trans e.symm), hb⟩
    · exact ⟨a, h, ha⟩
  have htree : (G.incidence.induce {l}ᶜ).IsTree :=
    ⟨hG.connected.induce_compl_singleton_of_degree_eq_one hl, hG.isAcyclic.induce _⟩
  obtain ⟨z, hz, huniq⟩ := SimpleGraph.degree_eq_one_iff_existsUnique_adj.mp hl
  rcases l with u | g
  · rcases z with z | f
    · exact (hz : False).elim
    · exact Or.inl ⟨u, f, fun e => hlv (congrArg Sum.inl e),
        fun k => ⟨fun hk => Sum.inr.inj (huniq (.inr k) hk), fun e => e ▸ hz⟩, htree⟩
  · rcases z with w | z
    · exact Or.inr ⟨g, w,
        fun t => ⟨fun ht => Sum.inl.inj (huniq (.inl t) ht), fun e => e ▸ hz⟩, htree⟩
    · exact (hz : False).elim

end Tree

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- One weighted round with each weight `1` is one round. -/
theorem stepWith_one (G : FactorGraph V F R) [∀ u, Fintype (G.dom u)]
    [∀ u, DecidableEq (G.dom u)] : G.stepWith (fun _ _ => 1) = G.step :=
  funext fun _ => Messages.ext (funext fun _ => funext fun _ => funext fun _ => one_mul _) rfl

-- WITNESS: none (a step of the proof of belief_iterate_step_eq_marginal)
/-- On a tree with `N + 1` nodes, from each start `m`, the weighted belief after `N` or more
weighted rounds is the weighted marginal. -/
theorem beliefWith_iterate_stepWith_eq_marginalWith (N : ℕ) :
    ∀ {V : Type u} {F : Type v} (G : FactorGraph V F R) [Fintype V] [DecidableEq V] [Fintype F]
      [DecidableEq F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)]
      (π : ∀ v, G.dom v → R), G.incidence.IsTree → Fintype.card V + Fintype.card F = N + 1 →
      ∀ (m : G.Messages) (n : ℕ), N ≤ n → ∀ (v : V) (x : G.dom v),
        ((G.stepWith π)^[n] m).beliefWith π v x = G.marginalWith π v x := by
  induction N with
  | zero =>
    intro V F G _ _ _ _ _ _ π _ hc _ n _ v x
    have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
    have : IsEmpty F := Fintype.card_eq_zero_iff.mp (by omega)
    have : Unique V := (Fintype.card_eq_one_iff_nonempty_unique.mp (by omega)).some
    obtain rfl : v = default := Subsingleton.elim _ _
    unfold Messages.beliefWith Messages.belief marginalWith
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Finset.sum_filter]
    refine ((Fintype.sum_equiv (Equiv.piUnique G.dom) _ (fun y => if y = x then π default y else 0)
      fun a => ?_).trans (by simp)).symm
    rw [Fintype.prod_unique, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
    rfl
  | succ N ih =>
    intro V F G _ _ _ _ _ _ π hG hc m n hn v x
    obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    rcases G.exists_leaf_of_isTree hG v (by omega) with ⟨u, f, huv, hf, htree⟩ | ⟨g, w, hw, htree⟩
    · have hcomm : ∀ (k : ℕ) (m' : G.Messages),
          (∀ (k' : F) (h : u ∈ G.scope k') (y : G.dom u), m'.toFactor k' ⟨u, h⟩ y = π u y) →
          ((G.stepWith π)^[k] m').eliminate π u =
            ((G.eliminateWith π u).stepWith fun t => π t)^[k] (m'.eliminate π u) := by
        intro k
        induction k with
        | zero => intro m' _; rfl
        | succ k ihk =>
          intro m' hm'
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            ihk _ (G.toFactor_stepWith_of_scope_iff u π hf m'), G.eliminate_stepWith u π m' hm']
      have hcard : Fintype.card {t : V // t ≠ u} + Fintype.card F = N + 1 := by
        have : Fintype.card {t : V // t ≠ u} = Fintype.card V - 1 := Set.card_ne_eq u
        have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
        omega
      have key := ih (G.eliminateWith π u) (fun t => π t)
        (G.isTree_incidence_eliminateWith π htree) hcard ((G.stepWith π m).eliminate π u) n
        (by omega) ⟨v, fun e => huv e.symm⟩ x
      rw [← G.marginalWith_eliminateWith u π hf ⟨v, fun e => huv e.symm⟩ x, ← key,
        ← hcomm n _ (G.toFactor_stepWith_of_scope_iff u π hf m), beliefWith_eliminate]
    · have hcomm : ∀ (k : ℕ) (m' : G.Messages),
          (∀ (t : V) (h : t ∈ G.scope g) (x : G.dom t), m'.toVar g ⟨t, h⟩ x =
            ∑ a : ((s : G.scope g) → G.dom s) with a ⟨t, h⟩ = x, G.factor g a) →
          ((G.stepWith π)^[k] m').erase g =
            ((G.erase g).stepWith (G.weightErase π g))^[k] (m'.erase g) := by
        intro k
        induction k with
        | zero => intro m' _; rfl
        | succ k ihk =>
          intro m' hm'
          rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
            ihk _ (G.toVar_stepWith_of_scope_eq π g hw m'), G.erase_stepWith π g m' hm']
      have hcard : Fintype.card V + Fintype.card {k : F // k ≠ g} = N + 1 := by
        have : Fintype.card {k : F // k ≠ g} = Fintype.card F - 1 := Set.card_ne_eq g
        have : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨g⟩
        omega
      have key := ih (G.erase g) (G.weightErase π g) (G.isTree_incidence_erase htree) hcard
        ((G.stepWith π m).erase g) n (by omega) v x
      have hfin : ∀ (t : V) (h : t ∈ G.scope g) (x : G.dom t),
          ((G.stepWith π)^[n] (G.stepWith π m)).toVar g ⟨t, h⟩ x =
            ∑ a : ((s : G.scope g) → G.dom s) with a ⟨t, h⟩ = x, G.factor g a := by
        rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
        exact G.toVar_stepWith_of_scope_eq π g hw _
      rw [← G.marginalWith_erase π g hw v x, ← key,
        ← hcomm n _ (G.toVar_stepWith_of_scope_eq π g hw m), G.beliefWith_erase π g _ hfin]

end Weight

variable (G : FactorGraph V F R) [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F]
  [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]

/-- Let `n + 1` be the count of the nodes or more. On a tree, from each start `m`, the belief
after `n` rounds is the marginal. -/
theorem belief_iterate_step_eq_marginal (hG : G.incidence.IsTree) (m : G.Messages)
    {n : ℕ} (hn : Fintype.card V + Fintype.card F ≤ n + 1) (v : V) (x : G.dom v) :
    ((G.step)^[n] m).belief v x = G.marginal v x := by
  have hV : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨v⟩
  have key := beliefWith_iterate_stepWith_eq_marginalWith
    (Fintype.card V + Fintype.card F - 1) G (fun _ _ => 1) hG (by omega) m n (by omega) v x
  rw [stepWith_one] at key
  unfold Messages.beliefWith marginalWith at key
  simpa [marginal] using key

/-- Let `n + 1` be the count of the nodes or more. On a tree, the belief after `n` rounds from
the unit messages is the marginal. -/
theorem belief_iterate_eq_marginal (hG : G.incidence.IsTree) {n : ℕ}
    (hn : Fintype.card V + Fintype.card F ≤ n + 1) (v : V) (x : G.dom v) :
    (G.iterate n).belief v x = G.marginal v x :=
  G.belief_iterate_step_eq_marginal hG _ hn v x

end FactorGraph

variable {R : Type w} {α β γ : Type x}

/-- The incidence graph of `chain φ ψ` is a tree. -/
theorem isTree_incidence_chain (φ : α → β → R) (ψ : β → γ → R) :
    (chain φ ψ).incidence.IsTree := by
  refine (SimpleGraph.Iso.isTree_iff (G' := SimpleGraph.pathGraph 5)
    ⟨⟨fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3 | .inl 2 => 4,
      fun | 0 => .inl 0 | 1 => .inr 0 | 2 => .inl 1 | 3 => .inr 1 | 4 => .inl 2,
      by decide, by decide⟩, ?_⟩).mpr
    (SimpleGraph.isTree_pathGraph_add_one 4)
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.pathGraph_adj, FactorGraph.incidence, chain]

/-- In `chain φ ψ`, the belief after four or more rounds is the marginal. -/
theorem belief_iterate_chain_eq_marginal [CommSemiring R] [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ] (φ : α → β → R) (ψ : β → γ → R)
    {n : ℕ} (hn : 4 ≤ n) (i : Fin 3) (x : (chain φ ψ).dom i) :
    ((chain φ ψ).iterate n).belief i x = (chain φ ψ).marginal i x :=
  (chain φ ψ).belief_iterate_eq_marginal (isTree_incidence_chain φ ψ)
    (by rw [Fintype.card_fin, Fintype.card_fin]; omega) i x

/-- Take a chain over `ℕ` with a constant factor and a factor with two values. The belief at
the variable `2` after one round is not the marginal. -/
theorem belief_iterate_one_chain_two_ne :
    ((chain (fun _ _ : Bool => (1 : ℕ)) (fun _ z : Bool => if z then (2 : ℕ) else 1)).iterate
        1).belief 2 true ≠
      (chain (fun _ _ : Bool => (1 : ℕ))
        (fun _ z : Bool => if z then (2 : ℕ) else 1)).marginal 2 true := by
  decide

/-- The graph of two factors on two variables, where the factor `i` reads the variable `i`
only. -/
def apart (φ : α → R) (ψ : β → R) : FactorGraph (Fin 2) (Fin 2) R where
  dom
    | 0 => α
    | 1 => β
  scope
    | 0 => {0}
    | 1 => {1}
  factor
    | 0 => fun a => φ (a ⟨0, by decide⟩)
    | 1 => fun a => ψ (a ⟨1, by decide⟩)

instance (φ : α → R) (ψ : β → R) [Fintype α] [Fintype β] : ∀ i, Fintype ((apart φ ψ).dom i)
  | 0 => ‹Fintype α›
  | 1 => ‹Fintype β›

instance (φ : α → R) (ψ : β → R) [DecidableEq α] [DecidableEq β] :
    ∀ i, DecidableEq ((apart φ ψ).dom i)
  | 0 => ‹DecidableEq α›
  | 1 => ‹DecidableEq β›

-- WITNESS: none (a graph fact of a Lean fixture)
/-- The incidence graph of `apart φ ψ` has no cycle. -/
theorem isAcyclic_incidence_apart (φ : α → R) (ψ : β → R) :
    (apart φ ψ).incidence.IsAcyclic := by
  have hf : Function.Injective
      (fun | .inl 0 => 0 | .inr 0 => 1 | .inl 1 => 2 | .inr 1 => 3 : Fin 2 ⊕ Fin 2 → Fin 4) := by
    decide
  refine SimpleGraph.IsAcyclic.comap (G' := SimpleGraph.pathGraph 4) ⟨_, ?_⟩ hf
    (SimpleGraph.isAcyclic_pathGraph 4)
  rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [SimpleGraph.pathGraph_adj, FactorGraph.incidence, apart]

/-- The incidence graph of `apart φ ψ` is not connected. -/
theorem not_connected_incidence_apart (φ : α → R) (ψ : β → R) :
    ¬(apart φ ψ).incidence.Connected := by
  intro h
  have key : ∀ a b : Fin 2 ⊕ Fin 2, (apart φ ψ).incidence.Reachable a b →
      Sum.elim id id a = Sum.elim id id b := by
    rintro a b ⟨p⟩
    induction p with
    | nil => rfl
    | @cons a b c hab _ ih =>
      refine Eq.trans ?_ ih
      revert hab
      rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp [FactorGraph.incidence, apart]
  exact absurd (key _ _ (h.preconnected (.inl 0) (.inl 1))) (by decide)

/-- Take `apart` over `ℕ` with a constant factor and a factor with two values. After each count
of rounds, the belief at the variable `0` is not the marginal. -/
theorem belief_iterate_apart_zero_ne (n : ℕ) :
    ((apart (fun _ : Bool => (1 : ℕ)) (fun b : Bool => if b then (2 : ℕ) else 1)).iterate
        n).belief 0 true ≠
      (apart (fun _ : Bool => (1 : ℕ))
        (fun b : Bool => if b then (2 : ℕ) else 1)).marginal 0 true := by
  have hm : (apart (fun _ : Bool => (1 : ℕ))
      (fun b : Bool => if b then (2 : ℕ) else 1)).marginal 0 true = 3 := by
    decide
  have key : ∀ m : (apart (fun _ : Bool => (1 : ℕ))
      (fun b : Bool => if b then (2 : ℕ) else 1)).Messages,
      ((apart (fun _ : Bool => (1 : ℕ))
        (fun b : Bool => if b then (2 : ℕ) else 1)).step m).belief 0 true = 1 := by
    intro m
    have h0 : (0 : Fin 2) ∈ (apart (fun _ : Bool => (1 : ℕ))
        (fun b : Bool => if b then (2 : ℕ) else 1)).scope 0 :=
      (by decide : (0 : Fin 2) ∈ ({0} : Finset (Fin 2)))
    unfold FactorGraph.Messages.belief
    rw [Fintype.prod_eq_single ⟨0, h0⟩]
    · refine (FactorGraph.toVar_step_of_forall_eq _ m (f := 0) (v := ⟨0, h0⟩) (fun u =>
        Subtype.ext (Finset.mem_singleton.mp (u.property : (u : Fin 2) ∈ ({0} : Finset (Fin 2)))))
        true).trans ?_
      decide +revert
    · rintro ⟨g, hg⟩ h
      match g, hg, h with
      | 0, _, h => exact (h rfl).elim
      | 1, hg, _ => exact absurd hg (by decide : (0 : Fin 2) ∉ ({1} : Finset (Fin 2)))
  rw [hm]
  cases n with
  | zero => decide
  | succ n =>
    rw [FactorGraph.iterate, Function.iterate_succ_apply', key]
    decide

end Tendrel
