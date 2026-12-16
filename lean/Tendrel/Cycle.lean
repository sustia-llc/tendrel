/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Tendrel.Belief

/-!
# The belief on a triangle of factors

`triangle φ ψ χ` is the graph of three factors on three variables with two variables in each
scope. `connected_incidence_triangle` and `not_isAcyclic_incidence_triangle` state that its
incidence graph is connected and has a cycle. `step_zero_triangle` states that one round of
`triangle φ ψ χ` from the zero family of messages gives the zero family. `triangleK` is a
triangle over `ℕ` with the domain `Bool` at each variable. `belief_iterate_triangle_zero_ne`
states that the belief of `triangleK` at the variable `0` is not the marginal, after each count
of rounds from the unit messages.
-/

@[expose] public section

universe w x

namespace Tendrel

variable {R : Type w} {α β γ : Type x}

/-- The graph of three factors on three variables, where the factor `i` reads the variables
`i` and `i + 1`. -/
def triangle (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    FactorGraph (Fin 3) (Fin 3) R where
  dom
    | 0 => α
    | 1 => β
    | 2 => γ
  scope
    | 0 => {0, 1}
    | 1 => {1, 2}
    | 2 => {2, 0}
  factor
    | 0 => fun a => φ (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)
    | 1 => fun a => ψ (a ⟨1, by decide⟩) (a ⟨2, by decide⟩)
    | 2 => fun a => χ (a ⟨2, by decide⟩) (a ⟨0, by decide⟩)

instance (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) [Fintype α] [Fintype β] [Fintype γ] :
    ∀ i, Fintype ((triangle φ ψ χ).dom i)
  | 0 => ‹Fintype α›
  | 1 => ‹Fintype β›
  | 2 => ‹Fintype γ›

instance (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) [DecidableEq α] [DecidableEq β]
    [DecidableEq γ] : ∀ i, DecidableEq ((triangle φ ψ χ).dom i)
  | 0 => ‹DecidableEq α›
  | 1 => ‹DecidableEq β›
  | 2 => ‹DecidableEq γ›

/-- The incidence graph of `triangle φ ψ χ` is the cycle graph on six nodes. -/
def incidenceTriangleIso (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (triangle φ ψ χ).incidence ≃g SimpleGraph.cycleGraph 6 where
  toFun
    | .inl 0 => 0
    | .inr 0 => 1
    | .inl 1 => 2
    | .inr 1 => 3
    | .inl 2 => 4
    | .inr 2 => 5
  invFun
    | 0 => .inl 0
    | 1 => .inr 0
    | 2 => .inl 1
    | 3 => .inr 1
    | 4 => .inl 2
    | 5 => .inr 2
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
      simp +decide [FactorGraph.incidence, triangle]

-- WITNESS: none (a graph fact of a Lean fixture)
/-- The incidence graph of `triangle φ ψ χ` is connected. -/
theorem connected_incidence_triangle (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (triangle φ ψ χ).incidence.Connected :=
  (incidenceTriangleIso φ ψ χ).connected_iff.mpr SimpleGraph.connected_cycleGraph_add_one

/-- The incidence graph of `triangle φ ψ χ` has a cycle. -/
theorem not_isAcyclic_incidence_triangle (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    ¬(triangle φ ψ χ).incidence.IsAcyclic := fun h =>
  h.embedding (incidenceTriangleIso φ ψ χ).symm.toEmbedding (SimpleGraph.cycleGraph.cycle 3)
    SimpleGraph.cycleGraph.isCycle_cycle

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `triangle φ ψ χ`, the variable `0` is in the scope of the factor `0`. -/
theorem zero_mem_scope_triangle_zero (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (0 : Fin 3) ∈ (triangle φ ψ χ).scope 0 :=
  (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `triangle φ ψ χ`, the variable `1` is in the scope of the factor `0`. -/
theorem one_mem_scope_triangle_zero (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (1 : Fin 3) ∈ (triangle φ ψ χ).scope 0 :=
  (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `triangle φ ψ χ`, the variable `1` is in the scope of the factor `1`. -/
theorem one_mem_scope_triangle_one (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (1 : Fin 3) ∈ (triangle φ ψ χ).scope 1 :=
  (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `triangle φ ψ χ`, the variable `2` is in the scope of the factor `1`. -/
theorem two_mem_scope_triangle_one (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (2 : Fin 3) ∈ (triangle φ ψ χ).scope 1 :=
  (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `triangle φ ψ χ`, the variable `2` is in the scope of the factor `2`. -/
theorem two_mem_scope_triangle_two (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (2 : Fin 3) ∈ (triangle φ ψ χ).scope 2 :=
  (by decide : (2 : Fin 3) ∈ ({2, 0} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `triangle φ ψ χ`, the variable `0` is in the scope of the factor `2`. -/
theorem zero_mem_scope_triangle_two (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (0 : Fin 3) ∈ (triangle φ ψ χ).scope 2 :=
  (by decide : (0 : Fin 3) ∈ ({2, 0} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- A property of the six pairs of a factor of `triangle φ ψ χ` and a variable of its scope
holds at each such pair. -/
theorem forall_scope_triangle (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    {P : (f : Fin 3) → (triangle φ ψ χ).scope f → Prop}
    (h00 : P 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩)
    (h01 : P 0 ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩)
    (h11 : P 1 ⟨1, one_mem_scope_triangle_one φ ψ χ⟩)
    (h12 : P 1 ⟨2, two_mem_scope_triangle_one φ ψ χ⟩)
    (h22 : P 2 ⟨2, two_mem_scope_triangle_two φ ψ χ⟩)
    (h20 : P 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩) (f : Fin 3)
    (v : (triangle φ ψ χ).scope f) : P f v := by
  obtain ⟨i, hi⟩ := v
  match f, i, hi with
  | 0, 0, _ => exact h00
  | 0, 1, _ => exact h01
  | 0, 2, hi => exact absurd hi (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  | 1, 0, hi => exact absurd hi (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
  | 1, 1, _ => exact h11
  | 1, 2, _ => exact h12
  | 2, 0, _ => exact h20
  | 2, 1, hi => exact absurd hi (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))
  | 2, 2, _ => exact h22

/-- An assignment of the scope of the factor `0` of `triangle φ ψ χ` is a pair of values. -/
def triangleScopeZeroEquiv (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    ((u : (triangle φ ψ χ).scope 0) → (triangle φ ψ χ).dom u) ≃ α × β where
  toFun a :=
    (a ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩, a ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩)
  invFun p
    | ⟨0, _⟩ => p.1
    | ⟨1, _⟩ => p.2
    | ⟨2, h⟩ => absurd h (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  left_inv a := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, h => exact absurd h (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  right_inv _ := rfl

/-- An assignment of the scope of the factor `1` of `triangle φ ψ χ` is a pair of values. -/
def triangleScopeOneEquiv (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    ((u : (triangle φ ψ χ).scope 1) → (triangle φ ψ χ).dom u) ≃ β × γ where
  toFun a :=
    (a ⟨1, one_mem_scope_triangle_one φ ψ χ⟩, a ⟨2, two_mem_scope_triangle_one φ ψ χ⟩)
  invFun p
    | ⟨0, h⟩ => absurd h (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
    | ⟨1, _⟩ => p.1
    | ⟨2, _⟩ => p.2
  left_inv a := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, h => exact absurd h (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
    | 1, _ => rfl
    | 2, _ => rfl
  right_inv _ := rfl

/-- An assignment of the scope of the factor `2` of `triangle φ ψ χ` is a pair of values. -/
def triangleScopeTwoEquiv (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    ((u : (triangle φ ψ χ).scope 2) → (triangle φ ψ χ).dom u) ≃ γ × α where
  toFun a :=
    (a ⟨2, two_mem_scope_triangle_two φ ψ χ⟩, a ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩)
  invFun p
    | ⟨0, _⟩ => p.2
    | ⟨1, h⟩ => absurd h (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))
    | ⟨2, _⟩ => p.1
  left_inv a := by
    funext ⟨i, hi⟩
    match i, hi with
    | 0, _ => rfl
    | 1, h => exact absurd h (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))
    | 2, _ => rfl
  right_inv _ := rfl

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, the belief at the variable `0` is the product of the messages from
the factor `0` and from the factor `2`. -/
theorem belief_triangle_zero [CommMonoid R] (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (x : α) :
    m.belief 0 x = m.toVar 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ x *
      m.toVar 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ x := by
  unfold FactorGraph.Messages.belief
  refine Fintype.prod_eq_mul
    (⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ : {f : Fin 3 // 0 ∈ (triangle φ ψ χ).scope f})
    ⟨2, zero_mem_scope_triangle_two φ ψ χ⟩ (by simp) ?_
  rintro ⟨g, hg⟩ ⟨h0, h2⟩
  match g, hg, h0, h2 with
  | 0, _, h0, _ => exact (h0 rfl).elim
  | 1, hg, _, _ => exact absurd hg (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
  | 2, _, _, h2 => exact (h2 rfl).elim

section Rules

variable [CommSemiring R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the variable `0` to the factor `0`
as the message from the factor `2` to the variable `0`. -/
theorem toFactor_step_triangle_zero_zero (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (x : α) :
    ((triangle φ ψ χ).step m).toFactor 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ x =
      m.toVar 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ x := by
  change ∏ g : {g : Fin 3 // g ≠ 0 ∧ (0 : Fin 3) ∈ (triangle φ ψ χ).scope g},
    m.toVar g ⟨0, g.property.2⟩ x = _
  refine Fintype.prod_eq_single (⟨2, by decide, zero_mem_scope_triangle_two φ ψ χ⟩ :
    {g : Fin 3 // g ≠ 0 ∧ (0 : Fin 3) ∈ (triangle φ ψ χ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, hg, _ => exact (hg.1 rfl).elim
  | 1, hg, _ => exact absurd hg.2 (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
  | 2, _, h => exact (h rfl).elim

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the variable `1` to the factor `0`
as the message from the factor `1` to the variable `1`. -/
theorem toFactor_step_triangle_zero_one (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (y : β) :
    ((triangle φ ψ χ).step m).toFactor 0 ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩ y =
      m.toVar 1 ⟨1, one_mem_scope_triangle_one φ ψ χ⟩ y := by
  change ∏ g : {g : Fin 3 // g ≠ 0 ∧ (1 : Fin 3) ∈ (triangle φ ψ χ).scope g},
    m.toVar g ⟨1, g.property.2⟩ y = _
  refine Fintype.prod_eq_single (⟨1, by decide, one_mem_scope_triangle_one φ ψ χ⟩ :
    {g : Fin 3 // g ≠ 0 ∧ (1 : Fin 3) ∈ (triangle φ ψ χ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, hg, _ => exact (hg.1 rfl).elim
  | 1, _, h => exact (h rfl).elim
  | 2, hg, _ => exact absurd hg.2 (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the variable `1` to the factor `1`
as the message from the factor `0` to the variable `1`. -/
theorem toFactor_step_triangle_one_one (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (y : β) :
    ((triangle φ ψ χ).step m).toFactor 1 ⟨1, one_mem_scope_triangle_one φ ψ χ⟩ y =
      m.toVar 0 ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩ y := by
  change ∏ g : {g : Fin 3 // g ≠ 1 ∧ (1 : Fin 3) ∈ (triangle φ ψ χ).scope g},
    m.toVar g ⟨1, g.property.2⟩ y = _
  refine Fintype.prod_eq_single (⟨0, by decide, one_mem_scope_triangle_zero φ ψ χ⟩ :
    {g : Fin 3 // g ≠ 1 ∧ (1 : Fin 3) ∈ (triangle φ ψ χ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, _, h => exact (h rfl).elim
  | 1, hg, _ => exact (hg.1 rfl).elim
  | 2, hg, _ => exact absurd hg.2 (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the variable `2` to the factor `1`
as the message from the factor `2` to the variable `2`. -/
theorem toFactor_step_triangle_one_two (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (z : γ) :
    ((triangle φ ψ χ).step m).toFactor 1 ⟨2, two_mem_scope_triangle_one φ ψ χ⟩ z =
      m.toVar 2 ⟨2, two_mem_scope_triangle_two φ ψ χ⟩ z := by
  change ∏ g : {g : Fin 3 // g ≠ 1 ∧ (2 : Fin 3) ∈ (triangle φ ψ χ).scope g},
    m.toVar g ⟨2, g.property.2⟩ z = _
  refine Fintype.prod_eq_single (⟨2, by decide, two_mem_scope_triangle_two φ ψ χ⟩ :
    {g : Fin 3 // g ≠ 1 ∧ (2 : Fin 3) ∈ (triangle φ ψ χ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, hg, _ => exact absurd hg.2 (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  | 1, hg, _ => exact (hg.1 rfl).elim
  | 2, _, h => exact (h rfl).elim

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the variable `2` to the factor `2`
as the message from the factor `1` to the variable `2`. -/
theorem toFactor_step_triangle_two_two (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (z : γ) :
    ((triangle φ ψ χ).step m).toFactor 2 ⟨2, two_mem_scope_triangle_two φ ψ χ⟩ z =
      m.toVar 1 ⟨2, two_mem_scope_triangle_one φ ψ χ⟩ z := by
  change ∏ g : {g : Fin 3 // g ≠ 2 ∧ (2 : Fin 3) ∈ (triangle φ ψ χ).scope g},
    m.toVar g ⟨2, g.property.2⟩ z = _
  refine Fintype.prod_eq_single (⟨1, by decide, two_mem_scope_triangle_one φ ψ χ⟩ :
    {g : Fin 3 // g ≠ 2 ∧ (2 : Fin 3) ∈ (triangle φ ψ χ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, hg, _ => exact absurd hg.2 (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  | 1, _, h => exact (h rfl).elim
  | 2, hg, _ => exact (hg.1 rfl).elim

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the variable `0` to the factor `2`
as the message from the factor `0` to the variable `0`. -/
theorem toFactor_step_triangle_two_zero (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (x : α) :
    ((triangle φ ψ χ).step m).toFactor 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ x =
      m.toVar 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ x := by
  change ∏ g : {g : Fin 3 // g ≠ 2 ∧ (0 : Fin 3) ∈ (triangle φ ψ χ).scope g},
    m.toVar g ⟨0, g.property.2⟩ x = _
  refine Fintype.prod_eq_single (⟨0, by decide, zero_mem_scope_triangle_zero φ ψ χ⟩ :
    {g : Fin 3 // g ≠ 2 ∧ (0 : Fin 3) ∈ (triangle φ ψ χ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, _, h => exact (h rfl).elim
  | 1, hg, _ => exact absurd hg.2 (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
  | 2, hg, _ => exact (hg.1 rfl).elim

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the factor `0` to the variable `0`
as a sum over the values of the variable `1`. -/
theorem toVar_step_triangle_zero_zero (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (x : α) :
    ((triangle φ ψ χ).step m).toVar 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ x =
      ∑ y, φ x y * m.toFactor 0 ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩ y := by
  change ∑ a : ((u : (triangle φ ψ χ).scope 0) → (triangle φ ψ χ).dom u)
      with a ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ = x,
    φ (a ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩) (a ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩) *
      ∏ u : {u : (triangle φ ψ χ).scope 0 // u ≠ ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩},
        m.toFactor 0 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (triangleScopeZeroEquiv φ ψ χ) _
    (fun p => if p.1 = x then
      φ p.1 p.2 * m.toFactor 0 ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩ p.2 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨1, one_mem_scope_triangle_zero φ ψ χ⟩, by simp⟩ :
      {u : (triangle φ ψ χ).scope 0 // u ≠ ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, _, hne, _ => exact (hne rfl).elim
      | 1, _, _, h => exact (h rfl).elim
      | 2, hi, _, _ => exact absurd hi (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  · rw [Fintype.sum_prod_type]
    simp

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the factor `0` to the variable `1`
as a sum over the values of the variable `0`. -/
theorem toVar_step_triangle_zero_one (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (y : β) :
    ((triangle φ ψ χ).step m).toVar 0 ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩ y =
      ∑ x, φ x y * m.toFactor 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ x := by
  change ∑ a : ((u : (triangle φ ψ χ).scope 0) → (triangle φ ψ χ).dom u)
      with a ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩ = y,
    φ (a ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩) (a ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩) *
      ∏ u : {u : (triangle φ ψ χ).scope 0 // u ≠ ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩},
        m.toFactor 0 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (triangleScopeZeroEquiv φ ψ χ) _
    (fun p => if p.2 = y then
      φ p.1 p.2 * m.toFactor 0 ⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩ p.1 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨0, zero_mem_scope_triangle_zero φ ψ χ⟩, by simp⟩ :
      {u : (triangle φ ψ χ).scope 0 // u ≠ ⟨1, one_mem_scope_triangle_zero φ ψ χ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, _, _, h => exact (h rfl).elim
      | 1, _, hne, _ => exact (hne rfl).elim
      | 2, hi, _, _ => exact absurd hi (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  · rw [Fintype.sum_prod_type]
    simp

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the factor `1` to the variable `1`
as a sum over the values of the variable `2`. -/
theorem toVar_step_triangle_one_one (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (y : β) :
    ((triangle φ ψ χ).step m).toVar 1 ⟨1, one_mem_scope_triangle_one φ ψ χ⟩ y =
      ∑ z, ψ y z * m.toFactor 1 ⟨2, two_mem_scope_triangle_one φ ψ χ⟩ z := by
  change ∑ a : ((u : (triangle φ ψ χ).scope 1) → (triangle φ ψ χ).dom u)
      with a ⟨1, one_mem_scope_triangle_one φ ψ χ⟩ = y,
    ψ (a ⟨1, one_mem_scope_triangle_one φ ψ χ⟩) (a ⟨2, two_mem_scope_triangle_one φ ψ χ⟩) *
      ∏ u : {u : (triangle φ ψ χ).scope 1 // u ≠ ⟨1, one_mem_scope_triangle_one φ ψ χ⟩},
        m.toFactor 1 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (triangleScopeOneEquiv φ ψ χ) _
    (fun p => if p.1 = y then
      ψ p.1 p.2 * m.toFactor 1 ⟨2, two_mem_scope_triangle_one φ ψ χ⟩ p.2 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨2, two_mem_scope_triangle_one φ ψ χ⟩, by simp⟩ :
      {u : (triangle φ ψ χ).scope 1 // u ≠ ⟨1, one_mem_scope_triangle_one φ ψ χ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, hi, _, _ => exact absurd hi (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
      | 1, _, hne, _ => exact (hne rfl).elim
      | 2, _, _, h => exact (h rfl).elim
  · rw [Fintype.sum_prod_type]
    simp

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the factor `1` to the variable `2`
as a sum over the values of the variable `1`. -/
theorem toVar_step_triangle_one_two (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (z : γ) :
    ((triangle φ ψ χ).step m).toVar 1 ⟨2, two_mem_scope_triangle_one φ ψ χ⟩ z =
      ∑ y, ψ y z * m.toFactor 1 ⟨1, one_mem_scope_triangle_one φ ψ χ⟩ y := by
  change ∑ a : ((u : (triangle φ ψ χ).scope 1) → (triangle φ ψ χ).dom u)
      with a ⟨2, two_mem_scope_triangle_one φ ψ χ⟩ = z,
    ψ (a ⟨1, one_mem_scope_triangle_one φ ψ χ⟩) (a ⟨2, two_mem_scope_triangle_one φ ψ χ⟩) *
      ∏ u : {u : (triangle φ ψ χ).scope 1 // u ≠ ⟨2, two_mem_scope_triangle_one φ ψ χ⟩},
        m.toFactor 1 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (triangleScopeOneEquiv φ ψ χ) _
    (fun p => if p.2 = z then
      ψ p.1 p.2 * m.toFactor 1 ⟨1, one_mem_scope_triangle_one φ ψ χ⟩ p.1 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨1, one_mem_scope_triangle_one φ ψ χ⟩, by simp⟩ :
      {u : (triangle φ ψ χ).scope 1 // u ≠ ⟨2, two_mem_scope_triangle_one φ ψ χ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, hi, _, _ => exact absurd hi (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
      | 1, _, _, h => exact (h rfl).elim
      | 2, _, hne, _ => exact (hne rfl).elim
  · rw [Fintype.sum_prod_type]
    simp

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the factor `2` to the variable `2`
as a sum over the values of the variable `0`. -/
theorem toVar_step_triangle_two_two (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (z : γ) :
    ((triangle φ ψ χ).step m).toVar 2 ⟨2, two_mem_scope_triangle_two φ ψ χ⟩ z =
      ∑ x, χ z x * m.toFactor 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ x := by
  change ∑ a : ((u : (triangle φ ψ χ).scope 2) → (triangle φ ψ χ).dom u)
      with a ⟨2, two_mem_scope_triangle_two φ ψ χ⟩ = z,
    χ (a ⟨2, two_mem_scope_triangle_two φ ψ χ⟩) (a ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩) *
      ∏ u : {u : (triangle φ ψ χ).scope 2 // u ≠ ⟨2, two_mem_scope_triangle_two φ ψ χ⟩},
        m.toFactor 2 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (triangleScopeTwoEquiv φ ψ χ) _
    (fun p => if p.1 = z then
      χ p.1 p.2 * m.toFactor 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ p.2 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨0, zero_mem_scope_triangle_two φ ψ χ⟩, by simp⟩ :
      {u : (triangle φ ψ χ).scope 2 // u ≠ ⟨2, two_mem_scope_triangle_two φ ψ χ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, _, _, h => exact (h rfl).elim
      | 1, hi, _, _ => exact absurd hi (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))
      | 2, _, hne, _ => exact (hne rfl).elim
  · rw [Fintype.sum_prod_type]
    simp

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangle φ ψ χ`, one round gives the message from the factor `2` to the variable `0`
as a sum over the values of the variable `2`. -/
theorem toVar_step_triangle_two_zero (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    (m : (triangle φ ψ χ).Messages) (x : α) :
    ((triangle φ ψ χ).step m).toVar 2 ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ x =
      ∑ z, χ z x * m.toFactor 2 ⟨2, two_mem_scope_triangle_two φ ψ χ⟩ z := by
  change ∑ a : ((u : (triangle φ ψ χ).scope 2) → (triangle φ ψ χ).dom u)
      with a ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩ = x,
    χ (a ⟨2, two_mem_scope_triangle_two φ ψ χ⟩) (a ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩) *
      ∏ u : {u : (triangle φ ψ χ).scope 2 // u ≠ ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩},
        m.toFactor 2 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (triangleScopeTwoEquiv φ ψ χ) _
    (fun p => if p.2 = x then
      χ p.1 p.2 * m.toFactor 2 ⟨2, two_mem_scope_triangle_two φ ψ χ⟩ p.1 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨2, two_mem_scope_triangle_two φ ψ χ⟩, by simp⟩ :
      {u : (triangle φ ψ χ).scope 2 // u ≠ ⟨0, zero_mem_scope_triangle_two φ ψ χ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, _, hne, _ => exact (hne rfl).elim
      | 1, hi, _, _ => exact absurd hi (by decide : (1 : Fin 3) ∉ ({2, 0} : Finset (Fin 3)))
      | 2, _, _, h => exact (h rfl).elim
  · rw [Fintype.sum_prod_type]
    simp

/-- In `triangle φ ψ χ`, one round from the zero family gives the zero family. -/
theorem step_zero_triangle (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R) :
    (triangle φ ψ χ).step ⟨fun _ _ _ => 0, fun _ _ _ => 0⟩ = ⟨fun _ _ _ => 0, fun _ _ _ => 0⟩ := by
  refine FactorGraph.Messages.ext ?_ ?_
  · funext f v
    revert f v
    refine forall_scope_triangle φ ψ χ ?_ ?_ ?_ ?_ ?_ ?_ <;> funext x
    · exact toFactor_step_triangle_zero_zero φ ψ χ _ x
    · exact toFactor_step_triangle_zero_one φ ψ χ _ x
    · exact toFactor_step_triangle_one_one φ ψ χ _ x
    · exact toFactor_step_triangle_one_two φ ψ χ _ x
    · exact toFactor_step_triangle_two_two φ ψ χ _ x
    · exact toFactor_step_triangle_two_zero φ ψ χ _ x
  · funext f v
    revert f v
    refine forall_scope_triangle φ ψ χ ?_ ?_ ?_ ?_ ?_ ?_ <;> funext x
    · exact (toVar_step_triangle_zero_zero φ ψ χ _ x).trans (by simp)
    · exact (toVar_step_triangle_zero_one φ ψ χ _ x).trans (by simp)
    · exact (toVar_step_triangle_one_one φ ψ χ _ x).trans (by simp)
    · exact (toVar_step_triangle_one_two φ ψ χ _ x).trans (by simp)
    · exact (toVar_step_triangle_two_two φ ψ χ _ x).trans (by simp)
    · exact (toVar_step_triangle_two_zero φ ψ χ _ x).trans (by simp)

end Rules

/-- The triangle over `ℕ` where the factor `0` has the values `2`, `1`, `0` and `1`, and each
other factor has the value `1` at two equal values and `0` at two other values. -/
abbrev triangleK : FactorGraph (Fin 3) (Fin 3) ℕ :=
  triangle (fun x y : Bool => if x then (if y then (1 : ℕ) else 0) else (if y then 1 else 2))
    (fun x y : Bool => if x = y then (1 : ℕ) else 0)
    (fun x y : Bool => if x = y then (1 : ℕ) else 0)

-- WITNESS: none (a step of a proof in Cycle.lean)
/-- In `triangleK`, take messages with each value `1` or more. After one round, each value is
`1` or more, and the message from the factor `0` to the variable `0` is `3` or more at
`false`. -/
theorem one_le_step_triangleK (m : triangleK.Messages)
    (hF : ∀ f v x, 1 ≤ m.toFactor f v x) (hV : ∀ f v x, 1 ≤ m.toVar f v x) :
    (∀ f v x, 1 ≤ (triangleK.step m).toFactor f v x) ∧
      (∀ f v x, 1 ≤ (triangleK.step m).toVar f v x) ∧
      3 ≤ (triangleK.step m).toVar 0 ⟨0, zero_mem_scope_triangle_zero _ _ _⟩ false := by
  have h01f := hF 0 ⟨1, one_mem_scope_triangle_zero _ _ _⟩ false
  have h01t := hF 0 ⟨1, one_mem_scope_triangle_zero _ _ _⟩ true
  have h00f := hF 0 ⟨0, zero_mem_scope_triangle_zero _ _ _⟩ false
  have h00t := hF 0 ⟨0, zero_mem_scope_triangle_zero _ _ _⟩ true
  refine ⟨?_, ?_, ?_⟩
  · refine forall_scope_triangle _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro x
    · exact (toFactor_step_triangle_zero_zero _ _ _ m x).symm ▸ hV _ _ _
    · exact (toFactor_step_triangle_zero_one _ _ _ m x).symm ▸ hV _ _ _
    · exact (toFactor_step_triangle_one_one _ _ _ m x).symm ▸ hV _ _ _
    · exact (toFactor_step_triangle_one_two _ _ _ m x).symm ▸ hV _ _ _
    · exact (toFactor_step_triangle_two_two _ _ _ m x).symm ▸ hV _ _ _
    · exact (toFactor_step_triangle_two_zero _ _ _ m x).symm ▸ hV _ _ _
  · refine forall_scope_triangle _ _ _ ?_ ?_ ?_ ?_ ?_ ?_ <;> intro (x : Bool)
    · rw [toVar_step_triangle_zero_zero, Fintype.sum_bool]
      cases x
      · simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_mul]
        omega
      · simp only [↓reduceIte, Fin.isValue, one_mul, Bool.false_eq_true, zero_mul, add_zero]
        omega
    · rw [toVar_step_triangle_zero_one, Fintype.sum_bool]
      cases x
      · simp only [↓reduceIte, Bool.false_eq_true, Fin.isValue, zero_mul, zero_add]
        omega
      · simp only [↓reduceIte, Fin.isValue, one_mul, Bool.false_eq_true]
        omega
    · rw [toVar_step_triangle_one_one, Fintype.sum_bool]
      cases x <;> simpa using hF _ _ _
    · rw [toVar_step_triangle_one_two, Fintype.sum_bool]
      cases x <;> simpa using hF _ _ _
    · rw [toVar_step_triangle_two_two, Fintype.sum_bool]
      cases x <;> simpa using hF _ _ _
    · rw [toVar_step_triangle_two_zero, Fintype.sum_bool]
      cases x <;> simpa using hF _ _ _
  · rw [toVar_step_triangle_zero_zero, Fintype.sum_bool]
    simp only [Bool.false_eq_true, ↓reduceIte, Fin.isValue, one_mul]
    omega

/-- In `triangleK`, after each count of rounds from the unit messages, the belief at the
variable `0` is not the marginal. -/
theorem belief_iterate_triangle_zero_ne (n : ℕ) :
    (triangleK.iterate n).belief 0 false ≠ triangleK.marginal 0 false := by
  have hm : triangleK.marginal 0 false = 2 := by decide
  have key : ∀ k, (∀ f v x, 1 ≤ (triangleK.iterate k).toFactor f v x) ∧
      ∀ f v x, 1 ≤ (triangleK.iterate k).toVar f v x := by
    intro k
    induction k with
    | zero => exact ⟨fun _ _ _ => le_rfl, fun _ _ _ => le_rfl⟩
    | succ k ih =>
      rw [FactorGraph.iterate, Function.iterate_succ_apply']
      exact ⟨(one_le_step_triangleK _ ih.1 ih.2).1, (one_le_step_triangleK _ ih.1 ih.2).2.1⟩
  rw [hm]
  cases n with
  | zero => decide
  | succ n =>
    have h3 := (one_le_step_triangleK _ (key n).1 (key n).2).2.2
    have h1 := (one_le_step_triangleK _ (key n).1 (key n).2).2.1 2
      ⟨0, zero_mem_scope_triangle_two _ _ _⟩ false
    rw [FactorGraph.iterate, Function.iterate_succ_apply', belief_triangle_zero]
    exact (Nat.mul_le_mul h3 h1).trans_lt' (by decide) |>.ne'

end Tendrel
