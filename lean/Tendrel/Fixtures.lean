/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.FinCases
public import Tendrel.SumProduct

/-!
# Messages on the graph of one factor and on the graph of two factors

`pair φ` is the graph of one factor on the variables of `Bool`. `pairScopeEquiv`,
`chainScopeZeroEquiv` and `chainScopeOneEquiv` send an assignment of the scope of a factor of
`pair φ` or of `chain φ ψ` to a pair of values. The theorems of the section `Rules` give
messages of `FactorGraph.step` and of `FactorGraph.iterate` on `pair φ` and on `chain φ ψ`,
over a commutative semiring and finite domains with decidable equality.
-/

@[expose] public section

universe w x

namespace Tendrel

variable {R : Type w} {α β γ : Type x}

/-- The graph of one factor `φ` on two variables with the domains `α` and `β`. -/
def pair (φ : α → β → R) : FactorGraph Bool Unit R where
  dom
    | false => α
    | true => β
  scope _ := Finset.univ
  factor _ a := φ (a ⟨false, Finset.mem_univ _⟩) (a ⟨true, Finset.mem_univ _⟩)

instance (φ : α → β → R) [Fintype α] [Fintype β] : ∀ b, Fintype ((pair φ).dom b)
  | false => ‹Fintype α›
  | true => ‹Fintype β›

instance (φ : α → β → R) [DecidableEq α] [DecidableEq β] : ∀ b, DecidableEq ((pair φ).dom b)
  | false => ‹DecidableEq α›
  | true => ‹DecidableEq β›

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `chain φ ψ`, the variable `0` is in the scope of the factor `0` and of no other
factor. -/
theorem chain_scope_zero (φ : α → β → R) (ψ : β → γ → R) (g : Fin 2) :
    (0 : Fin 3) ∈ (chain φ ψ).scope g ↔ g = 0 := by
  fin_cases g <;> simp [chain]

/-- An assignment of the scope of the factor of `pair φ` is a pair of values. -/
def pairScopeEquiv (φ : α → β → R) :
    ((u : (pair φ).scope ()) → (pair φ).dom u) ≃ α × β where
  toFun a := (a ⟨false, Finset.mem_univ _⟩, a ⟨true, Finset.mem_univ _⟩)
  invFun p
    | ⟨false, _⟩ => p.1
    | ⟨true, _⟩ => p.2
  left_inv a := by
    funext ⟨b, hb⟩
    cases b <;> rfl
  right_inv _ := rfl

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `chain φ ψ`, the variable `0` is in the scope of the factor `0`. -/
theorem zero_mem_scope_chain_zero (φ : α → β → R) (ψ : β → γ → R) :
    (0 : Fin 3) ∈ (chain φ ψ).scope 0 :=
  (by decide : (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `chain φ ψ`, the variable `1` is in the scope of the factor `0`. -/
theorem one_mem_scope_chain_zero (φ : α → β → R) (ψ : β → γ → R) :
    (1 : Fin 3) ∈ (chain φ ψ).scope 0 :=
  (by decide : (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `chain φ ψ`, the variable `1` is in the scope of the factor `1`. -/
theorem one_mem_scope_chain_one (φ : α → β → R) (ψ : β → γ → R) :
    (1 : Fin 3) ∈ (chain φ ψ).scope 1 :=
  (by decide : (1 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `chain φ ψ`, the variable `2` is in the scope of the factor `1`. -/
theorem two_mem_scope_chain_one (φ : α → β → R) (ψ : β → γ → R) :
    (2 : Fin 3) ∈ (chain φ ψ).scope 1 :=
  (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))

/-- An assignment of the scope of the factor `0` of `chain φ ψ` is a pair of values. -/
def chainScopeZeroEquiv (φ : α → β → R) (ψ : β → γ → R) :
    ((u : (chain φ ψ).scope 0) → (chain φ ψ).dom u) ≃ α × β where
  toFun a := (a ⟨0, zero_mem_scope_chain_zero φ ψ⟩, a ⟨1, one_mem_scope_chain_zero φ ψ⟩)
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

/-- An assignment of the scope of the factor `1` of `chain φ ψ` is a pair of values. -/
def chainScopeOneEquiv (φ : α → β → R) (ψ : β → γ → R) :
    ((u : (chain φ ψ).scope 1) → (chain φ ψ).dom u) ≃ β × γ where
  toFun a := (a ⟨1, one_mem_scope_chain_one φ ψ⟩, a ⟨2, two_mem_scope_chain_one φ ψ⟩)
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

section Rules

variable [CommSemiring R] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [Fintype γ] [DecidableEq γ]

/-- In `pair φ`, the message from the factor to the variable `false` after one round. -/
theorem toVar_iterate_one_pair_false (φ : α → β → R) (x : α) :
    ((pair φ).iterate 1).toVar () ⟨false, Finset.mem_univ _⟩ x = ∑ y, φ x y := by
  change ∑ a : ((u : (pair φ).scope ()) → (pair φ).dom u) with a ⟨false, Finset.mem_univ _⟩ = x,
    φ (a ⟨false, Finset.mem_univ _⟩) (a ⟨true, Finset.mem_univ _⟩) *
      ∏ _u : {u : (pair φ).scope () // u ≠ ⟨false, Finset.mem_univ _⟩}, (1 : R) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (pairScopeEquiv φ) _ (fun p => if p.1 = x then φ p.1 p.2 else 0)
    fun a => ?_).trans ?_
  · rw [Finset.prod_const_one, mul_one]
    rfl
  · simp [Fintype.sum_prod_type]

/-- In `chain φ ψ`, one round gives the message from the factor `0` to the variable `1` as a
sum over the values of the variable `0`. -/
theorem toVar_step_chain_zero_one (φ : α → β → R) (ψ : β → γ → R)
    (m : (chain φ ψ).Messages) (y : β) :
    ((chain φ ψ).step m).toVar 0 ⟨1, one_mem_scope_chain_zero φ ψ⟩ y =
      ∑ x, φ x y * m.toFactor 0 ⟨0, zero_mem_scope_chain_zero φ ψ⟩ x := by
  change ∑ a : ((u : (chain φ ψ).scope 0) → (chain φ ψ).dom u)
      with a ⟨1, one_mem_scope_chain_zero φ ψ⟩ = y,
    φ (a ⟨0, zero_mem_scope_chain_zero φ ψ⟩) (a ⟨1, one_mem_scope_chain_zero φ ψ⟩) *
      ∏ u : {u : (chain φ ψ).scope 0 // u ≠ ⟨1, one_mem_scope_chain_zero φ ψ⟩},
        m.toFactor 0 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (chainScopeZeroEquiv φ ψ) _
    (fun p => if p.2 = y then
      φ p.1 p.2 * m.toFactor 0 ⟨0, zero_mem_scope_chain_zero φ ψ⟩ p.1 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨0, zero_mem_scope_chain_zero φ ψ⟩, by simp⟩ :
      {u : (chain φ ψ).scope 0 // u ≠ ⟨1, one_mem_scope_chain_zero φ ψ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, _, _, h => exact (h rfl).elim
      | 1, _, hne, _ => exact (hne rfl).elim
      | 2, hi, _, _ => exact absurd hi (by decide : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)))
  · rw [Fintype.sum_prod_type]
    simp

/-- In `chain φ ψ`, one round gives the message from the factor `1` to the variable `2` as a
sum over the values of the variable `1`. -/
theorem toVar_step_chain_one_two (φ : α → β → R) (ψ : β → γ → R)
    (m : (chain φ ψ).Messages) (z : γ) :
    ((chain φ ψ).step m).toVar 1 ⟨2, two_mem_scope_chain_one φ ψ⟩ z =
      ∑ y, ψ y z * m.toFactor 1 ⟨1, one_mem_scope_chain_one φ ψ⟩ y := by
  change ∑ a : ((u : (chain φ ψ).scope 1) → (chain φ ψ).dom u)
      with a ⟨2, two_mem_scope_chain_one φ ψ⟩ = z,
    ψ (a ⟨1, one_mem_scope_chain_one φ ψ⟩) (a ⟨2, two_mem_scope_chain_one φ ψ⟩) *
      ∏ u : {u : (chain φ ψ).scope 1 // u ≠ ⟨2, two_mem_scope_chain_one φ ψ⟩},
        m.toFactor 1 u (a u) = _
  rw [Finset.sum_filter]
  refine (Fintype.sum_equiv (chainScopeOneEquiv φ ψ) _
    (fun p => if p.2 = z then
      ψ p.1 p.2 * m.toFactor 1 ⟨1, one_mem_scope_chain_one φ ψ⟩ p.1 else 0)
    fun a => ?_).trans ?_
  · rw [Fintype.prod_eq_single (⟨⟨1, one_mem_scope_chain_one φ ψ⟩, by simp⟩ :
      {u : (chain φ ψ).scope 1 // u ≠ ⟨2, two_mem_scope_chain_one φ ψ⟩})]
    · rfl
    · rintro ⟨⟨i, hi⟩, hne⟩ h
      match i, hi, hne, h with
      | 0, hi, _, _ => exact absurd hi (by decide : (0 : Fin 3) ∉ ({1, 2} : Finset (Fin 3)))
      | 1, _, _, h => exact (h rfl).elim
      | 2, _, hne, _ => exact (hne rfl).elim
  · rw [Fintype.sum_prod_type]
    simp

/-- In `chain φ ψ`, one round gives the message from the variable `1` to the factor `1` as the
message from the factor `0` to the variable `1`. -/
theorem toFactor_step_chain_one_one (φ : α → β → R) (ψ : β → γ → R)
    (m : (chain φ ψ).Messages) (y : β) :
    ((chain φ ψ).step m).toFactor 1 ⟨1, one_mem_scope_chain_one φ ψ⟩ y =
      m.toVar 0 ⟨1, one_mem_scope_chain_zero φ ψ⟩ y := by
  change ∏ g : {g : Fin 2 // g ≠ 1 ∧ (1 : Fin 3) ∈ (chain φ ψ).scope g},
    m.toVar g ⟨1, g.property.2⟩ y = _
  refine Fintype.prod_eq_single (⟨0, by decide, one_mem_scope_chain_zero φ ψ⟩ :
    {g : Fin 2 // g ≠ 1 ∧ (1 : Fin 3) ∈ (chain φ ψ).scope g}) ?_
  rintro ⟨g, hg⟩ h
  match g, hg, h with
  | 0, _, h => exact (h rfl).elim
  | 1, hg, _ => exact (hg.1 rfl).elim

/-- In `chain φ ψ`, the message from the factor `1` to the variable `2` after three
rounds. -/
theorem toVar_iterate_three_chain_two (φ : α → β → R) (ψ : β → γ → R) (z : γ) :
    ((chain φ ψ).iterate 3).toVar 1
      ⟨2, (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))⟩ z =
      ∑ y, (∑ x, φ x y) * ψ y z := by
  change ((chain φ ψ).step ((chain φ ψ).step ((chain φ ψ).step
    (FactorGraph.Messages.unit _)))).toVar 1 ⟨2, two_mem_scope_chain_one φ ψ⟩ z = _
  rw [toVar_step_chain_one_two]
  simp only [toFactor_step_chain_one_one, toVar_step_chain_zero_one]
  simp [FactorGraph.Messages.unit, mul_comm]

/-- In `chain φ ψ`, the message from the factor `1` to the variable `2` after one
round. -/
theorem toVar_iterate_one_chain_two (φ : α → β → R) (ψ : β → γ → R) (z : γ) :
    ((chain φ ψ).iterate 1).toVar 1
      ⟨2, (by decide : (2 : Fin 3) ∈ ({1, 2} : Finset (Fin 3)))⟩ z = ∑ y, ψ y z := by
  change ((chain φ ψ).step (FactorGraph.Messages.unit _)).toVar 1
    ⟨2, two_mem_scope_chain_one φ ψ⟩ z = _
  rw [toVar_step_chain_one_two]
  simp [FactorGraph.Messages.unit]

end Rules

end Tendrel
