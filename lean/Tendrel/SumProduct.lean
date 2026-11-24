/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Tendrel.Fixtures

/-!
# Messages on a factor graph with one domain for each variable

`FactorGraph.Messages G` holds one message for each direction of each pair of a factor and a
variable of its scope. `FactorGraph.step` computes one round, and `FactorGraph.iterate n` is the
result of `n` rounds from the unit messages.
-/

@[expose] public section

universe u v w x

namespace Tendrel

namespace FactorGraph

variable {V : Type u} {F : Type v} {R : Type w}

/-- One value for each factor, each variable of its scope and each value of that variable. -/
abbrev Message (G : FactorGraph V F R) : Type _ :=
  (f : F) → (v : G.scope f) → G.dom v → R

/-- The messages of a graph: `toFactor f v` goes from the variable `v` to the factor `f`,
and `toVar f v` goes from the factor `f` to the variable `v`. -/
structure Messages (G : FactorGraph V F R) where
  /-- The message from a variable of the scope of a factor to that factor. -/
  toFactor : G.Message
  /-- The message from a factor to a variable of its scope. -/
  toVar : G.Message

/-- Each message has the value `1` at each value of its variable. -/
def Messages.unit (G : FactorGraph V F R) [One R] : G.Messages :=
  ⟨fun _ _ _ => 1, fun _ _ _ => 1⟩

/-- One round: each message is computed from the messages `m`. -/
def step (G : FactorGraph V F R) [Fintype F] [DecidableEq V] [DecidableEq F]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (m : G.Messages) : G.Messages where
  toFactor f v x := ∏ g : {g : F // g ≠ f ∧ (v : V) ∈ G.scope g}, m.toVar g ⟨v, g.2.2⟩ x
  toVar f v x := ∑ a : ((u : G.scope f) → G.dom u) with a v = x,
    G.factor f a * ∏ u : {u : G.scope f // u ≠ v}, m.toFactor f u (a u)

/-- The messages after `n` rounds from the unit messages. -/
def iterate (G : FactorGraph V F R) [Fintype F] [DecidableEq V] [DecidableEq F]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (n : ℕ) : G.Messages :=
  (G.step)^[n] (Messages.unit G)

end FactorGraph

variable {R : Type w} {α β γ : Type x}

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
    m.toVar g ⟨1, g.2.2⟩ y = _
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
