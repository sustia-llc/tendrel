/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Tactic.FinCases
public import Tendrel.FactorGraph

/-!
# Two factor graphs: one factor on two variables, and two factors on three variables

`pair φ` is the graph of one factor on the variables of `Bool`. `chain φ ψ` is the graph of two
factors on the variables of `Fin 3`. `pairScopeEquiv`, `chainScopeZeroEquiv` and
`chainScopeOneEquiv` send an assignment of the scope of a factor of these graphs to a pair of
values.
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

/-- The graph of the factors `φ` and `ψ` on three variables with the domains `α`, `β`
and `γ`. -/
def chain (φ : α → β → R) (ψ : β → γ → R) : FactorGraph (Fin 3) (Fin 2) R where
  dom
    | 0 => α
    | 1 => β
    | 2 => γ
  scope
    | 0 => {0, 1}
    | 1 => {1, 2}
  factor
    | 0 => fun a => φ (a ⟨0, by decide⟩) (a ⟨1, by decide⟩)
    | 1 => fun a => ψ (a ⟨1, by decide⟩) (a ⟨2, by decide⟩)

instance (φ : α → β → R) (ψ : β → γ → R) [Fintype α] [Fintype β] [Fintype γ] :
    ∀ i, Fintype ((chain φ ψ).dom i)
  | 0 => ‹Fintype α›
  | 1 => ‹Fintype β›
  | 2 => ‹Fintype γ›

instance (φ : α → β → R) (ψ : β → γ → R) [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    ∀ i, DecidableEq ((chain φ ψ).dom i)
  | 0 => ‹DecidableEq α›
  | 1 => ‹DecidableEq β›
  | 2 => ‹DecidableEq γ›

-- WITNESS: none (a scope fact of a Lean fixture)
/-- In `chain φ ψ`, the variable `0` is in the scope of the factor `0` and of no other
factor. -/
theorem chain_scope_zero (φ : α → β → R) (ψ : β → γ → R) (g : Fin 2) :
    (0 : Fin 3) ∈ (chain φ ψ).scope g ↔ g = 0 := by
  fin_cases g <;> simp [chain]

/-- In a chain over `ℕ` with two indicator factors, the variable `1` is in two scopes,
and the marginal of the eliminated graph at the variable `0` is not the marginal of the
chain. -/
theorem marginal_eliminate_chain_one_ne :
    ((chain (fun a b : Bool => if a = b then (1 : ℕ) else 0)
        (fun a b : Bool => if a = b then (1 : ℕ) else 0)).eliminate 1).marginal
        ⟨0, by decide⟩ true ≠
      (chain (fun a b : Bool => if a = b then (1 : ℕ) else 0)
        (fun a b : Bool => if a = b then (1 : ℕ) else 0)).marginal 0 true := by
  decide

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

end Tendrel
