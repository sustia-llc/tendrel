/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Field
public import Peluang.Instances.FinStoch.Markov
public import Tendrel.FactorGraph
import Mathlib.Tactic.NormNum

/-!
# The joint state of a factor graph over `ℚ≥0`

`FactorGraph.total G` is the sum, over the full assignments, of the product of the factors, over
a commutative semiring and finite domains. `FactorGraph.sum_marginal` states that the marginal at
a variable, summed over its values, is the total. For a graph over `ℚ≥0` with a total that is not
`0`, `FactorGraph.joint` is the state of `FinStoch` on the full assignments whose mass is the
product of the factors over the total. `total_chain_of_hom` and `joint_chain_of_hom` give the
total and the joint state of the chain of a state `p` on `A ⊗ B` and a morphism `k : B ⟶ C`.
`total_chain_one_ne_one` and `total_chain_zero_eq_zero` give a chain over `ℚ≥0` whose total is not
`1` and a chain whose total is `0`.
-/

@[expose] public section

universe u v w x

open CategoryTheory MonoidalCategory ComonObj
open scoped NNRat

namespace Tendrel

namespace FactorGraph

section Total

variable {V : Type u} {F : Type v} {R : Type w}

/-- The sum, over the full assignments, of the product of the factors. -/
def total (G : FactorGraph V F R) [Fintype V] [DecidableEq V] [Fintype F]
    [∀ v, Fintype (G.dom v)] [CommSemiring R] : R :=
  ∑ a : (∀ u, G.dom u), ∏ f, G.factor f (fun u => a u)

/-- The marginal at a variable, summed over its values, is the total. -/
theorem sum_marginal (G : FactorGraph V F R) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (v : V) : ∑ x, G.marginal v x = G.total :=
  Finset.sum_fiberwise _ _ _

end Total

section Joint

variable {V : Type} {F : Type v}

/-- The object of `FinStoch` whose carrier is the type of the full assignments of `G`. -/
def jointObj (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V] [DecidableEq V]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] : FinStoch :=
  ⟨∀ u, G.dom u⟩

/-- The state of `FinStoch` on `G.jointObj` whose mass at an assignment is the product of
the factors over the total, for a total that is not `0`. -/
def joint (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V] [DecidableEq V] [Fintype F]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0) :
    𝟙_ FinStoch ⟶ G.jointObj where
  mass _ a := (∏ f, G.factor f (fun u => a u)) / G.total
  sum_one _ := by
    rw [← Finset.sum_div]
    exact div_self hZ

/-- The mass of `G.joint hZ` at an assignment. -/
theorem joint_mass (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0)
    (a : ∀ u, G.dom u) :
    (G.joint hZ).mass PUnit.unit a = (∏ f, G.factor f (fun u => a u)) / G.total :=
  rfl

end Joint

end FactorGraph

section Chain

variable {R : Type w} {α β γ : Type x}

/-- A full assignment of `chain φ ψ` is a triple of values. -/
def chainAssignEquiv (φ : α → β → R) (ψ : β → γ → R) :
    (∀ i, (chain φ ψ).dom i) ≃ α × β × γ where
  toFun a := (a 0, a 1, a 2)
  invFun p
    | 0 => p.1
    | 1 => p.2.1
    | 2 => p.2.2
  left_inv a := by
    funext i
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
  right_inv _ := rfl

-- WITNESS: none (a step of the proof of total_chain_of_hom)
/-- The total of `chain φ ψ` is the sum of `φ a b * ψ b c` over the triples of values. -/
theorem total_chain [CommSemiring R] [Fintype α] [Fintype β] [Fintype γ] (φ : α → β → R)
    (ψ : β → γ → R) : (chain φ ψ).total = ∑ a, ∑ b, ∑ c, φ a b * ψ b c := by
  unfold FactorGraph.total
  refine (Fintype.sum_equiv (chainAssignEquiv φ ψ) _ (fun p => φ p.1 p.2.1 * ψ p.2.1 p.2.2)
    fun a => ?_).trans ?_
  · rw [Fin.prod_univ_two]
    rfl
  · simp only [Fintype.sum_prod_type]

end Chain

/-- The chain of a state `p` on `A ⊗ B` and a morphism `k : B ⟶ C` has the total 1. -/
theorem total_chain_of_hom {A B C : FinStoch} (p : 𝟙_ FinStoch ⟶ A ⊗ B) (k : B ⟶ C) :
    (chain (fun a b => p.mass PUnit.unit (a, b)) k.mass).total = 1 := by
  rw [total_chain]
  simp only [← Finset.mul_sum, k.sum_one, mul_one]
  rw [← FinStoch.sum_tensor (fun q => p.mass PUnit.unit q)]
  exact p.sum_one PUnit.unit

/-- The joint state of the chain of a state `p` on `A ⊗ B` and a morphism `k : B ⟶ C`, read as a
triple, is `p` followed by a copy of `B` and `k`. -/
theorem joint_chain_of_hom {A B C : FinStoch} (p : 𝟙_ FinStoch ⟶ A ⊗ B) (k : B ⟶ C)
    (hZ : (chain (fun a b => p.mass PUnit.unit (a, b)) k.mass).total ≠ 0) :
    (chain (fun a b => p.mass PUnit.unit (a, b)) k.mass).joint hZ ≫
        (FinStoch.Hom.ofFun (fun a => (a 0, a 1, a 2)) :
          (chain (fun a b => p.mass PUnit.unit (a, b)) k.mass).jointObj ⟶ A ⊗ (B ⊗ C)) =
      p ≫ (A ◁ (Δ[B] ≫ (B ◁ k))) := by
  ext ⟨⟩ ⟨a, b, c⟩ : 1
  refine ((FinStoch.comp_ofFun_mass
    (Y := FactorGraph.jointObj (chain (fun a b => p.mass PUnit.unit (a, b)) k.mass))
    (Z := A ⊗ (B ⊗ C)) _ (chainAssignEquiv _ _) _ _).trans
    (FactorGraph.joint_mass _ hZ ((chainAssignEquiv _ _).symm (a, b, c)))).trans ?_
  rw [total_chain_of_hom, div_one, Fin.prod_univ_two]
  change p.mass PUnit.unit (a, b) * k.mass b c = _
  rw [FinStoch.comp_mass, FinStoch.sum_tensor, FinStoch.copy_eq_ofFun]
  have key : ∀ x y, (A ◁ ((FinStoch.Hom.ofFun fun x => (x, x)) ≫ B ◁ k)).mass (x, y) (a, b, c) =
      (if x = a then 1 else 0) * ((if y = b then 1 else 0) * k.mass y c) := fun x y => by
    change (if x = a then 1 else 0) *
      ((FinStoch.Hom.ofFun fun x => (x, x)) ≫ B ◁ k).mass y (b, c) = _
    rw [FinStoch.ofFun_comp_mass]
    rfl
  simp only [key, mul_ite, ite_mul, one_mul, mul_zero, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

/-- A chain over `ℚ≥0` whose total is not 1. -/
theorem total_chain_one_ne_one :
    (chain (fun _ _ : Bool => (1 : ℚ≥0)) (fun _ _ : Bool => (1 : ℚ≥0))).total ≠ 1 := by
  rw [total_chain]
  simp only [Fintype.sum_bool, mul_one]
  norm_num

/-- A chain over `ℚ≥0` whose total is 0. -/
theorem total_chain_zero_eq_zero :
    (chain (fun _ _ : Bool => (0 : ℚ≥0)) (fun _ _ : Bool => (1 : ℚ≥0))).total = 0 := by
  rw [total_chain]
  simp only [zero_mul, Finset.sum_const_zero]

end Tendrel
