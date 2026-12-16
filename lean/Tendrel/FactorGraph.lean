/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators

/-!
# Factor graphs with one domain for each variable

`FactorGraph V F R` has a domain for each variable of `V`, and each factor of `F` reads an
assignment of its scope. `FactorGraph.marginal` is the marginal of a graph at a value of a
variable. `FactorGraph.eliminate` is the graph on the variables other than one variable.
`FactorGraph.marginal_eliminate` states that the two marginals are equal when one factor has
the eliminated variable in its scope. `chain φ ψ` is the graph of two factors on the variables
of `Fin 3`. `marginal_eliminate_chain_one_ne` states that the two marginals differ in a chain
over `ℕ` where two factors have the eliminated variable in their scopes.
-/

@[expose] public section

universe u v w x

namespace Tendrel

/-- A factor graph on variables `V` and factors `F` with values in `R`. -/
structure FactorGraph (V : Type u) (F : Type v) (R : Type w) where
  /-- The domain of a variable. -/
  dom : V → Type x
  /-- The variables that a factor reads. -/
  scope : F → Finset V
  /-- The value of a factor on an assignment of its scope. -/
  factor : (f : F) → ((v : scope f) → dom v) → R

namespace FactorGraph

variable {V : Type u} {F : Type v} {R : Type w}

/-- The sum, over the full assignments with value `x` at `v`, of the product of the factors. -/
def marginal (G : FactorGraph V F R) [Fintype V] [DecidableEq V] [Fintype F]
    [∀ v, Fintype (G.dom v)] [∀ v, DecidableEq (G.dom v)] [CommSemiring R]
    (v : V) (x : G.dom v) : R :=
  ∑ a : (∀ u, G.dom u) with a v = x, ∏ f, G.factor f (fun u => a u)

/-- The graph on the variables other than `v`. A factor with `v` in its scope sums over the
values of `v`. Each other factor keeps its values. -/
def eliminate (G : FactorGraph V F R) [DecidableEq V] [AddCommMonoid R] (v : V)
    [∀ u, Fintype (G.dom u)] : FactorGraph {u : V // u ≠ v} F R where
  dom u := G.dom u
  scope f := (G.scope f).subtype (· ≠ v)
  factor f a :=
    if hv : v ∈ G.scope f then
      ∑ x : G.dom v, G.factor f fun w =>
        if h : (w : V) = v then h ▸ x else a ⟨⟨w, h⟩, Finset.mem_subtype.mpr w.property⟩
    else
      G.factor f fun w => a ⟨⟨w, fun h => hv (h ▸ w.property)⟩, Finset.mem_subtype.mpr w.property⟩

instance (G : FactorGraph V F R) [DecidableEq V] [AddCommMonoid R] (v : V)
    [∀ u, Fintype (G.dom u)] : ∀ u, Fintype ((G.eliminate v).dom u) :=
  fun u => inferInstanceAs (Fintype (G.dom u))

instance (G : FactorGraph V F R) [DecidableEq V] [AddCommMonoid R] (v : V)
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] :
    ∀ u, DecidableEq ((G.eliminate v).dom u) :=
  fun u => inferInstanceAs (DecidableEq (G.dom u))

/-- With `v` in the scope of `f` and of no other factor, the marginal of `G.eliminate v`
at a variable is the marginal of `G` at that variable. -/
theorem marginal_eliminate (G : FactorGraph V F R) [Fintype V] [DecidableEq V] [Fintype F]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    {v : V} {f : F} (hf : ∀ g, v ∈ G.scope g ↔ g = f) (u : {u : V // u ≠ v})
    (x : G.dom u) :
    (G.eliminate v).marginal u x = G.marginal u x := by
  have hsplit : ∀ (p : G.dom v × ∀ j : {j // j ≠ v}, G.dom j) (w : V) (h : w ≠ v),
      (Equiv.piSplitAt v G.dom).symm p w = p.2 ⟨w, h⟩ := fun p w h => dite_eq_right h
  have key : ∀ b : (∀ j : {j // j ≠ v}, G.dom j),
      (if b u = x then ∏ g, (G.eliminate v).factor g (fun w => b w) else 0) =
        ∑ y, if b u = x then
          ∏ g, G.factor g (fun w => (Equiv.piSplitAt v G.dom).symm (y, b) w) else 0 := by
    intro b
    classical
    by_cases hx : b u = x
    swap
    · simp only [ite_eq_right hx, Finset.sum_const_zero]
    have hrest : ∀ y, ∀ g ∈ Finset.univ.erase f,
        G.factor g (fun w => (Equiv.piSplitAt v G.dom).symm (y, b) ↑w) =
          (G.eliminate v).factor g fun w => b ↑w := by
      intro y g hg
      have hg' : v ∉ G.scope g := fun h => Finset.ne_of_mem_erase hg ((hf g).mp h)
      refine Eq.trans ?_ (dite_eq_right hg').symm
      congr 1
      funext w
      exact hsplit _ _ _
    have hfst : (G.eliminate v).factor f (fun w => b ↑w) =
        ∑ y, G.factor f (fun w => (Equiv.piSplitAt v G.dom).symm (y, b) ↑w) :=
      dite_eq_left ((hf f).mpr rfl)
    simp only [ite_eq_left hx]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), hfst, Finset.sum_mul]
    refine Fintype.sum_congr _ _ fun y => ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ f), Finset.prod_congr rfl (hrest y)]
  unfold FactorGraph.marginal
  rw [Finset.sum_filter, Finset.sum_filter,
    ← (Equiv.piSplitAt v G.dom).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  refine Fintype.sum_congr _ _ fun b => ?_
  refine (key b).trans (Fintype.sum_congr _ _ fun y => ?_)
  rw [hsplit _ _ u.property]

end FactorGraph

variable {R : Type w} {α β γ : Type x}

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

end Tendrel
