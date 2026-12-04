/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang.Instances.FinStoch.Conditional
public import Tendrel.Belief
public import Tendrel.Joint
import Mathlib.Tactic.NormNum

/-!
# Evidence on a factor graph and the conditional of `FinStoch`

`FactorGraph.clamp G e y` is the graph `G` with one more factor, the indicator of the value `y`
of the variable `e`. `FactorGraph.marginal_clamp` gives its marginal as a sum over the
assignments with the value `y` at `e`, over a commutative semiring and finite domains with
decidable equality. For a graph over `ℚ≥0` with a total that is not `0`,
`FactorGraph.pairState G hZ e v` is the state of `FinStoch` on the pairs of a value of `e` and a
value of `v`. `FactorGraph.marginal_clamp_div_eq_cond_mass` and
`FactorGraph.belief_iterate_clamp_div_eq_cond_mass` state that the marginal and the belief of
the clamped graph, over their sums, are the mass of `FinStoch.cond` of that state, for evidence
whose marginal is not `0`. `FactorGraph.isTree_incidence_clamp` states that the clamped graph
of a tree is a tree. `FactorGraph.belief_iterate_clamp_div_eq_cond_mass_of_isTree` states the
equation of the belief for a graph `G` that is a tree, after a count of rounds that is not less
than the count of the variables and the factors of `G`. `pairHalf` is a graph of one factor over
`ℚ≥0` with the total `1`.
`marginal_clamp_div_ne_cond_mass_pairHalf` states that the two sides differ in `pairHalf` at
evidence whose marginal is `0`.
-/

@[expose] public section

universe u v w x

open CategoryTheory MonoidalCategory
open scoped NNRat

namespace Tendrel

namespace FactorGraph

section Clamp

variable {V : Type u} {F : Type v} {R : Type w}

/-- The graph `G` with one more factor. Its scope is the variable `e`. Its value is `1` at
`y` and `0` at each other value. -/
def clamp (G : FactorGraph V F R) [Zero R] [One R] [∀ u, DecidableEq (G.dom u)]
    (e : V) (y : G.dom e) : FactorGraph V (Option F) R where
  dom := G.dom
  scope
    | none => {e}
    | some f => G.scope f
  factor
    | none => fun a => if a ⟨e, Finset.mem_singleton_self e⟩ = y then 1 else 0
    | some f => G.factor f

instance (G : FactorGraph V F R) [Zero R] [One R] [∀ u, DecidableEq (G.dom u)]
    [∀ u, Fintype (G.dom u)] (e : V) (y : G.dom e) : ∀ u, Fintype ((G.clamp e y).dom u) :=
  fun u => inferInstanceAs (Fintype (G.dom u))

instance (G : FactorGraph V F R) [Zero R] [One R] [∀ u, DecidableEq (G.dom u)] (e : V)
    (y : G.dom e) : ∀ u, DecidableEq ((G.clamp e y).dom u) :=
  fun u => inferInstanceAs (DecidableEq (G.dom u))

/-- The marginal of the clamped graph is the sum over the assignments with the value `y` at
`e`. -/
theorem marginal_clamp (G : FactorGraph V F R) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (e : V) (y : G.dom e) (v : V) (x : G.dom v) :
    (G.clamp e y).marginal v x =
      ∑ a : (∀ u, G.dom u) with a v = x ∧ a e = y, ∏ f, G.factor f (fun u => a u) := by
  unfold FactorGraph.marginal
  change ∑ a : (∀ u, G.dom u) with a v = x,
    ∏ f : Option F, (G.clamp e y).factor f (fun u => a u) = _
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [Fintype.prod_option, ite_and]
  change (if a v = x then (if a e = y then 1 else 0) * ∏ f, G.factor f (fun u => a u) else 0) = _
  rw [ite_mul, one_mul, zero_mul]

-- WITNESS: none (a step of the proof of marginal_clamp_div_eq_cond_mass)
/-- The total of the clamped graph is the marginal of `G` at the value `y` of `e`. -/
theorem total_clamp (G : FactorGraph V F R) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (e : V) (y : G.dom e) : (G.clamp e y).total = G.marginal e y := by
  unfold FactorGraph.total FactorGraph.marginal
  change ∑ a : (∀ u, G.dom u), ∏ f : Option F, (G.clamp e y).factor f (fun u => a u) = _
  rw [Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun a => ?_
  rw [Fintype.prod_option]
  change (if a e = y then 1 else 0) * ∏ f, G.factor f (fun u => a u) = _
  rw [ite_mul, one_mul, zero_mul]

-- WITNESS: none (a step of the proof of marginal_clamp_div_eq_cond_mass)
/-- The marginal of the clamped graph at a variable, summed over its values, is the marginal of
`G` at the value `y` of `e`. -/
theorem sum_marginal_clamp (G : FactorGraph V F R) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (e : V) (y : G.dom e) (v : V) : ∑ x, (G.clamp e y).marginal v x = G.marginal e y :=
  ((G.clamp e y).sum_marginal v).trans (G.total_clamp e y)

/-- The clamped graph of a tree is a tree. -/
theorem isTree_incidence_clamp (G : FactorGraph V F R) [Zero R] [One R]
    [∀ u, DecidableEq (G.dom u)] (e : V) (y : G.dom e) (h : G.incidence.IsTree) :
    (G.clamp e y).incidence.IsTree := by
  let r : V ⊕ Option F → V ⊕ F := fun
    | .inl v => .inl v
    | .inr (some f) => .inr f
    | .inr none => .inl e
  have hmap : ∀ a b : V ⊕ F, G.incidence.Adj a b →
      (G.clamp e y).incidence.Adj (Sum.map id some a) (Sum.map id some b) := by
    rintro (v | f) (w | g) hab <;> exact hab
  have hreach : ∀ a, (G.clamp e y).incidence.Reachable (.inl e) a := by
    rintro (v | (_ | f))
    · exact (h.connected.preconnected (.inl e) (.inl v)).map
        ⟨Sum.map id some, fun {a b} => hmap a b⟩
    · exact SimpleGraph.Adj.reachable (Finset.mem_singleton_self e)
    · exact (h.connected.preconnected (.inl e) (.inr f)).map
        ⟨Sum.map id some, fun {a b} => hmap a b⟩
  have hbr := SimpleGraph.isAcyclic_iff_forall_adj_isBridge.mp h.isAcyclic
  have hold : ∀ (v : V) (f : F), v ∈ G.scope f →
      ¬((G.clamp e y).incidence.deleteEdges {s(.inl v, .inr (some f))}).Reachable
        (.inl v) (.inr (some f)) := by
    intro v f hvf hr
    have key : ∀ a b,
        ((G.clamp e y).incidence.deleteEdges {s(.inl v, .inr (some f))}).Reachable a b →
          (G.incidence.deleteEdges {s(.inl v, .inr f)}).Reachable (r a) (r b) := by
      rintro a b ⟨p⟩
      induction p with
      | nil => exact .refl _
      | @cons a b c hab _ ih =>
        refine SimpleGraph.Reachable.trans ?_ ih
        rw [SimpleGraph.deleteEdges_adj] at hab
        obtain ⟨hadj, hne⟩ := hab
        rcases a with u | (_ | g) <;> rcases b with w | (_ | g')
        · exact hadj.elim
        · obtain rfl := Finset.mem_singleton.mp hadj
          exact .refl _
        · exact SimpleGraph.Adj.reachable
            (show (G.incidence.deleteEdges {s(.inl v, .inr f)}).Adj (.inl u) (.inr g') from
              SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hmem => hne (by simpa using hmem)⟩)
        · obtain rfl := Finset.mem_singleton.mp hadj
          exact .refl _
        · exact hadj.elim
        · exact hadj.elim
        · exact SimpleGraph.Adj.reachable
            (show (G.incidence.deleteEdges {s(.inl v, .inr f)}).Adj (.inr g) (.inl w) from
              SimpleGraph.deleteEdges_adj.mpr ⟨hadj, fun hmem => hne (by simpa using hmem)⟩)
        · exact hadj.elim
        · exact hadj.elim
    exact hbr (v := .inl v) (w := .inr f) hvf (key _ _ hr)
  have hnew : ¬((G.clamp e y).incidence.deleteEdges {s(.inl e, .inr none)}).Reachable
      (.inr none) (.inl e) := by
    rintro ⟨p⟩
    cases p with
    | @cons _ b _ hab _ =>
      rw [SimpleGraph.deleteEdges_adj] at hab
      obtain ⟨hadj, hne⟩ := hab
      rcases b with w | (_ | g)
      · obtain rfl := Finset.mem_singleton.mp hadj
        exact hne Sym2.eq_swap
      · exact hadj.elim
      · exact hadj.elim
  refine ⟨⟨fun a b => (hreach a).symm.trans (hreach b)⟩, ?_⟩
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro a b hab
  rcases a with u | (_ | g) <;> rcases b with w | (_ | g')
  · exact hab.elim
  · obtain rfl := Finset.mem_singleton.mp hab
    exact SimpleGraph.isBridge_iff.mpr fun hr => hnew hr.symm
  · exact hold u g' hab
  · obtain rfl := Finset.mem_singleton.mp hab
    rw [Sym2.eq_swap]
    exact SimpleGraph.isBridge_iff.mpr fun hr => hnew hr.symm
  · exact hab.elim
  · exact hab.elim
  · rw [Sym2.eq_swap]
    exact hold w g hab
  · exact hab.elim
  · exact hab.elim

end Clamp

section Cond

variable {V : Type} {F : Type v}

/-- The state of `FinStoch` on the pairs of a value of `e` and a value of `v`: `G.joint hZ`
followed by the map from an assignment to its values at `e` and at `v`. -/
def pairState (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V] [DecidableEq V] [Fintype F]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0) (e v : V) :
    𝟙_ FinStoch ⟶ (⟨G.dom e⟩ : FinStoch) ⊗ ⟨G.dom v⟩ :=
  G.joint hZ ≫ FinStoch.Hom.ofFun (fun a => (a e, a v))

-- WITNESS: none (a step of the proof of marginal_clamp_div_eq_cond_mass)
/-- The mass of `G.pairState hZ e v` at `(y, x)` is the marginal of the clamped graph over the
total of `G`. -/
theorem pairState_mass (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0)
    (e v : V) (y : G.dom e) (x : G.dom v) :
    (G.pairState hZ e v).mass PUnit.unit (y, x) = (G.clamp e y).marginal v x / G.total := by
  rw [marginal_clamp, Finset.sum_div, Finset.sum_filter]
  refine Fintype.sum_congr _ _ fun a => ?_
  have h : (((a e, a v) : ((⟨G.dom e⟩ : FinStoch) ⊗ ⟨G.dom v⟩).carrier) = (y, x)) ↔
      a v = x ∧ a e = y :=
    Prod.mk_inj.trans and_comm
  change (∏ f, G.factor f (fun u => a u)) / G.total *
    (if ((a e, a v) : ((⟨G.dom e⟩ : FinStoch) ⊗ ⟨G.dom v⟩).carrier) = (y, x) then 1 else 0) = _
  simp only [h, mul_ite, mul_one, mul_zero]

-- WITNESS: none (a step of the proof of marginal_clamp_div_eq_cond_mass)
/-- The mass of `G.pairState hZ e v` at `(y, x)`, summed over `x`, is the marginal of `G` at
the value `y` of `e` over the total of `G`. -/
theorem sum_pairState_mass (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V] [DecidableEq V]
    [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0)
    (e v : V) (y : G.dom e) :
    ∑ x : G.dom v, (G.pairState hZ e v).mass PUnit.unit (y, x) = G.marginal e y / G.total :=
  (Fintype.sum_congr _ _ fun x => G.pairState_mass hZ e v y x).trans
    ((Finset.sum_div _ _ _).symm.trans (congrArg (· / G.total) (G.sum_marginal_clamp e y v)))

/-- With a total that is not `0` and evidence of mass that is not `0`, the marginal of the
clamped graph over its sum is the mass of `FinStoch.cond`. -/
theorem marginal_clamp_div_eq_cond_mass (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0) [Fintype V]
    [DecidableEq V] [Fintype F] [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)]
    (hZ : G.total ≠ 0) (e v : V) (y : G.dom e) (hy : G.marginal e y ≠ 0) (x : G.dom v) :
    (G.clamp e y).marginal v x / ∑ x', (G.clamp e y).marginal v x' =
      (FinStoch.cond (G.pairState hZ e v)).mass (y, PUnit.unit) x := by
  change _ = if ∑ x', (G.pairState hZ e v).mass PUnit.unit (y, x') = 0 then _ else
    (G.pairState hZ e v).mass PUnit.unit (y, x) /
      ∑ x', (G.pairState hZ e v).mass PUnit.unit (y, x')
  rw [sum_pairState_mass, ite_eq_right (div_ne_zero hy hZ), pairState_mass, sum_marginal_clamp,
    div_div_div_cancel_right₀ hZ]

/-- On a clamped graph that is a tree, with a total that is not `0` and evidence of mass that is
not `0`: after `n` rounds, with `n + 1` not less than the count of the variables and the factors
of the clamped graph, the belief over its sum is the mass of `FinStoch.cond`. -/
theorem belief_iterate_clamp_div_eq_cond_mass (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0)
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [∀ u, Fintype (G.dom u)]
    [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0) (e v : V) (y : G.dom e)
    (hy : G.marginal e y ≠ 0) (hT : (G.clamp e y).incidence.IsTree) {n : ℕ}
    (hn : Fintype.card V + Fintype.card (Option F) ≤ n + 1) (x : G.dom v) :
    ((G.clamp e y).iterate n).belief v x / ∑ x', ((G.clamp e y).iterate n).belief v x' =
      (FinStoch.cond (G.pairState hZ e v)).mass (y, PUnit.unit) x := by
  have h := (G.clamp e y).belief_iterate_eq_marginal hT hn v
  rw [h x, Fintype.sum_congr _ _ h]
  exact G.marginal_clamp_div_eq_cond_mass hZ e v y hy x

/-- On a graph that is a tree, with a total that is not `0` and evidence of mass that is not
`0`: after a count of rounds that is not less than the count of the variables and the factors,
the belief of the clamped graph over its sum is the mass of `FinStoch.cond`. -/
theorem belief_iterate_clamp_div_eq_cond_mass_of_isTree (G : FactorGraph.{0, v, 0, 0} V F ℚ≥0)
    [Fintype V] [DecidableEq V] [Fintype F] [DecidableEq F] [∀ u, Fintype (G.dom u)]
    [∀ u, DecidableEq (G.dom u)] (hZ : G.total ≠ 0) (e v : V) (y : G.dom e)
    (hy : G.marginal e y ≠ 0) (hT : G.incidence.IsTree) {n : ℕ}
    (hn : Fintype.card V + Fintype.card F ≤ n) (x : G.dom v) :
    ((G.clamp e y).iterate n).belief v x / ∑ x', ((G.clamp e y).iterate n).belief v x' =
      (FinStoch.cond (G.pairState hZ e v)).mass (y, PUnit.unit) x :=
  G.belief_iterate_clamp_div_eq_cond_mass hZ e v y hy (G.isTree_incidence_clamp e y hT)
    (by rw [Fintype.card_option]; exact Nat.succ_le_succ hn) x

end Cond

end FactorGraph

section Pair

variable {R : Type w} {α β : Type x}

/-- A full assignment of `pair φ` is a pair of values. -/
def pairAssignEquiv (φ : α → β → R) : (∀ b, (pair φ).dom b) ≃ α × β where
  toFun a := (a false, a true)
  invFun p
    | false => p.1
    | true => p.2
  left_inv a := by
    funext b
    cases b <;> rfl
  right_inv _ := rfl

-- WITNESS: none (a step of the proof of total_pairHalf)
/-- The total of `pair φ` is the sum of `φ a b` over the pairs of values. -/
theorem total_pair [CommSemiring R] [Fintype α] [Fintype β] (φ : α → β → R) :
    (pair φ).total = ∑ a, ∑ b, φ a b := by
  unfold FactorGraph.total
  refine (Fintype.sum_equiv (pairAssignEquiv φ) _ (fun p => φ p.1 p.2) fun a => ?_).trans
    (Fintype.sum_prod_type _)
  rw [Fintype.prod_unique]
  rfl

end Pair

/-- The graph of one factor on two variables with the domain `Bool`. The factor has the value
`0` where the variable `false` has the value `true`, and `2⁻¹` at each other assignment. -/
abbrev pairHalf : FactorGraph Bool Unit ℚ≥0 :=
  pair (fun a _ : Bool => if a then (0 : ℚ≥0) else 2⁻¹)

-- WITNESS: none (a total of a Lean fixture)
/-- The total of `pairHalf` is 1. -/
theorem total_pairHalf : pairHalf.total = 1 := by
  rw [total_pair]
  simp only [Fintype.sum_bool]
  norm_num

set_option backward.isDefEq.respectTransparency.types false in
/-- In `pairHalf`, with evidence of mass `0`, the marginal of the clamped graph over its sum is
not the mass of `FinStoch.cond`. -/
theorem marginal_clamp_div_ne_cond_mass_pairHalf (hZ : pairHalf.total ≠ 0) :
    (pairHalf.clamp false true).marginal true false /
        ∑ x', (pairHalf.clamp false true).marginal true x' ≠
      (FinStoch.cond (pairHalf.pairState hZ false true)).mass (true, PUnit.unit) false := by
  have h0 : pairHalf.marginal false true = 0 := by
    unfold FactorGraph.marginal
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Fintype.prod_unique]
    change (if a false = true then (0 : ℚ≥0) else 2⁻¹) = 0
    rw [ite_eq_left (Finset.mem_filter.mp ha).2]
  rw [FactorGraph.sum_marginal_clamp, h0, div_zero]
  change 0 ≠ if ∑ x', (pairHalf.pairState hZ false true).mass PUnit.unit (true, x') = 0 then
    ((Fintype.card Bool : ℚ≥0))⁻¹ else _
  rw [FactorGraph.sum_pairState_mass, h0, zero_div, ite_eq_left rfl, Fintype.card_bool]
  norm_num

end Tendrel
