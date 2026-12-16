/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Tendrel.FactorGraph

/-!
# Messages on a factor graph with one domain for each variable

`FactorGraph.Messages G` holds one message for each direction of each pair of a factor and a
variable of its scope. `FactorGraph.Messages.unit G` holds the value `1` in each message.
`FactorGraph.step` computes one round, and `FactorGraph.iterate n` is the result of `n` rounds
from the unit messages.
-/

@[expose] public section

universe u v w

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
  toFactor f v x := ∏ g : {g : F // g ≠ f ∧ (v : V) ∈ G.scope g}, m.toVar g ⟨v, g.property.2⟩ x
  toVar f v x := ∑ a : ((u : G.scope f) → G.dom u) with a v = x,
    G.factor f a * ∏ u : {u : G.scope f // u ≠ v}, m.toFactor f u (a u)

/-- The messages after `n` rounds from the unit messages. -/
def iterate (G : FactorGraph V F R) [Fintype F] [DecidableEq V] [DecidableEq F]
    [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] [CommSemiring R]
    (n : ℕ) : G.Messages :=
  (G.step)^[n] (Messages.unit G)

end FactorGraph

end Tendrel
