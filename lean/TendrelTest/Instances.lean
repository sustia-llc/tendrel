/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Tendrel
import TendrelLint

/-!
# Instances

One `example` for each instance of the `Tendrel` library: the `Fintype` and `DecidableEq`
instances on the domains of `FactorGraph.eliminate`, of `FactorGraph.eliminateWith`, of
`FactorGraph.erase`, of `pair`, of `chain`, of `apart` and of `triangle`. Each one is found by
instance search.
-/

public section

universe u v w x

open Tendrel

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R) [DecidableEq V]
    [AddCommMonoid R] (v : V) [∀ u, Fintype (G.dom u)] :
    ∀ u, Fintype ((G.eliminate v).dom u) :=
  inferInstance

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R) [DecidableEq V]
    [AddCommMonoid R] (v : V) [∀ u, Fintype (G.dom u)] [∀ u, DecidableEq (G.dom u)] :
    ∀ u, DecidableEq ((G.eliminate v).dom u) :=
  inferInstance

example {R : Type w} {α β : Type x} (φ : α → β → R) [Fintype α] [Fintype β] :
    ∀ b, Fintype ((pair φ).dom b) :=
  inferInstance

example {R : Type w} {α β : Type x} (φ : α → β → R) [DecidableEq α] [DecidableEq β] :
    ∀ b, DecidableEq ((pair φ).dom b) :=
  inferInstance

example {R : Type w} {α β γ : Type x} (φ : α → β → R) (ψ : β → γ → R) [Fintype α] [Fintype β]
    [Fintype γ] : ∀ i, Fintype ((chain φ ψ).dom i) :=
  inferInstance

example {R : Type w} {α β γ : Type x} (φ : α → β → R) (ψ : β → γ → R) [DecidableEq α]
    [DecidableEq β] [DecidableEq γ] : ∀ i, DecidableEq ((chain φ ψ).dom i) :=
  inferInstance

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R) [DecidableEq V]
    [CommSemiring R] [∀ t, Fintype (G.dom t)] (π : ∀ v, G.dom v → R) (u : V) :
    ∀ t, Fintype ((G.eliminateWith π u).dom t) :=
  inferInstance

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R) [DecidableEq V]
    [CommSemiring R] [∀ t, Fintype (G.dom t)] [∀ t, DecidableEq (G.dom t)]
    (π : ∀ v, G.dom v → R) (u : V) : ∀ t, DecidableEq ((G.eliminateWith π u).dom t) :=
  inferInstance

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R)
    [∀ t, Fintype (G.dom t)] (g : F) : ∀ t, Fintype ((G.erase g).dom t) :=
  inferInstance

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R)
    [∀ t, DecidableEq (G.dom t)] (g : F) : ∀ t, DecidableEq ((G.erase g).dom t) :=
  inferInstance

example {R : Type w} {α β : Type x} (φ : α → R) (ψ : β → R) [Fintype α] [Fintype β] :
    ∀ i, Fintype ((apart φ ψ).dom i) :=
  inferInstance

example {R : Type w} {α β : Type x} (φ : α → R) (ψ : β → R) [DecidableEq α] [DecidableEq β] :
    ∀ i, DecidableEq ((apart φ ψ).dom i) :=
  inferInstance

example {R : Type w} {α β γ : Type x} (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    [Fintype α] [Fintype β] [Fintype γ] : ∀ i, Fintype ((triangle φ ψ χ).dom i) :=
  inferInstance

example {R : Type w} {α β γ : Type x} (φ : α → β → R) (ψ : β → γ → R) (χ : γ → α → R)
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    ∀ i, DecidableEq ((triangle φ ψ χ).dom i) :=
  inferInstance
