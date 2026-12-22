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
`FactorGraph.erase`, of `FactorGraph.clamp`, of `pair`, of `chain`, of `apart` and of `triangle`,
and the `IsMarkovKernel` instances of `condKernel` and of `gaussianKernel`. Each one is found by
instance search. Two more examples are on `pairHalf.clamp false true`: one
where instance search fails, and one where it succeeds with
`backward.isDefEq.respectTransparency.types` set to `false`.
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

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R) [Zero R] [One R]
    [∀ t, DecidableEq (G.dom t)] [∀ t, Fintype (G.dom t)] (e : V) (y : G.dom e) :
    ∀ t, Fintype ((G.clamp e y).dom t) :=
  inferInstance

example {V : Type u} {F : Type v} {R : Type w} (G : FactorGraph V F R) [Zero R] [One R]
    [∀ t, DecidableEq (G.dom t)] (e : V) (y : G.dom e) :
    ∀ t, DecidableEq ((G.clamp e y).dom t) :=
  inferInstance

example : True := by
  fail_if_success
    have : ∀ t, Fintype ((pairHalf.clamp false true).dom t) := inferInstance
  trivial

set_option backward.isDefEq.respectTransparency.types false in
example : ∀ t, Fintype ((pairHalf.clamp false true).dom t) :=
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

example {ι : Type u} [Fintype ι] [DecidableEq ι] (μ : ι → ℝ) (S : Matrix ι ι ℝ) (s : ι) :
    ProbabilityTheory.IsMarkovKernel (condKernel μ S s) :=
  inferInstance

example {ι : Type u} {𝓧 : Type v} [Fintype ι] [DecidableEq ι] [MeasurableSpace 𝓧]
    (m : 𝓧 → ι → ℝ) (hm : Measurable m) (C : Matrix ι ι ℝ) :
    ProbabilityTheory.IsMarkovKernel (gaussianKernel m hm C) :=
  inferInstance
