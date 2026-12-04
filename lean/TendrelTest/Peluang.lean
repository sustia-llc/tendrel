/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Peluang
public import Tendrel
import TendrelLint

/-!
# Peluang

Three `example` commands. The first applies `FinStoch.isConditional_cond` to a morphism
`f : A ⟶ X ⊗ Y` of `FinStoch`: `FinStoch.cond f` is a conditional of `f` on `X`. The second
applies `CategoryTheory.CopyDiscardCategory.isConditional_unique_as` to two conditionals
`g₁ g₂ : X ⊗ A ⟶ Y` of a morphism `f : A ⟶ X ⊗ Y` of `FinStoch`: `g₁` and `g₂` are almost
surely equal with respect to `Δ[A] ≫ (marginalFst f ▷ A)`. The third is
`Tendrel.FactorGraph.marginal_eliminate` with every argument explicit.
-/

public section

open CategoryTheory MonoidalCategory ComonObj CopyDiscardCategory

example {A X Y : FinStoch} (f : A ⟶ X ⊗ Y) : IsConditional f (FinStoch.cond f) :=
  FinStoch.isConditional_cond f

example {A X Y : FinStoch} {f : A ⟶ X ⊗ Y} {g₁ g₂ : X ⊗ A ⟶ Y}
    (h₁ : IsConditional f g₁) (h₂ : IsConditional f g₂) :
    AlmostSurelyEq (Δ[A] ≫ (marginalFst f ▷ A)) g₁ g₂ :=
  isConditional_unique_as h₁ h₂

example := @Tendrel.FactorGraph.marginal_eliminate
