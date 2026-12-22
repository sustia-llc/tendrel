/-
Copyright (c) 2026-present all contributors.
Released under the MIT license as described in the file LICENSE.
-/
module

public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.Probability.HasCondDistrib

/-!
# One scalar reading of a Gaussian

`condMean μ S s x` and `condCov S s` are a mean and a covariance computed from a mean `μ`, a
covariance `S`, a coordinate `s` and a value `x`, over a field.
`hasCondDistrib_multivariateGaussian` states over `ℝ` that they are the mean and the covariance of
the conditional law of a Gaussian vector given its coordinate `s`, for a positive semidefinite `S`.
`hasCondDistrib_read` is for a vector whose law given a random variable `X` is Gaussian with a mean
that is a function of `X` and a constant positive semidefinite covariance. It states that the law
given `X` and the coordinate `s` is Gaussian with the mean `condMean` and the covariance `condCov`.
`map_eval_multivariateGaussian_eq_withDensity` gives the density of the law of the coordinate `s`,
for a positive semidefinite `S` with `0 < S s s`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped RealInnerProductSpace

namespace Tendrel

variable {ι K : Type*}

section Field

variable [Field K]

/-- The mean after the coordinate `s` is read as `x`, for a mean `μ` and a covariance `S` over a
field. It is `μ` when `S s s = 0`. -/
def condMean (μ : ι → K) (S : Matrix ι ι K) (s : ι) (x : K) (i : ι) : K :=
  μ i + S i s * (S s s)⁻¹ * (x - μ s)

/-- The covariance after the coordinate `s` is read, for a covariance `S` over a field. It is `S`
when `S s s = 0`. -/
def condCov (S : Matrix ι ι K) (s : ι) : Matrix ι ι K :=
  fun i j ↦ S i j - S i s * (S s s)⁻¹ * S s j

-- WITNESS: none (a fact of condMean under a homomorphism of fields)
/-- For a homomorphism of fields `f`, `condMean` of the images of `μ`, `S` and `x` is the image of
`condMean μ S s x`. -/
theorem condMean_map {L : Type*} [Field L] (f : K →+* L) (μ : ι → K) (S : Matrix ι ι K) (s : ι)
    (x : K) (i : ι) :
    condMean (f ∘ μ) (S.map f) s (f x) i = f (condMean μ S s x i) := by
  simp [condMean]

-- WITNESS: none (a fact of condCov under a homomorphism of fields)
/-- For a homomorphism of fields `f`, `condCov` of the image of `S` is the image of
`condCov S s`. -/
theorem condCov_map {L : Type*} [Field L] (f : K →+* L) (S : Matrix ι ι K) (s : ι) :
    condCov (S.map f) s = (condCov S s).map f := by
  ext i j
  simp [condCov]

/-- The matrix that takes a vector `x` to the vector with the entry `x i - S i s * (S s s)⁻¹ * x s`
at `i`, for a matrix `S` over a field. -/
def residualMatrix [DecidableEq ι] (S : Matrix ι ι K) (s : ι) : Matrix ι ι K :=
  fun i j ↦ (if i = j then 1 else 0) - S i s * (S s s)⁻¹ * (if s = j then 1 else 0)

end Field

section Real

variable [Fintype ι] [DecidableEq ι] {S : Matrix ι ι ℝ}

omit [Fintype ι] [DecidableEq ι] in
-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- A positive semidefinite matrix over `ℝ` with the diagonal entry `0` at `s` has the column `0`
at `s`. -/
theorem apply_eq_zero_of_diag_eq_zero (hS : S.PosSemidef) {s : ι} (h : S s s = 0) (i : ι) :
    S i s = 0 := by
  have := ((hS.submatrix ![i, s]).dotProduct_mulVec_zero_iff (x := Pi.single 1 1)).1
    (by simp [mulVec, h])
  simpa [mulVec] using congrFun this 0

omit [Fintype ι] [DecidableEq ι] in
-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- For a positive semidefinite matrix over `ℝ`, an entry of the column `s` times the inverse of
the diagonal entry at `s` times that diagonal entry is the entry of the column, also when the
diagonal entry is `0`. -/
theorem mul_inv_mul_self (hS : S.PosSemidef) (s i : ι) :
    S i s * (S s s)⁻¹ * S s s = S i s := by
  by_cases h : S s s = 0
  · simp [h, apply_eq_zero_of_diag_eq_zero hS h]
  · field_simp

-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- The entries of `residualMatrix S s` times a vector, for a finite square matrix `S` over `ℝ`. -/
theorem residualMatrix_mulVec (s : ι) (x : ι → ℝ) (i : ι) :
    (residualMatrix S s *ᵥ x) i = x i - S i s * (S s s)⁻¹ * x s := by
  simp [residualMatrix, mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib, mul_assoc]

-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- The entries of `residualMatrix S s` times a matrix, for finite square matrices over `ℝ`. -/
theorem residualMatrix_mul (s : ι) (T : Matrix ι ι ℝ) (i j : ι) :
    (residualMatrix S s * T) i j = T i j - S i s * (S s s)⁻¹ * T s j := by
  rw [Matrix.mul_apply]
  simp [residualMatrix, sub_mul, Finset.sum_sub_distrib, mul_assoc]

-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- For a finite positive semidefinite matrix `S` over `ℝ`, the product of `residualMatrix S s`,
`S` and the transpose of `residualMatrix S s` is `condCov S s`. -/
theorem residualMatrix_conj (hS : S.PosSemidef) (s : ι) :
    residualMatrix S s * S * (residualMatrix S s)ᵀ = condCov S s := by
  ext i j
  have h (k : ι) : (S * (residualMatrix S s)ᵀ) k j = S k j - S k s * (S j s * (S s s)⁻¹) := by
    rw [Matrix.mul_apply]
    simp [residualMatrix, mul_sub, Finset.sum_sub_distrib]
  have h1 := mul_inv_mul_self hS s i
  rw [Matrix.mul_assoc, residualMatrix_mul, h, h, condCov]
  linear_combination (S j s * (S s s)⁻¹) * h1

omit [Fintype ι] [DecidableEq ι] in
-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- For a finite positive semidefinite matrix `S` over `ℝ`, `condCov S s` is positive
semidefinite. -/
theorem posSemidef_condCov [Finite ι] (hS : S.PosSemidef) (s : ι) :
    (condCov S s).PosSemidef := by
  classical
  have := Fintype.ofFinite ι
  rw [← residualMatrix_conj hS s, ← conjTranspose_eq_transpose_of_trivial]
  exact hS.mul_mul_conjTranspose_same _

-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- Let `S` be positive semidefinite. The image of the Gaussian law with the mean `m` and the
covariance `S` under the map `ω ↦ c + A ω` is the Gaussian law with the mean `c + A m` and the
covariance `A * S * Aᵀ`, for a square matrix `A`. -/
theorem map_multivariateGaussian (hS : S.PosSemidef) (m c : EuclideanSpace ℝ ι)
    (A : Matrix ι ι ℝ) :
    (multivariateGaussian m S).map (fun ω ↦ c + toEuclideanCLM (𝕜 := ℝ) A ω) =
      multivariateGaussian (c + toEuclideanCLM (𝕜 := ℝ) A m) (A * S * Aᵀ) := by
  have hA : (A * S * Aᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact hS.mul_mul_conjTranspose_same _
  have h : (multivariateGaussian m S).map (fun ω ↦ c + toEuclideanCLM (𝕜 := ℝ) A ω) =
      ((multivariateGaussian m S).map (toEuclideanCLM (𝕜 := ℝ) A)).map (c + ·) := by
    rw [Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  have : IsGaussian ((multivariateGaussian m S).map
      (fun ω ↦ c + toEuclideanCLM (𝕜 := ℝ) A ω)) := by
    rw [h]
    infer_instance
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [integral_map (by fun_prop) (by fun_prop), integral_add (integrable_const _)
      ((toEuclideanCLM (𝕜 := ℝ) A).integrable_comp IsGaussian.integrable_fun_id)]
    simp [ContinuousLinearMap.integral_comp_comm _ IsGaussian.integrable_fun_id]
  · rw [h, covarianceBilin_map_const_add]
    ext x y
    rw [covarianceBilin_map IsGaussian.memLp_two_id, covarianceBilin_multivariateGaussian hS,
      covarianceBilin_multivariateGaussian hA]
    have hadj (z : EuclideanSpace ℝ ι) :
        ((toEuclideanCLM (𝕜 := ℝ) A).adjoint z).ofLp = Aᵀ *ᵥ z.ofLp := by
      rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, ofLp_toEuclideanCLM,
        star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
    rw [hadj, hadj, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec _ A, ← mulVec_transpose]

/-- The kernel that takes `x` to `multivariateGaussian` with the mean `condMean μ S s x` and the
matrix `condCov S s`. For a positive semidefinite `S` that matrix is the covariance. -/
noncomputable def condKernel (μ : ι → ℝ) (S : Matrix ι ι ℝ) (s : ι) :
    Kernel ℝ (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian (toLp 2 (condMean μ S s x)) (condCov S s)
  measurable' := by
    have h : Measurable fun x : ℝ ↦ (toLp 2 (condMean μ S s x), condCov S s) := by
      unfold condMean
      fun_prop
    exact measurable_multivariateGaussian.comp h

-- WITNESS: none (a step of the proof of hasCondDistrib_multivariateGaussian)
/-- For a positive semidefinite `S`, `condKernel μ S s x` is the Gaussian law with the mean `μ` and
the covariance `condCov S s`, moved by the vector with the entry `S i s * (S s s)⁻¹ * (x - μ s)`
at `i`. -/
theorem condKernel_apply (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) (x : ℝ) :
    condKernel μ S s x =
      (multivariateGaussian (toLp 2 μ) (condCov S s)).map
        (toLp 2 (fun i ↦ S i s * (S s s)⁻¹ * (x - μ s)) + ·) := by
  have h (v : EuclideanSpace ℝ ι) :
      (multivariateGaussian (toLp 2 μ) (condCov S s)).map (v + ·) =
        multivariateGaussian (v + toLp 2 μ) (condCov S s) := by
    simpa using map_multivariateGaussian (posSemidef_condCov hS s) (toLp 2 μ) v 1
  refine Eq.trans ?_ (h _).symm
  change multivariateGaussian _ _ = _
  congr 1
  ext i
  simp [condMean, add_comm]

instance (μ : ι → ℝ) (S : Matrix ι ι ℝ) (s : ι) : IsMarkovKernel (condKernel μ S s) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (multivariateGaussian _ _)
    infer_instance

/-- For a Gaussian vector with the mean `μ` and a positive semidefinite covariance `S`,
`condKernel μ S s` is the conditional law of the vector given its coordinate `s`. -/
theorem hasCondDistrib_multivariateGaussian (hS : S.PosSemidef) (μ : ι → ℝ) (s : ι) :
    HasCondDistrib id (fun ω : EuclideanSpace ℝ ι ↦ ω s) (condKernel μ S s)
      (multivariateGaussian (toLp 2 μ) S) := by
  set P := multivariateGaussian (toLp 2 μ) S with hP
  set g : ι → ℝ := fun i ↦ S i s * (S s s)⁻¹ with hg
  set L := toEuclideanCLM (𝕜 := ℝ) (residualMatrix S s) with hL
  set c : EuclideanSpace ℝ ι := toLp 2 (fun i ↦ g i * μ s) with hc
  have hLapply (ω : EuclideanSpace ℝ ι) (i : ι) : L ω i = ω i - g i * ω s := by
    simpa [hL, hg] using residualMatrix_mulVec (S := S) s ω.ofLp i
  -- the residual vector has the law with the mean `μ` and the covariance `condCov S s`
  have hZ : P.map (fun ω ↦ c + L ω) = multivariateGaussian (toLp 2 μ) (condCov S s) := by
    rw [hP, hL, map_multivariateGaussian hS, residualMatrix_conj hS, ← hL]
    congr 1
    ext i
    simp [hLapply, hc]
  -- the reading and the residual vector are independent
  have hind : IndepFun (fun ω : EuclideanSpace ℝ ι ↦ ω s) (fun ω ↦ c + L ω) P := by
    have h0 : IndepFun (fun ω : EuclideanSpace ℝ ι ↦ ω s) (fun ω ↦ L ω) P := by
      have hG : HasGaussianLaw (fun ω : EuclideanSpace ℝ ι ↦ (ω s, L ω)) P :=
        (IsGaussian.hasGaussianLaw_id (μ := P)).map_fun
          ((EuclideanSpace.proj s : EuclideanSpace ℝ ι →L[ℝ] ℝ).prod L)
      refine hG.indepFun_of_covariance_inner fun x y ↦ ?_
      have h1 : (fun ω : EuclideanSpace ℝ ι ↦ ⟪x, ω s⟫) =
          fun ω ↦ ⟪toLp 2 (Pi.single s x), ω⟫ := by
        ext ω
        simp [PiLp.inner_apply, mul_comm]
      have h2 : (fun ω : EuclideanSpace ℝ ι ↦ ⟪y, L ω⟫) = fun ω ↦ ⟪L.adjoint y, ω⟫ := by
        ext ω
        rw [L.adjoint_inner_left]
      rw [h1, h2, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id, hP,
        covarianceBilin_comm, covarianceBilin_multivariateGaussian hS]
      have hadj : (L.adjoint y).ofLp = (residualMatrix S s)ᵀ *ᵥ y.ofLp := by
        rw [hL, ← ContinuousLinearMap.star_eq_adjoint, ← map_star, ofLp_toEuclideanCLM,
          star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      rw [hadj, mulVec_transpose, ← dotProduct_mulVec, mulVec_mulVec]
      have h3 : (residualMatrix S s * S) *ᵥ Pi.single s x = 0 := by
        ext i
        have := mul_inv_mul_self hS s i
        simp [residualMatrix_mul, this]
      simp [h3]
    exact h0.comp measurable_id (measurable_const_add c)
  have hjoint := hind.map_prod_eq_prod_map_map (by fun_prop) (by fun_prop)
  rw [hZ] at hjoint
  refine ⟨by fun_prop, ?_⟩
  -- the vector is a function of the reading and the residual vector
  let T : ℝ × EuclideanSpace ℝ ι → ℝ × EuclideanSpace ℝ ι :=
    fun p ↦ (p.1, toLp 2 (fun i ↦ g i * (p.1 - μ s)) + p.2)
  have hT : Measurable T := by fun_prop
  have hfac : (fun ω : EuclideanSpace ℝ ι ↦ (ω s, id ω)) = T ∘ fun ω ↦ (ω s, c + L ω) := by
    ext ω i
    · rfl
    · simp [T, hLapply, hc]
      ring
  rw [hfac, ← Measure.map_map hT (by fun_prop), hjoint]
  ext A hA
  rw [Measure.map_apply hT hA, Measure.prod_apply (hT hA), Measure.compProd_apply hA]
  refine lintegral_congr fun x ↦ ?_
  rw [condKernel_apply hS, Measure.map_apply (by fun_prop) (measurable_prodMk_left hA)]
  rfl

/-- The kernel that takes `x` to `multivariateGaussian` with the mean `m x` and the matrix `C`, for
a measurable `m`. For a positive semidefinite `C` that matrix is the covariance. -/
noncomputable def gaussianKernel {𝓧 : Type*} [MeasurableSpace 𝓧] (m : 𝓧 → ι → ℝ)
    (hm : Measurable m) (C : Matrix ι ι ℝ) : Kernel 𝓧 (EuclideanSpace ℝ ι) where
  toFun x := multivariateGaussian (toLp 2 (m x)) C
  measurable' := by
    have h : Measurable fun x ↦ (toLp 2 (m x), C) := by fun_prop
    exact measurable_multivariateGaussian.comp h

instance {𝓧 : Type*} [MeasurableSpace 𝓧] (m : 𝓧 → ι → ℝ) (hm : Measurable m)
    (C : Matrix ι ι ℝ) : IsMarkovKernel (gaussianKernel m hm C) where
  isProbabilityMeasure x := by
    change IsProbabilityMeasure (multivariateGaussian _ _)
    infer_instance

omit [Fintype ι] [DecidableEq ι] in
-- WITNESS: none (a measurability fact in the statement of hasCondDistrib_read)
/-- For a measurable `m`, `condMean (m x) C s y` is measurable in the pair of `x` and `y`. -/
theorem measurable_condMean {𝓧 : Type*} [MeasurableSpace 𝓧] {m : 𝓧 → ι → ℝ} (hm : Measurable m)
    (C : Matrix ι ι ℝ) (s : ι) : Measurable fun p : 𝓧 × ℝ ↦ condMean (m p.1) C s p.2 := by
  unfold condMean
  fun_prop

/-- Let the law of the vector given `X` be Gaussian with the mean `m X` and the covariance `C`, for
a measurable `m` and a positive semidefinite `C`. Its law given `X` and the coordinate `s` is
Gaussian, with the mean `condMean (m X) C s y` at the value `y` of the coordinate and the
covariance `condCov C s`. -/
theorem hasCondDistrib_read {𝓧 : Type*} [MeasurableSpace 𝓧] {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] {X : EuclideanSpace ℝ ι → 𝓧} {m : 𝓧 → ι → ℝ} (hm : Measurable m)
    {C : Matrix ι ι ℝ} (hC : C.PosSemidef) (s : ι)
    (h : HasCondDistrib id X (gaussianKernel m hm C) P) :
    HasCondDistrib id (fun ω ↦ (X ω, ω s))
      (gaussianKernel (fun p : 𝓧 × ℝ ↦ condMean (m p.1) C s p.2) (measurable_condMean hm C s)
        (condCov C s)) P := by
  have hf : Measurable fun ω : EuclideanSpace ℝ ι ↦ (ω s, ω) := by fun_prop
  have h1 := h.comp_left hf
  have h2 : (gaussianKernel m hm C).map (fun ω : EuclideanSpace ℝ ι ↦ (ω s, ω)) =
      (gaussianKernel m hm C).map (fun ω : EuclideanSpace ℝ ι ↦ ω s) ⊗ₖ
        gaussianKernel (fun p : 𝓧 × ℝ ↦ condMean (m p.1) C s p.2) (measurable_condMean hm C s)
          (condCov C s) := by
    ext x A hA
    rw [Kernel.map_apply _ hf, Kernel.compProd_apply hA, Kernel.map_apply _ (by fun_prop)]
    have h3 := (hasCondDistrib_multivariateGaussian hC (m x) s).map_eq
    have h4 := congrArg (fun Q ↦ Q A) h3
    rw [Measure.compProd_apply hA] at h4
    exact h4
  rw [h2] at h1
  exact h1.of_compProd

-- WITNESS: none (a step of the proof of map_eval_multivariateGaussian_eq_withDensity)
/-- The logarithm of the density at `x` of the Gaussian law on `ℝ` with the mean `m` and the
variance `v`, for `v` not `0`. -/
theorem log_gaussianPDFReal (m x : ℝ) {v : NNReal} (hv : v ≠ 0) :
    Real.log (gaussianPDFReal m v x) =
      -(1 / 2) * ((x - m) ^ 2 / v + Real.log v + Real.log (2 * Real.pi)) := by
  have hv' : (0 : ℝ) < v := by positivity
  rw [gaussianPDFReal, Real.log_mul (by positivity) (by positivity), Real.log_exp, Real.log_inv,
    Real.log_sqrt (by positivity), Real.log_mul (by positivity) (by positivity)]
  field_simp
  ring

/-- The law of the coordinate `s` of a Gaussian vector with the mean `μ` and a positive semidefinite
covariance `S` has the stated density with respect to the volume of `ℝ`, for `0 < S s s`. -/
theorem map_eval_multivariateGaussian_eq_withDensity (hS : S.PosSemidef) (μ : ι → ℝ) {s : ι}
    (hs : 0 < S s s) :
    (multivariateGaussian (toLp 2 μ) S).map (fun ω ↦ ω s) =
      volume.withDensity fun x ↦ ENNReal.ofReal (Real.exp
        (-(1 / 2) * ((x - μ s) ^ 2 / S s s + Real.log (S s s) + Real.log (2 * Real.pi)))) := by
  have hv : (S s s).toNNReal ≠ 0 := by simpa using hs
  rw [(measurePreserving_eval_multivariateGaussian hS (i := s)).map_eq,
    gaussianReal_of_var_ne_zero _ hv]
  congr 1
  ext x
  have h := log_gaussianPDFReal (μ s) x hv
  rw [Real.coe_toNNReal _ hs.le] at h
  rw [gaussianPDF, ← h, Real.exp_log (gaussianPDFReal_pos _ _ _ hv)]

end Real

end Tendrel
