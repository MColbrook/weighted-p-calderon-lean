module
public import Proof.CalderonN.FirstMetricNormalJets
public import Proof.CalderonN.FramedNormalMetric

/-! Public generic first-jet cancellation for the actual normal-coordinate
matrix and its volume-weighted inverse. These two proofs adapt the private
framedReferenceMatrix_first_zero and framedReferenceCoeff_first_zero bodies in
the pinned OpenAICalderon FirstMetricNormalJets source (BSD-3-Clause), retaining
its real determinant/inverse/square-root differentiation. Only names, namespace
and visibility are changed. This does not assume or prove a Green singularity.
The true normal-coordinate and orthonormal-frame inputs must be constructed in
the final metric application. AI adaptation: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set Filter CalderonN
open scoped ContDiff Topology Matrix.Norms.Operator
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ} [NeZero n]
local instance : TopologicalSpace (Mat n) :=
  @NormedAddCommGroup.toMetricSpace (Mat n) Matrix.linftyOpNormedAddCommGroup
    |>.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

theorem normalLogMatrix_first_zero
    {Y Ω : Set (X n)} (hΩ : IsOpen Ω) {K : ℝ} {g : MetricField n} (hg : Elliptic Ω K g)
    (hK : 0 < K) {E : X n × X n → X n} {R : X n → ℝ}
    (hN : NormalCoordinates Y Ω g E R) {y : X n} (hy : y ∈ Y) (hyΩ : y ∈ Ω)
    (e : Frame n) (he : ∀ i j, metricPair g y (e y i) (e y j) = if i = j then 1 else 0)
    (z : X n) :
    HasDerivAt (fun s : ℝ => framedNormalMetric g e E y s z) 0 0 := by
  classical
  have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
    HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      (hN.framedNormalMetric_first_zero hΩ hg hK hy hyΩ e he z i j).smul_const
        (Matrix.single i j (1 : ℝ) : Mat n)
  have hf : (fun s : ℝ => ∑ i, ∑ j, framedNormalMetric g e E y s z i j •
      (Matrix.single i j (1 : ℝ) : Mat n)) =
      fun s => framedNormalMetric g e E y s z := by
    funext s
    simp only [Matrix.smul_single, smul_eq_mul, mul_one]
    exact Matrix.sum_sum_single (framedNormalMetric g e E y s z)
  simpa only [hf, zero_smul, Finset.sum_const_zero] using h

theorem normalLogDivergenceCoeff_first_zero
    {Y Ω : Set (X n)} (hΩ : IsOpen Ω) {K : ℝ} {g : MetricField n} (hg : Elliptic Ω K g)
    (hK : 0 < K) {E : X n × X n → X n} {R : X n → ℝ}
    (hN : NormalCoordinates Y Ω g E R) {y : X n} (hy : y ∈ Y) (hyΩ : y ∈ Ω)
    (e : Frame n) (he : ∀ i j, metricPair g y (e y i) (e y j) = if i = j then 1 else 0)
    (z : X n) (i j : I n) :
    HasDerivAt (fun s : ℝ => divergenceCoeff (framedNormalMetric g e E y s) z i j) 0 0 := by
  let A (s : ℝ) := framedNormalMetric g e E y s z
  have hA : HasDerivAt A 0 0 := normalLogMatrix_first_zero hΩ hg hK hN hy hyΩ e he z
  have hA₀ : A 0 = 1 := hN.framedNormalMetric_zero hy e he z
  have hJ : IsUnit (A 0).det := by rw [hA₀, Matrix.det_one]; exact isUnit_one
  have hD : HasDerivAt (fun s => (A s).det) 0 0 := by
    have h := (hasFDerivAt_det_of_isUnit (A 0) hJ).comp_hasDerivAt 0 hA
    exact h.congr_deriv (map_zero (determinantDerivative (A 0)))
  have hId : IsUnit (A 0) := (Matrix.isUnit_iff_isUnit_det _).mpr hJ
  have hB : HasDerivAt (fun s => (A s)⁻¹) 0 0 := by
    have h := (hasFDerivAt_inverseMatrix_of_isUnit (A 0) hId).comp_hasDerivAt 0 hA
    exact h.congr_deriv (map_zero (inverseMatrixDerivative (A 0)))
  let L : Mat n →L[ℝ] ℝ := (Matrix.entryLinearMap ℝ ℝ i j).toContinuousLinearMap
  have hInv : HasDerivAt (fun s => (A s)⁻¹ i j) 0 0 :=
    (L.hasFDerivAt.comp_hasDerivAt 0 hB).congr_deriv (map_zero L)
  have hDet₀ : 0 < (A 0).det := by simp [hA₀]
  have hVolume := hD.sqrt hDet₀.ne'
  have h := hVolume.mul hInv
  change HasDerivAt (fun s => Real.sqrt (A s).det * (A s)⁻¹ i j) _ 0 at h
  change HasDerivAt (fun s => Real.sqrt (A s).det * (A s)⁻¹ i j) 0 0
  exact h.congr_deriv (by simp only [zero_div, zero_mul, mul_zero, add_zero])

end WeightedCalderon.DistributionRegularity
