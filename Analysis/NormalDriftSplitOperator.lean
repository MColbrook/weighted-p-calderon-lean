module
public import Proof.CalderonPatch.NativeBoundaryLayerOperator
/-! Exact signed split calculus with an arbitrary genuine extra drift.
The tangent derivative readout below reuses the pinned private coordinate
calculus verbatim, with its attribution: OpenAICalderon 606ebcb3305a1780744151f8455e6ab81243e8fc,
BSD-3-Clause, Catalin I. Carstea and Lauri Oksanen.
The new algebra identifies the full drifted operator, including dimension
two; it does not discard a lower-order conductivity term. Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.DistributionRegularity
open Set CalderonN CalderonPatch CalderonPatch.BoundaryLayer
open scoped ContDiff
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 20000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {n : ℕ}
local notation "Y" => X n
local notation "Z" => X (n+1)

private theorem fderiv_tangent_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Y × ℝ → F} (hV : Differentiable ℝ V) (y : Y) (t : ℝ) (v : Y) :
    fderiv ℝ (fun w : Y => V (w,t)) y v = fderiv ℝ V (y,t) (v,0) := by
  let L := ContinuousLinearMap.inl ℝ Y ℝ
  have hA : HasFDerivAt (fun w : Y => (w,t)) L y := by
    convert L.hasFDerivAt.add_const ((0 : Y),t) using 1
    funext w
    simp [L]
  exact congrArg (fun A : Y →L[ℝ] F => A v)
    (((hV (y,t)).hasFDerivAt.comp y hA).fderiv)

private theorem deriv_normal_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : Y × ℝ → F} (hV : Differentiable ℝ V) (y : Y) (t : ℝ) :
    deriv (fun r : ℝ => V (y,r)) t = fderiv ℝ V (y,t) (0,1) := by
  let L := ContinuousLinearMap.inr ℝ Y ℝ
  have hA : HasFDerivAt (fun r : ℝ => (y,r)) L t := by
    convert L.hasFDerivAt.const_add (y,(0 : ℝ)) using 1
    funext r
    simp [L]
  exact ((hV (y,t)).hasFDerivAt.comp t hA).hasDerivAt.deriv

private theorem contDiff_directional {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {V : E → F} (hV : ContDiff ℝ ∞ V) (v : E) :
    ContDiff ℝ ∞ (fun x => fderiv ℝ V x v) :=
  (hV.fderiv_right (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiff_const

private theorem fderiv_read_signed {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (R : ℂ →L[ℝ] ℝ) (w v : Y × ℝ) :
    fderiv ℝ (R ∘ V ∘ signedLayerCoordinates.symm) (signedLayerCoordinates w)
          (signedLayerCoordinates v) = R (fderiv ℝ V w v) := by
  have hw : signedLayerCoordinates.symm (signedLayerCoordinates w) = w :=
    signedLayerCoordinates.symm_apply_apply w
  have h₁ := R.hasFDerivAt.comp (signedLayerCoordinates w)
    ((((hV.differentiable (by simp) (signedLayerCoordinates.symm (signedLayerCoordinates w))).hasFDerivAt)).comp
      (signedLayerCoordinates w) (signedLayerCoordinates.symm.toContinuousLinearMap.hasFDerivAt))
  rw [h₁.fderiv]
  simp [hw]

private theorem coordDeriv_read_signed_first {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (R : ℂ →L[ℝ] ℝ) (y : Y) (t : ℝ) (i : I n) :
    coordDeriv i.succ (R ∘ V ∘ signedLayerCoordinates.symm) (signedLayerCoordinates (y,t)) =
      R (splitFirst V y t i) := by
  rw [coordDeriv, ← signedLayerCoordinates_axis_tangent]
  rw [fderiv_read_signed hV]
  rw [splitFirst,EuclideanSpace.basisFun_apply,← CalderonN.axis,
    fderiv_tangent_slice (hV.differentiable (by simp))]

theorem actual_coordDeriv_read_signed_tangent
    {V : Y × ℝ → ℂ} (hV : ContDiff ℝ ∞ V)
    (R : ℂ →L[ℝ] ℝ) (y : Y) (t : ℝ) (i : I n) :
    coordDeriv i.succ (R ∘ V ∘ signedLayerCoordinates.symm)
      (signedLayerCoordinates (y,t))=R (splitFirst V y t i) :=
  coordDeriv_read_signed_first hV R y t i

theorem complexSplitOperator_add_first_order_drift
    (A : Matrix (I n) (I n) ℂ) (τ : ℂ) (b d : I n → ℂ) (d0 : ℂ)
    (V : Y × ℝ → ℂ) (y : Y) (t : ℝ) :
    complexSplitOperator A (τ-2*d0) (fun i => b i+d i) V y t=
      complexSplitOperator A τ b V y t-d0*splitNormal V y t-
        ∑ i : I n,d i*splitFirst V y t i := by
  unfold complexSplitOperator
  simp only [add_mul,Finset.sum_add_distrib]
  ring

theorem complexSplitOperator_eq_negative_drifted_laplace
    {O : Set Z} (hO : IsOpen O) (g : MetricField (n+1))
    (hg : SmoothMetric O g) (hNorm : HasNormalMetricBlock 0 g O)
    (d : Z → I (n+1) → ℝ)
    (V : Y × ℝ → ℂ) (hV : ContDiff ℝ ∞ V)
    (y : Y) (t : ℝ) (hz : signedLayerCoordinates (y,t)∈O) :
    let z := signedLayerCoordinates (y,t)
    complexSplitOperator
      (Matrix.of (fun i j : I n => (((g z)⁻¹ i.succ j.succ : ℝ):ℂ)))
      ((-2*(laplaceFirstCoeff g z 0+d z 0):ℝ):ℂ)
      (fun i : I n => (laplaceFirstCoeff g z i.succ+d z i.succ:ℂ)) V y t=
      ⟨-(laplace g (Complex.reCLM ∘ V ∘ signedLayerCoordinates.symm) z+
          ∑ i : I (n+1),d z i*coordDeriv i
            (Complex.reCLM ∘ V ∘ signedLayerCoordinates.symm) z),
        -(laplace g (Complex.imCLM ∘ V ∘ signedLayerCoordinates.symm) z+
          ∑ i : I (n+1),d z i*coordDeriv i
            (Complex.imCLM ∘ V ∘ signedLayerCoordinates.symm) z)⟩ := by
  dsimp only
  let z := signedLayerCoordinates (y,t)
  have hτ : (((-2)*(laplaceFirstCoeff g z 0+d z 0):ℝ):ℂ)=
      (((-2)*laplaceFirstCoeff g z 0:ℝ):ℂ)-2*(d z 0:ℂ) := by
    push_cast
    ring
  have hRead (R : ℂ →L[ℝ] ℝ) :
      (∑ i : I (n+1),d z i*coordDeriv i (R ∘ V ∘ signedLayerCoordinates.symm) z)=
        d z 0*R (splitNormal V y t)+
          ∑ i : I n,d z i.succ*R (splitFirst V y t i) := by
    rw [Fin.sum_univ_succ]
    simp only [z,coordDeriv_read_signed_normal hV,actual_coordDeriv_read_signed_tangent hV]
  change complexSplitOperator _ _ _ V y t=_
  rw [hτ]
  rw [complexSplitOperator_add_first_order_drift,
    complexSplitOperator_eq_neg_laplace hO hg hNorm hV y t hz]
  dsimp only [z] at hRead
  apply Complex.ext
  · simp [hRead,Complex.mul_re,Complex.re_sum]
    ring
  · simp [hRead,Complex.mul_im,Complex.im_sum]
    ring

end WeightedCalderon.DistributionRegularity
