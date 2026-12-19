module
public import CompactTensorEllipticity
public import SmoothMatrixDirichletClosure
/-! ONE genuine native W1-infinity matrix for a given global smooth
SPD field on a bounded open domain. ALL first weak rows retain the
literal classical derivatives, and uniform ellipticity is DERIVED
from positivity on the actual compact closure. No native coefficient
or ellipticity certificate is supplied. Pinned PDEAtlas classical
weak graphs and attributed compact SPD positivity are reused.
Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.BoundaryRegularity
open scoped ENNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_smooth_SPD_native_W1_matrix
    {n : ℕ} [Fact (0 < n)] {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hBound : Bornology.IsBounded Ω)
    (G : CalderonN.MetricField n) (hG : CalderonN.SmoothMetric univ G) :
    ∃ (A : Fin n → Fin n → WkpSpaceOn n 1 ∞ Ω) (κ : ℝ),
      0<κ ∧
      (∀ i j,(wkpBaseCoordinateCLM (A i j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => G x i j) ∧
      (∀ k i j,(wkpCoordinateCLM (singleDerivIndex n k) (A i j) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] PDE.partialDeriv k (fun x => G x i j)) ∧
      AEUniformlyElliptic (fun i j => wkpBaseCoordinateCLM (A i j)) κ := by
  letI : NeZero n := ⟨ne_of_gt (Fact.out : 0<n)⟩
  have hGs (i j : Fin n) : ContDiff ℝ ∞ (fun x => G x i j) := by
    simpa only [contDiffOn_univ] using hG.1 i j
  have hClass (i j : Fin n) :=
    WeightedCalderon.DistributionRegularity.global_smooth_contDiffUpToBoundary
      hBound (fun x => G x i j) (hGs i j) 1
  let A : Fin n → Fin n → WkpSpaceOn n 1 ∞ Ω := fun i j =>
    (hClass i j).toWkpSpaceOn hΩ hBound ∞
  have hBase (i j : Fin n) :
      (wkpBaseCoordinateCLM (A i j) : EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] fun x => G x i j := by
    simpa only [A] using! (hClass i j).toWkpSpaceOn_base_ae hΩ hBound ∞
  have hDeriv (k i j : Fin n) :
      (wkpCoordinateCLM (singleDerivIndex n k) (A i j) :
        EuclideanSpace ℝ (Fin n) → ℝ)
        =ᵐ[domainMeasure n Ω] PDE.partialDeriv k (fun x => G x i j) := by
    simpa only [A,wkpCoordinateCLM_apply,singleDerivIndex_toList,
      PDE.iteratedPartialDeriv] using!
        (hClass i j).toWkpSpaceOn_apply_ae hΩ hBound ∞ (singleDerivIndex n k)
  obtain ⟨κ,hκ,hLower⟩ :=
    WeightedCalderon.ConductivityMetric.exists_uniform_lower_of_global_smoothSPD_on_compact
      (closure Ω) hBound.isCompact_closure G hG
  refine ⟨A,κ,hκ,hBase,hDeriv,hκ,?_⟩
  filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hBase i)),
    ae_restrict_mem hΩ.measurableSet] with x hx hxΩ ξ
  have hPoint := hLower x (subset_closure hxΩ) ξ
  have hSum :
      (∑ i : Fin n,∑ j : Fin n,wkpBaseCoordinateCLM (A i j) x*ξ j*ξ i)=
        principalEnergy (G x) ξ := by
    dsimp only [principalEnergy]
    apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [hx i j]
    ring
  rw [hSum]
  simpa only [dotProduct] using! hPoint

end WeightedCalderon.CriticalRegularity
