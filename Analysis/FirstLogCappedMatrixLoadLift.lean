module
public import CappedRadialFluxLiftContinuity
public import NativeMetricDivergenceTransport
public import FirstLogJetNormalizedDivergenceLoad

/-! Actual capped first-log divergence forcing is a literal native matrix load.
The explicit radial preimage is constructed as true L2 classes and satisfies
F_ki=sum_j A_ij V_kj. Its point bound is (J1/min(1,p-1))*mu, with no epsilon,
large cap, magnitude of b, or higher log derivative in that constant.
No matrix-load representation is assumed. The raw true normalized Jacobian and
actual divergence-load representatives are the displayed source-system inputs.
Reuse: proved canonical radial lift/Jacobian action and Mathlib Lp construction;
new native assembly Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open scoped ENNReal InnerProductSpace Sobolev ContDiff
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7000000

theorem exists_actual_first_log_capped_matrix_load_lift
    {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : IsOpen Ω) (hΩb : Bornology.IsBounded Ω)
    (p μ ε L J1 : ℝ) (hp : 1 < p) (hμ : 0 ≤ μ)
    (hε : 0 < ε) (hL : 0 < L) (hJ1 : 0 ≤ J1)
    (b : EuclideanSpace ℝ (Fin n) → ℝ) (hb : ContDiff ℝ ∞ b)
    (hDb : ∀ x ∈ Ω,‖gradient b x‖ ≤ J1)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hg : AEStronglyMeasurable g (domainMeasure n Ω))
    (hcap : ∀ᵐ x ∂domainMeasure n Ω,‖g x‖ ≤ μ)
    (A : Fin n → Fin n → DerivLp n ∞ Ω)
    (F : Fin n → Fin n → DerivLp n 2 Ω)
    (hA : ∀ i j,(A i j : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => Real.exp (b x)*PDE.Analysis.jacobianMatrix
        (cappedScaleNormalizedFlux p μ ε L) (g x) i j)
    (hF : ∀ k i,(F k i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
      fun x => Real.exp (b x)*gradient b x k*
        ((((ε+μ^2)^((p-2)/2))⁻¹ • cappedRegularizedFlux p 1 ε L (g x)) i)) :
    ∃ V : Fin n → Fin n → DerivLp n 2 Ω,
      (∀ k i,(V k i : EuclideanSpace ℝ (Fin n) → ℝ) =ᵐ[domainMeasure n Ω]
        fun x => cappedRadialFluxLift p ε L (gradient b x k) (g x) i) ∧
      (∀ k i,∀ᵐ x ∂domainMeasure n Ω,‖V k i x‖ ≤ (J1/min 1 (p-1))*μ) ∧
      ∀ k i,F k i=nativeMatrixLoad A (V k) i := by
  letI : IsFiniteMeasure (domainMeasure n Ω) := ⟨by
    simpa only [domainMeasure,Measure.restrict_apply_univ] using hΩb.measure_lt_top (μ := volume)⟩
  have hm : 0 < min 1 (p-1) := lt_min zero_lt_one (by linarith)
  let W := fun (k : Fin n) x => cappedRadialFluxLift p ε L (gradient b x k) (g x)
  let v := fun (k i : Fin n) x => ⟪W k x,EuclideanSpace.single i 1⟫_ℝ
  have hdb (k : Fin n) : AEStronglyMeasurable (fun x => gradient b x k) (domainMeasure n Ω) := by
    have hh : AEStronglyMeasurable
        (fun x => ⟪gradient b x,EuclideanSpace.single k (1 : ℝ)⟫_ℝ)
        (domainMeasure n Ω) :=
      (PDE.Analysis.contDiff_top_gradient hb).continuous.aestronglyMeasurable.inner
      (aestronglyMeasurable_const (b := EuclideanSpace.single k (1 : ℝ)))
    simpa only [EuclideanSpace.inner_single_right,conj_trivial,one_mul] using hh
  have hWm (k : Fin n) : AEStronglyMeasurable (W k) (domainMeasure n Ω) :=
    (continuous_cappedRadialFluxLift p ε L hp hε hL).comp_aestronglyMeasurable
      (hg.prodMk (hdb k))
  have hvm (k i : Fin n) : AEStronglyMeasurable (v k i) (domainMeasure n Ω) :=
    (hWm k).inner aestronglyMeasurable_const
  have hBound (k i : Fin n) : ∀ᵐ x ∂domainMeasure n Ω,
      ‖v k i x‖ ≤ (J1/min 1 (p-1))*μ := by
    filter_upwards [hcap,ae_restrict_mem hΩ.measurableSet] with x hx hxΩ
    have hdk : |gradient b x k| ≤ J1 := by
      simpa only [Real.norm_eq_abs] using
        (PiLp.norm_apply_le (gradient b x) k).trans (hDb x hxΩ)
    have hLift := (cappedRadialFluxLift_identity_and_bound p ε L
      (gradient b x k) hp hε hL (g x)).2
    have hLiftBound : ‖W k x‖ ≤ (J1/min 1 (p-1))*μ :=
      hLift.trans (mul_le_mul (div_le_div_of_nonneg_right hdk hm.le) hx
        (norm_nonneg _) (div_nonneg hJ1 hm.le))
    calc
      ‖v k i x‖ ≤ ‖W k x‖*‖EuclideanSpace.single i (1 : ℝ)‖ := norm_inner_le_norm _ _
      _ = ‖W k x‖ := by simp
      _ ≤ _ := hLiftBound
  have hMem (k i : Fin n) : MemLp (v k i) 2 (domainMeasure n Ω) :=
    MemLp.of_bound (hvm k i) ((J1/min 1 (p-1))*μ) (hBound k i)
  let V := fun k i => (hMem k i).toLp (v k i)
  have hVrep (k i : Fin n) : (V k i : EuclideanSpace ℝ (Fin n) → ℝ)
      =ᵐ[domainMeasure n Ω] fun x => cappedRadialFluxLift p ε L (gradient b x k) (g x) i := by
    filter_upwards [(hMem k i).coeFn_toLp] with x hx
    simpa only [V,v,W,EuclideanSpace.inner_single_right,conj_trivial,one_mul] using hx
  refine ⟨V,hVrep,?_,?_⟩
  · intro k i
    filter_upwards [(hMem k i).coeFn_toLp,hBound k i] with x hx hbnd
    simpa only [V,hx] using hbnd
  · intro k i
    apply Lp.ext
    filter_upwards [hF k i,nativeMatrixLoad_ae A (V k) i,
      ae_all_iff.mpr (hA i),ae_all_iff.mpr (hVrep k)] with x hfx hload hAx hVx
    rw [hfx,hload]
    symm
    calc
      (∑ j : Fin n,A i j x*V k j x) =
          Real.exp (b x)*(∑ j : Fin n,PDE.Analysis.jacobianMatrix
            (cappedScaleNormalizedFlux p μ ε L) (g x) i j*
              cappedRadialFluxLift p ε L (gradient b x k) (g x) j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        rw [hAx j,hVx j]
        ring
      _ = _ := by
        rw [actual_normalized_capped_jacobian_radial_lift p μ ε L (gradient b x k) hp hε hL]
        ring

end WeightedCalderon.CriticalRegularity
