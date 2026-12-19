module
public import NonlinearDN
public import SmoothClosureW1p
/-! Actual original W1p and fractional native data for a globally C1 scalar.
This is the finite-regularity adaptation of SmoothClosureW1p's real
classical-to-weak proof and OriginalSmoothBoundaryDatum's actual trace-range
construction. Attribution: EllipticPdes (Alejandro Soto Franco, Apache-2.0),
PDEAtlas Team (Apache-2.0), prior Codex AI source bridges.
New adaptation: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.WeakProblem
open Set MeasureTheory
open WeightedCalderon.CompactTest
open scoped ENNReal ContDiff InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem actual_global_C1_memW1p {n : ℕ}
    (D : SmoothBoundedDomain n) (p : ℝ)
    (F : Space n → ℝ) (hF : ContDiff ℝ 1 F) :
    MemW1p D.carrier p F (gradient F) := by
  have hG : Continuous (gradient F) := by
    change Continuous (fun x => (InnerProductSpace.toDual ℝ (Space n)).symm (fderiv ℝ F x))
    exact (InnerProductSpace.toDual ℝ (Space n)).symm.continuous.comp
      (hF.continuous_fderiv (by norm_num))
  refine ⟨Nonlinear.scalar_continuousOn_closure_memLp D F hF.continuous.continuousOn _,
    continuousOn_closure_gradient_memLp D (gradient F) hG.continuousOn _,?_⟩
  have hweak := EllipticPdes.hasWeakFDerivOn_fderiv
    (μ := (volume : Measure (Space n))) (hF.contDiffOn (s := (D.carrier : Set (Space n))))
  intro φ v
  have hl : Integrable (fun x : Space n => F x * fderiv ℝ (φ : Space n → ℝ) x v) volume := by
    simpa only [functionPairing,derivative_apply] using
      functionPairing_integrable_on_domain F hF.continuous.continuousOn (derivative v φ)
  have hr : Integrable (fun x : Space n => ⟪gradient F x,v⟫_ℝ * φ x) volume :=
    functionPairing_integrable_on_domain _ (hG.continuousOn.inner continuousOn_const) φ
  have hdφ : tsupport (fun x => fderiv ℝ (φ : Space n → ℝ) x v) ⊆ (D.carrier : Set (Space n)) :=
    (tsupport_fderiv_apply_subset ℝ (f := (φ : Space n → ℝ)) v).trans φ.tsupport_subset
  have hid : (∫ x : Space n,F x * fderiv ℝ (φ : Space n → ℝ) x v)=
      -(∫ x : Space n,⟪gradient F x,v⟫_ℝ * φ x) := by
    simpa only [smul_eq_mul,inner_gradient_left,mul_comm] using
      (hweak v).integral_eq φ.contDiff φ.hasCompactSupport φ.tsupport_subset
  refine ⟨hl.integrableOn,hr.integrableOn,?_⟩
  change (∫ x,F x * fderiv ℝ (φ : Space n → ℝ) x v
    ∂volume.restrict (D.carrier : Set (Space n)))=
      -(∫ x,⟪gradient F x,v⟫_ℝ * φ x ∂volume.restrict (D.carrier : Set (Space n)))
  rw [SobolevSpace.integral_mul_eq_global_of_tsupport_subset F _ hdφ,
    SobolevSpace.integral_mul_eq_global_of_tsupport_subset
      (fun x => ⟪gradient F x,v⟫_ℝ) (φ : Space n → ℝ) φ.tsupport_subset]
  exact hid

variable {m : ℕ} {p : ℝ} [Fact (1 ≤ ENNReal.ofReal p)]

theorem exists_actual_C1_boundary_datum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (F : Space (m+1) → ℝ) (hF : ContDiff ℝ 1 F) :
    ∃ B : BoundaryData D p,
      geometricTrace D (actual_global_C1_memW1p D p F hF)=boundaryValue D B := by
  letI := D.geometricAtlas
  have hMem := actual_global_C1_memW1p D p F hF
  have hReg : HasFractionalBoundaryRegularity D (geometricTrace D hMem) := by
    apply (SobolevSpace.Trace.C1.Fractional.FiniteExponent.mem_range_traceLp_iff p hp _).mp
    exact ⟨hMem.toAtlasSobolev,rfl⟩
  obtain ⟨B,hB⟩ := (mem_range_boundaryValue_iff D _).mpr hReg
  exact ⟨B,hB.symm⟩

def actualC1BoundaryDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (F : Space (m+1) → ℝ) (hF : ContDiff ℝ 1 F) : BoundaryData D p :=
  Classical.choose (exists_actual_C1_boundary_datum D hp F hF)

theorem geometricTrace_actualC1BoundaryDatum
    (D : SmoothBoundedDomain (m+1)) (hp : 1 < p)
    (F : Space (m+1) → ℝ) (hF : ContDiff ℝ 1 F) :
    geometricTrace D (actual_global_C1_memW1p D p F hF)=
      boundaryValue D (actualC1BoundaryDatum D hp F hF) :=
  Classical.choose_spec (exists_actual_C1_boundary_datum D hp F hF)

end WeightedCalderon.WeakProblem
