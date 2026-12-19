module

public import HalfspaceTraceIdeal
public import HalfspaceCutoffTrace
public import NativeHalfspacePrimitivePairing

/-! Genuine completed-trace domination and support from actual bulk H1 bounds.
The proved order-preserving native trace and real scalar operations
transfer absolute domination, without an unknown boundary representative.
A compact localization gives the same result on its actual boundary
core. Thus a potential dominated by an actual lower-tail graph has zero
trace where that tail's actual trace is zero. No composition, support,
trace inequality or boundary C0 certificate is supplied.
Reuse attributed actual halfspace trace-order/kernel/cutoff proofs.
Codex AI. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false

theorem native_halfspace_trace_abs_domination {m : ℕ}
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (C : ℝ) (hC : 0≤C)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM U x|≤C*wkpBaseCoordinateCLM V x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),|trace m U y|≤C*trace m V y := by
  have hbase : (wkpBaseCoordinateCLM (C • V) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => C*wkpBaseCoordinateCLM V x := by
    rw [map_smul]
    exact Lp.coeFn_smul C _
  have hneg : (wkpBaseCoordinateCLM (-U) :
      EuclideanSpace ℝ (Fin (m+1))→ℝ)=ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))]
        fun x => -wkpBaseCoordinateCLM U x := by
    rw [map_neg]
    exact Lp.coeFn_neg _
  have hu := native_halfspace_trace_mono_of_base_mono U (C • V) (by
    filter_upwards [hdom,hbase] with x hx hb
    rw [hb]
    exact (le_abs_self _).trans hx)
  have hl := native_halfspace_trace_mono_of_base_mono (-U) (C • V) (by
    filter_upwards [hdom,hbase,hneg] with x hx hb hn
    rw [hb,hn]
    exact (neg_le_abs _).trans hx)
  simp only [map_smul,map_neg] at hu hl
  filter_upwards [hu,hl,Lp.coeFn_smul C (trace m V),Lp.coeFn_neg (trace m U)]
    with y hupper hlower hs hn
  rw [hs,Pi.smul_apply,smul_eq_mul] at hupper hlower
  rw [hn,Pi.neg_apply] at hlower
  exact abs_le.mpr ⟨by linarith only [hlower],hupper⟩

theorem native_halfspace_trace_zero_of_dominating_trace_zero {m : ℕ}
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) (C : ℝ) (hC : 0≤C)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM U x|≤C*wkpBaseCoordinateCLM V x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),trace m V y=0 → trace m U y=0 := by
  filter_upwards [native_halfspace_trace_abs_domination U V C hC hdom] with y hy
  intro hv
  have hh : |trace m U y|≤0 := by simpa only [hv,mul_zero] using hy
  exact abs_nonpos_iff.mp hh

theorem native_halfspace_trace_abs_domination_on_cutoff_core {m : ℕ}
    (U V : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (C : ℝ) (hC : 0≤C) (hχ : ∀ x,0≤χ.toFun x)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM U x|≤C*wkpBaseCoordinateCLM V x) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),χ.toFun (joinTangentialNormal (y,0))≠0 →
      |trace m U y|≤C*trace m V y := by
  have hloc : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM (cutoffCLM χ U) x|≤
        C*wkpBaseCoordinateCLM (cutoffCLM χ V) x := by
    filter_upwards [cutoffCLM_base_apply_ae χ U,cutoffCLM_base_apply_ae χ V,hdom]
      with x hu hv hd
    change wkpBaseCoordinateCLM (cutoffCLM χ U) x=χ.toFun x*wkpBaseCoordinateCLM U x at hu
    change wkpBaseCoordinateCLM (cutoffCLM χ V) x=χ.toFun x*wkpBaseCoordinateCLM V x at hv
    rw [hu,hv,abs_mul,abs_of_nonneg (hχ x)]
    by_cases hz : χ.toFun x=0
    · simp [hz]
    · have hh := mul_le_mul_of_nonneg_left (hd hz) (hχ x)
      nlinarith only [hh]
  have ht := native_halfspace_trace_abs_domination (cutoffCLM χ U) (cutoffCLM χ V) C hC hloc
  filter_upwards [ht,halfspace_Hilbert_trace_cutoff_ae χ U,
    halfspace_Hilbert_trace_cutoff_ae χ V] with y hh hu hv
  intro hne
  have hc : 0<χ.toFun (joinTangentialNormal (y,0)) :=
    lt_of_le_of_ne (hχ _) (Ne.symm hne)
  change trace m (cutoffCLM χ U) y=
    χ.toFun (joinTangentialNormal (y,0))*trace m U y at hu
  change trace m (cutoffCLM χ V) y=
    χ.toFun (joinTangentialNormal (y,0))*trace m V y at hv
  rw [hu,hv,abs_mul,abs_of_nonneg (hχ _)] at hh
  have hh' : χ.toFun (joinTangentialNormal (y,0))*|trace m U y|≤
      χ.toFun (joinTangentialNormal (y,0))*(C*trace m V y) := by
    nlinarith only [hh]
  exact (mul_le_mul_iff_right₀ hc).mp hh'

end WeightedCalderon.CriticalRegularity
