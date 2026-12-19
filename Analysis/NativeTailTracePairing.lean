module

public import NativeHalfspaceTraceDomination
public import NativeReferenceBoundaryBudget

/-! Boundary potential pairings retain the actual lower-tail moment.
A true L2 integral argument bounds an absolute pairing by the pairing
of a genuine nonnegative test with the dominating tail. Actual completed
trace order/cutoff multiplication constructs the required domination
from bulk values on the physical compact core. Completed normal Green
then expresses that very tail moment by genuine bulk weak rows.
No pointwise boundary representative, trace-zero, numerical energy or
boundary-composition certificate is supplied.
Codex AI; reuse pinned L2 integral/trace/Green proofs.
-/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open WeightedCalderon.Extension SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev Distributions
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option backward.isDefEq.respectTransparency false

theorem real_L2_pair_abs_le_of_local_absolute_domination
    {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (P T V : Lp ℝ 2 μ) (C : ℝ)
    (hV : ∀ᵐ x ∂μ,0≤V x)
    (hdom : ∀ᵐ x ∂μ,V x≠0 → |P x|≤C*T x) :
    |⟪P,V⟫_ℝ|≤C*⟪T,V⟫_ℝ := by
  have hPV : Integrable (fun x => P x*V x) μ :=
    (Lp.memLp P).integrable_mul (Lp.memLp V)
  have hTV : Integrable (fun x => T x*V x) μ :=
    (Lp.memLp T).integrable_mul (Lp.memLp V)
  have hpair (A : Lp ℝ 2 μ) : ⟪A,V⟫_ℝ=∫ x,A x*V x ∂μ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun x => by
      simp only [RCLike.inner_apply,conj_trivial]
      ring
  rw [hpair,hpair]
  calc
    _≤∫ x,|P x*V x| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun x => P x*V x)
    _≤∫ x,C*(T x*V x) ∂μ := by
      apply integral_mono_ae hPV.norm (hTV.const_mul C)
      filter_upwards [hV,hdom] with x hv hd
      by_cases hz : V x=0
      · simp [hz]
      · rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg hv]
        have hh := mul_le_mul_of_nonneg_right (hd hz) hv
        nlinarith only [hh]
    _=C*(∫ x,T x*V x ∂μ) := by rw [integral_const_mul]

theorem native_halfspace_potential_pair_abs_le_tail_moment {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (C : ℝ) (hC : 0≤C) (hη : ∀ x,0≤η.toFun x) (hχ : ∀ x,0≤χ.toFun x)
    (hχ1 : ∀ x,η.toFun x≠0 → χ.toFun x=1)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM P x|≤C*wkpBaseCoordinateCLM T x) :
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩;
    |⟪trace m P,trace m V⟫_ℝ|≤C*⟪trace m T,trace m V⟫_ℝ := by
  let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩
  have ht : (trace m V : EuclideanSpace ℝ (Fin m)→ℝ)=ᵐ[volume]
      fun y => η.toFun (joinTangentialNormal (y,0)) := by
    change (trace m (globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩) : _→ℝ)=ᵐ[volume] _
    rw [trace_smooth]
    exact globalTestFunctionBoundaryLinear_apply_ae m ⟨η,subset_univ _⟩
  have htd := native_halfspace_trace_abs_domination_on_cutoff_core P T χ C hC hχ hdom
  apply real_L2_pair_abs_le_of_local_absolute_domination volume
    (trace m P) (trace m T) (trace m V) C
  · filter_upwards [ht] with y hy
    rw [hy]
    exact hη _
  · filter_upwards [ht,htd] with y hy hd
    intro hv
    have hηy : η.toFun (joinTangentialNormal (y,0))≠0 := by
      intro hz
      exact hv (hy.trans hz)
    apply hd
    rw [hχ1 _ hηy]
    exact one_ne_zero

theorem native_halfspace_potential_pair_abs_le_bulk_tail_moment {m : ℕ}
    (P T : WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)))
    (η χ : 𝓓((⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))),ℝ))
    (C : ℝ) (hC : 0≤C) (hη : ∀ x,0≤η.toFun x) (hχ : ∀ x,0≤χ.toFun x)
    (hχ1 : ∀ x,η.toFun x≠0 → χ.toFun x=1)
    (hdom : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      χ.toFun x≠0 → |wkpBaseCoordinateCLM P x|≤C*wkpBaseCoordinateCLM T x) :
    let V := globalTestFunctionToUpperH1Linear m ⟨η,subset_univ _⟩;
    |⟪trace m P,trace m V⟫_ℝ|≤
      C*(-(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T,
        wkpBaseCoordinateCLM V⟫_ℝ+
        ⟪wkpBaseCoordinateCLM T,
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ)) := by
  let φ : GlobalTestFunction m := ⟨η,subset_univ _⟩
  let V := globalTestFunctionToUpperH1Linear m φ
  have h := native_halfspace_potential_pair_abs_le_tail_moment P T η χ C hC hη hχ hχ1 hdom
  have hgreen := native_halfspace_H1_normal_green T V
  have heq : ⟪trace m T,trace m V⟫_ℝ=
      -(⟪wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) T,wkpBaseCoordinateCLM V⟫_ℝ+
        ⟪wkpBaseCoordinateCLM T,
          wkpCoordinateCLM (singleDerivIndex (m+1) (Fin.last m)) V⟫_ℝ) := by
    linarith only [hgreen]
  change |⟪trace m P,trace m V⟫_ℝ|≤C*⟪trace m T,trace m V⟫_ℝ at h
  rw [heq] at h
  exact h

end WeightedCalderon.CriticalRegularity
