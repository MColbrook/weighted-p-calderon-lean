module
public import GlobalNormalTraceSign
public import HalfspaceHilbertTraceBounds

/-! True linear height growth bounds the actual inward normal Sobolev trace.
The real completed trace bounds each inward translated state by C*h.
The scalar zero trace removes the original state from its quotient trace;
true H1 quotient convergence and actual Lp AE limits give the normal
trace bound C. No compact height majorant, pointwise boundary slice,
continuous gradient or normal-trace certificate is assumed.
Reuse: attributed PDEAtlas/Mathlib graph, trace and translation proofs
through the separately checked assemblies. New assembly: Codex AI.
-/
@[expose] public noncomputable section
namespace WeightedCalderon.Extension
open MeasureTheory Set Filter SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.GraphSpace.DifferenceQuotient SobolevSpace.GraphSpace.Rellich
open SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal RealInnerProductSpace Sobolev Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

 theorem global_inward_translated_base_abs_height {m : ℕ}
    (G : WkpSpaceOn (m+1) 1 2 (univ : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (C : ℝ)
    (hG : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM G x|≤C*x (Fin.last m))
    {h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM
        (restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
          (translateH1 (coordinateStep (PDE.Common.lastIndex (n := m+1)) h) G)) x|≤C*h+C*x (Fin.last m) := by
  letI : Fact (0 < m+1) := ⟨by omega⟩
  let a := coordinateStep (PDE.Common.lastIndex (n := m+1)) h
  have ht : (wkpBaseCoordinateCLM (translateH1 a G) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) univ] fun x => wkpBaseCoordinateCLM G (x+a) := by
    change (translateLp 2 a (wkpBaseCoordinateCLM G) : EuclideanSpace ℝ (Fin (m+1)) → ℝ)=ᵐ[_] _
    simpa only [Function.comp_apply,translationContinuousMap_apply] using
      translateLp_apply_ae 2 a (wkpBaseCoordinateCLM G)
  filter_upwards [restrictCLM_apply_ae (HalfSpace.measurableSet_upper (m+1))
    (subset_univ (HalfSpace.upper (m+1))) (translateH1 a G) (baseIndex (m+1) 1),
    ae_mono (domainMeasure_le (subset_univ (HalfSpace.upper (m+1)))) ht,
    ae_add_normalStep_upper hh hG] with x hx hy hz
  change wkpBaseCoordinateCLM
    (restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
      (translateH1 a G)) x=wkpBaseCoordinateCLM (translateH1 a G) x at hx
  rw [hx,hy]
  have he : (x+a) (Fin.last m)=x (Fin.last m)+h := by simp [a,coordinateStep,PDE.Common.lastIndex,Fin.last]
  exact hz.trans_eq (by rw [he];ring)

 theorem global_H2_normal_trace_abs_le_of_height_bound {m : ℕ}
    (G : WkpSpaceOn (m+1) 2 2 (univ : Set (EuclideanSpace ℝ (Fin (m+1)))))
    {C : ℝ} (hC : 0 ≤ C)
    (hG : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      |wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x|≤C*x (Fin.last m))
    (htrace : trace m (restrictCLM (HalfSpace.measurableSet_upper (m+1))
      (subset_univ (HalfSpace.upper (m+1))) (lowerOrderCLM (by omega : 1 ≤ 2) G))=0) :
    ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      |trace m (restrictCLM (HalfSpace.measurableSet_upper (m+1))
        (subset_univ (HalfSpace.upper (m+1))) (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) G)) y|≤C := by
  let R : WkpSpaceOn (m+1) 1 2 univ →L[ℝ] WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
    restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
  let u := lowerOrderCLM (by omega : 1 ≤ 2) G
  let k := PDE.Common.lastIndex (n := m+1)
  let ε := fun i : ℕ => 1/((i : ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := Nat.one_div_pos_of_nat
  have htraceR : trace m (R u)=0 := htrace
  have hbound (i : ℕ) : ∀ᵐ y : EuclideanSpace ℝ (Fin m),
      |trace m (R (differenceQuotientH1 k (ε i) u)) y|≤C := by
    have ht := halfspace_Hilbert_trace_abs_le_of_height_bound _ hC
      (global_inward_translated_base_abs_height u C hG (hε i).le)
    have heq : trace m (R (differenceQuotientH1 k (ε i) u))=
        (ε i)⁻¹ • trace m (R (translateH1 (coordinateStep k (ε i)) u)) := by
      simp only [differenceQuotientH1_apply,map_smul,map_sub,htraceR,sub_zero]
    rw [heq]
    filter_upwards [Lp.coeFn_smul ((ε i)⁻¹)
      (trace m (R (translateH1 (coordinateStep k (ε i)) u))),ht] with y hy hz
    rw [hy,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_nonneg (inv_nonneg.mpr (hε i).le)]
    calc
      _ ≤ (ε i)⁻¹*(C*ε i) := mul_le_mul_of_nonneg_left hz (inv_nonneg.mpr (hε i).le)
      _ = C*((ε i)⁻¹*ε i) := by ring
      _ = C := by rw [inv_mul_cancel₀ (hε i).ne',mul_one]
  have hlim := ((trace m).continuous.tendsto _).comp ((R.continuous.tendsto _).comp
    (tendsto_global_H2_differenceQuotientH1 G k ε tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => (hε i).ne')))
  exact lp_ae_abs_le_of_tendsto_varying_bounds hlim tendsto_const_nhds hbound

end WeightedCalderon.Extension
