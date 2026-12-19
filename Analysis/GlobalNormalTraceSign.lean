module
public import GlobalH2DifferenceQuotient
public import HalfspaceHilbertTraceOrder
public import PDE.Spaces.Sobolev.Calculus.DifferenceQuotient.HalfSpace.Forward

/-! True inward normal trace sign from actual H2 and one-sided value order.
Inward translations preserve AE nonnegativity in the upper halfspace.
The genuine completed trace preserves that order. Its zero boundary value
therefore makes every positive inward difference-quotient trace nonnegative.
Actual H1 convergence of global H2 quotients and trace continuity give
nonnegativity of the genuine normal derivative trace. No continuous
unknown/gradient or pointwise slice/FTC certificate is assumed.
Reuse: PDEAtlas Team Apache-2.0 actual graph translations/trace calculus,
immutable 5667695a5658fd715b2b0066e961f33fe056b258, and Mathlib closed Lp order.
New assembly: Codex AI.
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

 theorem global_inward_translated_base_nonneg {m : ℕ}
    (G : WkpSpaceOn (m+1) 1 2 (univ : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hG : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),0 ≤ wkpBaseCoordinateCLM G x)
    {h : ℝ} (hh : 0 ≤ h) :
    ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      0 ≤ wkpBaseCoordinateCLM
        (restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
          (translateH1 (coordinateStep (PDE.Common.lastIndex (n := m+1)) h) G)) x := by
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
  exact hz

 theorem global_H2_normal_trace_nonneg_of_zero_trace_nonneg {m : ℕ}
    (G : WkpSpaceOn (m+1) 2 2 (univ : Set (EuclideanSpace ℝ (Fin (m+1)))))
    (hG : ∀ᵐ x ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      0 ≤ wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) G) x)
    (htrace : trace m (restrictCLM (HalfSpace.measurableSet_upper (m+1))
      (subset_univ (HalfSpace.upper (m+1))) (lowerOrderCLM (by omega : 1 ≤ 2) G))=0) :
    0 ≤ trace m (restrictCLM (HalfSpace.measurableSet_upper (m+1))
      (subset_univ (HalfSpace.upper (m+1))) (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) G)) := by
  let R : WkpSpaceOn (m+1) 1 2 univ →L[ℝ] WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1)) :=
    restrictCLM (HalfSpace.measurableSet_upper (m+1)) (subset_univ (HalfSpace.upper (m+1)))
  let u := lowerOrderCLM (by omega : 1 ≤ 2) G
  let k := PDE.Common.lastIndex (n := m+1)
  let ε := fun i : ℕ => 1/((i : ℝ)+1)
  have hε (i : ℕ) : 0 < ε i := Nat.one_div_pos_of_nat
  have htraceR : trace m (R u)=0 := htrace
  have hpos (i : ℕ) : 0 ≤ trace m (R (differenceQuotientH1 k (ε i) u)) := by
    have ht := halfspace_Hilbert_trace_nonneg _ (global_inward_translated_base_nonneg u hG (hε i).le)
    have heq : trace m (R (differenceQuotientH1 k (ε i) u))=
        (ε i)⁻¹ • trace m (R (translateH1 (coordinateStep k (ε i)) u)) := by
      simp only [differenceQuotientH1_apply,map_smul,map_sub,htraceR,sub_zero]
    rw [heq]
    apply (Lp.coeFn_nonneg _).mp
    have htAE := (Lp.coeFn_nonneg _).mpr ht
    filter_upwards [Lp.coeFn_smul ((ε i)⁻¹)
      (trace m (R (translateH1 (coordinateStep k (ε i)) u))),htAE] with y hy hz
    rw [hy,Pi.smul_apply,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr (hε i).le) hz
  have hlim := ((trace m).continuous.tendsto _).comp ((R.continuous.tendsto _).comp
    (tendsto_global_H2_differenceQuotientH1 G k ε tendsto_one_div_add_atTop_nhds_zero_nat
      (fun i => (hε i).ne')))
  have hclosed : IsClosed (Ici (0 : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin m))))):=isClosed_Ici
  exact hclosed.mem_of_tendsto hlim (Eventually.of_forall hpos)

end WeightedCalderon.Extension
