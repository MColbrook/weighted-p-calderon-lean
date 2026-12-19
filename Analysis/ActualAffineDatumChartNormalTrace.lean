module
public import ActualAffineDatumCappedBoundarySize
public import CappedChartNormalTrace
/-! Genuine common normal traces for every affine smooth datum, in a given
actual source chart. Radius and bound precede t, caps, cutoffs, and states.
The SAME shifted chart H2 graph and tangential zero traces are constructed.
Codex AI; attributed native chart-H2/height/trace proofs reused. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Topology
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable {m : ℕ}
local notation "E" => Space (m+1)

theorem exists_actual_uniform_affine_capped_chart_normal_trace
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1<p)
    (f h b : E→ℝ) (hf : ContDiff ℝ ∞ f) (hh : ContDiff ℝ ∞ h) (hb : ContDiff ℝ ∞ b)
    (P : E) (hP : P∈frontier (D.carrier : Set E))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set E))
    (a : Fin A.N) (hPe : P∈(A.chart a).source)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (hside : ∀ x∈(A.chart a).source,x∈D.carrier ↔ 0<A.chart a x (Fin.last m))
    (hface : A.chart a P (Fin.last m)=0) :
    ∃ δ C : ℝ,0<δ ∧ 0<C ∧
      ∀ η : _root_.TestFunction (⊤ : TopologicalSpace.Opens E) ℝ ⊤,
      tsupport η.toFun ⊆ ball (A.chart a P) δ →
      tsupport η.toFun ⊆ (A.chart a).target →
      (∀ y∈HalfSpace.upper (m+1),|η.toFun y|≤1) →
      ∀ t : ℝ,|t|≤1 → ∀ ε L : ℝ,0<ε → 0<L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set E),
      (wkpBaseCoordinateCLM H : E→ℝ)=ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)](f+t•h) →
      U-H∈wkp0SubmoduleOn (n:=m+1) (k:=1) (p:=2) (Ω:=(D.carrier : Set E)) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set E),
        Integrable (nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set E)) ∧
        (∫ x,nativeCappedFluxPair p (fun x=>Real.exp (b x)) ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set E))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1≤2) W∈(h10SubmoduleOn (n:=m+1) (Ω:=HalfSpace.upper (m+1))).toSubmodule ∧
        (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) W) : E→ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
            (fun y=>η.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-(f+t•h) ((A.chart a).symm y))) ∧
        (∀ k : Fin (m+1),k≠PDE.Common.lastIndex (n:=m+1) →
          partialDerivCLM k W∈(h10SubmoduleOn (n:=m+1) (Ω:=HalfSpace.upper (m+1))).toSubmodule) ∧
        ∀ᵐ y : Space m,|trace m (partialDerivCLM (PDE.Common.lastIndex (n:=m+1)) W) y|≤C := by
  obtain ⟨r,hr,C,hC,hPhysical⟩ := exists_actual_uniform_affine_capped_common_center_boundary_size
    D p hp f h b hf hh hb P hP
  obtain ⟨δ,K,hδ,hK,hHeight⟩ := actual_common_center_size_implies_chart_height_bound
    (D.carrier : Set E) D.carrier.isOpen.measurableSet (A.chart a) (Fin.last m)
    P hPe he hei hside hface r C hr hC.le
  have hγ : SmoothPositiveWeight D.carrier (fun x=>Real.exp (b x)) :=
    ⟨⟨⊤,subset_univ _,(Real.contDiff_exp.comp hb).contDiffOn⟩,fun x _=>Real.exp_pos (b x)⟩
  refine ⟨δ,C*K,hδ,mul_pos hC hK,?_⟩
  intro η hηball hηtarget hηbound t ht ε L hε hL U H hH htrace hweak
  obtain ⟨W,hWtrace,hWbase,hWtan⟩ := exists_actual_original_weight_capped_shifted_chart_H2
    D A a (he.of_le (by simp)) (hei.of_le (by simp)) η hηtarget hηbound
      p ε L hp hε hL (fun x=>Real.exp (b x)) hγ (f+t•h) (hf.add (hh.const_smul t))
      H U hH htrace hweak
  refine ⟨W,hWtrace,hWbase,hWtan,?_⟩
  apply localized_H2_normal_trace_bound_of_local_height W hWtrace
    (fun y=>wkpBaseCoordinateCLM U ((A.chart a).symm y)-(f+t•h) ((A.chart a).symm y))
    (A.chart a P) δ (C*K) (mul_nonneg hC.le hK.le) η hηball hηbound hWbase
  have hhgt := hHeight (wkpBaseCoordinateCLM U) (f+t•h)
    (hPhysical t ht ε L hε hL U H hH htrace hweak)
  simpa [SobolevSpace.domainMeasure,HalfSpace.upper,PDE.Common.lastIndex,Fin.last] using hhgt

end WeightedCalderon.CriticalRegularity
end
