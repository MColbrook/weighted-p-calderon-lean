module
public import FirstLogUniformBoundarySize
public import CappedChartNormalTrace

/-! Actual chart height and native inward-normal trace bounds with ONE radius
and constant BEFORE EVERY logarithmic weight. Only ||Db|| on the physical
domain enters their quantitative budget. Actual SAME-state H2 and tangential
zero traces are constructed qualitatively, never supplied. No common ambient
log extension or higher-jet bound. Codex AI; attributed true common-centre
projection, CappedChartNormalTrace and pinned PDEAtlas/Mathlib H2/trace proofs. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.Trace.HalfSpace WeightedCalderon.WeakProblem
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions Topology
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
 theorem exists_first_log_uniform_capped_chart_height_size {m : ℕ}
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (e : OpenPartialHomeomorph (Space (m+1)) (Space (m+1)))
    (hPe : P ∈ e.source) (he : ContDiff ℝ ∞ e) (hei : ContDiff ℝ ∞ e.symm)
    (hside : ∀ x ∈ e.source,x ∈ D.carrier ↔ 0 < e x (Fin.last m))
    (hface : e P (Fin.last m)=0) (J1 : ℝ) (hJ1 : 0 ≤ J1) :
    ∃ δ C : ℝ,0 < δ ∧ 0 < C ∧
      ∀ (b : Space (m+1) → ℝ),ContDiff ℝ ∞ b →
      (∀ x ∈ D.carrier,‖gradient b x‖ ≤ J1) → ∀ (ε L : ℝ),0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∀ᵐ y ∂volume.restrict {y : Space (m+1) | 0 < y (Fin.last m)},
        y ∈ ball (e P) δ →
          |wkpBaseCoordinateCLM U (e.symm y)-f (e.symm y)|≤C*y (Fin.last m) := by
  obtain ⟨r,C,hr,hC,hphysical⟩ :=
    exists_first_log_uniform_capped_common_center_boundary_size D p hp f hf P hP J1 hJ1
  obtain ⟨δ,K,hδ,hK,hheight⟩ := actual_common_center_size_implies_chart_height_bound
    (D.carrier : Set (Space (m+1))) D.carrier.isOpen.measurableSet e (Fin.last m)
      P hPe he hei hside hface r C hr hC.le
  refine ⟨δ,C*K,hδ,mul_pos hC hK,?_⟩
  intro b hb hDb ε L hε hL U H hH htrace hweak
  exact hheight (wkpBaseCoordinateCLM U) f (hphysical b hb hDb ε L hε hL U H hH htrace hweak)

 theorem exists_first_log_uniform_capped_chart_normal_trace {m : ℕ} [Fact (0 < m+1)]
    (D : SmoothBoundedDomain (m+1)) (p : ℝ) (hp : 1 < p)
    (f : Space (m+1) → ℝ) (hf : ContDiff ℝ ∞ f)
    (P : Space (m+1)) (hP : P ∈ frontier (D.carrier : Set (Space (m+1))))
    (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (a : Fin A.N) (hPe : P ∈ (A.chart a).source)
    (he : ContDiff ℝ ∞ (A.chart a)) (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (hside : ∀ x ∈ (A.chart a).source,x ∈ D.carrier ↔ 0 < A.chart a x (Fin.last m))
    (hface : A.chart a P (Fin.last m)=0) (J1 : ℝ) (hJ1 : 0 ≤ J1) :
    ∃ δ C : ℝ,0 < δ ∧ 0 < C ∧
      ∀ (b : Space (m+1) → ℝ),ContDiff ℝ ∞ b →
      (∀ x ∈ D.carrier,‖gradient b x‖ ≤ J1) →
      ∀ η : _root_.TestFunction (⊤ : Opens (Space (m+1))) ℝ ⊤,
      tsupport η.toFun ⊆ ball (A.chart a P) δ →
      tsupport η.toFun ⊆ (A.chart a).target →
      (∀ y ∈ HalfSpace.upper (m+1),|η.toFun y|≤1) →
      ∀ (ε L : ℝ),0 < ε → 0 < L →
      ∀ U H : WkpSpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
      (wkpBaseCoordinateCLM H : Space (m+1) → ℝ)
        =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f →
      U-H ∈ wkp0SubmoduleOn (n := m+1) (k := 1) (p := 2)
        (Ω := (D.carrier : Set (Space (m+1)))) →
      (∀ Z : Wkp0SpaceOn (m+1) 1 2 (D.carrier : Set (Space (m+1))),
        Integrable (nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z)
          (SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))) ∧
        (∫ x,nativeCappedFluxPair p (fun x => Real.exp (b x)) ε L U Z x
          ∂SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1))))=0) →
      ∃ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
        lowerOrderCLM (by omega : 1 ≤ 2) W ∈
          (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule ∧
        (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1 ≤ 2) W) : Space (m+1) → ℝ)
          =ᵐ[SobolevSpace.domainMeasure (m+1) (HalfSpace.upper (m+1))]
            (fun y => η.toFun y*(wkpBaseCoordinateCLM U ((A.chart a).symm y)-f ((A.chart a).symm y))) ∧
        (∀ k : Fin (m+1),k ≠ PDE.Common.lastIndex (n := m+1) →
          partialDerivCLM k W ∈ (h10SubmoduleOn (n := m+1) (Ω := HalfSpace.upper (m+1))).toSubmodule) ∧
        ∀ᵐ y : Space m,
          |trace m (partialDerivCLM (PDE.Common.lastIndex (n := m+1)) W) y|≤C := by
  obtain ⟨δ,C,hδ,hC,hheight⟩ := exists_first_log_uniform_capped_chart_height_size
    D p hp f hf P hP (A.chart a) hPe he hei hside hface J1 hJ1
  refine ⟨δ,C,hδ,hC,?_⟩
  intro b hb hDb η hηball hηtarget hηbound ε L hε hL U H hH htrace hweak
  have hWeight : SmoothPositiveWeight D.carrier (fun x => Real.exp (b x)) :=
    ⟨⟨⊤,subset_univ _,hb.exp.contDiffOn⟩,fun _ _ => Real.exp_pos _⟩
  obtain ⟨W,hWtrace,hWbase,hWtan⟩ := exists_actual_original_weight_capped_shifted_chart_H2
    D A a (he.of_le (by simp)) (hei.of_le (by simp)) η hηtarget hηbound
      p ε L hp hε hL (fun x => Real.exp (b x)) hWeight f hf H U hH htrace hweak
  refine ⟨W,hWtrace,hWbase,hWtan,?_⟩
  apply localized_H2_normal_trace_bound_of_local_height W hWtrace
    (fun y => wkpBaseCoordinateCLM U ((A.chart a).symm y)-f ((A.chart a).symm y))
      (A.chart a P) δ C hC.le η hηball hηbound hWbase
  have hh := hheight b hb hDb ε L hε hL U H hH htrace hweak
  simpa [SobolevSpace.domainMeasure,HalfSpace.upper,PDE.Common.lastIndex,Fin.last] using hh

end WeightedCalderon.CriticalRegularity
