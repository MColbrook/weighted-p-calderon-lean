module
public import NativeHalfspaceVerticalValue
public import ChartScalarSourceValueIdentity
import Mathlib.Tactic

/-! Genuine actual PHYSICAL source values from the actual native normal cap.
Both the Sobolev vertical estimate and the chart/core scalar identity are proved
for the SAME W/H graph. True chartOnOmega QMP transports the result to physical
source points. A dimensional maximum of two CONSTRUCTED geometric constants
puts each actual cylinder point and its OWN boundary projection in the core.
No continuous unknown, value approximation or transport certificate is assumed.
Codex AI, with attributed imported ACL/QMP proofs. -/

@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables SobolevSpace.Slices SobolevSpace.Trace.HalfSpace
open scoped ENNReal NNReal InnerProductSpace Sobolev ContDiff Distributions
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option backward.isDefEq.respectTransparency false

theorem exists_actual_source_physical_vertical_value_bound {m : ℕ} [Fact (0 < m+1)] :
    ∃ B : ℝ,1≤B ∧
      ∀ {Ω : Set (EuclideanSpace ℝ (Fin (m+1)))}
      (A : SobolevSpace.Boundary.C1ExtensionAtlas (m+1) Ω) (a : Fin A.N)
      (hEi : ContDiff ℝ ∞ (fun y => (A.chart a).symm y))
      (f0 : EuclideanSpace ℝ (Fin (m+1)) → ℝ) (hf0 : ContDiff ℝ ∞ f0)
      (U G : WkpSpaceOn (m+1) 1 2 Ω),
      (wkpBaseCoordinateCLM G : EuclideanSpace ℝ (Fin (m+1)) → ℝ)
        =ᵐ[domainMeasure (m+1) Ω] f0 →
      ∀ htrace : U-G∈wkp0SubmoduleOn,
      ∀ (ξ η : _root_.TestFunction (⊤ : Opens (EuclideanSpace ℝ (Fin (m+1)))) ℝ ⊤)
      (hξ : tsupport ξ.toFun⊆(A.chart a).target)
      (K : Set (EuclideanSpace ℝ (Fin (m+1)))),
      K⊆(A.chart a).target →
      (∀ y∈K,ξ.toFun y=1) → (∀ y∈K,η.toFun y=1) →
      ∀ W : WkpSpaceOn (m+1) 2 2 (HalfSpace.upper (m+1)),
      lowerOrderCLM (by omega : 1≤2) W∈wkp0SubmoduleOn →
      lowerOrderCLM (by omega : 1≤2) W=
        (localizedHalfSpacePullbackCLM A.isOpen.measurableSet
          (A.chart_contDiff a) (A.chart_symm_contDiff a) (A.chart_target_bounded a)
          (A.chart_mem_iff_upper a) ξ hξ (⟨U-G,htrace⟩ : H10SpaceOn (m+1) Ω) :
            WkpSpaceOn (m+1) 1 2 (HalfSpace.upper (m+1))) →
      let H := nativeChartDatumH2 (A.chart a) hEi f0 hf0 η
      ∀ (z : EuclideanSpace ℝ (Fin m)) (r M : ℝ),0<r → 0≤M →
      ball (joinTangentialNormal (z,0)) r⊆K →
      (∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
        y∈ball (joinTangentialNormal (z,0)) r →
        |wkpBaseCoordinateCLM (partialDerivCLM (Fin.last m) (W+H)) y|≤M) →
      ∀ᵐ x ∂domainMeasure (m+1) Ω,x∈(A.chart a).source →
        (dist (splitTangentialNormal ((A.chart a) x)).1 z<r/(4*B) ∧
          0<(A.chart a) x (Fin.last m) ∧ (A.chart a) x (Fin.last m)≤r/(4*B)) →
        |wkpBaseCoordinateCLM U x-
          f0 ((A.chart a).symm
            (joinTangentialNormal ((splitTangentialNormal ((A.chart a) x)).1,0)))|
          ≤M*(A.chart a) x (Fin.last m) := by
  obtain ⟨Bv,hBv,hVert⟩ := exists_actual_native_halfspace_vertical_value_bound (m := m)
  obtain ⟨Bg,hBg,hGeom⟩ := exists_coordinate_cylinder_ball_constant (m := m)
  let B : ℝ := max Bv Bg
  have hBvB : Bv≤B := le_max_left _ _
  have hBgB : Bg≤B := le_max_right _ _
  have hB : 1≤B := hBv.trans hBvB
  refine ⟨B,hB,?_⟩
  intro Ω A a hEi f0 hf0 U G hG htrace ξ η hξ K hKt hξK hηK W hW0 hW H z r M hr hM hBall hcap
  let ρ : ℝ := r/(4*B)
  have hBvp : 0<Bv := lt_of_lt_of_le zero_lt_one hBv
  have hBgp : 0<Bg := lt_of_lt_of_le zero_lt_one hBg
  have hρv : ρ≤r/(4*Bv) := div_le_div_of_nonneg_left hr.le (by positivity)
    (mul_le_mul_of_nonneg_left hBvB (by norm_num))
  have hρg : ρ≤r/(4*Bg) := div_le_div_of_nonneg_left hr.le (by positivity)
    (mul_le_mul_of_nonneg_left hBgB (by norm_num))
  have hCorePoint (y : EuclideanSpace ℝ (Fin (m+1)))
      (hy : dist (splitTangentialNormal y).1 z<ρ ∧ 0<y (Fin.last m) ∧ y (Fin.last m)≤ρ) :
      y∈K := by
    have ht : |y (Fin.last m)|≤r/(4*Bg) := by
      rw [abs_of_pos hy.2.1]
      exact hy.2.2.trans hρg
    have hg := hGeom z (splitTangentialNormal y).1 r (y (Fin.last m))
      hr (hy.1.trans_le hρg) ht
    have hj : joinCoordinate (Fin.last m) ((splitTangentialNormal y).1,y (Fin.last m))=y := by
      rw [joinCoordinate_last_eq_tangential_normal]
      exact join_splitTangentialNormal y
    apply hBall
    simpa only [hj,joinCoordinate_last_eq_tangential_normal,Metric.mem_ball] using hg
  have hCoreBoundary (y : EuclideanSpace ℝ (Fin (m+1)))
      (hy : dist (splitTangentialNormal y).1 z<ρ) :
      joinTangentialNormal ((splitTangentialNormal y).1,0)∈K := by
    have hg := hGeom z (splitTangentialNormal y).1 r 0 hr
      (hy.trans_le hρg) (by simpa only [abs_zero] using div_nonneg hr.le (by positivity : 0≤4*Bg))
    apply hBall
    simpa only [joinCoordinate_last_eq_tangential_normal,Metric.mem_ball] using hg
  let f : EuclideanSpace ℝ (Fin (m+1)) → ℝ := fun y => η y*f0 ((A.chart a).symm y)
  have hf : ContDiff ℝ ∞ f := η.contDiff.mul (hf0.comp hEi)
  have hfc : HasCompactSupport f := η.hasCompactSupport.mul_right
  have hH : (wkpBaseCoordinateCLM (lowerOrderCLM (by omega : 1≤2) H) :
      EuclideanSpace ℝ (Fin (m+1)) → ℝ)
      =ᵐ[domainMeasure (m+1) (HalfSpace.upper (m+1))] f :=
    nativeChartDatumH2_base_ae (A.chart a) hEi f0 hf0 η
  have hValue := hVert W H hW0 f hf hfc hH z r M hr hM hcap
  have hScalar := actual_native_chart_affine_scalar_base_ae_on_core
    A a hEi f0 hf0 U G hG htrace ξ η hξ K hKt hξK hηK W hW
  have hCase : ∀ᵐ y ∂domainMeasure (m+1) (HalfSpace.upper (m+1)),
      (dist (splitTangentialNormal y).1 z<ρ ∧ 0<y (Fin.last m) ∧ y (Fin.last m)≤ρ) →
      |wkpBaseCoordinateCLM U ((A.chart a).symm y)-
        f0 ((A.chart a).symm (joinTangentialNormal ((splitTangentialNormal y).1,0)))|
        ≤M*y (Fin.last m) := by
    filter_upwards [hValue,hScalar] with y hv hs hy
    have hh := hv ⟨hy.1.trans_le hρv,hy.2.1,hy.2.2.trans hρv⟩
    rw [hs (hCorePoint y hy)] at hh
    have hη : η (joinTangentialNormal ((splitTangentialNormal y).1,0))=1 :=
      hηK _ (hCoreBoundary y hy.1)
    change |wkpBaseCoordinateCLM U ((A.chart a).symm y)-
      η (joinTangentialNormal ((splitTangentialNormal y).1,0))*
        f0 ((A.chart a).symm (joinTangentialNormal ((splitTangentialNormal y).1,0)))|
        ≤M*y (Fin.last m) at hh
    simpa only [hη,one_mul] using hh
  have hPhysical := actual_forward_chart_halfspace_predicate_ae A a _ hCase
  filter_upwards [hPhysical] with x hx hxS hxCyl
  have hh := hx hxS hxCyl
  simpa only [(A.chart a).left_inv hxS] using hh

end WeightedCalderon.CriticalRegularity
