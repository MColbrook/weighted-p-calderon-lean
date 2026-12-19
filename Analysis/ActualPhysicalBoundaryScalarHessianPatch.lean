module
public import ActualSmoothBoundaryScalarChartHessianJet
public import ActualSmoothDomainPrescribedGradientPhysicalPatch
public import ActualHessianCoordinateHolderTransport
public import ActualGradientCoordinateSecondChain
import Mathlib.Tactic
/-! The original scalar PDE constructs a SAME-exponent physical Hessian on
a true closed boundary patch. Actual chart H2 jets, literal second chain rule,
true QMP, and open AE/continuity identify derivatives of the SAME global
weak-gradient reading. No physical Hessian, transported jet, global H2 or
ambient C2 certificate is supplied. Codex AI; Physical genuine chart geometry
and Root/native closed-reading constructions are reused with attribution. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal ContDiff Sobolev InnerProductSpace Topology
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem scalar_linear_map_coordinate_sum
    {n : ℕ} (D : EuclideanSpace ℝ (Fin n)→L[ℝ] ℝ) :
    D=∑ j,D (EuclideanSpace.single j 1) •
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin n)→L[ℝ] ℝ) := by
  ext v
  have hv := EuclideanSpace.map_eq_sum_smul_single D v
  rw [hv]
  simp only [ContinuousLinearMap.sum_apply,ContinuousLinearMap.smul_apply,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j hj
  change v j*D (EuclideanSpace.single j 1)=D (EuclideanSpace.single j 1)*v j
  ring

theorem exists_actual_physical_boundary_patch_scalar_hessian
    {m : ℕ} (D : SmoothBoundedDomain (m+1))
    {q : ℝ≥0∞} (hq2 : 2<q)
    (hq : q≤(if 2 < m+1 then Inequalities.pStar (m+1) 2 else 4 : ℝ≥0))
    (A : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))))
    (a : Fin A.N) (he : ContDiff ℝ ∞ (A.chart a))
    (hei : ContDiff ℝ ∞ (A.chart a).symm)
    (P : Space (m+1)) (hP : P∈frontier (D.carrier : Set (Space (m+1))))
    (hPs : P∈(A.chart a).source)
    (g : CalderonN.MetricField (m+1)) (hg : CalderonN.SmoothMetric univ g)
    (B : Fin (m+1) → Fin (m+1) → DerivLp (m+1) ∞ (D.carrier : Set (Space (m+1))))
    (hB : ∀ i j,(B i j : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))]
        fun x => g x i j)
    (U : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))))
    (f0 : DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Space (m+1)→ℝ)
    (hf0 : (f0 : Space (m+1)→ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : HolderOnWith M γ f (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        ⟪f0,baseCoordCLM V⟫_ℝ)
    (G0 : Fin (m+1)→Space (m+1)→ℝ)
    (hG0C : ∀ i,ContinuousOn (G0 i) (closure (D.carrier : Set (Space (m+1)))))
    (hG0Read : ∀ i,G0 i =ᵐ[SobolevSpace.domainMeasure (m+1)
      (D.carrier : Set (Space (m+1)))] derivCoordCLM i U) :
    ∃ (ρ : ℝ) (C : ℝ≥0) (H : Fin (m+1)→Fin (m+1)→Space (m+1)→ℝ),
      0<ρ ∧ closedBall P ρ⊆(A.chart a).source ∧
      (∀ i j,ContinuousOn (H i j)
        (closure (D.carrier : Set (Space (m+1)))∩closedBall P ρ)) ∧
      (∀ i j,HolderOnWith C γ (H i j)
        (closure (D.carrier : Set (Space (m+1)))∩closedBall P ρ)) ∧
      ∀ i,ContDiffOn ℝ 1 (G0 i) ((D.carrier : Set (Space (m+1)))∩ball P ρ) ∧
        ∀ x∈(D.carrier : Set (Space (m+1)))∩ball P ρ,HasFDerivAt (G0 i)
          (∑ j,H i j x • (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ)) x := by
  classical
  letI : Fact (0 < m+1) := ⟨Nat.succ_pos m⟩
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  obtain ⟨r,CG,CH,Gc,Hc,hr,_hTarget,hGcCont,hGcHolder,hHcCont,hHcHolder,hGcClass,hChain⟩ :=
    exists_actual_smooth_boundary_chart_scalar_hessian_jet D hq2 hq A a he hei
      P hP hPs g hg B hB U f0 f hf0 hγ0 hγ1 hf hWeak
  let P0 := A.chart a P
  let V := (A.chart a).source∩(fun x => A.chart a x) ⁻¹' ball P0 (r/2)
  have hV : IsOpen V :=
    (A.chart a).open_source.inter (isOpen_ball.preimage he.continuous)
  have hPV : P∈V := by
    change P∈(A.chart a).source ∧ A.chart a P∈ball (A.chart a P) (r/2)
    exact ⟨hPs,mem_ball_self (half_pos hr)⟩
  obtain ⟨s,hs,hRoom⟩ := Metric.isOpen_iff.mp hV P hPV
  let ρ : ℝ := s/2
  have hρ : 0<ρ := by dsimp only [ρ]; positivity
  have hPatch : ∀ x∈closedBall P ρ,
      x∈(A.chart a).source ∧ A.chart a x∈ball P0 (r/2) := by
    intro x hx
    exact hRoom ((closedBall_subset_ball (by dsimp only [ρ]; linarith)) hx)
  let S := closure (HalfSpace.upper (m+1)∩ball P0 r)
  have hS : IsCompact S :=
    ((isBounded_ball (x := P0) (r := r)).subset inter_subset_right).isCompact_closure
  let K0 := closedBall P ρ
  let K := closure (D.carrier : Set (Space (m+1)))∩closedBall P ρ
  have hImage := (Trace.C1.chart_isImage_domain (n := m+1)
    (Ω := (D.carrier : Set (Space (m+1)))) a).closure
  have hMap : MapsTo (fun x => A.chart a x) K S := by
    intro x hx
    have hxRoom := hPatch x hx.2
    have hyClosure : A.chart a x∈closure (HalfSpace.upper (m+1)) :=
      (hImage.apply_mem_iff hxRoom.1).mpr hx.1
    have hyBall : A.chart a x∈ball P0 r :=
      (ball_subset_ball (by linarith : r/2≤r)) hxRoom.2
    have hh := isOpen_ball.inter_closure (s := ball P0 r)
      (t := HalfSpace.upper (m+1)) ⟨hyBall,hyClosure⟩
    simpa only [S,inter_comm] using hh

  let Jac (k i : Fin (m+1)) (x : Space (m+1)) :=
    (fderiv ℝ (fun y => A.chart a y) x (EuclideanSpace.single i 1)) k
  let DJ (j k i : Fin (m+1)) := PDE.partialDeriv j (Jac k i)
  have hJac (k i : Fin (m+1)) : ContDiff ℝ ∞ (Jac k i) := by
    have hDf : ContDiff ℝ ∞ (fderiv ℝ (fun x => A.chart a x)) :=
      he.fderiv_right (by simp)
    exact (PiLp.proj (𝕜 := ℝ) (2 : ENNReal) (fun _ : Fin (m+1) => ℝ) k).contDiff.comp
      (hDf.clm_apply (contDiff_const (c := EuclideanSpace.single i (1 : ℝ))))
  have hDJ (j k i : Fin (m+1)) : ContDiff ℝ ∞ (DJ j k i) := by
    exact (hJac k i).fderiv_right (by simp) |>.clm_apply
      (contDiff_const (c := EuclideanSpace.single j (1 : ℝ)))
  have hJacD (k i : Fin (m+1)) (x : Space (m+1)) :
      HasFDerivAt (Jac k i)
        (∑ j,DJ j k i x • (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ)) x := by
    have hd := ((hJac k i).differentiable (by simp) x).hasFDerivAt
    have heq : fderiv ℝ (Jac k i) x=
        ∑ j,DJ j k i x • (EuclideanSpace.proj j : Space (m+1)→L[ℝ] ℝ) :=
      scalar_linear_map_coordinate_sum _
    rw [heq] at hd
    exact hd
  obtain ⟨CP,hCP⟩ := exists_actual_holder_matrix_pullback_on_subset K0 K S
    (isCompact_closedBall P ρ) (convex_closedBall P ρ) inter_subset_right hS
    (fun x => A.chart a x) (he.of_le (by simp)).contDiffOn hMap
    (fun i k => Jac k i) (fun i k => (hJac k i).of_le (by simp) |>.contDiffOn)
    Gc hγ0 hγ1.le hGcHolder
  have hK : IsCompact K := D.bounded.isCompact_closure.of_isClosed_subset
    (isClosed_closure.inter isClosed_closedBall) inter_subset_left
  obtain ⟨CHp,hCHp⟩ := exists_actual_hessian_coordinate_holder_transport K0 K S
    (isCompact_closedBall P ρ) (convex_closedBall P ρ) hK inter_subset_right hS
    (fun x => A.chart a x) (he.of_le (by simp)).contDiffOn hMap Jac DJ
    (fun k i => (hJac k i).of_le (by simp) |>.contDiffOn)
    (fun j k i => (hDJ j k i).of_le (by simp) |>.contDiffOn)
    Gc Hc hγ0 hγ1.le hGcHolder hHcHolder
  let PG (i : Fin (m+1)) (x : Space (m+1)) := ∑ k,Jac k i x*Gc k (A.chart a x)
  let HP (i j : Fin (m+1)) (x : Space (m+1)) :=
    (∑ k,DJ j k i x*Gc k (A.chart a x))+
      ∑ k,Jac k i x*(∑ l,Jac l j x*Hc k l (A.chart a x))
  have hGradientReading (i : Fin (m+1)) (x : Space (m+1))
      (hx : x∈(A.chart a).source) :
      PG i x=(chartGradientMap (A.chart a) (A.chart a x)
        (WithLp.toLp 2 (fun j => Gc j (A.chart a x)))) i := by
    change (∑ j,(fderiv ℝ (fun y => A.chart a y) x
      (EuclideanSpace.single i 1)) j*Gc j (A.chart a x))=
        ((fderiv ℝ (fun y => A.chart a y)
          ((A.chart a).symm (A.chart a x))).adjoint
            (WithLp.toLp 2 (fun j => Gc j (A.chart a x)))) i
    rw [(A.chart a).left_inv hx,actual_adjointMap_coordinate]
    apply Finset.sum_congr rfl
    intro j hj
    change _=Gc j (A.chart a x)*_
    ring
  have hPGNative : ∀ i,PG i =ᵐ[SobolevSpace.domainMeasure (m+1)
      ((D.carrier : Set (Space (m+1)))∩ball P ρ)] derivCoordCLM i U := by
    let E := Boundary.C1ExtensionAtlas.Charts.chartOnΩ
      (Ω := (D.carrier : Set (Space (m+1)))) a
    have hTargetUpper : E.target⊆HalfSpace.upper (m+1) :=
      Boundary.C1ExtensionAtlas.Charts.chartOnΩ_target_subset_upper a
    have hOnTarget := hChain.filter_mono (ae_mono
      (domainMeasure_le hTargetUpper))
    have hPull := (quasiMeasurePreserving_partialHomeomorph (E := E)
      (A.chart_contDiff a) (A.chart_symm_contDiff a)).ae hOnTarget
    have hLocalSubset : (D.carrier : Set (Space (m+1)))∩ball P ρ⊆E.source := by
      intro x hx
      exact ⟨(hPatch x (ball_subset_closedBall hx.2)).1,hx.1⟩
    have hLocal := hPull.filter_mono (ae_mono (domainMeasure_le hLocalSubset))
    intro i
    filter_upwards [hLocal,ae_restrict_mem
      (D.carrier.isOpen.inter isOpen_ball).measurableSet] with x hx hxLocal
    have hxRoom := hPatch x (ball_subset_closedBall hxLocal.2)
    have hIn : E x∈ball P0 r :=
      (ball_subset_ball (by linarith : r/2≤r)) hxRoom.2
    have hh := congrArg (fun z : Space (m+1) => z i) (hx hIn)
    change (chartGradientMap (A.chart a) (A.chart a x)
      (WithLp.toLp 2 (fun j => Gc j (A.chart a x)))) i=
        derivCoordCLM i U ((A.chart a).symm (A.chart a x)) at hh
    calc
      PG i x = (chartGradientMap (A.chart a) (A.chart a x)
        (WithLp.toLp 2 (fun j => Gc j (A.chart a x)))) i :=
          hGradientReading i x hxRoom.1
      _ = derivCoordCLM i U x := by
        simpa only [(A.chart a).left_inv hxRoom.1] using hh
  let O := (D.carrier : Set (Space (m+1)))∩ball P ρ
  have hO : IsOpen O := D.carrier.isOpen.inter isOpen_ball
  have hOK : O⊆K := fun x hx => ⟨subset_closure hx.1,ball_subset_closedBall hx.2⟩
  have hEq (i : Fin (m+1)) : EqOn (PG i) (G0 i) O := by
    have hRead : G0 i =ᵐ[SobolevSpace.domainMeasure (m+1) O] derivCoordCLM i U :=
      ae_restrict_of_ae_restrict_of_subset
        (show O⊆(D.carrier : Set (Space (m+1))) from inter_subset_left) (hG0Read i)
    have hAE : PG i =ᵐ[SobolevSpace.domainMeasure (m+1) O] G0 i :=
      (hPGNative i).trans (Filter.EventuallyEq.symm hRead)
    exact MeasureTheory.Measure.eqOn_open_of_ae_eq hAE hO
      ((hCP i).continuousOn hγ0 |>.mono hOK)
      ((hG0C i).mono (fun x hx => subset_closure hx.1))
  have hMapOpen : MapsTo (fun x => A.chart a x) O (HalfSpace.upper (m+1)∩ball P0 r) := by
    intro x hx
    have hxRoom := hPatch x (ball_subset_closedBall hx.2)
    refine ⟨(A.chart_mem_iff_upper a x hxRoom.1).mp hx.1,?_⟩
    exact (ball_subset_ball (by linarith : r/2≤r)) hxRoom.2
  refine ⟨ρ,CHp,HP,hρ,fun x hx => (hPatch x hx).1,
    fun i j => (hCHp i j).continuousOn hγ0,hCHp,?_⟩
  intro i
  have hPG1 : ContDiffOn ℝ 1 (PG i) O := by
    apply ContDiffOn.sum
    intro k hk
    exact ((hJac k i).of_le (by simp)).contDiffOn.mul
      ((hGcClass k).1.comp (he.of_le (by simp)).contDiffOn hMapOpen)
  refine ⟨hPG1.congr (fun x hx => (hEq i hx).symm),?_⟩
  intro x hx
  have hD := actual_gradient_coordinate_second_chain (fun y => A.chart a y)
    (fderiv ℝ (fun y => A.chart a y) x) Jac DJ Gc Hc i x
    ((he.differentiable (by simp) x).hasFDerivAt) (fun l j => rfl)
    (fun k => hJacD k i x) (fun k => (hGcClass k).2 _ (hMapOpen hx))
  have heq : G0 i =ᶠ[𝓝 x] PG i := by
    filter_upwards [hO.mem_nhds hx] with y hy
    exact (hEq i hy).symm
  exact hD.congr_of_eventuallyEq heq
end WeightedCalderon.CriticalRegularity
