module
public import ActualSmoothDomainPrescribedGradientChartSharp
public import ActualSmoothDomainPrescribedGradientSubsetHolder
import Mathlib.Tactic
/-! SAME prescribed-exponent gradient on a true physical closed boundary patch.
The original PDE constructs the sharp chart reading. Genuine compact C1
geometry transports its Holder exponent, and actual quasi-measure preservation
transports the chain identity back to the original native weak gradient.
No chart PDE, physical gradient or Holder certificate is supplied.
Attributed chart/pullback and compact Holder proofs reused.
New assembly: Codex AI. -/
@[expose] public noncomputable section
namespace WeightedCalderon.CriticalRegularity
open MeasureTheory Set Filter Metric TopologicalSpace SobolevSpace SobolevSpace.GraphSpace
open SobolevSpace.WeakChangeOfVariables PDE.Elliptic.Regularity.Quasilinear
open WeightedCalderon.WeakProblem
open scoped ENNReal NNReal ContDiff Sobolev InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem exists_actual_physical_boundary_patch_prescribed_gradient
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
    (F : Fin (m+1) → DerivLp (m+1) 2 (D.carrier : Set (Space (m+1))))
    (f : Fin (m+1) → Space (m+1) → ℝ)
    (hF : ∀ i,(F i : Space (m+1) → ℝ)
      =ᵐ[SobolevSpace.domainMeasure (m+1) (D.carrier : Set (Space (m+1)))] f i)
    {M γ : ℝ≥0} (hγ0 : 0<γ) (hγ1 : γ<1)
    (hf : ∀ i,HolderOnWith M γ (f i) (closure (D.carrier : Set (Space (m+1)))))
    (hWeak : ∀ V : H10SpaceOn (m+1) (D.carrier : Set (Space (m+1))),
      variableCoeffForm (multiplicationCoefficientOperator B) U V=
        -(∑ i,⟪F i,derivCoordCLM i V⟫_ℝ)) :
    ∃ (ρ : ℝ) (C : ℝ≥0) (G : Fin (m+1) → Space (m+1) → ℝ),
      0<ρ ∧ closedBall P ρ⊆(A.chart a).source ∧
      (∀ i,ContinuousOn (G i)
        (closure (D.carrier : Set (Space (m+1)))∩closedBall P ρ)) ∧
      (∀ i,HolderOnWith C γ (G i)
        (closure (D.carrier : Set (Space (m+1)))∩closedBall P ρ)) ∧
      ∀ i,G i =ᵐ[SobolevSpace.domainMeasure (m+1)
        ((D.carrier : Set (Space (m+1)))∩ball P ρ)] derivCoordCLM i U := by
  classical
  letI : Fact (0 < m+1) := ⟨by omega⟩
  letI : Boundary.C1ExtensionAtlas (m+1) (D.carrier : Set (Space (m+1))) := A
  obtain ⟨r,C,Gc,hr,hTarget,hGcCont,hGcHolder,hChain⟩ :=
    exists_actual_smooth_boundary_chart_prescribed_gradient D hq2 hq A a he hei
      P hP hPs g hg B hB U F f hF hγ0 hγ1 hf hWeak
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
  let T (i j : Fin (m+1)) (x : Space (m+1)) : ℝ :=
    (fderiv ℝ (fun y => A.chart a y) x (EuclideanSpace.single i 1)) j
  have hT (i j : Fin (m+1)) : ContDiffOn ℝ 1 (T i j) K0 := by
    have hDf : ContDiff ℝ ∞ (fderiv ℝ (fun x => A.chart a x)) :=
      he.fderiv_right (by simp)
    exact (((PiLp.proj (𝕜 := ℝ) (2 : ENNReal) (fun _ : Fin (m+1) => ℝ) j).contDiff.comp
      (hDf.clm_apply (contDiff_const (c := EuclideanSpace.single i (1 : ℝ))))).of_le
        (by simp)).contDiffOn
  obtain ⟨Cp,hCp⟩ := exists_actual_holder_matrix_pullback_on_subset K0 K S
    (isCompact_closedBall P ρ) (convex_closedBall P ρ) inter_subset_right hS
    (fun x => A.chart a x) (he.of_le (by simp)).contDiffOn hMap T hT Gc hγ0 hγ1.le hGcHolder
  let G (i : Fin (m+1)) (x : Space (m+1)) : ℝ := ∑ j,T i j x*Gc j (A.chart a x)
  have hGradientReading (i : Fin (m+1)) (x : Space (m+1))
      (hx : x∈(A.chart a).source) :
      G i x=(chartGradientMap (A.chart a) (A.chart a x)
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
  refine ⟨ρ,Cp,G,hρ,fun x hx => (hPatch x hx).1,
    fun i => (hCp i).continuousOn hγ0,hCp,?_⟩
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
    G i x = (chartGradientMap (A.chart a) (A.chart a x)
      (WithLp.toLp 2 (fun j => Gc j (A.chart a x)))) i :=
        hGradientReading i x hxRoom.1
    _ = derivCoordCLM i U x := by
      simpa only [(A.chart a).left_inv hxRoom.1] using hh

end WeightedCalderon.CriticalRegularity
